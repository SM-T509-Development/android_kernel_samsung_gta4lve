#!/usr/bin/env python3

import re, os, sys, json, argparse, subprocess, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
try:
    from capstone import Cs, CS_ARCH_ARM64, CS_MODE_ARM
    from elftools.elf.elffile import ELFFile
except ImportError:
    sys.exit('missing deps: pip install capstone pyelftools')

CMT = re.compile(r'/\*\s*(\d+)\s+(\d+)\s*\*/')

def parse(text):
    """top-level fields of one pahole struct dump -> (fields, sizeof)"""
    fields, depth, anon, size = [], 0, 0, None
    for line in text.splitlines():
        m = re.search(r'/\*\s*size:\s*(\d+)', line)
        if m: size = int(m.group(1))
        code = line.split('/*')[0]
        c = CMT.search(line)
        entry_depth = depth
        depth += code.count('{') - code.count('}')
        closes_agg = entry_depth == 2 and depth == 1
        if c and (entry_depth == 1 and ';' in code and '{' not in code or closes_agg):
            off, sz = int(c.group(1)), int(c.group(2))
            if closes_agg:
                m = re.search(r'}\s*(\w+)', code)
                name = m.group(1) if m else None
                if not name: name = f'<anon{anon}>'; anon += 1
                fields.append(dict(name=name, off=off, size=sz, ptr_to=None)); continue
            m = re.search(r'\(\s*\*\s*(\w+)\s*\)', code) or re.search(r'(\w+)\s*(?:\[[^\]]*\]\s*)*;', code)
            if not m: continue
            p = re.match(r'\s*(?:const\s+|volatile\s+)*struct\s+(\w+)\s*\*(?!\s*\*)', code)
            fields.append(dict(name=m.group(1), off=off, size=sz, ptr_to=p.group(1) if p else None))
    return fields, size

def iter_structs(lines):
    name, buf = None, []
    for line in lines:
        if name is None:
            m = re.match(r'(?:struct|union) (\w+) \{', line)
            if m: name, buf = m.group(1), [line]
        else:
            buf.append(line)
            if line.startswith('}'):
                yield name, '\n'.join(buf); name = None

def fetch(vm, names):
    """pahole only the named structs (one pahole run, streamed) -> {name: (fields, size)}"""
    if not names: return {}
    p = subprocess.Popen(['pahole', '-C', ','.join(sorted(names)), vm], stdout=subprocess.PIPE,
                         stderr=subprocess.DEVNULL, text=True, errors='replace')
    out = {n: parse(t) for n, t in iter_structs(p.stdout)}
    p.wait()
    return out

def fetch_stock(vm, names):
    """same as fetch() but remembers results (keyed by vmlinux size+mtime) in .stock_cache.json"""
    st = os.stat(vm); key = [st.st_size, int(st.st_mtime)]
    cache_path = os.path.join(HERE, '.stock_cache.json'); cache = {}
    try:
        c = json.load(open(cache_path))
        if c.get('key') == key: cache = c['s']
    except Exception: pass
    miss = {n for n in names if n not in cache}
    if miss:
        got = fetch(vm, miss)
        for n in miss: cache[n] = list(got[n]) if n in got else None
        try: json.dump(dict(key=key, s=cache), open(cache_path, 'w'))
        except OSError: pass
    return {n: tuple(cache[n]) for n in names if cache.get(n)}

def load_layout(path, need_task=True):
    """parse a text file produced by:  pahole -C task_struct[,other,structs] vmlinux > file"""
    with open(path, errors='replace') as f:
        out = {n: parse(t) for n, t in iter_structs(f)}
    if not out or (need_task and 'task_struct' not in out): sys.exit(f'{path}: no usable structs in it')
    return out

CHECK_STRUCTS = ('task_struct,net_device,netdev_rx_queue,netdev_queue,sk_buff,wireless_dev,net,sock,socket,'
                 'device,platform_device,mm_struct,vm_area_struct,page,file,inode,dentry,cred,module')

def check_report(old, new):
    """print every struct whose size/fields differ between the two kernels. returns number of differing structs"""
    bad = 0
    for name in sorted(old):
        if name not in new: print(f'[{name}] not found in new kernel'); continue
        (fo, so), (fn, sn) = old[name], new[name]
        nb, ob = {f['name']: f for f in fn}, {f['name'] for f in fo}
        moved = [(f['name'], f['off'], nb[f['name']]['off']) for f in fo if f['name'] in nb and nb[f['name']]['off'] != f['off']]
        gone = [f['name'] for f in fo if f['name'] not in nb]
        added = [f['name'] for f in fn if f['name'] not in ob]
        if so == sn and not (moved or gone or added): print(f'[{name}] identical'); continue
        bad += 1
        print(f'[{name}] DIFFERENT  sizeof {so} -> {sn}')
        for n, a, b in moved[:15]: print(f'    moved   {n}: {a:#x} -> {b:#x}')
        if len(moved) > 15: print(f'    ... and {len(moved) - 15} more moved fields')
        for n in gone: print(f'    removed {n}')
        for n in added: print(f'    added   {n}')
    return bad

def discover(stock, new, depth=1):
    """task_struct + the structs reachable from it through pointer fields (a few levels)"""
    old_s, new_s, seen, frontier = {}, {}, set(), {'task_struct'}
    for _ in range(depth):
        frontier -= seen
        if not frontier: break
        seen |= frontier
        o, n = fetch_stock(stock, frontier), fetch(new, frontier)
        if 'task_struct' in frontier and not (o and n):
            sys.exit('task_struct not found by pahole in one of the vmlinux files (built without CONFIG_DEBUG_INFO?)')
        old_s.update(o); new_s.update(n)
        frontier = {f['ptr_to'] for d in (o, n) for fl, _ in d.values() for f in fl if f['ptr_to']}
    return old_s, new_s

def build_map(old, new):
    """every struct present in both kernels (unchanged ones too, so pointer types can be followed)"""
    m = {}
    for name, (fo, _) in old.items():
        if name not in new: continue
        nb = {f['name']: f for f in new[name][0]}
        res = []
        for f in fo:
            n = nb.get(f['name'])
            if not n or n['size'] != f['size']: continue
            res.append(dict(name=f['name'], old=f['off'], new=n['off'], size=f['size'], ptr_to=f['ptr_to'] or n['ptr_to']))
        m[name] = res
    return m

def shifted(mp):
    return sorted(n for n, fl in mp.items() if any(f['old'] != f['new'] for f in fl))

MEM = re.compile(r'\[\s*(\w+)\s*(?:,\s*#(-?(?:0x[0-9a-fA-F]+|\d+)))?\s*\](!?)(,)?')
ALIAS = {'fp': 'x29', 'lr': 'x30'}
CALLER_SAVED = {f'x{i}' for i in range(19)} | {'x30'}

def norm(r):
    r = ALIAS.get(r, r)
    return 'x' + r[1:] if re.fullmatch(r'w\d+', r) else r

def set_disp(w, d):
    if (w & 0x3b000000) == 0x39000000:
        size, V, opc = (w >> 30) & 3, (w >> 26) & 1, (w >> 22) & 3
        sc = 16 if (V and size == 0 and opc & 2) else 1 << size
        if d % sc or not 0 <= d // sc < 4096: return None
        return (w & ~(0xfff << 10)) | ((d // sc) << 10)
    if (w & 0x3b200c00) == 0x38000000:
        if not -256 <= d <= 255: return None
        return (w & ~(0x1ff << 12)) | ((d & 0x1ff) << 12)
    if (w & 0x3a000000) == 0x28000000:
        opc, V = (w >> 30) & 3, (w >> 26) & 1
        sc = (4 << opc) if V else (4 if opc == 0 else 8 if opc == 2 else 4)
        if d % sc or not -64 <= d // sc <= 63: return None
        return (w & ~(0x7f << 15)) | (((d // sc) & 0x7f) << 15)
    if (w & 0xffc00000) == 0x91000000:
        if not 0 <= d < 4096: return None
        return (w & ~(0xfff << 10)) | (d << 10)
    return None

def field_at(mp, st, off):
    best = None
    for f in mp.get(st, []):
        if f['old'] <= off < f['old'] + max(f['size'], 1) and (best is None or f['old'] > best['old']):
            best = f
    return best

def merge(a, b):
    return {r: t for r, t in a.items() if b.get(r) == t}

def patch_code(code, funcs, mp, md):
    patches, warns, fails = [], [], []
    state, alive, pending = {}, False, {}
    for ins in md.disasm(code, 0):
        a = ins.address
        if a in funcs: state, alive = {}, True; pending.pop(a, None)
        if a in pending:
            snaps = pending.pop(a) + ([state] if alive else [])
            state = snaps[0]
            for s in snaps[1:]: state = merge(state, s)
            alive = True
        mn, ops = ins.mnemonic, ins.op_str
        w = int.from_bytes(ins.bytes, 'little')
        if mn == 'mrs' and 'sp_el0' in ops:
            state[norm(ops.split(',')[0].strip())] = 'task_struct'; continue
        if mn in ('b', 'ret', 'br') or mn.startswith('b.') or mn in ('cbz', 'cbnz', 'tbz', 'tbnz'):
            m = re.search(r'#(0x[0-9a-f]+)\s*$', ops)
            if m and mn not in ('ret', 'br'): pending.setdefault(int(m.group(1), 16), []).append(dict(state))
            if mn in ('b', 'ret', 'br'): state, alive = {}, False
            continue
        if mn in ('bl', 'blr'):
            for r in CALLER_SAVED: state.pop(r, None)
            continue
        m = MEM.search(ops) if mn[:2] in ('ld', 'st') else None
        if m and not m.group(4):
            st = state.get(norm(m.group(1)))
            if st:
                off = int(m.group(2), 0) if m.group(2) else 0
                f = field_at(mp, st, off)
                dest = norm(ops.split(',')[0].strip())
                if f is None:
                    warns.append(f'{a:#x}: {mn} {ops}: {st}+{off:#x} not in any known field')
                else:
                    new = f['new'] + (off - f['old'])
                    if new != off:
                        nw = set_disp(w, new)
                        if nw is None: fails.append(f'{a:#x}: {mn} {ops}: cannot encode {st}.{f["name"]} {off:#x}->{new:#x}')
                        else:
                            ok = list(md.disasm(nw.to_bytes(4, 'little'), a))
                            patches.append((a, nw, f'{mn} {ops}  =>  {ok[0].mnemonic} {ok[0].op_str}   [{st}.{f["name"]}]'))
                    if mn == 'ldr' and dest.startswith('x') and f['ptr_to'] and off == f['old'] and f['ptr_to'] in mp:
                        state[dest] = f['ptr_to']; continue
        elif mn == 'add' and not m:
            mm = re.match(r'(\w+), (\w+), #(0x[0-9a-f]+|\d+)$', ops)
            if mm and state.get(norm(mm.group(2))):
                st, off = state[norm(mm.group(2))], int(mm.group(3), 0)
                f = field_at(mp, st, off)
                if f and f['new'] + off - f['old'] != off:
                    new = f['new'] + off - f['old']; nw = set_disp(w, new)
                    if nw is None: fails.append(f'{a:#x}: add {ops}: cannot encode {off:#x}->{new:#x}')
                    else:
                        ok = list(md.disasm(nw.to_bytes(4, 'little'), a))
                        patches.append((a, nw, f'add {ops}  =>  {ok[0].op_str}   [{st}.{f["name"]}]'))
        elif mn == 'mov' and re.fullmatch(r'x\d+, x\d+', ops):
            d, s = [norm(x.strip()) for x in ops.split(',')]
            if s in state: state[d] = state[s]; continue
        try: _, wr = ins.regs_access()
        except Exception: wr = ()
        for r in wr: state.pop(norm(ins.reg_name(r)), None)
        if mn[:2] == 'ld' and not wr: state.pop(norm(ops.split(',')[0].strip()), None)
    return patches, warns, fails

def patch_ko(path, mp, md, log):
    data = bytearray(open(path, 'rb').read())
    elf = ELFFile(open(path, 'rb'))
    if elf.header['e_machine'] != 'EM_AARCH64': log(f'  not aarch64, skipped'); return None, 0, 0
    funcs = {}
    st = elf.get_section_by_name('.symtab')
    if st:
        for s in st.iter_symbols():
            if s['st_info']['type'] == 'STT_FUNC' and isinstance(s['st_shndx'], int):
                funcs.setdefault(s['st_shndx'], set()).add(s['st_value'])
    n = nfail = 0
    for i, sec in enumerate(elf.iter_sections()):
        if not (sec['sh_flags'] & 4) or sec['sh_type'] != 'SHT_PROGBITS': continue
        p, w, f = patch_code(sec.data(), funcs.get(i, set()), mp, md)
        for off, nw, d in p:
            log(f'  {sec.name}+{off:#x}: {d}')
            data[sec['sh_offset'] + off: sec['sh_offset'] + off + 4] = nw.to_bytes(4, 'little')
        for x in w: log(f'  WARN {sec.name}+{x}')
        for x in f: log(f'  FAIL {sec.name}+{x}')
        n += len(p); nfail += len(f)
    return bytes(data), n, nfail

def main():
    ap = argparse.ArgumentParser(description='auto-patch .ko files for a new kernel build')
    ap.add_argument('new', nargs='?', help='vmlinux of the new (crashing) kernel, built with DWARF')
    ap.add_argument('--stock-layout', help='pahole text for the stock kernel (skips running pahole on it)')
    ap.add_argument('--new-layout', help='pahole text for the new kernel (skips running pahole on it)')
    ap.add_argument('--check', action='store_true', help='only compare struct layouts (use with --stock-layout/--new-layout made from pahole -C <many structs>)')
    ap.add_argument('--depth', type=int, default=1, help='1 = task_struct only (lowest RAM, default); 2-3 also follow its pointers')
    ap.add_argument('--stock', default=os.path.join(HERE, 'vmlinux_fine'))
    ap.add_argument('--clean', default=os.path.join(HERE, 'clean_ko_files'))
    ap.add_argument('-o', '--out', default=os.path.join(HERE, 'patched_ko_files'))
    ap.add_argument('--all', action='store_true', help='also copy unchanged .ko to the output dir')
    ap.add_argument('--dry-run', action='store_true', help='report only, write nothing')
    a = ap.parse_args()
    use_txt = bool(a.stock_layout and a.new_layout)
    if a.check:
        if not use_txt: sys.exit('--check needs --stock-layout and --new-layout (make them with: pahole -C ' + CHECK_STRUCTS + ' vmlinux > file)')
        n = check_report(load_layout(a.stock_layout, False), load_layout(a.new_layout, False))
        print(f'\n{n} struct(s) differ' + (' - a config change moved fields; fix the config (scripts/diffconfig) or patch the modules' if n else ''))
        sys.exit(1 if n else 0)
    need = [a.clean] + ([a.stock_layout, a.new_layout] if use_txt else [a.new, a.stock])
    for p in need:
        if not p or not os.path.exists(p): sys.exit(f'not found: {p}')
    if not use_txt and not shutil.which('pahole'): sys.exit('pahole not found (pkg/apt install dwarves)')

    print('reading struct layouts with pahole ...')
    old, new = (load_layout(a.stock_layout), load_layout(a.new_layout)) if use_txt else discover(a.stock, a.new, a.depth)
    mp = build_map(old, new)
    sh = shifted(mp)
    print(f'structs read: {len(mp)}   with shifted fields: {len(sh)}' + (f'  ({", ".join(sh[:12])}{" ..." if len(sh) > 12 else ""})' if sh else ''))
    if not sh:
        print('layouts are identical in both kernels - nothing to patch.')
        if not a.all: sys.exit(0)
    elif 'task_struct' not in mp:
        sys.exit('task_struct is missing from the layouts - the tool starts from `current`, so it needs it (pahole -C task_struct,cred,...)')
    print('note: patching only follows pointers that start at `current` (task_struct -> cred ...). '
          'Structs reached other ways (sock, net, module, net_device args) are NOT patched.')

    os.makedirs(a.out, exist_ok=True) if not a.dry_run else None
    lines = []
    def log(s): print(s); lines.append(s)
    md = Cs(CS_ARCH_ARM64, CS_MODE_ARM); md.detail = True
    changed, fails = [], 0
    for fn in sorted(os.listdir(a.clean)):
        if not fn.endswith('.ko'): continue
        log(f'== {fn}')
        if not sh:
            if not a.dry_run: shutil.copy2(os.path.join(a.clean, fn), a.out)
            continue
        data, n, nf = patch_ko(os.path.join(a.clean, fn), mp, md, log)
        fails += nf
        if data is None: continue
        log(f'  patched {n} instruction(s)')
        if n and not a.dry_run:
            open(os.path.join(a.out, fn), 'wb').write(data); changed.append(fn)
        elif n: changed.append(fn)
        elif a.all and not a.dry_run: shutil.copy2(os.path.join(a.clean, fn), a.out)
    if not a.dry_run:
        json.dump(mp, open(os.path.join(a.out, 'map.json'), 'w'), indent=1)
        open(os.path.join(a.out, 'patch_log.txt'), 'w').write('\n'.join(lines) + '\n')
    print('\n==== summary ====')
    print('modules to replace in socko:', ', '.join(changed) or 'none')
    if fails: print(f'!! {fails} instruction(s) could NOT be encoded (see FAIL lines) - those modules need manual work')
    if not a.dry_run: print('output:', a.out)
    sys.exit(2 if fails else 0)

if __name__ == '__main__': main()
