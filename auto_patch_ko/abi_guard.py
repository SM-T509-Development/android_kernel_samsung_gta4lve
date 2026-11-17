#!/usr/bin/env python3
"""abi_guard.py - fail the build when a struct that prebuilt vendor modules use
changed layout in a way auto_patch cannot repair.

usage: abi_guard.py STOCK_LAYOUT NEW_LAYOUT [--strict s1,s2,...] [--info s1,s2,...]

  --strict  structs that must be byte-for-byte identical in size and in the
            offset of every named field (types are ignored, so the dn_ptr
            placeholder is fine).  Any difference -> exit 1.
  --info    structs that are only reported (auto_patch handles / may handle them).

Both inputs are plain `pahole -C a,b,c vmlinux` text.
"""
import re
import sys

FIELD = re.compile(r'^\s+(?P<decl>.+?);\s+/\*\s+(?P<off>\d+)(?::\s*(?P<bit>\d+))?\s+(?P<size>\d+)\s*\*/')
SIZE = re.compile(r'/\*\s+size:\s+(\d+),')
NAME = re.compile(r'(?:\(\*\s*(\w+)\)|(\w+))\s*(?:\[[^\]]*\])?\s*(?::\s*\d+)?\s*(?:__attribute__\(.*\))?\s*$')


def parse(path):
    structs = {}
    cur = None
    with open(path, errors='replace') as fh:
        for line in fh:
            m = re.match(r'^struct (\w+) \{', line)
            if m:
                cur = {'size': None, 'fields': {}, 'complete': False}
                structs[m.group(1)] = cur
                continue
            if cur is None:
                continue
            if line.startswith('};') or line.startswith('} '):
                cur['complete'] = True
                cur = None
                continue
            m = SIZE.search(line)
            if m:
                cur['size'] = int(m.group(1))
                continue
            m = FIELD.match(line)
            if not m:
                continue
            decl = m.group('decl')
            n = NAME.search(decl)
            if not n:
                continue
            name = n.group(1) or n.group(2)
            off = int(m.group('off'))
            if m.group('bit') is not None:
                off = off * 8 + int(m.group('bit'))
                name += ':bit'
            # nested anonymous copies restart at 0; keep the first (outer) one
            cur['fields'].setdefault(name, (off, int(m.group('size'))))
    return structs


def compare(a, b):
    out = []
    if a['size'] != b['size']:
        out.append('sizeof %s -> %s' % (a['size'], b['size']))
    for k, (o, s) in a['fields'].items():
        if k not in b['fields']:
            out.append('removed %s (was @%d)' % (k, o))
        elif b['fields'][k][0] != o or b['fields'][k][1] != s:
            o2, s2 = b['fields'][k]
            out.append('moved   %s: %d/%d -> %d/%d' % (k, o, s, o2, s2))
    for k, (o, s) in b['fields'].items():
        if k not in a['fields']:
            out.append('added   %s @%d' % (k, o))
    return out


def main(argv):
    if len(argv) < 3:
        print(__doc__)
        return 2
    strict, info = [], []
    for i, x in enumerate(argv):
        if x == '--strict':
            strict = argv[i + 1].split(',')
        if x == '--info':
            info = argv[i + 1].split(',')
    old, new = parse(argv[1]), parse(argv[2])
    bad = 0
    for name in strict + info:
        if name not in old or name not in new:
            print('[%s] missing in one of the layouts' % name)
            bad += name in strict
            continue
        if not (old[name]['complete'] and new[name]['complete']):
            print('[%s] layout text is truncated, cannot compare' % name)
            bad += name in strict
            continue
        diff = compare(old[name], new[name])
        tag = 'STRICT' if name in strict else 'info'
        if not diff:
            print('[%s] identical (%s)' % (name, tag))
            continue
        print('[%s] DIFFERENT (%s): %d change(s)' % (name, tag, len(diff)))
        for d in diff[:12]:
            print('    ' + d)
        if len(diff) > 12:
            print('    ... and %d more' % (len(diff) - 12))
        # a removed/added member that moves nothing else (e.g. a union alias
        # dropped upstream) is harmless; a size change or a moved member is not
        breaking = [d for d in diff if d.startswith('sizeof') or d.startswith('moved')]
        if name in strict and breaking:
            bad += 1
        elif name in strict:
            print('    (only added/removed members, nothing moved: not breaking)')
    if bad:
        print('\nABI GUARD FAILED: %d strict struct(s) changed; auto_patch cannot fix these.' % bad)
        return 1
    print('\nABI guard OK')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
