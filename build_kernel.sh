#!/bin/bash

set -e

clear

export CLANG_TOOL_PATH=$(pwd)/toolchain/clang/host/linux-x86/clang-r510928/bin
export PATH=${CLANG_TOOL_PATH}:${PATH//"${CLANG_TOOL_PATH}:"}
export ARCH=arm64
export CROSS_COMPILE=aarch64-linux-gnu-
export CLANG_TRIPLE=aarch64-linux-gnu-

export BSP_BUILD_FAMILY=sharkl5Pro
export DTC_OVERLAY_TEST_EXT=$(pwd)/tools/mkdtimg/ufdt_apply_overlay
export DTC_OVERLAY_VTS_EXT=$(pwd)/tools/mkdtimg/ufdt_verify_overlay_host
export BSP_BUILD_ANDROID_OS=y

MAKE_ARGS=( -C "$(pwd)" O="$(pwd)/out" ARCH=arm64 BSP_BUILD_DT_OVERLAY=y CC=clang LD=ld.lld AR=llvm-ar NM=llvm-nm OBJCOPY=llvm-objcopy OBJDUMP=llvm-objdump READELF=llvm-readelf STRIP=llvm-strip CLANG_TRIPLE=aarch64-linux-gnu- )

make "${MAKE_ARGS[@]}" gta4lve_eur_open_defconfig
make "${MAKE_ARGS[@]}" -j"$(nproc)"

# auto zip flashable file for boot Image and ko files
BUILD_TIME=$(date +%Y%m%d_%H%M%S)
ZIP_NAME="BakaSU_SUSFS_${BUILD_TIME}.zip"

rm -rf auto_patch_ko/patched_ko_files auto_patch_ko/layout_fine.txt auto_patch_ko/layout_error.txt auto_patch_ko/vmlinux_error
cp out/vmlinux auto_patch_ko/vmlinux_error
cd auto_patch_ko

STRUCTS=task_struct,cred,net_device,netdev_rx_queue,sk_buff,wireless_dev
pahole -C $STRUCTS vmlinux_fine  > layout_fine.txt
pahole -C $STRUCTS vmlinux_error > layout_error.txt

# 1) ABI guard: stop the build when a struct the stock modules use changed in a way auto_patch cannot repair
python3 abi_guard.py layout_fine.txt layout_error.txt \
  --strict sk_buff,net_device,netdev_rx_queue \
  --info task_struct,cred \
  || { echo "ABI BREAK: fix the config, don't flash"; exit 1; }

# 2) informational only: --check exits non-zero when structs differ, --all below patches them
python3 auto_patch_limited_dump.py --check --stock-layout layout_fine.txt --new-layout layout_error.txt || true

# 3) symbol guard: every symbol the stock modules need must be EXPORTED by the new kernel (or by another module)
llvm-nm vmlinux_error | awk 'NF==3{print $3}' | sed -n 's/^__ksymtab_//p' > ksyms.txt
llvm-nm --defined-only clean_ko_files/*.ko | awk 'NF==3{print $3}' | sed -n 's/^__ksymtab_//p' >> ksyms.txt
for f in clean_ko_files/*.ko; do llvm-nm -u "$f" | awk '$1=="U"{print $2}'; done | sort -u > need.txt
MISSING=$(comm -13 <(sort -u ksyms.txt) need.txt)
if [ -n "$MISSING" ]; then
  echo "MISSING SYMBOLS (a config you changed removed them):"
  echo "$MISSING"
  exit 1
fi

# 4) patch the modules
python3 auto_patch_limited_dump.py --all --stock-layout layout_fine.txt --new-layout layout_error.txt || { echo "PATCH FAILED"; exit 1; }
ls patched_ko_files/*.ko >/dev/null 2>&1 || { echo "NO PATCHED MODULES"; exit 1; }
cd ..

cp out/arch/arm64/boot/Image AnyKernel3/Image
mkdir -p AnyKernel3/modules/socko
rm -f AnyKernel3/modules/socko/*.ko
cp auto_patch_ko/patched_ko_files/*.ko AnyKernel3/modules/socko/

cd AnyKernel3
rm -f ./*.zip
zip -r -9 "$ZIP_NAME" Image META-INF anykernel.sh modules tools
cd ..
mv "AnyKernel3/$ZIP_NAME" .
ls -lsha "$ZIP_NAME"

