#!/bin/bash

set -e

clear

export CROSS_COMPILE=$(pwd)/toolchain/gcc/linux-x86/aarch64/aarch64-linux-android-4.9/bin/aarch64-linux-android-
export ARCH=arm64
export CLANG_TOOL_PATH=$(pwd)/toolchain/clang/host/linux-x86/clang-r383902/bin/
export PATH=${CLANG_TOOL_PATH}:${PATH//"${CLANG_TOOL_PATH}:"}

export BSP_BUILD_FAMILY=qogirl6
export DTC_OVERLAY_TEST_EXT=$(pwd)/tools/mkdtimg/ufdt_apply_overlay
export DTC_OVERLAY_VTS_EXT=$(pwd)/tools/mkdtimg/ufdt_verify_overlay_host
export BSP_BUILD_ANDROID_OS=y

make -C $(pwd) O=$(pwd)/out BSP_BUILD_DT_OVERLAY=y CC=clang LD=ld.lld ARCH=arm64 CLANG_TRIPLE=aarch64-linux-gnu- gta4lve_eur_open_defconfig
make -C $(pwd) O=$(pwd)/out BSP_BUILD_DT_OVERLAY=y CC=clang LD=ld.lld ARCH=arm64 CLANG_TRIPLE=aarch64-linux-gnu- -j"$(nproc)"

# auto zip flashable file for boot Image and ko files
BUILD_TIME=$(date +%Y%m%d_%H%M%S)
ZIP_NAME="BakaSU_SUSFS_${BUILD_TIME}.zip"

cp out/vmlinux auto_patch_ko/vmlinux_error
cd auto_patch_ko
rm -rf patched_ko_files
pahole -C task_struct vmlinux_fine  > layout_fine.txt
pahole -C task_struct vmlinux_error > layout_error.txt
python3 auto_patch_limited_dump.py --stock-layout layout_fine.txt --new-layout layout_error.txt
cd ..

cp out/Image AnyKernel3/Image
cp auto_patch_ko/patched_ko_files/{mali_gondul.ko,sprdwl_ng.ko} AnyKernel3/modules/socko/

cd AnyKernel3
zip -r -9 "$ZIP_NAME" .
mv "$ZIP_NAME" ..
cd ..
clear
ls -lsha "$ZIP_NAME"
