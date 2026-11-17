
properties() { '
kernel.string=CuteCat Kernel by DevCat3 @ github
do.devicecheck=1
do.modules=0
do.systemless=0
do.cleanup=1
do.cleanuponabort=0
device.name1=gta4lve
supported.versions=
supported.patchlevels=
supported.vendorpatchlevels=
'; }

boot_attributes() {
  set_perm_recursive 0 0 755 644 $RAMDISK/*;
  set_perm_recursive 0 0 750 750 $RAMDISK/init* $RAMDISK/sbin;
}

BLOCK=/dev/block/by-name/boot;
IS_SLOT_DEVICE=0;
RAMDISK_COMPRESSION=auto;
PATCH_VBMETA_FLAG=auto;

. tools/ak3-core.sh;

SOCKO_SRC=$AKHOME/modules/socko;
SOCKO_WORK=$AKHOME/socko_work;
SOCKO_IMG=$SOCKO_WORK/socko.img;
SOCKO_MNT=$SOCKO_WORK/mnt;
SOCKO_MODS=$(cd $SOCKO_SRC 2>/dev/null && ls *.ko 2>/dev/null);
SOCKO_DONE="";
SOCKO_COUNT=0;

find_socko_block() {
  local c;

  for c in /dev/block/by-name/socko /dev/block/bootdevice/by-name/socko /dev/block/platform/*/by-name/socko /dev/block/platform/*/*/by-name/socko; do
    if [ -e "$c" ]; then
      readlink -f "$c";
      return 0;
    fi;
  done;

  c=$(find /dev/block -name socko 2>/dev/null | head -n 1);
  [ "$c" ] && readlink -f "$c";
}

socko_magic() {
  local ext erofs f2fs;

  ext=$(dd if=$SOCKO_IMG bs=1 skip=1080 count=2 2>/dev/null | od -An -tx1 | tr -d ' \n');
  erofs=$(dd if=$SOCKO_IMG bs=1 skip=1024 count=4 2>/dev/null | od -An -tx1 | tr -d ' \n');
  f2fs=$erofs;

  [ "$ext" == "53ef" ] && { echo ext4; return; }
  [ "$erofs" == "e2e1f5e0" ] && { echo erofs; return; }
  [ "$f2fs" == "1020f5f2" ] && { echo f2fs; return; }

  echo unknown;
}

prepare_socko() {
  local size free fstype mod target found total;

  [ "$SOCKO_MODS" ] || abort "No .ko files found in modules/socko inside the zip. Aborting.";

  total=0;
  for mod in $SOCKO_MODS; do
    total=$((total + 1));
  done;

  SOCKO_BLK=$(find_socko_block);
  [ "$SOCKO_BLK" ] || abort "socko partition not found. Aborting.";

  blockdev --setrw $SOCKO_BLK 2>/dev/null;

  size=$(blockdev --getsize64 $SOCKO_BLK);
  [ "$size" ] && [ "$size" -gt 0 ] || abort "Cannot read socko partition size. Aborting.";
  SOCKO_SIZE=$size;

  mkdir -p $SOCKO_WORK $SOCKO_MNT;

  free=$(df -Pk $SOCKO_WORK | tail -n 1 | awk '{print $4}');
  [ "$free" ] && [ $((free * 1024)) -gt $((size + 4194304)) ] || abort "Not enough free space in $SOCKO_WORK for socko image. Aborting.";

  dd if=$SOCKO_BLK of=$SOCKO_IMG bs=4096 2>/dev/null || abort "Failed to dump socko partition. Aborting.";

  SOCKO_ORIG_MD5=$(md5sum $SOCKO_IMG | awk '{print $1}');

  fstype=$(socko_magic);
  [ "$fstype" == "ext4" ] || abort "Unsupported socko filesystem ($fstype). Only ext4 is handled. Aborting.";

  mount -t ext4 -o rw,loop $SOCKO_IMG $SOCKO_MNT 2>/dev/null || abort "Failed to mount socko image read-write. Aborting.";

  for mod in $SOCKO_MODS; do
    found=$(find $SOCKO_MNT -name $mod 2>/dev/null);

    if [ -z "$found" ]; then
      umount $SOCKO_MNT;
      abort "$mod not found inside socko. Aborting.";
    fi;

    for target in $found; do
      cat $SOCKO_SRC/$mod > $target || {
        umount $SOCKO_MNT;
        abort "Failed writing $mod (no space?). Aborting.";
      };

      sync;

      if [ "$(md5sum $SOCKO_SRC/$mod | awk '{print $1}')" != "$(md5sum $target | awk '{print $1}')" ]; then
        umount $SOCKO_MNT;
        abort "Verification failed for $mod. Aborting.";
      fi;
    done;

    SOCKO_DONE="$SOCKO_DONE $mod";
    SOCKO_COUNT=$((SOCKO_COUNT + 1));
  done;

  sync;

  umount $SOCKO_MNT || abort "Failed to unmount socko image. Aborting.";

  SOCKO_NEW_MD5=$(md5sum $SOCKO_IMG | awk '{print $1}');

  [ "$SOCKO_NEW_MD5" != "$SOCKO_ORIG_MD5" ] || abort "Image unchanged after replacement. Aborting.";
  [ "$(stat -c %s $SOCKO_IMG)" == "$SOCKO_SIZE" ] || abort "Image size changed. Aborting.";
}

flash_socko() {
  local back;

  dd if=$SOCKO_IMG of=$SOCKO_BLK bs=4096 2>/dev/null || abort "Failed to write socko partition. Restore from socko_stock.img.";

  sync;

  back=$(dd if=$SOCKO_BLK bs=4096 count=$((SOCKO_SIZE / 4096)) 2>/dev/null | md5sum | awk '{print $1}');

  [ "$back" == "$SOCKO_NEW_MD5" ] || abort "socko verification failed. Restore from socko_stock.img.";
}

prepare_socko;

dump_boot;

write_boot;

flash_socko;

