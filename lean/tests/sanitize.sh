#!/usr/bin/env bash
# ASan/UBSan run of the real tinydng v3 C11 decoder over the bundled corpus.
# The Lean model is validated separately by `dngdiff`; this script checks the
# C side for memory and undefined-behaviour errors on the same inputs.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
pkg="$(cd "$here/.." && pwd)"
v3="$pkg/ffi/v3"
out="${TMPDIR:-/tmp}/tinydng-sanitize"
cc="${CC:-clang}"

rm -rf "$out"
mkdir -p "$out"

cflags=(-O1 -g -std=c11 -pthread -fsanitize=address,undefined -fno-omit-frame-pointer
        -DTINYDNG_NO_PSD -DTINYDNG_NO_BASELINE_JPEG -I"$v3" -I"$pkg/..")

sources=(
  tinydng_api.c tinydng_io.c tinydng_tiff.c tinydng_dng.c
  tinydng_codec.c tinydng_write.c tiny_dng_ljpeg92_v2.c
  tinydng_miniz.c
)

for src in "${sources[@]}"; do
  "$cc" "${cflags[@]}" -c "$v3/$src" -o "$out/${src%.c}.o"
done
"$cc" "${cflags[@]}" "$here/td_decode_hash.c" "$out"/*.o -o "$out/td_decode_hash"

status=0
while IFS= read -r path; do
  if [ ! -f "$pkg/$path" ]; then
    printf 'sanitize: skipping missing corpus file: %s\n' "$path" >&2
    continue
  fi
  if ! ASAN_OPTIONS=detect_leaks=0 "$out/td_decode_hash" "$pkg/$path" >/dev/null; then
    printf 'sanitizer failure: %s\n' "$path" >&2
    status=1
  fi
done <<'EOF'
tests/corpus/colorchart.dng
tests/corpus/tests_data/lzw_rgb8.tiff
tests/corpus/tests_data/packbits_rgb8.tiff
tests/corpus/tests_data/deflate_rgb8.tiff
tests/corpus/tests_data/planar_lzw_rgb8.tiff
tests/corpus/tests_data/lzw-no-predictor.tiff
tests/corpus/generated/seed_00_u16_mono.tif
tests/corpus/generated/seed_01_f32.tif
tests/corpus/generated/seed_02_pred2_u16.tif
tests/corpus/generated/seed_03_pred3_f32.tif
tests/corpus/generated/seed_04_packed12.tif
tests/corpus/generated/seed_05_packed14.tif
tests/corpus/generated/seed_06_tiled_u8.tif
tests/corpus/generated/seed_07_bigtiff_u8.tif
tests/corpus/generated/seed_08_ljpeg16.dng
tests/corpus/generated/seed_09_lzw16.tif
tests/corpus/generated/seed_10_rgb8.tif
tests/corpus/ljpeg/seed_00_lj_pred1.dng
tests/corpus/ljpeg/seed_01_lj_pred2.dng
tests/corpus/ljpeg/seed_02_lj_pred3.dng
tests/corpus/ljpeg/seed_03_lj_pred4.dng
tests/corpus/ljpeg/seed_04_lj_pred5.dng
tests/corpus/ljpeg/seed_05_lj_pred6.dng
tests/corpus/ljpeg/seed_06_lj_pred7.dng
tests/corpus/ljpeg/seed_07_lj_spp2.dng
tests/corpus/ljpeg/seed_08_lj_spp3.dng
tests/corpus/ljpeg/seed_09_lj_spp4.dng
tests/corpus/ljpeg/seed_10_lj_noise.dng
tests/corpus/ljpeg/seed_11_lj_noise_pred6.dng
tests/corpus/ljpeg/seed_12_lj_restart.dng
tests/corpus/ljpeg/seed_13_lj_tiled.dng
tests/corpus/ljpeg/seed_14_lj_tiled_spp2.dng
EOF

if [ "$status" -eq 0 ]; then
  printf 'sanitize: asan/ubsan clean on corpus\n'
fi
exit "$status"