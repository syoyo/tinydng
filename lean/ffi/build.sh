#!/usr/bin/env bash
# Build the tinydng v3 static library plus the scalar FFI oracle used by
# `dngdiff`. PSD and the stb_image baseline-JPEG path are intentionally
# compiled out: the Lean model covers the lossless DNG codecs, and the
# differential corpus contains lossless JPEG (SOF3) only.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
pkg="$(cd "$here/.." && pwd)"
root="$(cd "$pkg/.." && pwd)"
out="$pkg/ffi-build"
obj="$out/obj"
lean_prefix="$(lean --print-prefix)"
cc="${CC:-clang}"

mkdir -p "$obj"

cflags=(-O2 -std=c11 -fPIC -pthread -Wall -Wextra
        -I"$here/v3" -I"$root" -I"$lean_prefix/include"
        -DTINYDNG_NO_PSD -DTINYDNG_NO_BASELINE_JPEG)

sources=(
  tinydng_api.c tinydng_io.c tinydng_tiff.c tinydng_dng.c
  tinydng_codec.c tinydng_write.c tiny_dng_ljpeg92_v2.c
  tinydng_miniz.c
)

for src in "${sources[@]}"; do
  "$cc" "${cflags[@]}" -c "$here/v3/$src" -o "$obj/${src%.c}.o"
done

"$cc" "${cflags[@]}" -c "$here/tdl.c" -o "$obj/tdl.o"

rm -f "$out/libtinydng_v3.a" "$out/libtdng_ffi.a"
ar rcs "$out/libtinydng_v3.a" \
  $(for src in "${sources[@]}"; do printf '%s ' "$obj/${src%.c}.o"; done)
ar rcs "$out/libtdng_ffi.a" "$obj/tdl.o"

printf 'built %s and %s\n' "$out/libtinydng_v3.a" "$out/libtdng_ffi.a"
