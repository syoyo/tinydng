# Differential and fuzz harness

`dngdiff`, `dngfuzz`, and the sanitizer script all run from the `lean/`
package directory.

## Corpus

The corpus lives under `tests/corpus/` (ignored by Git):

- `tests/corpus/colorchart.dng`
- `tests/corpus/tests_data/*.tiff`
- `tests/corpus/generated/seed_*.tif[f]`
- `tests/corpus/ljpeg/seed_*_lj_*.dng`

`tests/gen_v3_corpus.c` generates the `generated/seed_*` fixtures
(`gen <dir>`) and, in a separate run, the LJPEG coverage set
(`gen <dir> lj`: Annex-H selectors 1..7, 2..4 components, noise, restart
markers, padded edge tiles) into `tests/corpus/ljpeg/`.  The
`tests_data` fixtures are the small TIFFs used by the C v3 tests.  The
corpus is intentionally not committed; CI/local runs must create it first.
`dngfuzz` skips missing corpus files with a warning, so the generated corpus
can still be fuzzed in a checkout without the external fixtures.

## Checks

```sh
cd lean
.lake/build/bin/dngdiff                 # Lean model vs C loader
.lake/build/bin/dngfuzz --seed 1 --per-file 25 --no-keep
bash tests/sanitize.sh                  # ASan/UBSan C corpus run
bash tests/check_no_sorry.sh            # proof gate
bash tests/capped.sh lake build         # build capped at 4 cores / 20 GB
.lake/build/bin/dngencdiff              # Lean writer -> C and Lean readers
```

`dngdiff` compares geometry, samples-per-pixel, bit width, segment count,
metadata fields, output size, and the FNV-1a-64 pixel digest against the C
oracle (`ffi/tdl.c`).  It also checks `tinydng_decode_region` over 12
windows per image (corners, centre, full row/column, LCG windows) and over
every segment rect (what `tinydng_decode_segment` decodes) against crops of
the Lean full decode.

The C oracle builds from the `ffi/v3/` snapshot, not the repository-root
sources: copy changed C files there.  Lake does not relink `dngdiff`,
`dngfuzz` or `dngencdiff` when only `ffi-build/*.a` changes; delete those
three binaries after `ffi/build.sh` to force a relink.  `dngfuzz` mutates corpus bytes and runs the same
comparison on accepted inputs.

## Build prerequisites

```sh
cd lean
bash ffi/build.sh   # libtinydng_v3.a + libtdng_ffi.a
lake build
```
