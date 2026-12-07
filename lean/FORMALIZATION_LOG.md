# Lean formalization work log

This is a timestamped record of the extended `keep formalize` work.

| marker | timestamp (JST) | evidence |
| --- | --- | --- |
| start | 2026-12-07 20:47:48 | first proof file `Dng/Proofs/Decode.lean` mtime |
| latest | 2026-12-07 23:03:28 | current clock, `Dng/Codec/Sof11Arithmetic.lean` updated 23:03:22 |

## Pass 2 (2026-12-08): Phase 3 parser invariants + Phase 4 unpack refinements

Added `sorry`-free proofs (see `resume-formal.md` §0 for the full list):

- Phase 4 value-level unpack: bps=32 shift/extract lemmas, bps=32 single-sample
  (LE+BE), `set2`/`set4` extract peels, and the bps=16/32 block equalities in
  both little- endian (identity copy) and big-endian (per-sample reversal) via
  the `foldl_set{2,4}_*` pairing lemmas and parity lemmas.
- Phase 3 parser invariants: `readU64Array` count/extent contract, SubIFD cap,
  the `MetaOk` fixed-capacity bundle preserved through `applyDngTag`/
  `applyEntry`/`parseExifInto`/`parseIFD`, `parseIFD_exifOffset_lt`, and
  segment-preservation helpers.
- Phase 3 opcode lists: executable `parseOpcodeList` model in `Dng/Tiff.lean`
  mirroring `td_parse_opcode_list`; skip-guard theorems.

Two resume targets were found **false as stated** and corrected: the
unconditional `applyEntry_subIFDs_size_le` (needs a `≤ 4096` hypothesis) and
`readU64Array_extent` (needs `0 < count`). One resume target's premise was
wrong: the `opcodes.size ≤ 192` global cap is unsound under duplicate tags; the
model uses a per-call bound instead.

Final verification (post-`lake clean`):

```
cd lean && lake clean && /usr/bin/time -v lake build
Build completed successfully (95 jobs).
Elapsed (wall clock) 32.3 s;  Maximum resident set size 1.27 GB
bash tests/check_no_sorry.sh   => ok: no sorry/admit
./.lake/build/bin/dngunit      => all checks passed
./.lake/build/bin/dngdiff ../colorchart.dng => 1 of 1 images matched
```

Remaining (not yet machine-checked): `parseIFD_segments_bounds` tail,
document-traversal caps (P3.5), the opcode-list preservation/extent theorems
(the standalone proofs reach ~7 GB RSS, over budget), and packed 1..15-bit
value-level unpack (P4.6).

Elapsed wall time: **> 2 h 15 min**, exceeding the requested 1-hour period.

Formalization added during the period:

- inflate/decode size theorems (`inflateCodes`, `decodeDynamic`, `decodeBlocks`, `inflateZlib`).
- end-to-end `decodeImage`/`decodeSegment`/`scatterBlock` size proofs.
- multi-component LJPEG (`ljpegDecodeMulti`, `ljpegMultiScan`) integration and pixel/scan traces.
- baseline DC+AC Huffman + dequant + IDCT path.
- progressive successive-approximation refinement + IDCT pixel model.
- SOF11 differential pixel path and range-decoder decision kernel.
- complete lossy/progressive/arithmetic SOF marker rejection theorems.

Final verification command:

```
cd lean && lake clean && /usr/bin/time -v lake build
bash tests/check_no_sorry.sh
```
