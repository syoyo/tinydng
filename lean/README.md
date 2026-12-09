# Lean 4 formalization and differential validation of tinydng v3

This directory contains an executable Lean 4 model of the lossless TIFF/DNG
decode path in `tinydng v3`, together with machine-checked proofs about the
fixed-width arithmetic and buffer geometry, and a differential harness that
links the real C11 library into a Lean executable.

The model is written against Lean 4.33.1 (`lean-toolchain`) and uses only the
standard library; there is no Mathlib dependency.

## What is modelled

- classic TIFF (42) and BigTIFF (43), little- and big-endian,
- BFS IFD traversal with SubIFDs/EXIF, depth and image-count caps,
- DNG/TIFF tags and metadata arrays, with the same checked arithmetic and
  bounds failures as the C implementation,
- uncompressed, PackBits, LZW and zlib/DEFLATE strips and tiles,
- packed 1..15-bit samples (MSB-first), 16/32-bit native samples, 1/2/4-byte
  output widths, chunky and planar layouts,
- TIFF predictors 1..7, including the 16-bit and floating-point paths,
- DNG lossless JPEG (SOF3) for the single-component 16-bit subset used by
  the corpus.

The relevant modules are `Dng/Basic.lean` (byte reader and checked
arithmetic), `Dng/Tiff.lean` (header/IFD entries), `Dng/Document.lean` (BFS
traversal), `Dng/Geometry.lean` (segment construction), and
`Dng/Codec/*.lean` plus `Dng/Decode.lean` (codecs and the whole-image
pipeline).

## Machine-checked properties

`Dng/Proofs/` contains `sorry`-free theorems:

- `Proofs/Basic.lean`: every successful reader step advances the cursor by
  exactly the number of bytes read; `checkedAdd`/`checkedMul` are sound and
  cannot overflow.
- `Proofs/Ifd.lean`: the BFS queue-depth invariant, the SubIFD depth cap, and
  the `1024` image / IFD step bounds.
- `Proofs/Geometry.lean`: `ceilDiv` produces enough bytes for a packed row,
  and output widths are positive for every supported bit depth.
- `Proofs/Codec.lean`: IFD entry-table rows fit inside the checked table
  range, segment `offset + byteCount` cannot overflow the file, little-endian
  16/32-bit reads stay below `2^16`/`2^32`, 16/32-bit stores preserve array
  size, and sign extension stays inside the signed `s`-bit range.
- `Proofs/Metadata.lean`: parser-level IFD/EXIF offset invariants:
  `parseExifInto_out_of_range`/`parseExifInto_off_lt` and
  `parseIFD_out_of_range`/`parseIFD_off_lt`.
- `Proofs/Metadata.lean` (Phase 3 parser invariants):
  `payload_size_eq`/`payload_dataOff_le` (a `payload` result has exactly
  `count*typeSize` bytes and lies inside the file); `readU64Array_guard`,
  `readU64Array_count_le` (a successful array read has exactly `count` values,
  capped by `max`), and `readU64Array_extent` (a non-empty array read stays in
  the file); `applyEntry_subIFDs_size_le` and `parseIFD_subIFDs_size_le` bound
  `subIFDs.size` by `4096`; `applyDngTag_preserves_metaOk`,
  `applyEntry_preserves_metaOk`, `parseExifInto_preserves_metaOk`,
  `parseIFD_metaOk`, plus `metaOk_default`/`metaOk_congr` and
  `mergeFixed_size`, establish the `MetaOk` fixed-capacity bundle (CFA pattern
  16, plane colours 4, matrices 9, levels 4, tone curve 64, noise profile 8,
  CR2 slices 3, etc.); `parseIFD_exifOffset_lt` bounds a present
  `exifIfdOffset` by the file size; `applyDngTag_segments`/`applyEntry_segments`
  show the entry loop never touches `image.segments`.
- `Proofs/Metadata.lean` (Phase 3 opcode lists): the model now parses
  `OpcodeList1/2/3` (`parseOpcodeList`/`parseOpcodeListGo`/`applyOpcodeExtra`
  in `Dng/Tiff.lean`, mirroring `td_parse_opcode_list`; `pushOpcode` factors
  the opcode push);
  `parseOpcodeList_short`/`parseOpcodeList_toomany` prove the skip guards;
  `parseOpcodeList_preserves_metaOk`/`parseOpcodeList_opcodes_le`/
  `parseOpcodeList_segments` preserve the metadata bundle, the 64-opcode
  budget, and the segment array; `go_extent`/`parseOpcodeList_extent` (via
  `OpcodeExtentRel` and `opcodeExtentRel_push`) bound every newly captured
  opcode's `params` by the payload; and the `OpcodeOk` bundle
  (`applyOpcodeExtra_preserves_opcodeOk`, `parseOpcodeList_preserves_opcodeOk`)
  bounds gainmap items (`maxGainmapItems`, `pixels.size = pixelCount * 4`),
  warp planes/coefficients/centre, and vignette terms/centre. The bundle is
  lifted to the full document parse (`parseIFD_opcodeOk`, via
  `applyDngTag_preserves_opcodeOk`, `parseExifInto_preserves_opcodeOk`,
  `applyEntry_preserves_opcodeOk` and `forIn_opcodeOk_gen`).
- `Proofs/Unpack.lean` (Phase 4 value-level unpack): the bps=32, 16 and packed
  byte-extraction results `uint8_ofNat_shift24(_and)`, `uint8_ofNat_shift8_32`,
  `uint8_ofNat_shift16_32`, `uint8_ofNat_low`; single-sample
  `unpackBlock_bps32_one_sample(_be)`; block equalities
  `unpackBlock_bps16_eq_spec`, `unpackBlock_bps32_eq_spec` (little-endian
  identity copy of the source prefix) and `unpackBlock_bps16_be_eq_spec`,
  `unpackBlock_bps32_be_eq_spec` (big-endian per-sample byte reversal, via
  `foldl_set2_pairs`/`foldl_set4_quads`/`foldl_set2_swap`/`foldl_set2_pairs`,
  and the parity lemmas `parity_mod`/`parity_div`/`swap_global`/`swap4_global`).
  The multi-byte peel helpers `set2_extract_succ`/`set4_extract_succ` and the
  store rewrites `writeLE16_eq`/`writeLE32_eq`/`writeLE16_be`/`writeLE32_be_eq`
  underlie them.  The little-endian kernel value lemmas `writeLE32_get`,
  `readLE16_eq_add`/`readLE32_eq_add` and the round-trips
  `readLE16_writeLE16`/`readLE32_writeLE32` close the read/write specs.
  Predictor value specifications:
  `unpredictH_byte_eq`/`unpredictH_16_eq`/`unpredictH_32_eq` (predictor 2:
  every sample is the running masked sum of its row's original samples along
  the sample axis, via `trackPrefix(16/32)`, `go8/16/32_spec`,
  `foldl_tracks_spec(_k)` and `channels_spec8/16/32`, `rows_spec8/16/32`) and
  `unpredictFP_byte_eq` (predictor 3: `fpPrefix` strided prefix sums plus the
  byte-plane transpose, via `fpAcc_spec`, `fpTranspose_spec`, `fpRow_spec`,
  `fpRows_spec`).
- `Proofs/Packed.lean` (Phase 4 packed samples): the bit-refill invariant
  `packedRefill_spec` — after the MSB-first byte refill loop, `nb' = nb + 8·(rp'-rp)`
  and `bb' = bb·256^(rp'-rp) + bytesBE src (rp'-rp) rp` — via
  `bytesBE_front`/`packedRefill_rp_ge`, plus the fuel bounds
  `packedRefill_stopped`/`packedRefill_bounds` (`bps ≤ 15` and `nb < bps + 8`
  make two iterations always sufficient).  The complete value-level
  1..15-bit packed-sample specification:
  - `packedSample` — the `bps`-bit MSB-first sample value of bits
    `[p, p+bps)` of the row's big-endian byte run, independent of the
    covering byte count (`packedSample_irrel`);
  - `PackedInv`/`packedSampleStep_inv` — the per-step loop invariant: each
    step writes the `packedSample` value of its sample (under `packedVal`
    1-bit inversion), preserves the invariant, and leaves fewer than 8 bits
    buffered;
  - `packed_row_fold` — the per-row fold satisfies the invariant for every
    sample and writes exactly the spec;
  - `unpackBlock_packed_one_row` / `unpackBlock_packed_eq_spec` — the full
    value-level unpack equalities (single row and whole block, rows
    byte-aligned), via `rows_eq_flat`, `rowstep_eq_flatstep`,
    `packedFlatStep`, `flat_append_shift`, `foldl_congr_range`,
    `packed_row_K`, `bytesBE_lt`/`bytesBE_append`/`div_shift8`/`div_mod_bits`
    and the `packedRefill` bounds.
- `Proofs/Metadata.lean` (Phase 3 document traversal, P3.5): the SubIFD
  enqueue loop is hoisted as `enqueueSubIFDs` and the post-`parseIFD` tail as
  `stepFinish` (both behaviour-identical).  The three traversal caps are
  machine-checked end to end: `enqueueSubIFDs_fields`/`enqueueSubIFDs_queue_le`
  (queue-only mutations, queue bounded by `1 <<< 20`), the `stepFinish`
  tail lemmas (`stepFinish_images_le`/`_queue_le`/`_ifdSeq`), and
  `parseDocumentStep_images_le`/`_queue_le`/`_ifdSeq_le` plus
  `parseDocumentLoop_invariants` (the fuel loop preserves all three caps).
- `Proofs/Segments.lean`: `buildSegments_bounds` proves every segment from a
  successful `buildSegments` satisfies `offset + byteCount ≤ data.size`,
  via `buildTileSegments_bounds`/`buildStripSegments_bounds` and the
  checked-push loop invariants.
- `Proofs/Segments.lean`: reusable segment-push loop invariant
  (`SegmentBound`, `forIn_range_push_segment_bounded`) for the
  successful-`buildSegments` bounds proof.
- `Proofs/Segments.lean`: `SegmentBound`, the checked-push helper
  `pushSegmentChecked` (used by `buildSegments`), and
  `pushSegmentChecked_bounds`/`forIn_range_push_segment_bounded` for the
  successful segment-build bounds proof.
- `Proofs/Codec.lean` also proves `writeLE16_get`: the shared little-endian
  16-bit store writes exactly `v &&& 255` and `(v >>> 8) &&& 255` at the
  target bytes.
- `Proofs/Unpack.lean` proves the general value-level bps=8 equality
  `unpackBlock_bps8_eq_spec`: the decoder output is the source prefix mapped
  over `Array.range (bw*bh*spp)`, via `nested_rows_eq_flat`,
  `foldl_set_range_extract`, and `set_extract_succ`.
- `Proofs/Unpack.lean` also proves the offset range-copy invariant
  `foldl_set_range_extract`/`foldl_set_size`, composing `set_extract_succ`
  into the `List.range`/`Array.set!` prefix-copy lemma for value-level
  bps=8 unpack refinement.
- `Proofs/Unpack.lean` also proves the extract/set range-copy invariant
  `set_extract_succ` (`(a.set! n v).extract 0 (n+1) = (a.extract 0 n).push v`),
  the missing building block for the general bps=8 prefix-copy proof.
- `Proofs/Unpack.lean` also proves the value-level single-pixel bps=8 case
  `unpackBlock_bps8_one_sample`.
- `Proofs/Unpack.lean` also states an explicit unpack-kernel spec:
  `unpackBlockSpecSize` and `unpackBlock_eq_spec_size` pin the shared
  `unpackBlock` output size to `bw * bh * spp * outBytesFor bps`.
- `Proofs/Ljpeg.lean`: the SOF3 bit reader consumes exactly the requested
  number of bits and returns an `n`-bit value; Huffman traversal advances by
  1..16 bits; sign extension has the three documented cases; and predictor
  modes 1..7 compute the lossless-JPEG equations.  The central theorem,
  `ljpegStep_pixel_exact`, says that every successful pixel step writes
  exactly the masked predictor-plus-residual sample into the sample array and
  its low/high bytes into the output.  `ljpegDecodeBytes_size` then pins the
  decoded buffer to `2 * width * height * components` bytes.
  `ljpegDecodeBytes_rejects_sof0/sof1/sof2/sof11` pin the baseline,
  progressive, and arithmetic-coded marker rejection paths (and
  `ljpegDecodeBytes_rejects_no_soi` pins the SOI requirement of the entry
  points, matching the C decoder);
  `parseJpeg_rejects_sof0/sof1/sof2/sof11` prove the marker-level rejection
  (SOI + SOF marker returns `none`) independently of the outer decoder.
  `lossySofMarkers` enumerates every non-SOF3 SOF variant (baseline,
  extended, progressive, differential, arithmetic-coded);
  `parseJpeg_rejects_all_lossy_sof` and `parseJpeg_rejects_lossy_sof` prove
  complete marker-level rejection for that set.
  `ljpegStepComp_size` proves the interleaved per-component pixel step
  preserves the output buffer size, and `ljpegDecodeBytes_size_multi` states
  the multi-component output bound `2 * width * height * components`.
  `ljpegStepMulti`/`ljpegMultiScan` model full interleaved multi-component
  scans; `ljpegStepMulti_sample_exact`, `ljpegStepMulti_pixel_exact`,
  `ljpegStepComp_pixel_exact`, `ljpegStepMulti_size`,
  `ljpegMultiScan_size`, and `ljpegMultiScan_trace` prove the per-sample
  reconstruction, interleaved output-byte writes, step-size preservation,
  whole-scan output size, and the complete step-by-step state trace.  `ljpegDecodeBytes` dispatches
  `comps == 1` to the single-component path and `comps > 1` to the
  multi-component path; `ljpegDecodeMulti_size` proves the dispatched
  multi-component output size.  `ljpegLoop_trace_huff`,
  `ljpegLoop_trace_survives` and `ljpegLoop_final_output_huff` give the
  symbol-tagged loop trace, the never-overwritten property and the final
  output-word/symbol tie.
- `Proofs/Inflate.lean`: `inflateCodesStep_size`/`inflateCodes_size_le`,
  `decodeDynamic_size_le`, `decodeBlocksStep_size`/`decodeBlocks_size_le`,
  and `inflateZlib_size_le` bound every successful zlib/DEFLATE decode by
  its output cap.
- `Proofs/Lzw.lean`: the LZW bit reader consumes exactly `codeSize` bits and
  returns a value below `2 ^ codeSize` (`lzwReadCode_pos`/`lzwReadCode_lt`);
  expansions are nonempty and their content is the dictionary chain
  (`lzwExpand_content`); the loop invariant `LzwInv` (a well-formed
  4096-entry dictionary) is preserved by resets and inserts; the threaded
  chunk spec `lzwDecode_go_chunks_codes` tags each chunk with a valid
  12-bit code and proves the tag sequence is a prefix of the cursor-mirroring
  `lzwCodes` (`lzwCodes_prefix_add` is fuel monotonicity,
  `lzwDecode_chunk_tags_eq_take` the exact take form). `lzwDecode_chunks_sum`
  decomposes the decoded size into the chunk sizes, `lzwDecode_chunks_nonempty`
  shows no chunk is empty, `lzwDecode_chunks_length_bound` bounds the chunk
  count by `input.size * 8 / 9`, and `lzwDecode_mem_chunk_code` attributes
  every output byte to an expansion of a valid code.
- `Proofs/PackBits.lean`: the output is a prefix of the reference expansion
  (`packbitsDecodeGo_spec`); `packbitsPacket`/`PacketOk` say a chunk is
  exactly one packet's emission, and `packbitsDecode_chunks` proves the output
  is a concatenation of such chunks. The tag list is exactly the first
  `chunks.length` entries of the cursor sequence `packbitsTags`
  (`packbitsDecode_chunks_tags_eq_take`, plus pointwise and get! forms); each
  tag lies in `[2i, input.size)` (`packbitsTags_get!_interval`,
  `packbitsDecode_chunk_tags_interval`), the chain is strictly increasing
  (`packbitsTags_pairwise`), its length is at most the fuel and at most half
  the input size (`packbitsTags_length_le_half`,
  `packbitsDecode_chunks_length_le_half`), and `packbitsDecode_chunks_sum`
  decomposes the decoded size into the packet sizes.
- `Codec/Sof11.lean`, `Codec/Sof11Arithmetic.lean`, `Codec/Sof11ArithInput.lean`:
  the SOF11 differential reconstruction `sof11Scan` produces samples below
  65536 and its byte output is the little-endian byte-pair flatMap
  (`sof11ScanBytes_toList`, `sof11ScanBytes_getElem`); each sample is
  recoverable from its pair (`sof11ScanBytes_pair_toNat`) and the encoding is
  injective on 16-bit scans (`sof11ScanBytes_inj`); the element at `i` is the
  pixel computed from the first `i` differentials (`sof11Scan_getElem`,
  `sof11Scan_extract_eq`). The arithmetic range-decoder kernel
  (`arithBit`/`arithBits`, plus the renormalising `arithInputBit`/
  `arithInputBits`) has machine-checked split cases, code-inside-range,
  positivity and a 256 floor, strict-decrease and growth bounds, byte-cursor
  containment/monotonicity/advance bounds, data preservation, and end-to-end
  specs for `sof11DecodeBytes`/`sof11DecodeBytesFromInput` (including byte-pair
  reconstruction).
- `Proofs/Decode.lean` (size): `copyBlockBytes_size`, `copyBlockBytes_get`
  (the block copy writes exactly `ob` bytes at the destination and nothing
  else), `scatterBlock_size`, `decodeSegment_size`, and `decodeImage_size`
  prove that block scattering and the whole-image segment fold preserve the
  exact output size.
- `Proofs/Decode.lean` (destination addressing): `dstSample` with
  `dstSample_lt`/`dstSample_inj` and `range_disjoint`; the channel/column/row
  fold invariants `scatterC_spec`, `scatterDX_spec`, `scatterDY_spec`
  (using `dstSample_inj_dx`/`dstSample_inj_dy`); `scatterBlockWith_get` - each
  destination byte equals its covering block byte or the original. Witness
  uniqueness for segments: `dstSample_inj_full`, `segSrc_eq`, the `SegOwns`
  structure with `SegOwns.src`/`SegOwns.src_eq`.
- `Proofs/Decode.lean` (decode value specs): `applyPredictor` and
  `decodeBlockStored_tail_value` (the decode tail is the predictor applied to
  the unpacked block); `decodeBlockStored_none` (uncompressed blocks decode
  the extracted segment bytes); `decodeSegment_eq_scatter` and
  `decodeSegment_get` (a covered destination byte equals the decoded block
  byte, planar dispatch included); `decodeImage_fold`/`decodeImage_single`/
  `decodeImage_single_get` (end-to-end for single-segment images);
  `foldlMError_tracks` (generic disjoint-track invariant for Except folds,
  with the size-aware buffer component); `planeSelF`/`effSppF` helpers and
  `decodeSegment_step`/`decodeSegment_keep` (the per-segment value/preserve
  facts).

These prove the arithmetic, length, and LJPEG pixel-reconstruction invariants
of the model, not a formal refinement of the C code. The C library is
validated operationally through the differential and sanitizer harnesses
below.

- `Codec/BaselineJpeg.lean` / `Proofs/BaselineJpeg.lean`: a pixel-level
  DC-only baseline-JPEG block model.  `baselineDcBlock` reconstructs the
  8×8 constant block `clamp(DC * Q / 8 + 128)`;
  `baselineDcBlock_size`, `baselineDcBlock_get`, and
  `baselineDcPixel_lt_256` prove its size, per-pixel value, and 8-bit range.
  `cosTable`, `baselineIdct2`, `baselineIdctPixel`, and `baselineAcBlock`
  extend the model to an 8x8 DC+AC integer IDCT; `baselineAcBlock_size`,
  `baselineAcBlock_get`, and `baselineAcBlock_get_lt_256` prove its size,
  per-pixel value, and 8-bit range.  `baselineDcCoeffFromEntropy` and
  `baselineDcPixelFromEntropy` model the baseline DC Huffman + amplitude +
  dequant + IDCT subset; `baselineDcPixelFromEntropy_lt_256` proves the
  reconstructed pixel is 8-bit.  `baselineDecodeAc`, `baselineDecodeBlock`,
  `baselineDequantBlock`, and `baselineBlockFromEntropy` model the full
  baseline DC+AC Huffman loop + dequant + IDCT path;
  `baselineBlockFromEntropy_size` and
  `baselineBlockFromEntropy_get_lt_256` prove its 64-pixel size and 8-bit
  pixel range.  `ProgressiveJpeg.lean` models the AC
  successive-approximation refinement step (`progressiveAcRefine`,
  `progressiveRefineBlock`) and reconstructs pixels through the verified
  IDCT path (`progressivePixels`); the corresponding size, per-pixel value,
  and 8-bit-range proofs are in `Proofs/ProgressiveJpeg.lean`.
  `Sof11.lean` models the SOF11 arithmetic-coded differential pixel path
  (`sof11Predict`, `sof11Pixel`, `sof11Scan`, `sof11ScanBytes`) and proves
  the scan size, the end-to-end 16-bit byte-output size, and the 16-bit
  wrapped pixel bound.  `Sof11Arithmetic.lean` adds the total range-decoder
  decision kernel (`ArithState`, `arithBit`, `arithBits`), the decoded-bit
  length theorem (`arithBits_length`), and an end-to-end
  `sof11DecodeBytes`/`sof11DecodeBytes_size` path.
  `Sof11ArithInput.lean` adds a byte-input, renormalising decoder
  (`ArithInput`, `arithRenorm`, `arithInputBit(s)`) with
  `arithInputBits_length` and `sof11DecodeBytesFromInput_size`.  `JpegImage.lean`
  assembles multiple 8x8 blocks into image-level baseline and progressive
  rasters with `baselineImage_size` and `progressiveImage_size`, and provides
  MCU/block-grid paths `baselineGridImage`/`progressiveGridImage` with
  `baselineGridImage_size`/`progressiveGridImage_size` and 8-bit pixel
  bounds.
  `Proofs/Format.lean` proves the fixed-capacity metadata padding invariant
  (`pad_size`), default CFA/raw capacities (`cfa_default_*`,
  `raw_default_*`), EXIF/segment bounds (`exif_orientation_lt_65536`,
  `segment_byteCount_lt_2_64`, `segment_width_lt_2_32`), and
  gainmap/opcode/warp/vignette default-capacity invariants.  `Proofs/Validation.lean` proves
  fast-format-check soundness (`isDngHeader_true_size_ge_four`) and checked
  header-parse soundness (`parseHeader_success_size_ge_eight`).  This complements the
  marker-level rejection rules for full baseline and progressive JPEG.

## Build

Prerequisites: `elan`/Lean 4.33.1, `lake`, a C11 compiler (`clang` on macOS),
and `ar`.

```sh
cd lean
bash ffi/build.sh       # builds libtdng_ffi.a and libtinydng_v3.a
lake build             # builds the model, proofs, dngdiff and dngunit
```

`ffi/build.sh` compiles the vendored `tinydng` sources with
`TINYDNG_NO_PSD` and `TINYDNG_NO_BASELINE_JPEG`. PSD and lossy/baseline JPEG
are deliberately outside this development's scope.

## Run the checks

```sh
cd lean
.lake/build/bin/dngunit        # arithmetic/packing smoke tests
.lake/build/bin/dngdiff        # Lean model vs. real C11 loader
bash tests/sanitize.sh         # ASan/UBSan over the same corpus
```

`dngdiff` decodes every image through `Dng.decodeImage`, decodes it again
through `tinydng_decode_image` via the FFI shim `ffi/tdl.c`, and compares
width, height, samples-per-pixel, decoded storage bit width, byte size and
the FNV-1a-64 digest of the pixel buffer. The bundled corpus covers
uncompressed, PackBits, LZW, Deflate, planar/tiled/BigTIFF, predictors 2/3,
packed 12/14-bit, 16/32-bit, and SOF3 lossless JPEG. Explicit paths can be
passed to `dngdiff` to check additional files.

The corpus is regenerated by `tests/gen_v3_corpus.c`; `tests/td_decode_hash.c`
is the standalone C oracle used by the sanitizer script.  See
`tests/HARNESS.md` for the corpus layout and the `dngdiff`/`dngfuzz`/
`sanitize.sh` commands.

## Scope and limitations

- Lossy JPEG, baseline/progressive JPEG and arithmetic-coded SOF11 are not
  modelled pixel-exactly; such inputs are rejected by the model (the C build
  here also compiles out baseline JPEG).
- PSD/PSB, streaming I/O and threading internals are out of scope.  The
  writer side is covered by an executable Lean encoder (`Dng/Encode/`:
  single-strip 16-bit mono TIFF, uncompressed or SOF3 lossless JPEG) whose
  output `dngencdiff` round-trips through both the C library and the Lean
  model; `ljpeg_roundtrip` (`Proofs/LjpegEntropy.lean`) proves the decoder
  scan reconstructs the image from a stream holding the encoder's codes.
- Multi-component LJPEG is not decoded; the corpus uses a one-component
  SOF3 image.
- The LJPEG proof characterizes each pixel step, the decoder's output size,
  and the loop trace: `ljpegLoop_trace_huff` exposes the Huffman symbol
  decoded at each step, `ljpegLoop_trace_survives` shows a written word is
  never overwritten later, and `ljpegLoop_final_output_huff` ties each final
  output word to its step's symbol (given the buffer-size invariant).  The
  differential harness checks the complete pixel buffer against the C
  implementation.  `Proofs/LjpegSpec.lean` states the single-component decoder as a whole:
  `ljpegDecodeSingle_eq_spec` shows a successful decode equals the pure
  reconstruction fold `ljpegRecon` over the residuals produced by the
  entropy layer `ljpegDiffs`.
- The proofs cover the Lean model's invariants, not a full refinement proof
  of the C implementation.
