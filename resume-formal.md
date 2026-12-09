# TinyDNG Lean formalization — remaining work + resume prompt

Last updated: 2026-12-10 (pass 13)

**State: everything originally planned is complete and committed** (Phases 1–4,
opcode invariants, predictor value specs, scatter addressing spec, decode value
specs through decodeImage_get, the segment-disjointness chain, PackBits
refinement and LZW output/chunk specs). The only open refinement is threading
`LzwInv` through `lzwDecode_go_chunks_code` so the KwKwK chunk is tagged with
`nextCode` inside the loop (the committed version tags it with `prev`, which is
still an actual code it expands, and `chunkOk_kwkwk` proves the `nextCode` tag
under `LzwInv` as a standalone fact).

All supporting lemmas for that final refinement are committed:
`LzwInv`, `lzwInv_init/reset/set/prev`, `dict_set_ok`, `code_le_of_not_bad`,
`prev_lt_of_lzwInv`, `chunkOk_kwkwk`, `lzwChain_set_eq`, `lzwChain_stable`,
`lzwExpand_kwkwk`. What remains is the branch-scope plumbing inside the loop
induction; a fresh session should rewrite the threaded theorem from a blank
page (invariant in the statement from the start) rather than retrofitting the
committed proof.
Repository: `/mnt/nvme02/work/tinydng`
Lean project: `/mnt/nvme02/work/tinydng/lean`

## 0. Progress since pass 1 (2026-12-08, this session)

Completed and integrated (all `sorry`-free, `lake build` green, 95 jobs):

- **P4.1** `uint8_ofNat_shift24`/`_and` (plus `peel_mod`/`peel_div`/
  `reassoc_low`/`reassoc_mid`) — avoided the old `change … % 256` blow-up by
  rewriting with `Nat.mul_add_div`/`Nat.mul_add_mod` instead of `omega`/`change`.
- **P4.2** `unpackBlock_bps32_one_sample` and `_be`.
- **P4.3** `set2_extract_succ`, `set4_extract_succ`.
- **P4.4** `unpackBlock_bps16_eq_spec` (LE identity copy) and
  `unpackBlock_bps16_be_eq_spec` (BE adjacent swap).
- **P4.5** `unpackBlock_bps32_eq_spec` (LE) and `unpackBlock_bps32_be_eq_spec`
  (BE 4-byte reversal). Helpers: `uint8_ofNat_low`, `writeLE16_eq`/`_be`,
  `writeLE32_eq`/`_be_eq`, `foldl_set2_pairs`, `foldl_set4_quads`,
  `foldl_set2_swap`, `foldl_set4_swap`, `parity_mod`/`parity_div`/
  `swap_global`/`swap4_global`/`swap_global'`.
- **P3.1** `payload_size_eq`, `payload_dataOff_le`, `readU64Array_guard`,
  `readU64Array_count_le`, `readU64Array_extent` (extent needs `0 < count`,
  because the count=0 path returns `#[]` without a bounds check — the original
  statement was false).
- **P3.2** `applyEntry_subIFDs_size_le` (needs `st.subIFDs.size ≤ 4096`
  hypothesis — the unconditional form was false) and `parseIFD_subIFDs_size_le`.
- **P3.3** `mergeFixed_size`, `MetaOk`, `metaOk_default`,
  `applyDngTag_preserves_metaOk`, `applyEntry_preserves_metaOk`,
  `parseExifInto_preserves_metaOk`, `parseIFD_metaOk`, `metaOk_congr`,
  `metaOk_setSegs`, `forIn_metaOk_gen`.
- **P3.4** (complete, pass 5) `parseIFD_exifOffset_lt`;
  `applyDngTag_segments`, `applyEntry_segments` (segment-preservation
  helpers); `parseIFDEntries_segments_nil` (hoisted entry-loop lemma, pass 4);
  `parseIFD_segments_bounds` (pass 5 — every segment in a successful `parseIFD`
  result satisfies `offset + byteCount ≤ doc.data.size`).
- **P3.6** (partial) the executable model `parseOpcodeList`/`parseOpcodeListGo`/
  `applyOpcodeExtra` in `Dng/Tiff.lean` (mirrors `td_parse_opcode_list`;
  warp/vignette/gainmap shapes and the `maxOpcodes`/`maxGainmapItems` caps);
  `parseOpcodeList_short`/`parseOpcodeList_toomany`.

**Still remaining**: nothing from Phases 1–4. The last items closed in pass 9:

- P3.6 tail: `go_extent`/`parseOpcodeList_extent` (the extent
  membership-transfer) and the `OpcodeOk` content bundle for
  gainmap/warp/vignette. The `{ acc with ... }` state-elaboration blocker was
  resolved by hoisting `pushOpcode` in the model (behaviour-identical).
- P4.7: predictor value specifications `unpredictH_byte_eq`/`_16_eq`/`_32_eq`,
  `unpredictFP_byte_eq`, plus the little-endian read/write round-trips.

P3.6 (opcode lists) is **complete** (passes 8–9): the model is wired into
applyDngTag, and `Proofs/Metadata.lean` proves `go_opcodes_le`,
`applyOpcodeExtra_opcodes`, `applyOpcodeExtra_preserves_metaOk`,
`metaOk_push`, `go_metaOk`, `parseOpcodeList_preserves_metaOk`,
`parseOpcodeList_opcodes_le`, `parseOpcodeList_segments`,
`applyOpcodeExtra_segments`, `go_segments`, the extent chain
(`OpcodeExtentRel`, `go_extent`, `parseOpcodeList_extent`), and the
`OpcodeOk` content chain (`applyOpcodeExtra_preserves_opcodeOk`,
`parseOpcodeList_preserves_opcodeOk`), plus the applyDngTag
metaOk/segments opcode-arm discharges.

P3.5 (document traversal caps) is **complete** (pass 7): `enqueueSubIFDs`
and `stepFinish` hoisted in the model, and `Proofs/Metadata.lean` proves
`enqueueSubIFDs_fields`/`enqueueSubIFDs_queue_le`, the stepFinish tail
lemmas, `parseDocumentStep_images_le`/`_queue_le`/`_ifdSeq_le` and
`parseDocumentLoop_invariants` — all `sorry`-free.

P4.6 (packed 1..15-bit value-level unpack) is **complete** (pass 6): the
model's packed branch is hoisted into `packedRefill`/`packedSampleStep`/
`packedRowFold`, and `Proofs/Packed.lean` proves the full chain —
`packedRefill_spec`/`_bounds`, `packedSample(_irrel)`, `PackedInv`/
`packedSampleStep_inv`, `packed_row_fold`, `unpackBlock_packed_one_row`,
`unpackBlock_packed_eq_spec` — all `sorry`-free, with bps=5/11 unit
regressions added.

---

1. the concrete list of **remaining** Phase 1–4 work, and
2. a copy-paste **resume prompt** for a fresh agent/session.

Do not redo anything listed under “Already proven”. Start at **P4.1**.

**Remaining at a glance**

- **Phase 3:** complete (P3.1–P3.6).
- **Phase 4:** complete (P4.1–P4.7).

---

## 1. Current verified state

Fresh verification at the time of writing:

```console
$ cd lean && lake build
Build completed successfully (97 jobs).

$ bash tests/check_no_sorry.sh
ok: no sorry/admit in lean/Dng lean/Diff lean/tests
```

Last clean-build measurement (pass 9):

```console
$ cd lean && lake clean && /usr/bin/time -v lake build
Build completed successfully (97 jobs).
User time (seconds): ~269
Elapsed (wall clock): ~59 s
Maximum resident set size: ~1.38 GB
```

Constraint: keep the clean build **under ~10 minutes** and keep peak memory
well below the ~15 GB blow-up that a previous `>>> 24` proof triggered.

### 1.1 Already proven / complete

Phase 1 (SOF11 arithmetic + byte input):

- `Dng/Codec/Sof11.lean`, `Sof11Arithmetic.lean`, `Sof11ArithInput.lean`
- `Dng/Proofs/*` theorems for SOF11 renormalisation, decision kernel, and
  byte-input path (see `lean/README.md`).

Phase 2 (baseline/progressive image level and MCU grid):

- `Dng/Proofs/BaselineJpeg.lean`, `ProgressiveJpeg.lean`, `JpegImage.lean`
- MCU grid sizes/bounds, image-level size theorems, baseline DC+AC,
  dequant/IDCT, progressive refinement.

Phase 3 / codec + geometry:

- `Dng/Proofs/Inflate.lean`: `inflateCodes_size_le`,
  `decodeDynamic_size_le`, `decodeBlocks_size_le`, `inflateZlib_size_le`.
- `Dng/Proofs/Decode.lean`: `copyBlockBytes_size`, `scatterBlock_size`,
  `decodeSegment_size`, `decodeImage_size`.
- `Dng/Proofs/Ljpeg.lean`: LJPEG single/multi-component pixel and size
  theorems, predictor 1–7 equations, all lossy/progressive/arithmetic SOF
  marker rejection theorems.
- `Dng/Proofs/Segments.lean`: `buildSegments_bounds`,
  `buildTileSegments_bounds`, `buildStripSegments_bounds`,
  `buildSegmentsDispatch_bounds`, `pushSegmentChecked_bounds`,
  `forIn_range_push_segment_bounded`, `forIn_range_push_checked_bounded`.
- `Dng/Proofs/Metadata.lean`: `parseExifInto_out_of_range`,
  `parseExifInto_off_lt`, `parseIFD_out_of_range`, `parseIFD_off_lt`.
- `Dng/Proofs/Format.lean`: `pad_size`, default fixed-capacity metadata
  sizes, segment width/byteCount bounds.

Phase 4 / value-level unpack (partial):

- `Dng/Proofs/Unpack.lean`:
  - general bps=8: `unpackBlock_bps8_eq_spec`
  - bps=8 single row/sample: `unpackBlock_bps8_one_row`,
    `unpackBlock_bps8_one_sample`
  - empty block: `unpackBlock_bh_zero`
  - size spec: `unpackBlockSpecSize`, `unpackBlock_eq_spec_size`
  - row flattening: `nested_rows_eq_flat`
  - range-copy: `set_extract_succ`, `foldl_set_size`,
    `foldl_set_range_extract`
  - bps=16 single sample: `unpackBlock_bps16_one_sample`
  - UInt8 helpers: `uint8_and_255`, `uint8_ofNat_and_255`,
    `uint8_ofNat_shift8`, `uint8_ofNat_shift8'`, `uint8_ofNat_shift16`,
    `uint8_ofNat_and_255_nat`
  - generic byte helpers: `high_byte`, `and_255_of_lt`
  - array assembly: `set2`, `set4`

Validation / harness:

- `Dng/Proofs/Validation.lean`: `isDngHeader_true_size_ge_four`,
  `parseHeader_success_size_ge_eight`.
- `Dng/Proofs/Codec.lean`: `writeLE16_get` and related.
- `lean/tests/HARNESS.md`, `dngunit`, `dngdiff`, `dngfuzz` all wired in the
  lakefile.

---

## 2. Remaining work

The objective “finish Phase 1–4” is **not** complete until the items below
have machine-checked theorems and the verification protocol in §4 passes.

### Phase 3 — parser-level metadata invariants (remaining)

#### P3.1 `readU64Array` success contract

File: `lean/Dng/Tiff.lean` (`readU64Array`), new proofs in
`lean/Dng/Proofs/Metadata.lean`.

Target:

```lean
theorem readU64Array_count_le {e : Entry} {doc : Document} {max : Nat}
    {ifdIndex : UInt32} {vals : Array UInt64}
    (h : readU64Array e doc max ifdIndex = .ok vals) :
    vals.size = e.count.toNat ∧ e.count.toNat ≤ max

theorem readU64Array_extent {e : Entry} {doc : Document} {max : Nat}
    {ifdIndex : UInt32} {vals : Array UInt64}
    (h : readU64Array e doc max ifdIndex = .ok vals) :
    e.dataOff.toNat + e.count.toNat * e.typeSize.toNat ≤ doc.data.size
```

Notes:

- `readU64Array` checks `count > max` and `p.size < n * e.typeSize`, so both
  goals should follow by unfolding and `split`/`simp`.
- `extent` needs the `payload` range lemma already implicit in the model
  (`Entry.payload` returns exactly the bounded bytes); add a small
  `payload_size_le` helper if useful.

#### P3.2 SubIFD entry path

File: `lean/Dng/Tiff.lean` (`applyEntry`, tag `0x014A`), proofs in
`lean/Dng/Proofs/Metadata.lean`.

Target:

```lean
theorem applyEntry_subIFDs_size_le {doc : Document} {ifdIndex : UInt32}
    {st st' : ParsedIFD} {e : Entry}
    (h : applyEntry doc ifdIndex st e = .ok st') :
    st'.subIFDs.size ≤ 4096

theorem parseIFD_subIFDs_size_le {doc : Document} {off : Nat}
    {ifdIndex : UInt32} {st : ParsedIFD}
    (h : parseIFD doc off ifdIndex = .ok st) :
    st.subIFDs.size ≤ 4096
```

Strategy:

- For `0x014A`, `readU64Array e doc 4096` gives `vals.size ≤ 4096`, and
  `vals.map ...` preserves size.
- For every other tag, `st'.subIFDs = st.subIFDs`; carry the invariant
  `st.subIFDs.size ≤ 4096` through the `parseIFD` entry loop.
- A generic “match on `e.tag`” proof can be done by `unfold applyEntry` then
  `split <;> simp [...]`; keep it as one helper so the loop proof is short.

#### P3.3 Fixed-capacity metadata invariant bundle

File: new proofs in `lean/Dng/Proofs/Format.lean` or
`lean/Dng/Proofs/Metadata.lean`.

Define a bundled predicate:

```lean
structure MetaOk (img : ImageInfo) : Prop where
  cfa_pattern : img.cfa.pattern.size = 16
  cfa_planeColor : img.cfa.planeColor.size = 4
  raw_blackLevel : img.raw.blackLevel.size = 4
  raw_whiteLevel : img.raw.whiteLevel.size = 4
  raw_colorMatrix1 : img.raw.colorMatrix1.size = 9
  raw_colorMatrix2 : img.raw.colorMatrix2.size = 9
  raw_forwardMatrix1 : img.raw.forwardMatrix1.size = 9
  raw_forwardMatrix2 : img.raw.forwardMatrix2.size = 9
  raw_cameraCalibration1 : img.raw.cameraCalibration1.size = 9
  raw_cameraCalibration2 : img.raw.cameraCalibration2.size = 9
  raw_analogBalance : img.raw.analogBalance.size = 3
  raw_asShotNeutral : img.raw.asShotNeutral.size = 3
  raw_dngVersion : img.raw.dngVersion.size = 4
  raw_activeArea : img.raw.activeArea.size = 4
  raw_profileToneCurve : img.raw.profileToneCurve.size = 64
  raw_noiseProfile : img.raw.noiseProfile.size = 8
  raw_cr2Slices : img.raw.cr2Slices.size = 3
```

Targets:

```lean
theorem metaOk_default : MetaOk ({} : ImageInfo)

theorem applyDngTag_preserves_metaOk {doc : Document} {ifdIndex : UInt32}
    {img out : ImageInfo} {e : Entry}
    (h : applyDngTag doc ifdIndex img e = .ok out) (hin : MetaOk img) :
    MetaOk out

theorem parseExifInto_preserves_metaOk {doc : Document} {off : Nat}
    {ifdIndex : UInt32} {img out : ImageInfo}
    (h : parseExifInto doc off ifdIndex img = .ok out) (hin : MetaOk img) :
    MetaOk out

theorem parseIFD_metaOk {doc : Document} {off : Nat} {ifdIndex : UInt32}
    {st : ParsedIFD} (h : parseIFD doc off ifdIndex = .ok st) :
    MetaOk st.image
```

Add the supporting lemma first:

```lean
theorem mergeFixed_size [Inhabited α] (old vals : Array α) (n : Nat) (d : α) :
    (mergeFixed old vals n d).size = n := by
  unfold mergeFixed
  rw [foldl_set_size, pad_size]
```

(`foldl_set_size` currently lives in `Dng/Proofs/Unpack.lean`; either import
it or move it to a shared proof file. Avoid a module cycle: `Proofs/Unpack`
imports `Codec/Unpack`, which imports `Basic`/`Format`, so
`Proofs/Format` importing `Proofs/Unpack` is acyclic.)

#### P3.4 `parseIFD` postconditions: EXIF offset and segment bounds

File: `lean/Dng/Proofs/Metadata.lean`.

Targets:

```lean
theorem parseIFD_exifOffset_lt {doc : Document} {off : Nat} {ifdIndex : UInt32}
    {st : ParsedIFD} {exifOff : Nat}
    (h : parseIFD doc off ifdIndex = .ok st)
    (he : st.exifIfdOffset = some exifOff) :
    exifOff < doc.data.size

theorem parseIFD_segments_bounds {doc : Document} {off : Nat}
    {ifdIndex : UInt32} {st : ParsedIFD}
    (h : parseIFD doc off ifdIndex = .ok st) :
    ∀ s ∈ st.image.segments, SegmentBound doc s
```

Strategy:

- `parseIFD_exifOffset_lt`: if `exifIfdOffset = some exifOff`, the `<-` bind
  ran `parseExifInto doc exifOff ...` successfully; use
  `parseExifInto_off_lt`.
- `parseIFD_segments_bounds`: split on `st.hasWidth && st.hasHeight`.
  In the `true` branch, `buildSegments` succeeded and
  `buildSegments_bounds` applies; in the `false` branch
  `st.image.segments` is the default empty array (verify with `simp`).

#### P3.5 Document traversal caps

File: `lean/Dng/Document.lean` (`parseDocumentStep`,
`parseDocumentLoop`, `parseDocument`), proofs in
`lean/Dng/Proofs/Metadata.lean`.

Targets:

```lean
theorem parseDocumentStep_images_le {base : Document} {s s' : DocState}
    (h : parseDocumentStep base s = .ok (some s')) (hin : s.images.size ≤ 1024) :
    s'.images.size ≤ 1024

theorem parseDocumentStep_queue_le {base : Document} {s s' : DocState}
    (h : parseDocumentStep base s = .ok (some s')) (hin : s.queue.size ≤ 1 <<< 20) :
    s'.queue.size ≤ 1 <<< 20

theorem parseDocumentStep_ifdSeq_le {base : Document} {s s' : DocState}
    (h : parseDocumentStep base s = .ok (some s')) (hin : s.ifdSeq ≤ 1024) :
    s'.ifdSeq ≤ 1024

theorem parseDocumentLoop_invariants {base : Document} {fuel : Nat}
    {s s' : DocState} (h : parseDocumentLoop base fuel s = .ok s')
    (himg : s.images.size ≤ 1024) (hq : s.queue.size ≤ 1 <<< 20)
    (hseq : s.ifdSeq ≤ 1024) :
    s'.images.size ≤ 1024 ∧ s'.queue.size ≤ 1 <<< 20 ∧ s'.ifdSeq ≤ 1024
```

Notes:

- The guards are `if s.queue.size < (1 <<< 20) then enqueue ... else s`, so a
  push produces size `≤ 1 <<< 20`, not `<`.
- `images.push` is guarded by `s.images.size >= 1024 → throw`, so success
  gives `≤ 1024`.
- `ifdSeq` is checked `>= 1024 → throw` before increment, so success gives
  `≤ 1024`.
- Induction over `fuel` for `parseDocumentLoop`; `none`/`error` cases are
  vacuous.

#### P3.6 Gainmap / opcode / warp / vignette — **COMPLETE (pass 9; extent + `OpcodeOk` content bundle)**

Current state: `lean/Dng/Format.lean` only defines the structs and default
array sizes; `applyDngTag` ignores `0xC675`/`0xC676`/`0xC677`. There is **no
executable parser** in the Lean model, so there is currently nothing to attach
parser-level invariants to. The C implementation is
`td_parse_opcode_list` in `tinydng_dng.c` (lines ~225–415).

Recommended fix (mirrors C closely, small enough to prove):

1. Add a best-effort parser to the Lean model:

```lean
def parseOpcodeList (listIndex : UInt32) (payload : ByteArray)
    (img : ImageInfo) : ImageInfo
```

It should mirror `td_parse_opcode_list`:

- opcode data is big-endian;
- `numOpcodes` is the first `u32`; if `numOpcodes > 64` (C `TD_MAX_OPCODES`)
  return `img` unchanged;
- each record: `id`, `version`, `flags`, `nbytes` (4 × `u32`), then `nbytes`
  payload bytes;
- abort remaining records if `payload` is too short or `nbytes` runs past the
  list extent;
- `id == 1` warp: `n = u32`; accept only `1 ≤ n ≤ 4` and
  `4 + n*48 + 16 ≤ nbytes`; fill `coeff` (24) and `center` (2);
- `id == 3` vignette: accept only `7*8 ≤ nbytes`; fill `k` (5) and
  `center` (2);
- `id == 9` gainmap: require `76 ≤ nbytes`; read 10 × `u32`, 4 × `f64`,
  1 × `u32` (`mapPlanes`); `numItems = mapPointsV * mapPointsH * mapPlanes`
  must be non-zero, `≤ 4*1024*1024` (`TD_MAX_GAINMAP_ITEMS`), and
  `76 + numItems*4 ≤ nbytes`; store `pixels` of exactly `numItems*4` bytes,
  `pixelCount = numItems`;
- otherwise record a generic `Opcode` only (as C does with
  `td_capture_opcode`).

2. Wire `0xC675`/`0xC676`/`0xC677` into `applyDngTag` using
   `e.payload doc` (the model works on the bounded payload, which is simpler
   than C’s absolute offsets).

3. Prove a bundled invariant, analogous to `MetaOk`:

```lean
structure OpcodeOk (img : ImageInfo) : Prop where
  /-- Every accepted opcode list appends at most 64 generic opcodes. -/
  opcodes_le : img.opcodes.size ≤ 192   -- 3 lists × TD_MAX_OPCODES
  gainmap_ok : ∀ gm ∈ img.gainmaps,
    gm.pixelCount ≤ 4 * 1024 * 1024 ∧ gm.pixels.size = gm.pixelCount * 4
  warp_ok : ∀ w ∈ img.warps,
    w.planeCount.toNat ≤ 4 ∧ w.coeff.size = 24 ∧ w.center.size = 2
  vignette_ok : ∀ v ∈ img.vignettes,
    v.k.size = 5 ∧ v.center.size = 2

theorem parseOpcodeList_preserves_OpcodeOk (listIndex : UInt32)
    (payload : ByteArray) (img : ImageInfo) (hin : OpcodeOk img) :
    OpcodeOk (parseOpcodeList listIndex payload img)

theorem parseOpcodeList_opcodes_le (listIndex : UInt32) (payload : ByteArray)
    (img : ImageInfo) :
    (parseOpcodeList listIndex payload img).opcodes.size ≤
      img.opcodes.size + 64

theorem parseOpcodeList_extent (listIndex : UInt32) (payload : ByteArray)
    (img : ImageInfo) :
    -- every captured/generic opcode's payload lies inside `payload`
    ∀ op ∈ (parseOpcodeList listIndex payload img).opcodes,
      op.params.size ≤ payload.size
```

Notes:

- `opcodes.size ≤ 192` is the three-list total; a single call appends at most
  64. Do not state `≤ 64` for the accumulated `img.opcodes` field.
- The gainmap bound `76 + pixels.size ≤ payload.size` should be stated per
  newly accepted gainmap; phrasing it as `pixels.size ≤ payload.size - 76`
  inside the `OpcodeOk` predicate is awkward for pre-existing gainmaps, so
  either (a) keep `pixels.size = pixelCount*4` in `OpcodeOk` and prove the
  extent as a separate lemma about the newly appended element, or (b) add a
  `pixelOffset`/`opcodeBytes` field to `Gainmap` in the model and include
  `76 + pixels.size ≤ opcodeBytes` in `OpcodeOk`. Prefer (b) if you want a
  single invariant; it is a small additive model change.
- Mirror the C acceptance predicates exactly so the model stays faithful:
  warp `4 + n*48 + 16 ≤ nbytes`, vignette `56 ≤ nbytes`, gainmap
  `76 ≤ nbytes` plus the overflow-safe item count.

4. Rerun `dngunit` and `dngdiff ../colorchart.dng` (and ideally
   `../pixel3.dng`, `../proraw-48mp-02.dng`) because this changes model
   metadata behavior.

If the user decides this is out of scope, record a **scope exception** in
`lean/README.md` instead of silently leaving it out: state that the Lean model
does not parse opcode lists, that this is a model-coverage gap (not a proof
gap), and that the C behaviour is covered only by `dngdiff`/`dngfuzz`. Do not
claim Phase 3 is complete without either the parser proofs or the explicit
exception.

---

### Phase 4 — value-level unpack refinements (remaining)

#### P4.1 bps=32 high-byte lemma without the blow-up

File: `lean/Dng/Proofs/Unpack.lean`.

The previous attempt (`>>> 24` plus `&&& 255` plus
`Nat.mod_eq_of_lt`/`and_two_pow_sub_one_eq_mod`) reproducibly drove the full
build to ~15 GB and was removed. The standalone scratch file compiled, so this
is an elaboration-resource problem, not a false goal.

Use this decomposition instead (mirrors the already-working `shift8`/`shift16`
proofs and avoids the `&&&`/mod normalisation entirely):

```lean
theorem uint8_ofNat_shift24 (b3 b2 b1 b0 : UInt8) :
    UInt8.ofNat ((b3.toNat * 16777216 + b2.toNat * 65536 +
      b1.toNat * 256 + b0.toNat) >>> 24) = b3 := by
  apply UInt8.toNat_inj.1
  change (((b3.toNat * 16777216 + b2.toNat * 65536 +
    b1.toNat * 256 + b0.toNat) >>> 24)) % 256 = b3.toNat
  have hb3 : b3.toNat < 256 := by simpa using UInt8.toNat_lt b3
  have hb2 : b2.toNat < 256 := by simpa using UInt8.toNat_lt b2
  have hb1 : b1.toNat < 256 := by simpa using UInt8.toNat_lt b1
  have hb0 : b0.toNat < 256 := by simpa using UInt8.toNat_lt b0
  have hlow : b2.toNat * 65536 + b1.toNat * 256 + b0.toNat < 16777216 := by omega
  have hshift :
      (b3.toNat * 16777216 + (b2.toNat * 65536 + b1.toNat * 256 + b0.toNat))
        >>> 24 = b3.toNat := by
    rw [Nat.shiftRight_eq_div_pow, show 2 ^ 24 = 16777216 by decide]
    rw [Nat.mul_comm b3.toNat 16777216]
    rw [Nat.mul_add_div (m := 16777216) (by decide) b3.toNat
      (b2.toNat * 65536 + b1.toNat * 256 + b0.toNat)]
    rw [Nat.div_eq_of_lt hlow]
    omega
  rw [show b3.toNat * 16777216 + b2.toNat * 65536 + b1.toNat * 256 + b0.toNat =
      b3.toNat * 16777216 + (b2.toNat * 65536 + b1.toNat * 256 + b0.toNat) by omega]
  rw [hshift]
  exact Nat.mod_eq_of_lt hb3

-- The `&&& 255` form needed by `writeLE32` is a one-line corollary:
theorem uint8_ofNat_shift24_and (b3 b2 b1 b0 : UInt8) :
    UInt8.ofNat (((b3.toNat * 16777216 + b2.toNat * 65536 +
      b1.toNat * 256 + b0.toNat) >>> 24) &&& 255) = b3 := by
  rw [uint8_ofNat_and_255_nat]
  exact uint8_ofNat_shift24 b3 b2 b1 b0
```

Important: the assembly equality in the middle can be proved by `omega` on
`Nat` addition of numerals (it did compile standalone), or by
`Nat.add_assoc` rewrites. Avoid `simp`, `ring`, and `ac_rfl` on the full
4-term sum if the module gets slow.

Status of this snippet: **verified standalone** on 2026-12-08 with

```console
$ cd lean && timeout 120 lake env lean /tmp/opencode/Shift24Test.lean
exit: 0
```

The open risk is only integration into the full `Dng.Proofs.Unpack` module,
which is exactly where the old proof blew up. Use the incremental
`lake build Dng.Proofs.Unpack` loop described in §4, and keep the `&&&`-free
statement as the primary theorem.

If this still blows up **when integrated into `Dng.Proofs.Unpack`**:

1. Prove it in a separate module `Dng/Proofs/UnpackShift24.lean` that imports
   only `Dng.Proofs.Unpack`, and import that module from `Dng/Proofs/Unpack.lean`
   (or from `Dng.lean`) only after it builds incrementally with
   `lake build Dng.Proofs.UnpackShift24`.
2. Try `set_option maxHeartbeats 200000 in` on just this theorem.
3. Try proving the pure `Nat` lemma (`hshift`) first, then the `UInt8`
   corollary as a separate theorem; do not combine the `Nat` division and the
   `UInt8` mod in one `change`.
4. Fallback: prove the byte extraction with `BitVec`/`Nat.testBit`
   (`Nat.testBit_eq_decide`, `Nat.shiftRight_eq_div_pow`) or with a
   `UInt32`-level `BitVec 32` `bv_decide` lemma, then bridge to `UInt8`.
5. Hard rule: never leave a non-terminating build. If a proof exceeds
   ~2 minutes or ~2 GB in an incremental module build, kill it, remove the
   theorem, and report the blocker instead of committing it.

#### P4.2 bps=32 single-sample value theorem

File: `lean/Dng/Proofs/Unpack.lean`, right after
`unpackBlock_bps16_one_sample`.

Target:

```lean
theorem unpackBlock_bps32_one_sample (src : ByteArray) :
    unpackBlock src 1 1 1 32 false false =
      #[src[0]!, src[1]!, src[2]!, src[3]!] := by
  simp [unpackBlock, outBytesFor, writeLE32, uint8_and_255,
    uint8_ofNat_shift8', uint8_ofNat_shift16, uint8_ofNat_shift24_and, set4]
```

Status: **verified standalone** together with P4.1 (`exit: 0`). If this
simp set is slow in the integrated module, replace `simp [...]` with an
explicit `rw` chain:
`unfold unpackBlock outBytesFor writeLE32` → `simp only [Nat.reduceEqDecide]`
→ `rw [set4]` → close each byte with the matching `uint8_ofNat_shift*`. Do
not add `set_option maxHeartbeats` around the whole file; scope it to the one
theorem.

Also add the big-endian variant (the packing formula is reversed):

```lean
theorem unpackBlock_bps32_one_sample_be (src : ByteArray) :
    unpackBlock src 1 1 1 32 true false =
      #[src[3]!, src[2]!, src[1]!, src[0]!] := by
  -- same proof with `bigEndian := true`; `writeLE32` still emits little-endian,
  -- so the output bytes are the reversed input bytes
  ...
```

(Verify the exact expected order by unfolding `unpackBlock`; do not guess.)

#### P4.3 Byte-pair / byte-quad extract building blocks

File: `lean/Dng/Proofs/Unpack.lean`.

The bps=8 proof uses `set_extract_succ` to peel one `set!` off an `extract`.
For 16/32-bit samples, one sample writes two/four bytes. Add:

```lean
theorem set2_extract_succ {α : Type} (a : Array α) (n : Nat) (x y : α)
    (h : n + 1 < a.size) :
    (((a.set! n x).set! (n + 1) y).extract 0 (n + 2)) =
      ((a.extract 0 n).push x).push y

theorem set4_extract_succ {α : Type} (a : Array α) (n : Nat) (x y z w : α)
    (h : n + 3 < a.size) :
    ((((a.set! n x).set! (n + 1) y).set! (n + 2) z).set! (n + 3) w).extract 0 (n + 4) =
      ((((a.extract 0 n).push x).push y).push z).push w
```

Prove them by `Array.ext` + case analysis on the index (same pattern as
`set_extract_succ` and `set4`), or by using `set_extract_succ` twice/four
times with the right index arithmetic. Keep them generic (`{α : Type}`) so
they are reusable.

Then define output-byte specs:

```lean
def LE16Bytes (v : Nat) : Array UInt8 :=
  #[UInt8.ofNat (v &&& 255), UInt8.ofNat ((v >>> 8) &&& 255)]

def LE32Bytes (v : Nat) : Array UInt8 :=
  #[UInt8.ofNat (v &&& 255), UInt8.ofNat ((v >>> 8) &&& 255),
    UInt8.ofNat ((v >>> 16) &&& 255), UInt8.ofNat ((v >>> 24) &&& 255)]
```

Check the exact `Array.flatMap` API in this Lean version before committing to
it; if it is awkward, keep the spec as an `Array.ofFn`/`getElem` predicate or
as an explicit `Array.replicate` + `foldl set!` and prove equality with
`foldl_set_range_extract`.

#### P4.4 General bps=16 block equality (little-endian and big-endian)

File: `lean/Dng/Proofs/Unpack.lean`.

Target shape (little-endian first):

```lean
theorem unpackBlock_bps16_eq_spec (src : ByteArray) (bw bh spp : Nat) :
    unpackBlock src bw bh spp 16 false false =
      -- for each sample s in [0, bw*bh*spp), emit the two bytes of the
      -- little-endian sample value read from src at rowSrc + 2*(s % rowSamples)
      ...
```

Recommended decomposition, mirroring bps=8:

1. **One row**, then **all rows**:
   - `unpackBlock_bps16_one_row` (bh = 1).
   - `unpackBlock_bps16_eq_spec` via `nested_rows_eq_flat` (the outer row fold
     writes disjoint row segments; the same flattening lemma applies if you
     phrase the spec as a flat fold over `bw*bh*spp` samples with offset
     `y*rowSamples*2 + s*2`).
2. **Range-copy lemma for pairs**:
   - either generalize `foldl_set_range_extract` to a fold of
     `writeLE16` at `base + 2*s`, producing an `extract` of the prefix plus a
     `List.flatMap`/`Array.flatMap` of `LE16Bytes`;
   - or prove a `getElem` version (this is well-formed Lean; the `if`
     condition keeps the index, so no existentially bound variable leaks
     into a branch):
     ```lean
     theorem getElem_foldl_writeLE16 (n base : Nat) (f : Nat → Nat)
         (init : Array UInt8) (i : Nat) (hi : i < init.size) :
       ((List.range n).foldl (fun a s => writeLE16 a (base + 2*s) (f s)) init)[i]'hi =
         if base ≤ i ∧ i < base + 2*n then
           if (i - base) % 2 = 0 then
             UInt8.ofNat ((f ((i - base) / 2)) &&& 255)
           else
             UInt8.ofNat (((f ((i - base) / 2)) >>> 8) &&& 255)
         else init[i]'hi
     ```
     and then `Array.ext` for the block theorem. This avoids `extract` and
     `flatMap` API friction at the cost of a case-heavy index proof.
3. **Big-endian**: the only difference is, for each sample,
   `v := hi * 256 + lo` instead of `lo * 256 + hi`. Prove a shared
   `pack16 (be : Bool) hi lo` function and instantiate; or duplicate the
   little-endian proof with the two bytes swapped. Do not leave BE unproven —
   `unpackBlock` has a real `bigEndian` branch.

Hypotheses: the value theorem needs source bytes to exist. State it with
`hsrc : bw * bh * spp * 2 ≤ src.size` (or per-row `hsrc`) so `src[i]!` is the
real byte; without it `get!` returns `0` and the spec must model that. Prefer
the bound hypothesis and a separate corollary for the well-formed block case.

#### P4.5 General bps=32 block equality (little-endian and big-endian)

Same structure as P4.4 with `writeLE32`, `LE32Bytes`, `set4_extract_succ`
(or the `getElem` version), stride 4, and
`hsrc : bw * bh * spp * 4 ≤ src.size`.

Depends on P4.1/P4.2. Do not start until the `>>> 24` lemma builds in the
full module.

#### P4.6 Packed-sample value-level unpack (bps 1..15)

File: `lean/Dng/Proofs/Unpack.lean`, targeting the `else` branch of
`unpackBlock`.

This is the hardest remaining item. Model the packed row as a bit stream.

Suggested spec function:

```lean
/-- MSB-first bit read: value of `n` bits starting at absolute bit `bitPos`. -/
def readBits (src : ByteArray) (bitPos n : Nat) : Nat :=
  (List.range n).foldl (fun acc k =>
    let p := bitPos + k
    acc * 2 + ((src[p / 8]!.toNat >>> (7 - p % 8)) &&& 1)) 0
```

Target (single row first):

```lean
theorem unpackBlock_packed_one_row (src : ByteArray) (bw spp bps : Nat)
    (hbps : 1 ≤ bps ∧ bps ≤ 15) (hinv : Bool)
    (hsrc : packedRowBytes bw spp bps ≤ src.size) :
    unpackBlock src bw 1 spp bps false hinv =
      (Array.range (bw * spp)).map (fun s =>
        let v := readBits src (s * bps) bps
        let v := if hinv && bps == 1 then (if v == 1 then 0 else 255) else v
        -- ob = 1 for bps ≤ 8, ob = 2 for bps > 8
        ...)
```

Proof strategy:

1. **Refill invariant.** `refill` reads whole bytes MSB-first:
   ```
   after refill: nb' = nb + 8 * (rp' - rp), rp' ≤ rp + 4, nb' < bps + 8,
   and the low nb' bits of bb' are the last nb' bits of the stream ending at
   bit rp'*8.
   ```
   Prove by induction on `fuel`. With the per-row start `nb = 0` and
   `bps ≤ 15`, show `4` fuel is always enough (`ceil(bps/8) ≤ 2`), and after
   consuming `bps` bits the remainder satisfies `nb < 8` (the loop refills in
   8-bit steps until `nb ≥ bps`, so `nb < bps + 8`; subtract `bps` → `< 8`).
2. **Per-sample extraction.** From the invariant at sample `s`:
   `v = (bb >>> (nb - bps)) &&& ((1 <<< bps) - 1)` equals
   `readBits src (s*bps) bps`, because the consumed bit position is
   `s*bps` and `bb` holds the next `nb` bits.
3. **Row byte alignment.** `packedRowBytes` uses `ceilDiv`, so the next row
   starts at a byte boundary. The outer row fold resets `(rp, bb, nb)` to
   `(rowSrc, 0, 0)`; no cross-row bit carry. Prove the block theorem by
   flattening rows with a `nested_rows_eq_flat` analogue for arbitrary
   per-row transforms that only touch `[rowOut, rowOut + rowSamples*ob)`.
4. **`invert1bit`.** The model maps bps=1 value `1` to `0` and `0` to `255`
   (Photoshop/PSD bitmap semantics; see AGENTS.md). Prove it as a final
   `if` in the spec; for `bps ≠ 1` or `invert1bit = false`, it is the
   identity.
5. **Bounds.** `refill` uses `src[rp]!` (default 0 past the end). Either state
   `hsrc : bh * packedRowBytes bw spp bps ≤ src.size`, or add a spec clause
   for the zero-padded tail. Prefer `hsrc` plus a corollary.

If the full block proof is too large, prove in this order and keep each
theorem: `refill_spec` → `packed_sample_spec` → `packed_one_row` →
`packed_eq_spec`. Do not leave an intermediate `sorry`.

#### P4.7 Optional stretch — **COMPLETE (pass 9; `unpredictH` 8/16/32-bit, `unpredictFP`, LE round-trips)**

- Value-level `unpredictH` (predictor 2) for bytes=1/2/4:
  `unpredictH_size` exists, but there is no value spec. Add
  `unpredictH_byte_eq` / `unpredictH_16_eq` / `unpredictH_32_eq` mirroring
  the C accumulation and mask semantics.
- Value-level `unpredictFP` (predictor 3) byte-plane transpose.
- Compose the unpack + predictor theorems into a single `decodeBlock` value
  theorem if the model has such a function.
- Extend `readLE16Spec`/`readLE32Spec` value lemmas (currently
  `writeLE16_get` exists; `readLE32` value spec is not listed as proven).

---

## 3. Constraints and pitfalls

- **No `sorry` / `admit`** anywhere in `lean/Dng`, `lean/Diff`, `lean/tests`.
  `tests/check_no_sorry.sh` is the gate.
- **Never commit a non-terminating proof.** The `>>> 24` attempt hit a ~15 GB
  build. Use a scratch file with `lake env lean Test.lean` and a hard
  `timeout`; kill and remove anything that exceeds ~2 minutes / ~2 GB in an
  incremental module build.
- **Remove scratch files before finalizing**: `lean/Test.lean` and
  `lean/Test2.lean` currently exist from earlier experiments and are not part
  of the lake targets. Delete them (or move them to `/tmp/opencode`) before
  the final verification.
- Do not `lake clean` while a background `lake build` is running.
- The worktree has many unrelated uncommitted/untracked files. Touch only the
  Lean model/proofs/README/tests you need.
- **Do not push** (see the mandatory pre-push checklist in `AGENTS.md`).
  Push only after explicit user approval.
- Keep the model faithful to C. If a theorem requires changing the model
  (e.g. adding `parseOpcodeList`), keep the change additive and update
  `lean/README.md` + `lean/tests/HARNESS.md`.
- If a gap is a *model-coverage* gap (no executable parser) rather than a
  proof gap, say so explicitly and get user agreement before claiming the
  phase complete.

---

## 4. Verification protocol (run after every meaningful step)

```bash
cd /mnt/nvme02/work/tinydng/lean

# 1. Incremental build of the touched proof module
lake build Dng.Proofs.Unpack        # or the module you changed

# 2. Full build
lake build

# 3. No-sorry gate
bash tests/check_no_sorry.sh

# 4. Differential/unit checks (needed if model behavior changed)
./.lake/build/bin/dngunit
./.lake/build/bin/dngdiff ../colorchart.dng
# also: ../pixel3.dng, ../proraw-48mp-02.dng when changing metadata/decode

# 5. Clean, timed build (final evidence for the phase)
lake clean && /usr/bin/time -v lake build
```

Final acceptance for a phase requires:

- `lake build` green, 95 jobs (or the new job count), no warnings that hide
  errors;
- `check_no_sorry.sh` green;
- clean-build wall time under ~10 minutes and memory well under the previous
  ~15 GB failure;
- `dngunit` / `dngdiff` green if model behavior changed;
- the new theorem names added to `lean/README.md` with one-line descriptions.

---

## 5. Suggested work order

1. **P4.1** `uint8_ofNat_shift24` (+ `_and` corollary) — unblocks everything
   in bps=32.
2. **P4.2** `unpackBlock_bps32_one_sample` (+ BE variant).
3. **P4.3** `set2_extract_succ`, `set4_extract_succ`, `LE16Bytes`,
   `LE32Bytes`.
4. **P4.4** bps=16 one-row → full block (LE, then BE).
5. **P4.5** bps=32 one-row → full block (LE, then BE).
6. **P4.6** packed `refill_spec` → per-sample → one-row → full block.
7. **P3.1–P3.5** `readU64Array`, SubIFD, `MetaOk`, `parseIFD` postconditions,
   document caps.
8. **P3.6** opcode-list parser + bounds proofs (or documented scope
   exception).
9. **P4.7** optional predictor value specs.
10. Update `lean/README.md`, `lean/tests/HARNESS.md`, and
    `lean/FORMALIZATION_LOG.md`; delete `lean/Test*.lean`; run §4.

Timebox suggestion: P4.1–P4.2 ≈ 30–60 min; P4.4–P4.5 ≈ 2–4 h; P4.6 ≈ 3–6 h;
P3.1–P3.5 ≈ 2–3 h; P3.6 ≈ 3–6 h.

---

## 6. Resume prompt (copy everything in the block below)

```text
You are continuing the TinyDNG Lean 4 formalization in
/mnt/nvme02/work/tinydng. Read /mnt/nvme02/work/tinydng/resume-formal.md
first; it contains the current proven inventory and the exact remaining
tasks. Objective: finish Phases 1–4. Do not redo completed work.

Current verified state (re-check, do not assume):
- cd lean && lake build  => 95 jobs, green
- bash tests/check_no_sorry.sh => "ok: no sorry/admit"
- clean build ~46–53 s, ~1.2 GB peak RSS
- Proven: SOF11, baseline/progressive JPEG image+MCU, inflate/decode
  size, LJPEG single/multi-component + SOF rejection, segment bounds,
  EXIF/IFD offset invariants, general bps=8 unpack equality, bps=16
  single-sample, UInt8 shift8/shift16 helpers, set2/set4.
- Remaining: bps=32 and packed value-level unpackBlock equalities;
  parser-level SubIFD/MetaOk/parseIFD postconditions/document caps; and
  gainmap/opcode/warp/vignette parser coverage (the Lean model currently
  has no executable opcode-list parser).

Hard constraints:
- No sorry/admit. Keep `bash tests/check_no_sorry.sh` green.
- Never leave a non-terminating build. A previous `>>> 24` proof drove the
  build to ~15 GB; use the decomposition in the file, scratch-file it with
  a hard timeout, and remove it if it does not converge.
- Do not push (AGENTS.md pre-push policy). Do not touch unrelated
  uncommitted files. Delete lean/Test.lean and lean/Test2.lean before
  finalizing.
- Keep the model faithful to the C implementation. Additive model changes
  only; update lean/README.md and lean/tests/HARNESS.md when behavior or
  coverage changes.

First action: run
  cd lean && lake build && bash tests/check_no_sorry.sh
then start with P4.1 (`uint8_ofNat_shift24`, using the `&&&`-free
decomposition and the `uint8_ofNat_and_255_nat` corollary), then P4.2
(`unpackBlock_bps32_one_sample`). After each theorem: `lake build` and
`check_no_sorry.sh`. Then continue in the §5 work order.

For P3.6: either add `parseOpcodeList` mirroring `td_parse_opcode_list`
(opcodes ≤ 64, 76-byte gainmap header, gainmap items ≤ 4*1024*1024,
warp `4+n*48+16 ≤ nbytes`, vignette `56 ≤ nbytes`) and prove the
count/extent/pixel bounds, or record an explicit scope exception in
lean/README.md after asking the user. Do not silently skip it.

Before ending the turn, show evidence:
- the exact new theorem names and where they live,
- `lake build` result,
- `bash tests/check_no_sorry.sh` result,
- final `lake clean && /usr/bin/time -v lake build` timing/memory,
- dngunit/dngdiff results if model behavior changed.
If blocked by a Lean resource issue that you cannot work around, say so
clearly with the failing goal and the commands you tried; do not claim a
phase is complete without the proofs.
```

---

## 7. Quick reference: file map

| Concern | File |
| --- | --- |
| Unpack kernel + proofs | `lean/Dng/Codec/Unpack.lean`, `lean/Dng/Proofs/Unpack.lean` |
| Segment construction + bounds | `lean/Dng/Geometry.lean`, `lean/Dng/Proofs/Segments.lean` |
| Metadata tags / `applyEntry` / `readU64Array` | `lean/Dng/Tiff.lean` |
| Document traversal | `lean/Dng/Document.lean` |
| Metadata/format invariants | `lean/Dng/Proofs/Metadata.lean`, `lean/Dng/Proofs/Format.lean` |
| Format structs (gainmap/opcode/warp/vignette) | `lean/Dng/Format.lean` |
| Tag constants (opcode lists, SubIFDs) | `lean/Dng/Tags.lean` |
| Decode/inflate/LJPEG/JPEG proofs | `lean/Dng/Proofs/*.lean` |
| Model docs / harness docs / log | `lean/README.md`, `lean/tests/HARNESS.md`, `lean/FORMALIZATION_LOG.md` |
| C opcode-list reference | `tinydng_dng.c` (`td_parse_opcode_list`, ~225–415) |
