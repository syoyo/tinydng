import Dng.Proofs.TiffGridEntry
import Dng.Proofs.TiffIfdLoop

/-!
# The grid writer's IFD: entry loop and per-tag `applyEntry` steps
-/

set_option linter.unusedSimpArgs false

namespace Dng

/-- The entry loop over rows that parse to `E i` is a monadic fold of
`applyEntry` over those entries. -/
theorem entriesLoop_fold (doc : Document) (idx : UInt32) (start : Nat) (E : Nat → Entry)
    (hbig : doc.bigEndian = false) :
    ∀ (l : List Nat) (st : ParsedIFD),
      (∀ i ∈ l, parseEntryRow doc (start + i * 12) 12 4
          { data := doc.data, pos := start + i * 12, endian := .little } = .ok (E i) ∧
        (E i).typeSize ≠ 0) →
      forIn l st (fun i st => do
        let pos := start + i * 12
        let e ← parseEntryRow doc pos 12 4
          { data := doc.data, pos, endian := if doc.bigEndian then .big else .little }
        if e.typeSize == 0 then pure (ForInStep.yield st)
        else do
          let st ← applyEntry doc idx st e
          pure (ForInStep.yield st)) =
      (l.map E).foldlM (applyEntry doc idx) st := by
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons i l ih =>
    intro st h
    obtain ⟨hrow, hts⟩ := h i List.mem_cons_self
    simp only [List.forIn_cons, hbig, Bool.false_eq_true, if_false, List.map_cons,
      List.foldlM_cons]
    rw [hrow]
    simp only [bind, Except.bind, hts, beq_iff_eq, if_false]
    cases applyEntry doc idx st (E i) with
    | error e => rfl
    | ok st' =>
      have := ih st' (fun j hj => h j (List.mem_cons_of_mem _ hj))
      simp only [hbig, bind, Except.bind, Bool.false_eq_true, if_false, beq_iff_eq] at this
      exact this

section
variable (doc : Document) (i : UInt32) (st : ParsedIFD) (pos ext : Nat) (vb : List UInt8)

theorem aEntry_count (tag typ cnt : Nat) (hc : cnt < 4294967296) :
    (aEntry pos tag typ cnt vb ext).count.toNat = cnt := by
  simp [aEntry, UInt32.toNat_ofNat']; omega

theorem applyA_width (v : Nat) (hv : (aEntry pos 256 4 1 vb ext).uintAt doc 0 = some (UInt64.ofNat v))
    (hb : v < 4294967296) :
    applyEntry doc i st (aEntry pos 256 4 1 vb ext) =
      .ok { st with image := { st.image with width := (UInt64.ofNat v).toUInt32 }, hasWidth := true } := by
  unfold applyEntry
  simp only [show (aEntry pos 256 4 1 vb ext).tag = 256 from rfl, aEntry_count pos ext vb 256 4 1 (by decide),
    scalarU32_of _ doc v hv hb]
  rfl

theorem applyA_height (v : Nat) (hv : (aEntry pos 257 4 1 vb ext).uintAt doc 0 = some (UInt64.ofNat v))
    (hb : v < 4294967296) :
    applyEntry doc i st (aEntry pos 257 4 1 vb ext) =
      .ok { st with image := { st.image with height := (UInt64.ofNat v).toUInt32 }, hasHeight := true } := by
  unfold applyEntry
  simp only [show (aEntry pos 257 4 1 vb ext).tag = 257 from rfl, aEntry_count pos ext vb 257 4 1 (by decide),
    scalarU32_of _ doc v hv hb]
  rfl

theorem applyA_bps (cnt : Nat) (hc0 : 0 < cnt) (hc : cnt < 4294967296)
    (hv : (aEntry pos 258 3 cnt vb ext).uintAt doc 0 = some (UInt64.ofNat 16)) :
    applyEntry doc i st (aEntry pos 258 3 cnt vb ext) =
      .ok { st with image := { st.image with bitsPerSample := 16 }, hasBps := true } := by
  unfold applyEntry
  simp only [show (aEntry pos 258 3 cnt vb ext).tag = 258 from rfl, aEntry_count pos ext vb 258 3 cnt hc,
    scalarU32_of _ doc 16 hv (by decide)]
  simp [show cnt ≠ 0 by omega]
  rfl

theorem applyA_comp (v : Nat) (hv : (aEntry pos 259 3 1 vb ext).uintAt doc 0 = some (UInt64.ofNat v))
    (hb : v < 65536) :
    applyEntry doc i st (aEntry pos 259 3 1 vb ext) =
      .ok { st with image := { st.image with compression := (UInt64.ofNat v).toUInt16 },
                    hasCompression := true } := by
  unfold applyEntry
  simp only [show (aEntry pos 259 3 1 vb ext).tag = 259 from rfl, aEntry_count pos ext vb 259 3 1 (by decide),
    scalarU16_of _ doc v hv hb]
  rfl

theorem applyA_photo : applyEntry doc i st (aEntry pos 262 3 1 vb ext) = .ok st := by
  unfold applyEntry applyDngTag
  simp only [show (aEntry pos 262 3 1 vb ext).tag = 262 from rfl]
  rfl

theorem applyA_spp (v : Nat) (hv : (aEntry pos 277 3 1 vb ext).uintAt doc 0 = some (UInt64.ofNat v))
    (hb : v < 65536) :
    applyEntry doc i st (aEntry pos 277 3 1 vb ext) =
      .ok { st with image := { st.image with samplesPerPixel := (UInt64.ofNat v).toUInt16 },
                    hasSpp := true } := by
  unfold applyEntry
  simp only [show (aEntry pos 277 3 1 vb ext).tag = 277 from rfl, aEntry_count pos ext vb 277 3 1 (by decide),
    scalarU16_of _ doc v hv hb]
  rfl

theorem applyA_rows (v : Nat) (hv : (aEntry pos 278 4 1 vb ext).uintAt doc 0 = some (UInt64.ofNat v))
    (hb : v < 4294967296) :
    applyEntry doc i st (aEntry pos 278 4 1 vb ext) =
      .ok { st with image := { st.image with rowsPerStrip := (UInt64.ofNat v).toUInt32 },
                    hasRows := true } := by
  unfold applyEntry
  simp only [show (aEntry pos 278 4 1 vb ext).tag = 278 from rfl, aEntry_count pos ext vb 278 4 1 (by decide),
    scalarU32_of _ doc v hv hb]
  rfl

theorem applyA_tw (v : Nat) (hv : (aEntry pos 322 4 1 vb ext).uintAt doc 0 = some (UInt64.ofNat v))
    (hb : v < 4294967296) :
    applyEntry doc i st (aEntry pos 322 4 1 vb ext) =
      .ok { st with image := { st.image with tileWidth := (UInt64.ofNat v).toUInt32 },
                    hasTileWidth := true } := by
  unfold applyEntry
  simp only [show (aEntry pos 322 4 1 vb ext).tag = 322 from rfl, aEntry_count pos ext vb 322 4 1 (by decide),
    scalarU32_of _ doc v hv hb]
  rfl

theorem applyA_tl (v : Nat) (hv : (aEntry pos 323 4 1 vb ext).uintAt doc 0 = some (UInt64.ofNat v))
    (hb : v < 4294967296) :
    applyEntry doc i st (aEntry pos 323 4 1 vb ext) =
      .ok { st with image := { st.image with tileLength := (UInt64.ofNat v).toUInt32 },
                    hasTileLength := true } := by
  unfold applyEntry
  simp only [show (aEntry pos 323 4 1 vb ext).tag = 323 from rfl, aEntry_count pos ext vb 323 4 1 (by decide),
    scalarU32_of _ doc v hv hb]
  rfl

theorem applyA_arr (tag : Nat) (vals : List Nat) (arr : Array UInt64)
    (hr : readU64Array (aEntry pos tag 4 vals.length (encVals 4 vals) ext) doc (1 <<< 24) i = .ok arr) :
    (tag = 273 → applyEntry doc i st (aEntry pos 273 4 vals.length (encVals 4 vals) ext) =
      .ok { st with stripOffsets := arr }) ∧
    (tag = 279 → applyEntry doc i st (aEntry pos 279 4 vals.length (encVals 4 vals) ext) =
      .ok { st with stripByteCounts := arr }) ∧
    (tag = 324 → applyEntry doc i st (aEntry pos 324 4 vals.length (encVals 4 vals) ext) =
      .ok { st with tileOffsets := arr }) ∧
    (tag = 325 → applyEntry doc i st (aEntry pos 325 4 vals.length (encVals 4 vals) ext) =
      .ok { st with tileByteCounts := arr }) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> unfold applyEntry <;>
    simp only [show ∀ t, (aEntry pos t 4 vals.length (encVals 4 vals) ext).tag = UInt16.ofNat t from
      fun _ => rfl] <;> simp only [hr] <;> rfl

end

end Dng
