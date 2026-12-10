import Dng.Proofs.TiffEntry

/-!
# `applyEntry` on the writer's tags
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem scalarU32_of (e : Entry) (doc : Document) (v : Nat)
    (hv : e.uintAt doc 0 = some (UInt64.ofNat v)) (hb : v < 4294967296) :
    e.scalarU32 doc = some (UInt64.ofNat v) := by
  have hle : ¬ (UInt64.ofNat v).toNat > 0xFFFFFFFF := by
    simp only [UInt64.toNat_ofNat']; omega
  simp only [Entry.scalarU32, hv, hle, if_false]

theorem scalarU16_of (e : Entry) (doc : Document) (v : Nat)
    (hv : e.uintAt doc 0 = some (UInt64.ofNat v)) (hb : v < 65536) :
    e.scalarU16 doc = some (UInt64.ofNat v) := by
  have hle : ¬ (UInt64.ofNat v).toNat > 0xFFFF := by
    simp only [UInt64.toNat_ofNat']; omega
  simp only [Entry.scalarU16, hv, hle, if_false]

theorem applyEntry_width (doc : Document) (i : UInt32) (st : ParsedIFD) (pos v : Nat)
    (hv : (wEntry pos 256 4).uintAt doc 0 = some (UInt64.ofNat v)) (hb : v < 4294967296) :
    applyEntry doc i st (wEntry pos 256 4) =
      .ok { st with image := { st.image with width := (UInt64.ofNat v).toUInt32 }, hasWidth := true } := by
  have ht : (wEntry pos 256 4).tag = 256 := rfl
  have hc : (wEntry pos 256 4).count = 1 := rfl
  unfold applyEntry
  simp only [ht, hc, scalarU32_of _ doc v hv hb]
  rfl

theorem applyEntry_height (doc : Document) (i : UInt32) (st : ParsedIFD) (pos v : Nat)
    (hv : (wEntry pos 257 4).uintAt doc 0 = some (UInt64.ofNat v)) (hb : v < 4294967296) :
    applyEntry doc i st (wEntry pos 257 4) =
      .ok { st with image := { st.image with height := (UInt64.ofNat v).toUInt32 }, hasHeight := true } := by
  have ht : (wEntry pos 257 4).tag = 257 := rfl
  have hc : (wEntry pos 257 4).count = 1 := rfl
  unfold applyEntry
  simp only [ht, hc, scalarU32_of _ doc v hv hb]
  rfl

theorem applyEntry_comp (doc : Document) (i : UInt32) (st : ParsedIFD) (pos v : Nat)
    (hv : (wEntry pos 259 3).uintAt doc 0 = some (UInt64.ofNat v)) (hb : v < 65536) :
    applyEntry doc i st (wEntry pos 259 3) =
      .ok { st with image := { st.image with compression := (UInt64.ofNat v).toUInt16 }, hasCompression := true } := by
  have ht : (wEntry pos 259 3).tag = 259 := rfl
  have hc : (wEntry pos 259 3).count = 1 := rfl
  unfold applyEntry
  simp only [ht, hc, scalarU16_of _ doc v hv hb]
  rfl

theorem applyEntry_spp (doc : Document) (i : UInt32) (st : ParsedIFD) (pos v : Nat)
    (hv : (wEntry pos 277 3).uintAt doc 0 = some (UInt64.ofNat v)) (hb : v < 65536) :
    applyEntry doc i st (wEntry pos 277 3) =
      .ok { st with image := { st.image with samplesPerPixel := (UInt64.ofNat v).toUInt16 }, hasSpp := true } := by
  have ht : (wEntry pos 277 3).tag = 277 := rfl
  have hc : (wEntry pos 277 3).count = 1 := rfl
  unfold applyEntry
  simp only [ht, hc, scalarU16_of _ doc v hv hb]
  rfl

theorem applyEntry_rows (doc : Document) (i : UInt32) (st : ParsedIFD) (pos v : Nat)
    (hv : (wEntry pos 278 4).uintAt doc 0 = some (UInt64.ofNat v)) (hb : v < 4294967296) :
    applyEntry doc i st (wEntry pos 278 4) =
      .ok { st with image := { st.image with rowsPerStrip := (UInt64.ofNat v).toUInt32 }, hasRows := true } := by
  have ht : (wEntry pos 278 4).tag = 278 := rfl
  have hc : (wEntry pos 278 4).count = 1 := rfl
  unfold applyEntry
  simp only [ht, hc, scalarU32_of _ doc v hv hb]
  rfl

theorem applyEntry_bps (doc : Document) (i : UInt32) (st : ParsedIFD) (pos v : Nat)
    (hv : (wEntry pos 258 3).uintAt doc 0 = some (UInt64.ofNat v)) (hv16 : v < 65536) :
    applyEntry doc i st (wEntry pos 258 3) =
      .ok { st with image := { st.image with bitsPerSample := (UInt64.ofNat v).toUInt16 }, hasBps := true } := by
  have ht : (wEntry pos 258 3).tag = 258 := rfl
  have hc : (wEntry pos 258 3).count = 1 := rfl
  have hle : ¬ (UInt64.ofNat v).toNat > 0xFFFF := by
    simp only [UInt64.toNat_ofNat']; omega
  unfold applyEntry
  simp only [ht, hc, scalarU32_of _ doc v hv (by omega), hle]
  rfl

theorem applyEntry_photometric (doc : Document) (i : UInt32) (st : ParsedIFD) (pos : Nat) :
    applyEntry doc i st (wEntry pos 262 3) = .ok st := by
  have ht : (wEntry pos 262 3).tag = 262 := rfl
  unfold applyEntry applyDngTag
  simp only [ht]
  rfl

theorem readU64Array_one (doc : Document) (i : UInt32) (pos tag v : Nat)
    (hsz : pos + 12 ≤ doc.data.size)
    (hv : (wEntry pos tag 4).uintAt doc 0 = some (UInt64.ofNat v)) :
    readU64Array (wEntry pos tag 4) doc (1 <<< 24) i = .ok #[UInt64.ofNat v] := by
  have hc : (wEntry pos tag 4).count = 1 := rfl
  have hts : (wEntry pos tag 4).typeSize = 4 := rfl
  have hoff : (wEntry pos tag 4).dataOff = pos + 8 := rfl
  have hp : (wEntry pos tag 4).payload doc = some (doc.data.extract (pos + 8) (pos + 8 + 4)) := by
    simp only [Entry.payload, hc, hts, hoff]
    simp [show pos + 8 + 4 ≤ doc.data.size by omega]
  have hu : (wEntry pos tag 4).uints doc (1 <<< 24) = some #[UInt64.ofNat v] := by
    simp only [Entry.uints, hc]
    simp [collectOpt, hv]
  unfold readU64Array
  simp only [hc, hp, hu, hts]
  simp [show pos + 8 + 4 ≤ doc.data.size by omega]
  rfl

theorem applyEntry_offsets (doc : Document) (i : UInt32) (st : ParsedIFD) (pos v : Nat)
    (hsz : pos + 12 ≤ doc.data.size)
    (hv : (wEntry pos 273 4).uintAt doc 0 = some (UInt64.ofNat v)) :
    applyEntry doc i st (wEntry pos 273 4) = .ok { st with stripOffsets := #[UInt64.ofNat v] } := by
  have ht : (wEntry pos 273 4).tag = 273 := rfl
  unfold applyEntry
  simp only [ht, readU64Array_one doc i pos 273 v hsz hv]
  rfl

theorem applyEntry_counts (doc : Document) (i : UInt32) (st : ParsedIFD) (pos v : Nat)
    (hsz : pos + 12 ≤ doc.data.size)
    (hv : (wEntry pos 279 4).uintAt doc 0 = some (UInt64.ofNat v)) :
    applyEntry doc i st (wEntry pos 279 4) = .ok { st with stripByteCounts := #[UInt64.ofNat v] } := by
  have ht : (wEntry pos 279 4).tag = 279 := rfl
  unfold applyEntry
  simp only [ht, readU64Array_one doc i pos 279 v hsz hv]
  rfl

end Dng
