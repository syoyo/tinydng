import Dng.Proofs.TiffGridIfdParse

/-!
# Grid writer: segment construction
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem forIn_push_all (doc : Document) (idx : UInt32) (tag : UInt16) (f : Nat → Segment)
    (hb : ∀ i, (f i).offset.toNat ≤ doc.data.size ∧
      (f i).byteCount.toNat ≤ doc.data.size - (f i).offset.toNat) :
    ∀ (l : List Nat) (acc : Array Segment),
      forIn l acc (fun i segs => do
        let segs ← pushSegmentChecked doc idx tag segs (f i)
        pure (ForInStep.yield segs)) = .ok (acc ++ (l.map f).toArray) := by
  intro l
  induction l with
  | nil => intro acc; simp [forIn, List.forIn', pure, Except.pure]
  | cons a l ih =>
    intro acc
    simp only [List.forIn_cons]
    have hp : pushSegmentChecked doc idx tag acc (f a) = .ok (acc.push (f a)) := by
      unfold pushSegmentChecked
      have := hb a
      simp only [show ¬ ((f a).offset.toNat > doc.data.size ||
        (f a).byteCount.toNat > doc.data.size - (f a).offset.toNat) = true by simp; omega,
        if_false]; rfl
    simp only [hp, bind, Except.bind, pure, Except.pure]
    have := ih (acc.push (f a))
    simp only [bind, Except.bind, pure, Except.pure] at this
    rw [this]
    simp

theorem sum_take_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  have := congrArg List.sum (List.take_append_drop i l)
  rw [List.sum_append] at this; omega

theorem lget! (l : List Nat) (i : Nat) (hi : i < l.length) : l[i]! = l[i] := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

theorem sum_take_succ' (l : List Nat) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i]! := by
  rw [lget! _ _ hi, List.take_succ, List.getElem?_eq_getElem hi]
  simp only [List.sum_append, Option.toList_some, List.sum_cons, List.sum_nil]; omega

namespace GridCfg
variable (g : GridCfg) (samples : Array Nat)

theorem off_add_len (i : Nat) (hi : i < g.rects.length) :
    (g.offs samples)[i]! + (g.lens samples)[i]! ≤ (g.write samples).size := by
  have hl := lens_length g samples
  unfold offs
  rw [prefixOffs_get _ _ _ (by omega), write_size, ← lens_sum]
  have h1 := sum_take_le (g.lens samples) (i + 1)
  rw [sum_take_succ' _ _ (by omega)] at h1
  omega

theorem arr_get (l : List Nat) (i : Nat) (hv : ∀ v ∈ l, v < 4294967296) :
    ((l.toArray.map UInt64.ofNat)[i]!).toNat = l[i]! := by
  by_cases hi : i < l.length
  · rw [getElem!_pos (l.toArray.map UInt64.ofNat) i (by simpa using hi), lget! _ _ hi]
    simp only [Array.getElem_map, List.getElem_toArray, UInt64.toNat_ofNat']
    have := hv _ (List.getElem_mem hi); omega
  · have hi' : ¬ i < (l.toArray.map UInt64.ofNat).size := by simpa using hi
    rw [getElem!_neg (l.toArray.map UInt64.ofNat) i hi', List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

theorem seg_bounds (i : Nat) (hok : g.Ok samples) :
    (((g.offs samples).toArray.map UInt64.ofNat)[i]!).toNat ≤ (g.write samples).size ∧
    (((g.lens samples).toArray.map UInt64.ofNat)[i]!).toNat ≤
      (g.write samples).size - (((g.offs samples).toArray.map UInt64.ofNat)[i]!).toNat := by
  have hsz := hok.size32
  rw [arr_get _ _ (fun v hv => by have := offs_le g samples v hv; omega),
    arr_get _ _ (fun v hv => by have := lens_le g samples v hv; omega)]
  by_cases hi : i < g.rects.length
  · have := off_add_len g samples i hi; omega
  · have h1 : (g.offs samples)[i]! = 0 := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by rw [offs_length]; omega)]; rfl
    have h2 : (g.lens samples)[i]! = 0 := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by rw [lens_length]; omega)]; rfl
    omega

def stripSt (nx : Nat) : ParsedIFD :=
  { ({} : ParsedIFD) with
    image := { ({} : ParsedIFD).image with
      width := (UInt64.ofNat g.w).toUInt32, height := (UInt64.ofNat g.h).toUInt32,
      bitsPerSample := 16, compression := (UInt64.ofNat g.comp).toUInt16,
      samplesPerPixel := (UInt64.ofNat g.spp).toUInt16,
      rowsPerStrip := (UInt64.ofNat g.rows).toUInt32 },
    hasWidth := true, hasHeight := true, hasBps := true, hasCompression := true,
    hasSpp := true, hasRows := true,
    stripOffsets := (g.offs samples).toArray.map UInt64.ofNat,
    stripByteCounts := (g.lens samples).toArray.map UInt64.ofNat, nextIFD := nx }

def tileSt (nx : Nat) : ParsedIFD :=
  { ({} : ParsedIFD) with
    image := { ({} : ParsedIFD).image with
      width := (UInt64.ofNat g.w).toUInt32, height := (UInt64.ofNat g.h).toUInt32,
      bitsPerSample := 16, compression := (UInt64.ofNat g.comp).toUInt16,
      samplesPerPixel := (UInt64.ofNat g.spp).toUInt16,
      tileWidth := (UInt64.ofNat g.tw).toUInt32, tileLength := (UInt64.ofNat g.tl).toUInt32 },
    hasWidth := true, hasHeight := true, hasBps := true, hasCompression := true,
    hasSpp := true, hasTileWidth := true, hasTileLength := true,
    tileOffsets := (g.offs samples).toArray.map UInt64.ofNat,
    tileByteCounts := (g.lens samples).toArray.map UInt64.ofNat, nextIFD := nx }

theorem rects_strip (ht : g.tiled = false) : g.rects.length = ceilDivU64 g.h g.rows := by
  simp [rects, gridRects, ht]

theorem rects_tile (ht : g.tiled = true) :
    g.rects.length = ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl := by
  simp [rects, gridRects, ht]

theorem ceil_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < ceilDivU64 a b := by
  unfold ceilDivU64
  by_cases h : a % b = 0
  · have := Nat.div_add_mod a b
    have : 0 < a / b := by
      rcases Nat.eq_zero_or_pos (a / b) with h0 | h0
      · rw [h0, h] at this; omega
      · exact h0
    omega
  · simp [h]

theorem buildSegments_strip (doc : Document) (idx : UInt32) (hok : g.Ok samples)
    (hdata : doc.data = g.write samples) (ht : g.tiled = false) (nx : Nat) :
    buildSegments doc idx (g.stripSt samples nx) = .ok ((List.range (ceilDivU64 g.h g.rows)).map
      (stripSegment (g.stripSt samples nx) (g.stripSt samples nx).image g.h g.rows
        (ceilDivU64 g.h g.rows))).toArray := by
  have hw := ofNat_lt_u32 g.w hok.w32
  have hh := ofNat_lt_u32 g.h hok.h32
  have hr := ofNat_lt_u32 g.rows hok.rows32
  have hs := ofNat_lt_u16 g.spp (by have := hok.spp16; omega)
  have hN := rects_strip g ht
  have hoL := offs_length g samples
  have hlL := lens_length g samples
  have hNp := ceil_pos g.h g.rows hok.h0 hok.rows0
  have hw0 := hok.w0; have hh0 := hok.h0; have hr0 := hok.rows0
  have hs1 := hok.spp1; have hs16 := hok.spp16; have hpx := hok.pix
  unfold buildSegments buildSegmentsDispatch
  simp only [stripSt] at *
  have m1 : g.w % 4294967296 = g.w := Nat.mod_eq_of_lt hok.w32
  have m2 : g.h % 4294967296 = g.h := Nat.mod_eq_of_lt hok.h32
  have m3 : g.rows % 4294967296 = g.rows := Nat.mod_eq_of_lt hok.rows32
  have m4 : g.spp % 65536 = g.spp := Nat.mod_eq_of_lt (by omega)
  have e1 : UInt32.ofNat g.w ≠ 0 := fun h => by
    have := congrArg UInt32.toNat h; simp [UInt32.toNat_ofNat'] at this; omega
  have e2 : UInt32.ofNat g.h ≠ 0 := fun h => by
    have := congrArg UInt32.toNat h; simp [UInt32.toNat_ofNat'] at this; omega
  have e3 : UInt32.ofNat g.rows ≠ 0 := fun h => by
    have := congrArg UInt32.toNat h; simp [UInt32.toNat_ofNat'] at this; omega
  have e4 : UInt16.ofNat g.spp ≠ 0 := fun h => by
    have := congrArg UInt16.toNat h; simp [UInt16.toNat_ofNat'] at this; omega
  have e5 : ¬ 16 < UInt16.ofNat g.spp := fun h => by
    have := UInt16.lt_iff_toNat_lt.mp h; simp [UInt16.toNat_ofNat'] at this; omega
  simp [e1, e2, e3, e4, e5, m1, m2, m3, m4, show ¬ 1073741824 < g.w * g.h by simp at hpx; omega,
    hoL, hlL, hN, show ceilDivU64 g.h g.rows ≠ 0 by omega, bind, Except.bind, pure, Except.pure]
  unfold buildStripSegments
  have hb := fun i => seg_bounds g samples i hok
  rw [← hdata] at hb
  simp only [Array.size_map, List.size_toArray, List.length_map, hoL, hN]
  rw [forIn_push_all doc idx _ _ (fun i => by simpa [stripSegment] using hb i)]
  simp

theorem buildSegments_tile (doc : Document) (idx : UInt32) (hok : g.Ok samples)
    (hdata : doc.data = g.write samples) (ht : g.tiled = true) (nx : Nat) :
    buildSegments doc idx (g.tileSt samples nx) = .ok
      ((List.range (ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl)).map
      (tileSegment (g.tileSt samples nx) (g.tileSt samples nx).image g.w g.h g.tw g.tl
        (ceilDivU64 g.w g.tw) (ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl))).toArray := by
  have hN := rects_tile g ht
  have hoL := offs_length g samples
  have hlL := lens_length g samples
  have hA := ceil_pos g.w g.tw hok.w0 hok.tw0
  have hD := ceil_pos g.h g.tl hok.h0 hok.tl0
  have hAD : 0 < ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl := Nat.mul_pos hA hD
  have hw0 := hok.w0; have hh0 := hok.h0; have htw0 := hok.tw0; have htl0 := hok.tl0
  have hs1 := hok.spp1; have hs16 := hok.spp16; have hpx := hok.pix
  unfold buildSegments buildSegmentsDispatch
  simp only [tileSt] at *
  have m1 : g.w % 4294967296 = g.w := Nat.mod_eq_of_lt hok.w32
  have m2 : g.h % 4294967296 = g.h := Nat.mod_eq_of_lt hok.h32
  have m3 : g.tw % 4294967296 = g.tw := Nat.mod_eq_of_lt hok.tw32
  have m5 : g.tl % 4294967296 = g.tl := Nat.mod_eq_of_lt hok.tl32
  have m4 : g.spp % 65536 = g.spp := Nat.mod_eq_of_lt (by omega)
  have e1 : UInt32.ofNat g.w ≠ 0 := fun h => by
    have := congrArg UInt32.toNat h; simp [UInt32.toNat_ofNat'] at this; omega
  have e2 : UInt32.ofNat g.h ≠ 0 := fun h => by
    have := congrArg UInt32.toNat h; simp [UInt32.toNat_ofNat'] at this; omega
  have e3 : 0 < UInt32.ofNat g.tw := UInt32.lt_iff_toNat_lt.mpr (by simp [UInt32.toNat_ofNat']; omega)
  have e6 : 0 < UInt32.ofNat g.tl := UInt32.lt_iff_toNat_lt.mpr (by simp [UInt32.toNat_ofNat']; omega)
  have e4 : UInt16.ofNat g.spp ≠ 0 := fun h => by
    have := congrArg UInt16.toNat h; simp [UInt16.toNat_ofNat'] at this; omega
  have e5 : ¬ 16 < UInt16.ofNat g.spp := fun h => by
    have := UInt16.lt_iff_toNat_lt.mp h; simp [UInt16.toNat_ofNat'] at this; omega
  simp [e1, e2, e3, e4, e5, e6, m1, m2, m3, m4, m5, show ¬ 1073741824 < g.w * g.h by simp at hpx; omega,
    hoL, hlL, hN, show ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl ≠ 0 by omega,
    bind, Except.bind, pure, Except.pure]
  unfold buildTileSegments
  have hb := fun i => seg_bounds g samples i hok
  rw [← hdata] at hb
  simp only [Array.size_map, List.size_toArray, List.length_map, hoL, hN, UInt32.toNat_ofNat', m3, m5]
  rw [forIn_push_all doc idx _ _ (fun i => by simpa [tileSegment] using hb i)]
  simp; omega

end GridCfg

end Dng
