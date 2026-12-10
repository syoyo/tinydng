import Dng.Proofs.TiffGridBlock

/-!
# Grid TIFF writer → reader → decoder round trip
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem ceil_lt (h r i : Nat) (hr : 0 < r) (hi : i < ceilDivU64 h r) : i * r < h := by
  unfold ceilDivU64 at hi
  have e1 : h / r * r + h % r = h := by rw [Nat.mul_comm]; exact Nat.div_add_mod h r
  by_cases hm : h % r = 0
  · simp [hm] at hi
    have := Nat.mul_le_mul_right r (show i + 1 ≤ h / r by omega)
    rw [Nat.succ_mul] at this; omega
  · simp [hm] at hi
    have := Nat.mul_le_mul_right r (show i ≤ h / r by omega)
    omega

theorem blockSamples_val (w h spp : Nat) (samples : Array Nat) (x0 y0 bw bh : Nat)
    (hval : ∀ i, i < samples.size → samples[i]! < 65536) :
    ∀ i, i < (blockSamples w h spp samples x0 y0 bw bh).size →
      (blockSamples w h spp samples x0 y0 bw bh)[i]! < 65536 := by
  intro i hi
  rw [getElem!_pos (blockSamples w h spp samples x0 y0 bw bh) i hi]
  have hmem := Array.getElem_mem hi
  generalize (blockSamples w h spp samples x0 y0 bw bh)[i] = v at hmem ⊢
  unfold blockSamples at hmem
  obtain ⟨k, -, rfl⟩ := Array.mem_map.mp hmem
  simp only
  split
  · by_cases hk : ((y0 + k / spp / bw) * w + (x0 + k / spp % bw)) * spp + k % spp < samples.size
    · exact hval _ hk
    · rw [getElem!_neg samples _ hk]; decide
  · decide

namespace GridCfg
variable (g : GridCfg) (samples : Array Nat)

theorem payload_get (i : Nat) (hi : i < g.rects.length) :
    (g.payloads samples)[i]! = encodeBlock g.comp g.spp g.pred (g.rects[i]!).2.2.1 (g.rects[i]!).2.2.2
      (blockSamples g.w g.h g.spp samples (g.rects[i]!).1 (g.rects[i]!).2.1 (g.rects[i]!).2.2.1
        (g.rects[i]!).2.2.2) := by
  unfold payloads
  rw [getElem!_pos _ _ (by simpa using hi), getElem!_pos g.rects i hi]
  simp

theorem lens_get (i : Nat) (hi : i < g.rects.length) :
    (g.lens samples)[i]! = ((g.payloads samples)[i]!).length := by
  have hpl := payloads_length g samples
  unfold lens
  rw [getElem!_pos _ _ (by simp [hpl]; exact hi), getElem!_pos _ _ (by rw [hpl]; exact hi)]
  simp

/-- Hypotheses on the configuration under which every segment decodes. -/
structure Dec : Prop where
  comp : g.comp = 1 ∨ g.comp = 7
  p1 : g.comp = 7 → 1 ≤ g.pred
  p7 : g.comp = 7 → g.pred ≤ 7
  w16 : g.w < 65536
  rows16 : g.rows < 65536
  tw16 : g.tw < 65536
  tl16 : g.tl < 65536
  ss : samples.size = g.w * g.h * g.spp
  val : ∀ i, i < samples.size → samples[i]! < 65536

theorem segOk_of (doc : Document) (img : ImageInfo) (hok : g.Ok samples) (hd : g.Dec samples)
    (hdata : doc.data = g.write samples) (hbe : doc.bigEndian = false)
    (hB : img.bitsPerSample = 16) (hC : img.compression = UInt16.ofNat g.comp)
    (hpr : img.predictor = 1) (hS : img.samplesPerPixel.toNat = g.spp)
    (hW : img.width.toNat = g.w) (hH : img.height.toNat = g.h)
    (seg : Segment) (i : Nat) (hi : i < g.rects.length)
    (hx : seg.x.toNat = (g.rects[i]!).1) (hy : seg.y.toNat = (g.rects[i]!).2.1)
    (hsw : seg.w.toNat = (g.rects[i]!).2.2.1) (hsh : seg.h.toNat = (g.rects[i]!).2.2.2)
    (hbw : 0 < (g.rects[i]!).2.2.1) (hbh : 0 < (g.rects[i]!).2.2.2)
    (hbw2 : (g.rects[i]!).2.2.1 < 65536) (hbh2 : (g.rects[i]!).2.2.2 < 65536)
    (hpl : seg.plane.toNat = 0)
    (hoff : seg.offset.toNat = (g.offs samples)[i]!) (hbc : seg.byteCount.toNat = (g.lens samples)[i]!) :
    SegOk doc img (le16Bytes samples) seg := by
  have hpay := write_payload g samples i hi
  rw [← hdata, payload_get g samples i hi] at hpay
  have hfit := off_add_len g samples i hi
  rw [← hdata] at hfit
  have hlen := lens_get g samples i hi
  rw [payload_get g samples i hi] at hlen
  refine ⟨by omega, by omega, hpl, le16Bytes (blockSamples g.w g.h g.spp samples (g.rects[i]!).1
    (g.rects[i]!).2.1 (g.rects[i]!).2.2.1 (g.rects[i]!).2.2.2), ?_, ?_⟩
  · rw [hsw, hsh, hS]
    exact decodeBlock_grid doc img seg g.comp g.spp g.pred _ _ _ hbe hB hC hd.comp hpr
      (by rw [hbc, hlen]) (by rw [hoff, hbc, hpay]) (by rw [hoff, hbc]; exact hfit)
      (blockSamples_size _ _ _ _ _ _ _ _) (blockSamples_val _ _ _ _ _ _ _ _ hd.val)
      hbw hbh hbw2 hbh2 hok.spp1 hok.spp16 hd.p1 hd.p7
  · rw [hS, hW, hH]
    exact blockMatches_of g.w g.h g.spp samples seg _ _ _ _ hx hy hsw hsh hd.ss

theorem rects_get_strip (ht : g.tiled = false) (i : Nat) (hi : i < ceilDivU64 g.h g.rows) :
    g.rects[i]! = (0, i * g.rows, g.w,
      if g.h - i * g.rows < g.rows then g.h - i * g.rows else g.rows) := by
  have : i < g.rects.length := by rw [rects_strip g ht]; exact hi
  rw [getElem!_pos g.rects i this]
  simp [rects, gridRects, ht]

theorem rects_get_tile (ht : g.tiled = true) (i : Nat)
    (hi : i < ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl) :
    g.rects[i]! = ((i % ceilDivU64 g.w g.tw) * g.tw, (i / ceilDivU64 g.w g.tw) * g.tl, g.tw, g.tl) := by
  have : i < g.rects.length := by rw [rects_tile g ht]; exact hi
  rw [getElem!_pos g.rects i this]
  simp [rects, gridRects, ht]

theorem img_facts (hok : g.Ok samples) :
    let img := (g.ifdSt samples).image
    img.bitsPerSample = 16 ∧ img.compression = UInt16.ofNat g.comp ∧ img.predictor = 1 ∧
      img.planarConfiguration = 1 ∧ img.samplesPerPixel.toNat = g.spp ∧
      img.width.toNat = g.w ∧ img.height.toNat = g.h ∧
      img.segments = (g.segsL samples).toArray := by
  have hs := hok.spp16
  have hw := hok.w32
  have hh := hok.h32
  simp only [ifdSt, baseSt]
  split <;> simp [tileSt, stripSt, UInt32.toNat_ofNat', UInt16.toNat_ofNat']
  all_goals exact ⟨by omega, hw, hh⟩

theorem segs_ok (doc : Document) (hok : g.Ok samples) (hd : g.Dec samples)
    (hdata : doc.data = g.write samples) (hbe : doc.bigEndian = false) :
    ∀ seg ∈ g.segsL samples, SegOk doc (g.ifdSt samples).image (le16Bytes samples) seg := by
  obtain ⟨hB, hC, hpr, -, hS, hW, hH, -⟩ := img_facts g samples hok
  have hoffs := fun i => arr_get (g.offs samples) i
    (fun v hv => by have := offs_le g samples v hv; have := hok.size32; omega)
  have hlens := fun i => arr_get (g.lens samples) i
    (fun v hv => by have := lens_le g samples v hv; have := hok.size32; omega)
  intro seg hseg
  unfold segsL at hseg
  cases ht : g.tiled
  · simp only [ht, Bool.false_eq_true, if_false, List.mem_map, List.mem_range] at hseg
    obtain ⟨i, hi, rfl⟩ := hseg
    have hr0 := hok.rows0
    have hy := ceil_lt g.h g.rows i hr0 hi
    have hR := rects_get_strip g ht i hi
    have hiN : i < g.rects.length := by rw [rects_strip g ht]; exact hi
    have hh32 := hok.h32
    have hr32 := hd.rows16
    have hw16 := hd.w16
    have hw0 := hok.w0
    apply segOk_of g samples doc _ hok hd hdata hbe hB hC hpr hS hW hH _ i hiN
    all_goals (try simp only [hR, stripSegment, stripSt])
    all_goals try simp [Nat.mod_eq_of_lt hi, show 0 < ceilDivU64 g.h g.rows by omega,
      u32_toNat_of_lt _ (show i * g.rows < 4294967296 by omega), show ¬ g.h ≤ i * g.rows by omega,
      Nat.div_eq_of_lt hi, UInt32.toNat_ofNat', hoffs, hlens]
    all_goals first | omega | (split <;> omega) | simpa using hoffs i | simpa using hlens i
  · simp only [ht, if_true, List.mem_map, List.mem_range] at hseg
    obtain ⟨i, hi, rfl⟩ := hseg
    have hA := ceil_pos g.w g.tw hok.w0 hok.tw0
    have hR := rects_get_tile g ht i hi
    have hiN : i < g.rects.length := by rw [rects_tile g ht]; exact hi
    have hcol : i % ceilDivU64 g.w g.tw * g.tw < g.w :=
      ceil_lt g.w g.tw _ hok.tw0 (Nat.mod_lt _ hA)
    have hrow : i / ceilDivU64 g.w g.tw * g.tl < g.h :=
      ceil_lt g.h g.tl _ hok.tl0 ((Nat.div_lt_iff_lt_mul hA).mpr (by rw [Nat.mul_comm]; exact hi))
    have hw32 := hok.w32
    have hh32 := hok.h32
    have htw := hd.tw16
    have htl := hd.tl16
    have htw0 := hok.tw0
    have htl0 := hok.tl0
    apply segOk_of g samples doc _ hok hd hdata hbe hB hC hpr hS hW hH _ i hiN
    all_goals (try simp only [hR, tileSegment, tileSt])
    all_goals try simp [Nat.mod_eq_of_lt hi, show 0 < ceilDivU64 g.w g.tw * ceilDivU64 g.h g.tl by
        exact Nat.mul_pos hA (ceil_pos g.h g.tl hok.h0 hok.tl0), hA,
      u32_toNat_of_lt _ (show i % ceilDivU64 g.w g.tw * g.tw < 4294967296 by omega),
      u32_toNat_of_lt _ (show i / ceilDivU64 g.w g.tw * g.tl < 4294967296 by omega),
      u32_toNat_of_lt _ (show g.tw < 4294967296 by omega),
      u32_toNat_of_lt _ (show g.tl < 4294967296 by omega),
      Nat.div_eq_of_lt hi, UInt32.toNat_ofNat', hoffs, hlens]
    all_goals first | omega | (split <;> omega) | simpa using hoffs i | simpa using hlens i

theorem segs_cover (hok : g.Ok samples) :
    Covers (g.segsL samples) g.w g.h := by
  unfold segsL
  cases ht : g.tiled
  · simp only [Bool.false_eq_true, if_false]
    exact stripSegments_cover _ _ g.w g.h g.rows
      (by simp [stripSt, UInt32.toNat_ofNat']; exact hok.w32) hok.rows0 hok.h32
  · simp only [if_true]
    exact tileSegments_cover _ _ g.w g.h g.tw g.tl hok.tw0 hok.tl0 hok.tw32 hok.tl32 hok.w32 hok.h32

/-- **Grid TIFF writer → reader → decoder round trip.** For strips or tiles,
uncompressed or lossless JPEG, 1..16 interleaved 16-bit samples per pixel:
the writer's file parses to one image, which decodes to the little-endian
bytes of the input samples. -/
theorem write_roundtrip (hok : g.Ok samples) (hd : g.Dec samples)
    (hcap : g.w * g.h * g.spp * 2 ≤ decodeMemoryCap) :
    ∃ doc, parseDocument (g.write samples) = .ok doc ∧ doc.images.size = 1 ∧
      decodeImage doc doc.images[0]! = .ok (le16Bytes samples) := by
  obtain ⟨doc, hp, hdata, hbe, himg⟩ := parseDocument_grid g samples hok
  refine ⟨doc, hp, by rw [himg]; rfl, ?_⟩
  rw [himg]
  show decodeImage doc (g.ifdSt samples).image = _
  obtain ⟨hB, -, -, hP, hS, hW, hH, hsegs⟩ := img_facts g samples hok
  have hs1 := hok.spp1
  have hs16 := hok.spp16
  apply decodeImage_grid doc _ _ hP hB (by rw [hW]; exact hok.w0) (by rw [hH]; exact hok.h0)
    (by rw [hS]; omega) (by rw [hS]; omega) (by rw [hW, hH]; exact hok.pix)
    (by rw [hW, hH, hS]; exact hcap)
    (by rw [le16Bytes_size, hd.ss, hW, hH, hS]; omega)
  · rw [hsegs]; simpa using segs_ok g samples doc hok hd hdata hbe
  · rw [hsegs, hW, hH]; simpa using segs_cover g samples hok

end GridCfg

/-- The round trip, stated on `tiffWriteGrid`. -/
theorem tiffWriteGrid_roundtrip (w h spp comp pred rows tw tl : Nat) (tiled : Bool)
    (samples : Array Nat)
    (hok : GridCfg.Ok { w, h, spp, comp, pred, rows, tw, tl, tiled } samples)
    (hd : GridCfg.Dec { w, h, spp, comp, pred, rows, tw, tl, tiled } samples)
    (hcap : w * h * spp * 2 ≤ decodeMemoryCap) :
    ∃ doc, parseDocument (tiffWriteGrid w h spp comp pred rows tw tl tiled samples) = .ok doc ∧
      doc.images.size = 1 ∧ decodeImage doc doc.images[0]! = .ok (le16Bytes samples) :=
  GridCfg.write_roundtrip _ samples hok hd hcap

end Dng
