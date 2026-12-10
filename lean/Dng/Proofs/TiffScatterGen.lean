import Dng.Decode
import Dng.Geometry

/-!
# Scatter of arbitrary segment grids (strips / tiles, chunky, any spp)

`scatterBlockWith` is a fold of single-byte writes. If every write copies the
target image's byte at its destination, the output after any sequence of
blocks is the target on the written indices and unchanged elsewhere; when
the segments cover every pixel, `decodeImage` returns the target.
-/

set_option linter.unusedSimpArgs false

namespace Dng

/-- The `(dst, src)` byte writes `scatterBlockWith` performs, in order. -/
def scatterWrites (planeSel : Nat → Nat) (block : Array UInt8) (seg : Segment)
    (bw bh spp effSpp ob w h : Nat) : List (Nat × Nat) :=
  (List.range bh).flatMap (fun dy => (List.range bw).flatMap (fun dx =>
    if seg.x.toNat + dx < w && seg.y.toNat + dy < h then
      (List.range effSpp).flatMap (fun c =>
        if ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size then
          (List.range ob).map (fun b =>
            ((((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + planeSel c) * ob + b,
              ((dy * bw + dx) * effSpp + c) * ob + b))
        else [])
    else []))

def applyWrites (block : Array UInt8) (l : List (Nat × Nat)) (out : Array UInt8) : Array UInt8 :=
  l.foldl (fun o p => o.set! p.1 block[p.2]!) out

theorem applyWrites_append (block : Array UInt8) (l1 l2 : List (Nat × Nat)) (out : Array UInt8) :
    applyWrites block (l1 ++ l2) out = applyWrites block l2 (applyWrites block l1 out) := by
  simp [applyWrites, List.foldl_append]

theorem scatterBlockWith_eq (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw bh spp effSpp ob w h : Nat) :
    scatterBlockWith planeSel out block seg bw bh spp effSpp ob w h =
      applyWrites block (scatterWrites planeSel block seg bw bh spp effSpp ob w h) out := by
  unfold scatterBlockWith scatterWrites applyWrites
  rw [List.foldl_flatMap]
  congr 1; funext o dy
  rw [List.foldl_flatMap]
  congr 1; funext o dx
  by_cases hc : seg.x.toNat + dx < w && seg.y.toNat + dy < h
  · simp only [hc, if_true]
    rw [List.foldl_flatMap]
    congr 1; funext o c
    by_cases hs : ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size
    · simp only [hs, if_true, copyBlockBytes, List.foldl_map]
    · simp [hs]
  · simp only [hc]; simp

theorem applyWrites_size (block : Array UInt8) :
    ∀ (l : List (Nat × Nat)) (out : Array UInt8), (applyWrites block l out).size = out.size := by
  intro l
  induction l with
  | nil => intro out; rfl
  | cons p l ih => intro out; simp [applyWrites] at ih ⊢; rw [ih]; simp

/-- Every write copies the target byte: the result is the target on the
written in-range indices and the input elsewhere. -/
theorem applyWrites_get (block T : Array UInt8) :
    ∀ (l : List (Nat × Nat)) (out : Array UInt8), (∀ p ∈ l, block[p.2]! = T[p.1]!) →
      ∀ k, k < out.size →
        (applyWrites block l out)[k]! = if (∃ p ∈ l, p.1 = k) then T[k]! else out[k]! := by
  intro l
  induction l with
  | nil => intro out _ k _; simp [applyWrites]
  | cons p l ih =>
    intro out hT k hk
    have ih' := ih (out.set! p.1 block[p.2]!) (fun q hq => hT q (List.mem_cons_of_mem _ hq)) k
      (by simp [hk])
    simp only [applyWrites, List.foldl_cons] at ih' ⊢
    rw [ih']
    by_cases hl : ∃ q ∈ l, q.1 = k
    · rw [if_pos hl, if_pos (by obtain ⟨q, hq, he⟩ := hl; exact ⟨q, List.mem_cons_of_mem _ hq, he⟩)]
    · rw [if_neg hl]
      by_cases hp : p.1 = k
      · subst hp
        rw [Array.getElem!_set!_self _ _ _ hk, if_pos ⟨p, List.mem_cons_self, rfl⟩,
          hT p List.mem_cons_self]
      · rw [Array.getElem!_set!_ne _ _ _ _ hp]
        rw [if_neg]
        rintro ⟨q, hq, he⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp he
        · exact hl ⟨q, hq', he⟩

/-! ## Whole-image decode over a covering segment grid -/

/-- A decoded block holds the target bytes of its (clipped) rectangle. -/
def BlockMatches (T B : Array UInt8) (seg : Segment) (spp w h : Nat) : Prop :=
  B.size = seg.w.toNat * seg.h.toNat * spp * 2 ∧
  ∀ dy dx c b, dy < seg.h.toNat → dx < seg.w.toNat → c < spp → b < 2 →
    seg.x.toNat + dx < w → seg.y.toNat + dy < h →
    B[((dy * seg.w.toNat + dx) * spp + c) * 2 + b]! =
      T[(((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + c) * 2 + b]!

def segWrites (B : Array UInt8) (seg : Segment) (spp w h : Nat) : List (Nat × Nat) :=
  scatterWrites (fun c => c) B seg seg.w.toNat seg.h.toNat spp spp 2 w h

theorem segWrites_match (T B : Array UInt8) (seg : Segment) (spp w h : Nat)
    (hm : BlockMatches T B seg spp w h) : ∀ p ∈ segWrites B seg spp w h, B[p.2]! = T[p.1]! := by
  intro p hp
  unfold segWrites scatterWrites at hp
  simp only [List.mem_flatMap, List.mem_range] at hp
  obtain ⟨dy, hdy, dx, hdx, hp⟩ := hp
  split at hp
  · rename_i hin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    simp only [List.mem_flatMap, List.mem_range] at hp
    obtain ⟨c, hc, hp⟩ := hp
    split at hp
    · simp only [List.mem_map, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      exact hm.2 dy dx c b hdy hdx hc hb hin.1 hin.2
    · simp at hp
  · simp at hp

/-- Hypotheses on one segment of a chunky 16-bit image. -/
def SegOk (doc : Document) (img : ImageInfo) (T : Array UInt8) (seg : Segment) : Prop :=
  0 < seg.w.toNat ∧ 0 < seg.h.toNat ∧ seg.plane.toNat = 0 ∧
  ∃ B, decodeBlock doc img seg seg.w.toNat seg.h.toNat img.samplesPerPixel.toNat = .ok B ∧
    BlockMatches T B seg img.samplesPerPixel.toNat img.width.toNat img.height.toNat

theorem decodeSegment_chunky (doc : Document) (img : ImageInfo) (out B : Array UInt8)
    (seg : Segment) (hP : img.planarConfiguration = 1) (hB : img.bitsPerSample = 16)
    (hspp : 0 < img.samplesPerPixel.toNat) (hw : 0 < seg.w.toNat) (hh : 0 < seg.h.toNat)
    (hpl : seg.plane.toNat = 0)
    (hd : decodeBlock doc img seg seg.w.toNat seg.h.toNat img.samplesPerPixel.toNat = .ok B) :
    decodeSegment doc img out seg = .ok (applyWrites B
      (segWrites B seg img.samplesPerPixel.toNat img.width.toNat img.height.toNat) out) := by
  unfold decodeSegment
  simp only [hP, hB]
  simp [Nat.pos_iff_ne_zero.mp hw, Nat.pos_iff_ne_zero.mp hh, hpl, hspp, hd, outBytesFor]
  rw [if_neg (by omega)]
  show Except.ok (scatterBlock out B seg _ _ _ _ 2 _ _ false) = _
  simp only [scatterBlock, if_false, Bool.false_eq_true]
  rw [scatterBlockWith_eq]
  rfl

open Classical in
theorem fold_segs (doc : Document) (img : ImageInfo) (T : Array UInt8) (N : Nat)
    (hP : img.planarConfiguration = 1) (hB : img.bitsPerSample = 16)
    (hspp : 0 < img.samplesPerPixel.toNat) :
    ∀ (segs : List Segment) (out : Array UInt8), out.size = N →
      (∀ seg ∈ segs, SegOk doc img T seg) →
      ∃ r, foldlMError (decodeSegment doc img) segs out = .ok r ∧ r.size = N ∧
        ∀ k, k < N → r[k]! =
          if (∃ seg ∈ segs, ∃ B, decodeBlock doc img seg seg.w.toNat seg.h.toNat
                img.samplesPerPixel.toNat = .ok B ∧
              ∃ p ∈ segWrites B seg img.samplesPerPixel.toNat img.width.toNat img.height.toNat,
                p.1 = k)
          then T[k]! else out[k]! := by
  intro segs
  induction segs with
  | nil => intro out hs _; exact ⟨out, rfl, hs, fun k _ => by simp⟩
  | cons seg segs ih =>
    intro out hs hok
    obtain ⟨hw, hh, hpl, B, hd, hm⟩ := hok seg List.mem_cons_self
    have hstep := decodeSegment_chunky doc img out B seg hP hB hspp hw hh hpl hd
    let o1 := applyWrites B (segWrites B seg img.samplesPerPixel.toNat img.width.toNat
      img.height.toNat) out
    have ho1 : o1.size = N := by simp [o1, applyWrites_size, hs]
    obtain ⟨r, hr, hrs, hrk⟩ := ih o1 ho1 (fun s hs' => hok s (List.mem_cons_of_mem _ hs'))
    refine ⟨r, ?_, hrs, fun k hk => ?_⟩
    · simp only [foldlMError, hstep]; exact hr
    · rw [hrk k hk]
      have hget := applyWrites_get B T _ out (segWrites_match T B seg _ _ _ hm) k (by omega)
      by_cases h1 : ∃ seg' ∈ segs, ∃ B', decodeBlock doc img seg' seg'.w.toNat seg'.h.toNat
          img.samplesPerPixel.toNat = .ok B' ∧
          ∃ p ∈ segWrites B' seg' img.samplesPerPixel.toNat img.width.toNat img.height.toNat,
            p.1 = k
      · rw [if_pos h1, if_pos]
        obtain ⟨s', hs', rest⟩ := h1
        exact ⟨s', List.mem_cons_of_mem _ hs', rest⟩
      · rw [if_neg h1]
        show o1[k]! = _
        rw [hget]
        by_cases h2 : ∃ p ∈ segWrites B seg img.samplesPerPixel.toNat img.width.toNat
            img.height.toNat, p.1 = k
        · rw [if_pos h2, if_pos ⟨seg, List.mem_cons_self, B, hd, h2⟩]
        · rw [if_neg h2, if_neg]
          rintro ⟨s', hs', B', hd', hp⟩
          rcases List.mem_cons.mp hs' with rfl | hs''
          · rw [hd] at hd'; cases hd'; exact h2 hp
          · exact h1 ⟨s', hs'', B', hd', hp⟩

/-- Every pixel lies in some segment's rectangle. -/
def Covers (segs : List Segment) (w h : Nat) : Prop :=
  ∀ x y, x < w → y < h → ∃ seg ∈ segs, seg.x.toNat ≤ x ∧ x < seg.x.toNat + seg.w.toNat ∧
    seg.y.toNat ≤ y ∧ y < seg.y.toNat + seg.h.toNat

theorem write_mem (B : Array UInt8) (seg : Segment) (spp w h x y c b : Nat)
    (hB : B.size = seg.w.toNat * seg.h.toNat * spp * 2)
    (hx : x < w) (hy : y < h) (hc : c < spp) (hb : b < 2)
    (hx0 : seg.x.toNat ≤ x) (hx1 : x < seg.x.toNat + seg.w.toNat)
    (hy0 : seg.y.toNat ≤ y) (hy1 : y < seg.y.toNat + seg.h.toNat) :
    ∃ p ∈ segWrites B seg spp w h, p.1 = ((y * w + x) * spp + c) * 2 + b := by
  let dy := y - seg.y.toNat
  let dx := x - seg.x.toNat
  have hdy : dy < seg.h.toNat := by omega
  have hdx : dx < seg.w.toNat := by omega
  have hfit : ((dy * seg.w.toNat + dx) * spp + c) * 2 + 2 ≤ B.size := by
    rw [hB]
    have h1 : dy * seg.w.toNat + dx + 1 ≤ seg.w.toNat * seg.h.toNat := by
      have := Nat.mul_le_mul_right seg.w.toNat (show dy + 1 ≤ seg.h.toNat by omega)
      rw [Nat.succ_mul, Nat.mul_comm seg.h.toNat] at this; omega
    have h2 := Nat.mul_le_mul_right spp h1
    rw [Nat.succ_mul] at h2
    omega
  refine ⟨((((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + c) * 2 + b,
    ((dy * seg.w.toNat + dx) * spp + c) * 2 + b), ?_, ?_⟩
  · unfold segWrites scatterWrites
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨dy, hdy, dx, hdx, ?_⟩
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨c, hc, ?_⟩
    rw [if_pos hfit]
    simp only [List.mem_map, List.mem_range]
    exact ⟨b, hb, rfl⟩
  · simp only [show seg.y.toNat + dy = y by omega, show seg.x.toNat + dx = x by omega]

theorem decodeImage_grid (doc : Document) (img : ImageInfo) (T : Array UInt8)
    (hP : img.planarConfiguration = 1) (hB : img.bitsPerSample = 16)
    (hw : 0 < img.width.toNat) (hh : 0 < img.height.toNat)
    (hs1 : 0 < img.samplesPerPixel.toNat) (hs16 : img.samplesPerPixel.toNat ≤ 16)
    (hpix : img.width.toNat * img.height.toNat ≤ 1 <<< 30)
    (hcap : img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat * 2 ≤ decodeMemoryCap)
    (hT : T.size = img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat * 2)
    (hok : ∀ seg ∈ img.segments.toList, SegOk doc img T seg)
    (hcov : Covers img.segments.toList img.width.toNat img.height.toNat) :
    decodeImage doc img = .ok T := by
  have hbad : bpsBad img = false := by simp [bpsBad, hB]
  have hbig : imageTooBig img = false := by
    simp only [imageTooBig, hB]; simp [outBytesFor]; omega
  generalize hW : img.width.toNat = w at *
  generalize hH : img.height.toNat = h at *
  generalize hS : img.samplesPerPixel.toNat = spp at *
  obtain ⟨r, hr, hrs, hrk⟩ := fold_segs doc img T (w * h * spp * 2) hP hB (by omega)
    img.segments.toList (Array.replicate (w * h * spp * 2) 0) (by simp)
    (fun seg hseg => hok seg hseg)
  rw [hS, hW, hH] at hrk
  have hreq : r = T := by
    apply Array.ext (by omega)
    intro k h1 h2
    have hk := hrk k (by omega)
    rw [if_pos] at hk
    · rw [getElem!_pos r k h1, getElem!_pos T k h2] at hk; exact hk
    · -- decompose k into (y, x, c, b)
      have hspp : 0 < spp := by omega
      let sI := k / 2
      let pI := sI / spp
      have hb : k % 2 < 2 := Nat.mod_lt _ (by decide)
      have hc : sI % spp < spp := Nat.mod_lt _ hspp
      have hpI : pI < w * h := by
        have : sI < w * h * spp := by omega
        exact (Nat.div_lt_iff_lt_mul hspp).mpr this
      have hx : pI % w < w := Nat.mod_lt _ hw
      have hy : pI / w < h := by
        rw [Nat.div_lt_iff_lt_mul hw]; rw [Nat.mul_comm] at hpI; exact hpI
      obtain ⟨seg, hseg, hx0, hx1, hy0, hy1⟩ := hcov _ _ hx hy
      obtain ⟨_, _, _, B, hd, hm⟩ := hok seg hseg
      simp only [hW, hH, hS] at hd hm
      obtain ⟨p, hp, hpk⟩ := write_mem B seg spp w h _ _ _ _ hm.1 hx hy hc hb hx0 hx1 hy0 hy1
      refine ⟨seg, hseg, B, hd, p, hp, ?_⟩
      rw [hpk]
      have e1 : pI / w * w + pI % w = pI := by
        have := Nat.div_add_mod pI w; rw [Nat.mul_comm] at this; exact this
      have e2 : pI * spp + sI % spp = sI := by
        have := Nat.div_add_mod sI spp; rw [Nat.mul_comm] at this; exact this
      rw [e1, e2]
      omega
  unfold decodeImage
  rw [hW, hH, hS]
  simp only [hP, hbad, hbig, hB]
  simp [Nat.pos_iff_ne_zero.mp hw, Nat.pos_iff_ne_zero.mp hh, show spp ≠ 0 by omega,
    show ¬ 16 < spp by omega, outBytesFor]
  rw [← hreq]
  exact hr

/-! ## Strip and tile grids cover the image -/

theorem u32_toNat_of_lt (v : Nat) (hv : v < 4294967296) : v.toUInt32.toNat = v := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hv]

theorem ceilDiv_spec (a b : Nat) (hb : 0 < b) : a ≤ ceilDivU64 a b * b := by
  unfold ceilDivU64
  have e1 : a / b * b + a % b = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a b
  have e2 := Nat.mod_lt a hb
  by_cases hm : a % b = 0
  · simp only [hm, beq_self_eq_true, if_true, Nat.add_zero]; omega
  · simp only [hm, beq_iff_eq, if_false, Nat.succ_mul]; omega

/-- Pixel coordinate split: `v = q * d + r` with `r < d`. -/
theorem divmod_split (v d : Nat) (hd : 0 < d) :
    v / d * d ≤ v ∧ v < v / d * d + d := by
  have e1 : v / d * d + v % d = v := by rw [Nat.mul_comm]; exact Nat.div_add_mod v d
  have e2 := Nat.mod_lt v hd
  omega

theorem stripSegments_cover (st : ParsedIFD) (img : ImageInfo) (w h rows : Nat)
    (hwI : img.width.toNat = w) (hrows : 0 < rows) (hh : h < 4294967296) :
    Covers ((List.range (ceilDivU64 h rows)).map
      (stripSegment st img h rows (ceilDivU64 h rows))) w h := by
  intro x y hx hy
  have hiN : y / rows < ceilDivU64 h rows :=
    (Nat.div_lt_iff_lt_mul hrows).mpr (by have := ceilDiv_spec h rows hrows; omega)
  obtain ⟨hy0, hy1⟩ := divmod_split y rows hrows
  generalize y / rows = i at *
  have hNpos : 0 < ceilDivU64 h rows := by omega
  refine ⟨stripSegment st img h rows (ceilDivU64 h rows) i,
    List.mem_map.mpr ⟨i, List.mem_range.mpr hiN, rfl⟩, ?_⟩
  simp only [stripSegment, Nat.mod_eq_of_lt hiN, hNpos, if_true]
  have hyr : i * rows < 4294967296 := by omega
  rw [u32_toNat_of_lt _ hyr, hwI]
  refine ⟨by simp, by simp; omega, hy0, ?_⟩
  by_cases hge : i * rows ≥ h
  · omega
  · rw [if_neg hge]
    by_cases hlt : h - i * rows < rows
    · rw [if_pos hlt, u32_toNat_of_lt _ (by omega)]; omega
    · rw [if_neg hlt, u32_toNat_of_lt _ (by omega)]; omega

theorem tileSegments_cover (st : ParsedIFD) (img : ImageInfo) (w h tw tl : Nat)
    (htw : 0 < tw) (htl : 0 < tl) (htw2 : tw < 4294967296) (htl2 : tl < 4294967296)
    (hw2 : w < 4294967296) (hh2 : h < 4294967296) :
    Covers ((List.range (ceilDivU64 w tw * ceilDivU64 h tl)).map
      (tileSegment st img w h tw tl (ceilDivU64 w tw) (ceilDivU64 w tw * ceilDivU64 h tl))) w h := by
  intro x y hx hy
  have hcol : x / tw < ceilDivU64 w tw :=
    (Nat.div_lt_iff_lt_mul htw).mpr (by have := ceilDiv_spec w tw htw; omega)
  have hrow : y / tl < ceilDivU64 h tl :=
    (Nat.div_lt_iff_lt_mul htl).mpr (by have := ceilDiv_spec h tl htl; omega)
  obtain ⟨hx0, hx1⟩ := divmod_split x tw htw
  obtain ⟨hy0, hy1⟩ := divmod_split y tl htl
  generalize ceilDivU64 w tw = A at *
  generalize ceilDivU64 h tl = D at *
  generalize x / tw = col at *
  generalize y / tl = row at *
  have hA : 0 < A := by omega
  generalize hiDef : row * A + col = i
  have hi : i < A * D := by
    have := Nat.mul_le_mul_right A (show row + 1 ≤ D by omega)
    rw [Nat.succ_mul, Nat.mul_comm D A] at this; omega
  have hloc : i % (A * D) = i := Nat.mod_eq_of_lt hi
  have hc : i % A = col := by
    rw [← hiDef]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcol]
  have hr : i / A = row := by
    rw [← hiDef]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hcol]; simp
  refine ⟨tileSegment st img w h tw tl A (A * D) i,
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
  simp only [tileSegment, show 0 < A * D by omega, hA, if_true, hloc, hc, hr]
  simp only [u32_toNat_of_lt (col * tw) (by omega), u32_toNat_of_lt (row * tl) (by omega),
    u32_toNat_of_lt tw htw2, u32_toNat_of_lt tl htl2]
  omega

end Dng
