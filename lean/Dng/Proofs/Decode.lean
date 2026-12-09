import Dng.Decode
import Dng.Geometry
import Dng.Proofs.Segments
import Dng.Proofs.Unpack

/-!
# Whole-image decode pipeline properties

Machine-checked bounds and size invariants for `segmentInput`,
`decodeBlockStored`, and `decodeImage`:
* `segmentInput` returns `need` bytes and proves `seg.offset + need ≤ doc.data.size`,
* `decodeBlockStored` produces `bw * bh * spp * outBytesFor bps` bytes,
* `decodeImage` produces `width * height * samplesPerPixel * outBytesFor bps` bytes.
-/

namespace Dng

theorem segmentInput_size {doc : Document} {seg : Segment} {need : Nat} {raw : ByteArray}
    (h : segmentInput doc seg need = .ok raw) :
    raw.size = need ∧ seg.offset.toNat + need ≤ doc.data.size := by
  unfold segmentInput at h
  dsimp only at h
  split at h
  · simp [decodeFail, throw] at h
  · rename_i hguard
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨?_, by omega⟩
    simp [Nat.min_eq_left (by omega : seg.offset.toNat + need ≤ doc.data.size),
          Nat.add_sub_cancel_left]

private theorem except_bind_ok {α β : Type} {x : Except Error α} {f : α → Except Error β}
    {r : β} (h : (x >>= f) = .ok r) :
    ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

/-- Specification-level predictor dispatch (the success path of
`decodeBlockStored`'s tail). -/
def applyPredictor (img : ImageInfo) (block : Array UInt8) (bw bh spp : Nat) :
    Array UInt8 :=
  let bytes := outBytesFor img.bitsPerSample.toNat
  if img.predictor == 2 then unpredictH block bw bh spp bytes
  else if img.predictor == 3 then unpredictFP block bw bh spp bytes
  else block

/-- The tail of `decodeBlockStored` computes exactly the predictor applied to
the unpacked block. -/
theorem decodeBlockStored_tail_value (doc : Document) (img : ImageInfo)
    (bw bh spp need : Nat) (src : ByteArray) (blk : Array UInt8)
    (h : (if (src.size != need) = true then decodeFail .decode "decompressed size mismatch"
      else if (img.predictor == 2) = true then
        if (img.sampleFormat == 3) = true then decodeFail .unsupported "predictor 2 invalid for float samples"
        else pure (unpredictH (unpackBlock src bw bh spp img.bitsPerSample.toNat doc.bigEndian false) bw bh spp (outBytesFor img.bitsPerSample.toNat))
      else if (img.predictor == 3) = true then
        if (img.sampleFormat != 3) = true then decodeFail .unsupported "predictor 3 requires float samples"
        else pure (unpredictFP (unpackBlock src bw bh spp img.bitsPerSample.toNat doc.bigEndian false) bw bh spp (outBytesFor img.bitsPerSample.toNat))
      else pure (unpackBlock src bw bh spp img.bitsPerSample.toNat doc.bigEndian false)) = .ok blk)
    (h2 : (img.predictor == 2) = true → img.sampleFormat ≠ 3)
    (h3 : (img.predictor == 3) = true → (img.sampleFormat == 3) = true) :
    blk = applyPredictor img
      (unpackBlock src bw bh spp img.bitsPerSample.toNat doc.bigEndian false) bw bh spp := by
  split at h
  · simp [decodeFail, throw] at h
  · rename_i hne
    unfold applyPredictor
    split at h
    · rename_i hp2
      split at h
      · rename_i hsf
        exact absurd (beq_iff_eq.mp hsf) (h2 hp2)
      · rename_i hsf
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [if_pos hp2]
    · rename_i hp2
      split at h
      · rename_i hp3
        split at h
        · rename_i hsf
          exact absurd (beq_iff_eq.mp (h3 hp3)) (bne_iff_ne.mp hsf)
        · rename_i hsf
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          rw [if_neg hp2, if_pos hp3]
      · rename_i hp3
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [if_neg hp2, if_neg hp3]


private theorem decodeBlockStored_tail (doc : Document) (img : ImageInfo)
    (bw bh spp need : Nat) (src : ByteArray) (blk : Array UInt8)
    (h : (if (src.size != need) = true then decodeFail .decode "decompressed size mismatch"
      else if (img.predictor == 2) = true then
        if (img.sampleFormat == 3) = true then decodeFail .unsupported "predictor 2 invalid for float samples"
        else pure (unpredictH (unpackBlock src bw bh spp img.bitsPerSample.toNat doc.bigEndian false) bw bh spp (outBytesFor img.bitsPerSample.toNat))
      else if (img.predictor == 3) = true then
        if (img.sampleFormat != 3) = true then decodeFail .unsupported "predictor 3 requires float samples"
        else pure (unpredictFP (unpackBlock src bw bh spp img.bitsPerSample.toNat doc.bigEndian false) bw bh spp (outBytesFor img.bitsPerSample.toNat))
      else pure (unpackBlock src bw bh spp img.bitsPerSample.toNat doc.bigEndian false)) = .ok blk) :
    blk.size = bw * bh * spp * outBytesFor img.bitsPerSample.toNat := by
  split at h
  · simp [decodeFail, throw] at h
  · split at h
    · split at h
      · simp [decodeFail, throw] at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        rw [unpredictH_size, unpackBlock_size]
    · split at h
      · split at h
        · simp [decodeFail, throw] at h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          rw [unpredictFP_size, unpackBlock_size]
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact unpackBlock_size _ _ _ _ _ _ _

theorem decodeBlockStored_size {doc : Document} {img : ImageInfo} {seg : Segment}
    {bw bh spp : Nat} {blk : Array UInt8}
    (h : decodeBlockStored doc img seg bw bh spp = .ok blk) :
    blk.size = bw * bh * spp * outBytesFor img.bitsPerSample.toNat := by
  unfold decodeBlockStored at h
  simp only [bind, pure, Except.bind, decodeFail] at h
  split at h <;> try split at h <;> try split at h <;> try split at h <;>
    try split at h <;> try split at h <;> try split at h <;> try split at h <;>
    try split at h <;> try split at h <;> try split at h <;> try split at h <;>
    all_goals (try (simp_all [unpackBlock_size, unpredictH_size, unpredictFP_size, Except.ok.injEq, reduceCtorEq, Except.pure, pure]))
  all_goals (try contradiction)
  all_goals (try (simp only [Except.pure, Except.ok.injEq] at h; subst h; simp [unpredictH_size, unpredictFP_size, unpackBlock_size]))

/-- Generic invariant for an `Except` fold whose steps own pairwise-disjoint
index sets: bytes owned by a step are set to that step's value, everything
else is preserved. -/
theorem foldlMError_tracks {α : Type} (f : Array UInt8 → α → Except Error (Array UInt8))
    (Owns : α → Nat → Prop) (Val : α → Nat → UInt8) (N : Nat)
    (hstepsz : ∀ acc x out, f acc x = .ok out → out.size = acc.size) :
    ∀ (l : List α)
      (hnodup : l.Nodup)
      (hdisj : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ i, Owns x i → ¬ Owns y i)
      (hstep : ∀ acc x out, acc.size = N → f acc x = .ok out → ∀ i, Owns x i → out[i]! = Val x i)
      (hkeep : ∀ acc x out, acc.size = N → f acc x = .ok out → ∀ i, ¬ Owns x i → out[i]! = acc[i]!)
      (acc out : Array UInt8), acc.size = N → foldlMError f l acc = .ok out →
      (∀ x ∈ l, ∀ i, Owns x i → out[i]! = Val x i) ∧
      (∀ i, (∀ x ∈ l, ¬ Owns x i) → out[i]! = acc[i]!) ∧
      out.size = N := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ _ acc out hacc h
    simp only [foldlMError, Except.ok.injEq] at h
    subst h
    exact ⟨fun x hx => absurd hx (by simp), fun i _ => rfl, hacc⟩
  | cons x0 xs ih =>
    intro hnodup hdisj hstep hkeep acc out hacc h
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnot, hnod⟩ := hnodup
    simp only [foldlMError, bind, Except.bind] at h
    obtain ⟨mid, hmid, hrest⟩ := except_bind_ok h
    have hmidN : mid.size = N := by rw [hstepsz _ _ _ hmid]; exact hacc
    obtain ⟨hval, hout, hsize⟩ := ih hnod
      (fun x hx y hy => hdisj x (by simp [hx]) y (by simp [hy]))
      hstep hkeep mid out hmidN hrest
    refine ⟨?_, ?_, hsize⟩
    · intro x hx i hi
      rcases List.mem_cons.mp hx with heq | hx
      · have hi0 : Owns x0 i := heq ▸ hi
        rw [hout i (fun x hx => hdisj x0 (by simp) x (by simp [hx])
          (fun hh => hnot (hh.symm ▸ hx)) i hi0), show Val x i = Val x0 i by rw [heq]]
        exact hstep acc x0 mid hacc hmid i hi0
      · exact hval x hx i hi
    · intro i hi
      rw [hout i (fun x hx => hi x (by simp [hx]))]
      exact hkeep acc x0 mid hacc hmid i (fun h0 => hi x0 (by simp) h0)

private theorem foldlMError_size {α : Type} (f : Array UInt8 → α → Except Error (Array UInt8))
    (hf : ∀ acc x out, f acc x = .ok out → out.size = acc.size) :
    ∀ (l : List α) (acc out : Array UInt8),
      foldlMError f l acc = .ok out → out.size = acc.size := by
  intro l
  induction l with
  | nil =>
    intro acc out h
    simp only [foldlMError, Except.ok.injEq] at h
    subst h
    rfl
  | cons x xs ih =>
    intro acc out h
    simp only [foldlMError, bind, Except.bind] at h
    obtain ⟨b, hb, hrest⟩ := except_bind_ok h
    rw [ih b out hrest, hf acc x b hb]

private theorem foldl_preserves_size {α : Type} (l : List α)
    (f : Array UInt8 → α → Array UInt8)
    (hf : ∀ a x, (f a x).size = a.size) (init : Array UInt8) :
    (l.foldl f init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (f init x), hf init x]

/-- Destination sample offset of the `(dy, dx, c)` block of a segment. -/
def dstSample (seg : Segment) (planeSel : Nat → Nat) (w spp : Nat) (dy dx c : Nat) : Nat :=
  (((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + planeSel c)

/-- Source offset of the `(dy, dx, c)` block. -/
def srcOff (bw effSpp ob : Nat) (dy dx c : Nat) : Nat :=
  ((dy * bw + dx) * effSpp + c) * ob

theorem dstSample_lt (seg : Segment) (planeSel : Nat → Nat) {w spp dy dx c : Nat}
    (hx : seg.x.toNat + dx < w) (hy : seg.y.toNat + dy < h) (hsel : planeSel c < spp) :
    dstSample seg planeSel w spp dy dx c < w * h * spp := by
  unfold dstSample
  have h1 : seg.y.toNat + dy < h := hy
  have h2 : seg.x.toNat + dx < w := hx
  have h3 : (seg.y.toNat + dy) * w + (seg.x.toNat + dx) < h * w := by
    have hm := Nat.mul_le_mul_right w (show seg.y.toNat + dy + 1 ≤ h by omega)
    rw [Nat.succ_mul] at hm
    omega
  have h4 : ((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + planeSel c < h * w * spp := by
    have hm := Nat.mul_le_mul_right spp (show (seg.y.toNat + dy) * w + (seg.x.toNat + dx) + 1 ≤ h * w by omega)
    rw [Nat.succ_mul] at hm
    omega
  have h5 : w * h * spp = h * w * spp := by rw [Nat.mul_comm w h]
  omega

theorem dstSample_inj (seg : Segment) (planeSel : Nat → Nat) {w spp effSpp : Nat}
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c')
    {dy dy' dx dx' c c' : Nat}
    (hc : c < effSpp) (hc' : c' < effSpp)
    (h : dstSample seg planeSel w spp dy dx c = dstSample seg planeSel w spp dy' dx' c') :
    c = c' := by
  unfold dstSample at h
  have h1 : planeSel c = planeSel c' := by
    have h4 : ((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + planeSel c =
        ((seg.y.toNat + dy') * w + (seg.x.toNat + dx')) * spp + planeSel c' := h
    have h5 : (((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + planeSel c) % spp =
        (((seg.y.toNat + dy') * w + (seg.x.toNat + dx')) * spp + planeSel c') % spp := by rw [h4]
    rw [mul_add_mod', mul_add_mod', Nat.mod_eq_of_lt (hsel c hc),
      Nat.mod_eq_of_lt (hsel c' hc')] at h5
    exact h5
  exact hseli c c' hc hc' h1

end Dng

namespace Dng

/-- Two equal-length byte windows at distinct starts are disjoint. -/
theorem range_disjoint {a b ob x : Nat} (h : a ≠ b) (hx : x < ob) :
    a * ob + x < b * ob ∨ b * ob + ob ≤ a * ob + x := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · left
    have hm := Nat.mul_le_mul_right ob (show a + 1 ≤ b by omega)
    rw [Nat.succ_mul] at hm
    omega
  · right
    have hm := Nat.mul_le_mul_right ob (show b + 1 ≤ a by omega)
    rw [Nat.succ_mul] at hm
    omega


theorem copyBlockBytes_size (out block : Array UInt8) (dstOff srcOff ob : Nat) :
    (copyBlockBytes out block dstOff srcOff ob).size = out.size := by
  unfold copyBlockBytes
  apply foldl_preserves_size
  intro a b
  simp [Array.size_set!]

/-- A successful block decode has exactly the expected byte size. -/
theorem decodeBlock_size {doc : Document} {img : ImageInfo} {seg : Segment}
    {bw bh effSpp : Nat} {blk : Array UInt8}
    (h : decodeBlock doc img seg bw bh effSpp = .ok blk) :
    blk.size = bw * bh * effSpp * outBytesFor img.bitsPerSample.toNat := by
  unfold decodeBlock at h
  simp only [bind, pure, Except.bind, decodeFail] at h
  split at h <;> try split at h <;> try split at h <;> try split at h <;> try split at h <;> try split at h <;> try split at h <;> try split at h
  all_goals (try (simp [decodeFail, throw] at h))
  all_goals
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    first
      | assumption
      | (rename_i hne
         simpa [bne_iff_ne, ne_eq] using hne)


/-- Uncompressed `decodeBlockStored`: on success the result is the TIFF
predictor applied to the unpacked segment bytes. -/
theorem decodeBlockStored_none {doc : Document} {img : ImageInfo} {seg : Segment}
    {bw bh spp : Nat} {blk : Array UInt8}
    (h : decodeBlockStored doc img seg bw bh spp = .ok blk)
    (hcomp : img.compression = 1)
    (h2 : (img.predictor == 2) = true → img.sampleFormat ≠ 3)
    (h3 : (img.predictor == 3) = true → (img.sampleFormat == 3) = true)
    (hbounds : seg.offset.toNat + (if img.bitsPerSample.toNat == 8 ||
        img.bitsPerSample.toNat == 16 || img.bitsPerSample.toNat == 32 then
          bw * spp * (img.bitsPerSample.toNat / 8) * bh
        else packedRowBytes bw spp img.bitsPerSample.toNat * bh) ≤ doc.data.size) :
    blk = applyPredictor img
      (unpackBlock (doc.data.extract seg.offset.toNat (seg.offset.toNat + (if
          img.bitsPerSample.toNat == 8 || img.bitsPerSample.toNat == 16 ||
          img.bitsPerSample.toNat == 32 then bw * spp * (img.bitsPerSample.toNat / 8) * bh
          else packedRowBytes bw spp img.bitsPerSample.toNat * bh)))
        bw bh spp img.bitsPerSample.toNat doc.bigEndian false) bw bh spp := by
  unfold decodeBlockStored at h
  rw [hcomp] at h
  simp only [bind, pure, Except.bind, decodeFail] at h
  by_cases hbc : seg.byteCount.toNat < (if img.bitsPerSample.toNat == 8 ||
      img.bitsPerSample.toNat == 16 || img.bitsPerSample.toNat == 32 then
        bw * spp * (img.bitsPerSample.toNat / 8) * bh
      else packedRowBytes bw spp img.bitsPerSample.toNat * bh)
  · rw [if_pos hbc] at h
    cases h
  · rw [if_neg hbc] at h
    obtain ⟨src, hsrc, htail⟩ := except_bind_ok h
    unfold segmentInput at hsrc
    have hb1 : ¬ seg.offset.toNat > doc.data.size := by omega
    have hb2 : ¬ (if img.bitsPerSample.toNat == 8 || img.bitsPerSample.toNat == 16 ||
          img.bitsPerSample.toNat == 32 then bw * spp * (img.bitsPerSample.toNat / 8) * bh
          else packedRowBytes bw spp img.bitsPerSample.toNat * bh) >
        doc.data.size - seg.offset.toNat := by omega
    rw [if_neg (by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, not_or]
      exact ⟨hb1, hb2⟩)] at hsrc
    simp only [pure, Except.pure, Except.ok.injEq] at hsrc
    subst hsrc
    exact decodeBlockStored_tail_value doc img bw bh spp _ _ blk htail h2 h3


/-- `copyBlockBytes` copies exactly `ob` bytes from `srcOff` to `dstOff`
(inside the destination buffer) and leaves everything else alone. -/
theorem copyBlockBytes_get (out block : Array UInt8) (dstOff srcOff ob : Nat)
    (h : dstOff + ob ≤ out.size) :
    (∀ b < ob, (copyBlockBytes out block dstOff srcOff ob)[dstOff + b]! = block[srcOff + b]!) ∧
    (∀ i, (i < dstOff ∨ dstOff + ob ≤ i) →
      (copyBlockBytes out block dstOff srcOff ob)[i]! = out[i]!) := by
  unfold copyBlockBytes
  have hmain : ∀ B ≤ ob,
      (∀ b < B, ((List.range B).foldl
        (fun out b => out.set! (dstOff + b) block[srcOff + b]!) out)[dstOff + b]! =
          block[srcOff + b]!) ∧
      (∀ i, (i < dstOff ∨ dstOff + B ≤ i) →
        ((List.range B).foldl
          (fun out b => out.set! (dstOff + b) block[srcOff + b]!) out)[i]! = out[i]!) ∧
      ((List.range B).foldl
          (fun out b => out.set! (dstOff + b) block[srcOff + b]!) out).size = out.size := by
    intro B
    induction B with
    | zero =>
      intro _
      exact ⟨fun b hb => absurd hb (by omega), fun i _ => rfl, rfl⟩
    | succ B ih =>
      intro hB
      obtain ⟨hdone, honly, hsz⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      refine ⟨?_, ?_, ?_⟩
      · intro b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
        · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
          exact hdone b hb
        · rw [Array.getElem!_set!_self _ _ _ (by rw [hsz]; omega)]
      · intro i hi
        rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
        exact honly i (by omega)
      · rw [Array.size_set!]
        exact hsz
  exact ⟨(hmain ob (by omega)).1, (hmain ob (by omega)).2.1⟩


theorem dstSample_inj_dx (seg : Segment) (planeSel : Nat → Nat) {w spp effSpp : Nat}
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c')
    {dy dx dx' c c' : Nat} (hc : c < effSpp) (hc' : c' < effSpp)
    (h : dstSample seg planeSel w spp dy dx c = dstSample seg planeSel w spp dy dx' c') :
    dx = dx' := by
  unfold dstSample at h
  have h1 : planeSel c = planeSel c' := by
    have h5 : (((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + planeSel c) % spp =
        (((seg.y.toNat + dy) * w + (seg.x.toNat + dx')) * spp + planeSel c') % spp := by rw [h]
    rw [mul_add_mod', mul_add_mod', Nat.mod_eq_of_lt (hsel c hc),
      Nat.mod_eq_of_lt (hsel c' hc')] at h5
    exact h5
  have h2 : c = c' := hseli c c' hc hc' h1
  subst h2
  have hcancel : ((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp =
      ((seg.y.toNat + dy) * w + (seg.x.toNat + dx')) * spp := Nat.add_right_cancel h
  have hp : 0 < spp := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsel c hc)
  have h4 := Nat.mul_right_cancel hp hcancel
  omega

/-- One channel copy of a scatter block (identity when the block is clipped). -/
def scatterStep (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw spp effSpp ob w h dy dx c : Nat) : Array UInt8 :=
  if seg.x.toNat + dx < w ∧ seg.y.toNat + dy < h ∧
      ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size then
    copyBlockBytes out block (dstSample seg planeSel w spp dy dx c * ob)
      (((dy * bw + dx) * effSpp + c) * ob) ob
  else out

/-- The first `C` channel copies of a scatter block. -/
def scatterCFold (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw spp effSpp ob w h dy dx C : Nat) : Array UInt8 :=
  (List.range C).foldl
    (fun out c => scatterStep planeSel out block seg bw spp effSpp ob w h dy dx c) out

theorem scatterCFold_succ (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw spp effSpp ob w h dy dx C : Nat) :
    scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx (C + 1) =
      scatterStep planeSel (scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx C)
        block seg bw spp effSpp ob w h dy dx C := by
  simp [scatterCFold, List.range_succ, List.foldl_append]

/-- Channel-level scatter invariant: after `C` channel copies, each copied
channel sits at its destination range, and nothing else has moved. -/
theorem scatterC_spec (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw spp effSpp ob w h dy dx : Nat)
    (hout : w * h * spp * ob ≤ out.size)
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c') :
    ∀ C ≤ effSpp,
      (∀ c < C, seg.x.toNat + dx < w → seg.y.toNat + dy < h →
        ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size →
        ∀ b < ob,
          (scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx C)[
            dstSample seg planeSel w spp dy dx c * ob + b]! =
          block[((dy * bw + dx) * effSpp + c) * ob + b]!) ∧
      (∀ i, (∀ c < C, seg.x.toNat + dx < w → seg.y.toNat + dy < h →
          ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size →
          ∀ b < ob, i ≠ dstSample seg planeSel w spp dy dx c * ob + b) →
        (scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx C)[i]! = out[i]!) ∧
      (scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx C).size = out.size := by
  intro C
  induction C with
  | zero =>
    intro _
    exact ⟨fun c hc => absurd hc (by omega), fun i _ => rfl, rfl⟩
  | succ C ih =>
    intro hC
    obtain ⟨hdone, honly, hsz⟩ := ih (by omega)
    rw [scatterCFold_succ]
    by_cases hcond : seg.x.toNat + dx < w ∧ seg.y.toNat + dy < h ∧
        ((dy * bw + dx) * effSpp + C) * ob + ob ≤ block.size
    · rw [scatterStep, if_pos hcond]
      have hdst : dstSample seg planeSel w spp dy dx C * ob + ob ≤ out.size := by
        have hlt := dstSample_lt seg planeSel hcond.1 hcond.2.1 (hsel C (by omega))
        have hm := Nat.mul_le_mul_right ob
          (show dstSample seg planeSel w spp dy dx C + 1 ≤ w * h * spp by omega)
        rw [Nat.succ_mul] at hm
        omega
      obtain ⟨hnew, hnewout⟩ := copyBlockBytes_get (scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx C) block (dstSample seg planeSel w spp dy dx C * ob) (((dy * bw + dx) * effSpp + C) * ob) ob (by rw [hsz]; exact hdst)
      refine ⟨?_, ?_, ?_⟩
      · intro c hc hx hy hs b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
        · rw [hnewout _ (range_disjoint (by
            intro he
            have := dstSample_inj seg planeSel hsel hseli (by omega) (by omega) he
            omega) hb)]
          exact hdone c hc hx hy hs b hb
        · exact hnew b hb
      · intro i hi
        rw [hnewout i (by
          by_cases hin : dstSample seg planeSel w spp dy dx C * ob ≤ i ∧
              i < dstSample seg planeSel w spp dy dx C * ob + ob
          · right
            have hb : i - dstSample seg planeSel w spp dy dx C * ob < ob := by omega
            have := hi C (by omega) hcond.1 hcond.2.1 hcond.2.2 (i - dstSample seg planeSel w spp dy dx C * ob) hb
            omega
          · omega)]
        exact honly i (fun c hc hx hy hs b hb => hi c (by omega) hx hy hs b hb)
      · rw [copyBlockBytes_size]
        exact hsz
    · rw [scatterStep, if_neg hcond]
      refine ⟨?_, ?_, hsz⟩
      · intro c hc hx hy hs b hb
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | rfl
        · exact hdone c hc hx hy hs b hb
        · exact absurd ⟨hx, hy, hs⟩ hcond
      · intro i hi
        exact honly i (fun c hc hx hy hs b hb => hi c (by omega) hx hy hs b hb)


theorem dstSample_inj_dy (seg : Segment) (planeSel : Nat → Nat) {w spp effSpp : Nat}
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c')
    (hw : 0 < w)
    {dy dy' dx dx' c c' : Nat} (hc : c < effSpp) (hc' : c' < effSpp)
    (hx : seg.x.toNat + dx < w) (hx' : seg.x.toNat + dx' < w)
    (h : dstSample seg planeSel w spp dy dx c = dstSample seg planeSel w spp dy' dx' c') :
    dy = dy' := by
  unfold dstSample at h
  have h1 : planeSel c = planeSel c' := by
    have h5 : (((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp + planeSel c) % spp =
        (((seg.y.toNat + dy') * w + (seg.x.toNat + dx')) * spp + planeSel c') % spp := by rw [h]
    rw [mul_add_mod', mul_add_mod', Nat.mod_eq_of_lt (hsel c hc),
      Nat.mod_eq_of_lt (hsel c' hc')] at h5
    exact h5
  have h2 : c = c' := hseli c c' hc hc' h1
  subst h2
  have hmul : ((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) * spp =
      ((seg.y.toNat + dy') * w + (seg.x.toNat + dx')) * spp := by
    have := h
    omega
  have hp : 0 < spp := Nat.lt_of_le_of_lt (Nat.zero_le _) (hsel c hc)
  have h3 := Nat.mul_right_cancel hp hmul
  have h4 : (seg.y.toNat + dy) = ((seg.y.toNat + dy) * w + (seg.x.toNat + dx)) / w := by
    rw [mul_add_div' _ _ _ hw, Nat.div_eq_of_lt hx, Nat.add_zero]
  have h5 : (seg.y.toNat + dy') = ((seg.y.toNat + dy') * w + (seg.x.toNat + dx')) / w := by
    rw [mul_add_div' _ _ _ hw, Nat.div_eq_of_lt hx', Nat.add_zero]
  rw [h3] at h4
  omega


/-- Row-level scatter invariant: after `DX` column blocks of row `dy`, every
copied channel of every copied column sits at its destination range, and
nothing else has moved. -/
theorem scatterDX_spec (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw spp effSpp ob w h dy : Nat)
    (hout : w * h * spp * ob ≤ out.size)
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c') :
    ∀ DX ≤ bw,
      (∀ dx < DX, ∀ c < effSpp, seg.x.toNat + dx < w → seg.y.toNat + dy < h →
        ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size →
        ∀ b < ob,
          ((List.range DX).foldl (fun out dx =>
            scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out)[
            dstSample seg planeSel w spp dy dx c * ob + b]! =
          block[((dy * bw + dx) * effSpp + c) * ob + b]!) ∧
      (∀ i, (∀ dx < DX, ∀ c < effSpp, seg.x.toNat + dx < w → seg.y.toNat + dy < h →
          ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size →
          ∀ b < ob, i ≠ dstSample seg planeSel w spp dy dx c * ob + b) →
        ((List.range DX).foldl (fun out dx =>
            scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out)[i]! = out[i]!) ∧
      ((List.range DX).foldl (fun out dx =>
            scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out).size =
        out.size := by
  intro DX
  induction DX with
  | zero =>
    intro _
    exact ⟨fun dx hdx => absurd hdx (by omega), fun i _ => rfl, rfl⟩
  | succ DX ih =>
    intro hDX
    obtain ⟨hdone, honly, hsz⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hrow := scatterC_spec planeSel
      ((List.range DX).foldl (fun out dx =>
        scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out)
      block seg bw spp effSpp ob w h dy DX (by omega) hsel hseli effSpp (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro dx hdx c hc hx hy hs b hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hdx with hdx | rfl
      · have hne : dstSample seg planeSel w spp dy dx c ≠
            dstSample seg planeSel w spp dy DX c := by
          intro he
          have h1 := dstSample_inj_dx seg planeSel hsel hseli hc hc he
          omega
        have hne' : dstSample seg planeSel w spp dy dx c * ob + b <
              dstSample seg planeSel w spp dy DX c * ob ∨
            dstSample seg planeSel w spp dy DX c * ob + ob ≤
              dstSample seg planeSel w spp dy dx c * ob + b :=
          range_disjoint (by omega) hb
        have := hrow.2.1 _ (fun c'' hc'' _ _ _ b'' hb'' => by
          have hne2 := range_disjoint (by
            intro he
            have := dstSample_inj_dx (w := w) (spp := spp) (effSpp := effSpp) (dy := dy) (dx := dx) (dx' := DX) (c := c) (c' := c'') seg planeSel hsel hseli hc hc'' he
            omega) hb
          show dstSample seg planeSel w spp dy dx c * ob + b ≠ dstSample seg planeSel w spp dy DX c'' * ob + b''
          intro heq
          rcases hne2 with hlt | hge
          · rw [heq] at hlt
            exact absurd hlt (by omega)
          · rw [heq] at hge
            exact absurd hge (by omega))
        rw [this]
        exact hdone dx hdx c hc hx hy hs b hb
      · exact hrow.1 c hc hx hy hs b hb
    · intro i hi
      have hnew : ∀ c < effSpp, seg.x.toNat + DX < w → seg.y.toNat + dy < h →
          ((dy * bw + DX) * effSpp + c) * ob + ob ≤ block.size →
          ∀ b < ob, i ≠ dstSample seg planeSel w spp dy DX c * ob + b := by
        intro c hc hx hy hs b hb
        exact hi DX (by omega) c hc hx hy hs b hb
      rw [hrow.2.1 i hnew]
      exact honly i (fun dx hdx c hc hx hy hs b hb => hi dx (by omega) c hc hx hy hs b hb)
    · rw [hrow.2.2]
      exact hsz


/-- Row-level scatter invariant: after `DY` row blocks, every copied channel
of every copied column and row sits at its destination range, and nothing
else has moved. -/
theorem scatterDY_spec (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw spp effSpp ob w h : Nat)
    (hout : w * h * spp * ob ≤ out.size)
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c')
    (hw : 0 < w) :
    ∀ DY ≤ bh,
      (∀ dy < DY, ∀ dx < bw, ∀ c < effSpp, seg.x.toNat + dx < w → seg.y.toNat + dy < h →
        ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size →
        ∀ b < ob,
          ((List.range DY).foldl (fun out dy =>
            (List.range bw).foldl (fun out dx =>
              scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out) out)[
            dstSample seg planeSel w spp dy dx c * ob + b]! =
          block[((dy * bw + dx) * effSpp + c) * ob + b]!) ∧
      (∀ i, (∀ dy < DY, ∀ dx < bw, ∀ c < effSpp, seg.x.toNat + dx < w →
          seg.y.toNat + dy < h → ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size →
          ∀ b < ob, i ≠ dstSample seg planeSel w spp dy dx c * ob + b) →
        ((List.range DY).foldl (fun out dy =>
            (List.range bw).foldl (fun out dx =>
              scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out) out)[i]! = out[i]!) ∧
      ((List.range DY).foldl (fun out dy =>
            (List.range bw).foldl (fun out dx =>
              scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out) out).size =
        out.size := by
  intro DY
  induction DY with
  | zero =>
    intro _
    exact ⟨fun dy hdy => absurd hdy (by omega), fun i _ => rfl, rfl⟩
  | succ DY ih =>
    intro hDY
    obtain ⟨hdone, honly, hsz⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hrow := scatterDX_spec planeSel
      ((List.range DY).foldl (fun out dy =>
        (List.range bw).foldl (fun out dx =>
          scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out) out)
      block seg bw spp effSpp ob w h DY (by omega) hsel hseli bw (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro dy hdy dx hdx c hc hx hy hs b hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hdy with hdy | rfl
      · have := hrow.2.1 _ (fun dx'' hdx'' c'' hc'' hx'' hy'' hs'' b'' hb'' => by
          have hne2 := range_disjoint (by
            intro he
            have := dstSample_inj_dy (w := w) (spp := spp) (effSpp := effSpp)
              (dy := dy) (dy' := DY) (dx := dx) (dx' := dx'') (c := c) (c' := c'')
              seg planeSel hsel hseli hw hc hc'' hx hx'' he
            omega) hb
          show dstSample seg planeSel w spp dy dx c * ob + b ≠
            dstSample seg planeSel w spp DY dx'' c'' * ob + b''
          intro heq
          rcases hne2 with hlt | hge
          · rw [heq] at hlt
            omega
          · rw [heq] at hge
            omega)
        rw [this]
        exact hdone dy hdy dx hdx c hc hx hy hs b hb
      · exact hrow.1 dx hdx c hc hx hy hs b hb
    · intro i hi
      rw [hrow.2.1 i (fun dx'' hdx'' c'' hc'' hx'' hy'' hs'' b'' hb'' =>
        hi DY (by omega) dx'' hdx'' c'' hc'' hx'' hy'' hs'' b'' hb'')]
      exact honly i (fun dy hdy dx hdx c hc hx hy hs b hb =>
        hi dy (by omega) dx hdx c hc hx hy hs b hb)
    · rw [hrow.2.2]
      exact hsz


theorem List.foldl_id {α β : Type} (l : List α) (b : β) : l.foldl (fun b _ => b) b = b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; exact ih _

theorem List.foldl_congr {α β : Type} {f g : β → α → β} (h : ∀ b a, f b a = g b a) :
    ∀ (l : List α) (b : β), l.foldl f b = l.foldl g b
  | [], b => rfl
  | a :: l, b => by
    rw [List.foldl_cons, List.foldl_cons, h, foldl_congr h l]

/-- The model's per-column step equals the channel fold (the x/y guard is
hoisted outside the channel loop in the model, distributed inside here). -/
theorem scatterC_bridge (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw spp effSpp ob w h dy dx : Nat) :
    (let x := seg.x.toNat + dx
     let y := seg.y.toNat + dy
     if x < w && y < h then
       (List.range effSpp).foldl (fun out c =>
         let srcOff := ((dy * bw + dx) * effSpp + c) * ob
         if srcOff + ob <= block.size then
           let dstSample := (y * w + x) * spp + planeSel c
           copyBlockBytes out block (dstSample * ob) srcOff ob
         else out) out
     else out) =
    scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp := by
  dsimp only
  by_cases hA : seg.x.toNat + dx < w ∧ seg.y.toNat + dy < h
  · rw [if_pos (by
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true_eq.mpr hA.1, decide_eq_true_eq.mpr hA.2⟩)]
    unfold scatterCFold
    apply List.foldl_congr
    intro o c
    by_cases hB : ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size
    · rw [if_pos hB]
      unfold scatterStep
      rw [if_pos ⟨hA.1, hA.2, hB⟩]
      unfold dstSample
      rfl
    · rw [if_neg hB]
      unfold scatterStep
      rw [if_neg (by intro hc; exact hB hc.2.2)]
  · rw [if_neg (by
      intro hc
      rw [Bool.and_eq_true] at hc
      exact hA ⟨decide_eq_true_eq.mp hc.1, decide_eq_true_eq.mp hc.2⟩)]
    have hstep : ∀ (o : Array UInt8) (c : Nat),
        scatterStep planeSel o block seg bw spp effSpp ob w h dy dx c = o := by
      intro o c
      unfold scatterStep
      rw [if_neg (by intro hc; exact hA ⟨hc.1, hc.2.1⟩)]
    unfold scatterCFold
    have hfold : ∀ (l : List Nat) (o : Array UInt8),
        l.foldl (fun o c => scatterStep planeSel o block seg bw spp effSpp ob w h dy dx c) o = o := by
      intro l
      induction l with
      | nil => intro o; rfl
      | cons x xs ih =>
        intro o
        rw [List.foldl_cons, hstep o x]
        exact ih o
    exact (hfold (List.range effSpp) out).symm


theorem scatterBlockWith_get (planeSel : Nat → Nat) (out block : Array UInt8) (seg : Segment)
    (bw bh spp effSpp ob w h : Nat)
    (hout : w * h * spp * ob ≤ out.size)
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c')
    (hw : 0 < w) :
    (∀ dy < bh, ∀ dx < bw, ∀ c < effSpp, seg.x.toNat + dx < w → seg.y.toNat + dy < h →
      ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size →
      ∀ b < ob,
        (scatterBlockWith planeSel out block seg bw bh spp effSpp ob w h)[
          dstSample seg planeSel w spp dy dx c * ob + b]! =
        block[((dy * bw + dx) * effSpp + c) * ob + b]!) ∧
    (∀ i, (∀ dy < bh, ∀ dx < bw, ∀ c < effSpp, seg.x.toNat + dx < w → seg.y.toNat + dy < h →
        ((dy * bw + dx) * effSpp + c) * ob + ob ≤ block.size →
        ∀ b < ob, i ≠ dstSample seg planeSel w spp dy dx c * ob + b) →
      (scatterBlockWith planeSel out block seg bw bh spp effSpp ob w h)[i]! = out[i]!) := by
  have hmain := scatterDY_spec planeSel out block seg bw spp effSpp ob w h hout hsel hseli hw
    bh (Nat.le_refl bh)
  have hmodel : scatterBlockWith planeSel out block seg bw bh spp effSpp ob w h =
      (List.range bh).foldl (fun out dy => (List.range bw).foldl (fun out dx =>
        scatterCFold planeSel out block seg bw spp effSpp ob w h dy dx effSpp) out) out := by
    unfold scatterBlockWith
    apply List.foldl_congr
    intro o dy
    apply List.foldl_congr
    intro o2 dx
    exact scatterC_bridge planeSel o2 block seg bw spp effSpp ob w h dy dx
  rw [hmodel]
  exact ⟨hmain.1, hmain.2.1⟩


/-- Full destination injectivity: equal destination samples force the same
block coordinates. -/
theorem dstSample_inj_full (seg : Segment) (planeSel : Nat → Nat) {w spp effSpp : Nat}
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c')
    (hw : 0 < w) {dy dy' dx dx' c c' : Nat}
    (hc : c < effSpp) (hc' : c' < effSpp)
    (hx : seg.x.toNat + dx < w) (hx' : seg.x.toNat + dx' < w)
    (h : dstSample seg planeSel w spp dy dx c = dstSample seg planeSel w spp dy' dx' c') :
    dy = dy' ∧ dx = dx' ∧ c = c' := by
  have hc_eq : c = c' := dstSample_inj (w := w) (spp := spp) (effSpp := effSpp)
    seg planeSel hsel hseli hc hc' h
  subst hc_eq
  have hdy : dy = dy' := dstSample_inj_dy (w := w) (spp := spp) (effSpp := effSpp)
    seg planeSel hsel hseli hw hc hc hx hx' h
  subst hdy
  have hdx : dx = dx' := dstSample_inj_dx (w := w) (spp := spp) (effSpp := effSpp)
    seg planeSel hsel hseli hc hc h
  exact ⟨rfl, hdx, rfl⟩

/-- Two destination bytes of the same segment that coincide have the same
source byte (the destination map is injective). -/
theorem segSrc_eq {bw spp effSpp ob w : Nat} {seg : Segment} {planeSel : Nat → Nat}
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c')
    (hw : 0 < w) (hob : 0 < ob)
    {dy1 dx1 c1 b1 dy2 dx2 c2 b2 : Nat}
    (hc1 : c1 < effSpp) (hc2 : c2 < effSpp)
    (hx1 : seg.x.toNat + dx1 < w) (hx2 : seg.x.toNat + dx2 < w)
    (hb1 : b1 < ob) (hb2 : b2 < ob)
    (h : dstSample seg planeSel w spp dy1 dx1 c1 * ob + b1 =
        dstSample seg planeSel w spp dy2 dx2 c2 * ob + b2) :
    ((dy1 * bw + dx1) * effSpp + c1) * ob + b1 =
      ((dy2 * bw + dx2) * effSpp + c2) * ob + b2 := by
  have hb : b1 = b2 := by
    have h1 : b1 = (dstSample seg planeSel w spp dy1 dx1 c1 * ob + b1) % ob := by
      rw [mul_add_mod', Nat.mod_eq_of_lt hb1]
    have h2 : b2 = (dstSample seg planeSel w spp dy2 dx2 c2 * ob + b2) % ob := by
      rw [mul_add_mod', Nat.mod_eq_of_lt hb2]
    rw [h] at h1
    omega
  have hd : dstSample seg planeSel w spp dy1 dx1 c1 =
      dstSample seg planeSel w spp dy2 dx2 c2 := by
    have h3 : (ob * dstSample seg planeSel w spp dy1 dx1 c1 + b1) / ob =
        (ob * dstSample seg planeSel w spp dy2 dx2 c2 + b2) / ob := by
      rw [Nat.mul_comm ob, Nat.mul_comm ob, h]
    rw [Nat.mul_add_div hob, Nat.mul_add_div hob, Nat.div_eq_of_lt hb1,
      Nat.div_eq_of_lt hb2, Nat.add_zero, Nat.add_zero] at h3
    exact h3
  obtain ⟨hdy, hdx, hc⟩ := dstSample_inj_full seg planeSel hsel hseli hw hc1 hc2 hx1 hx2 hd
  subst hdy
  subst hdx
  subst hc
  rw [hb]


/-- A destination byte covered by a scatter block of one segment. -/
structure SegOwns (seg : Segment) (planeSel : Nat → Nat) (w h spp effSpp ob : Nat)
    (i : Nat) where
  dy : Nat
  dx : Nat
  c : Nat
  b : Nat
  hdy : dy < seg.h.toNat
  hdx : dx < seg.w.toNat
  hc : c < effSpp
  hx : seg.x.toNat + dx < w
  hy : seg.y.toNat + dy < h
  hb : b < ob
  hidx : i = dstSample seg planeSel w spp dy dx c * ob + b

/-- The source block byte a destination witness points at. -/
def SegOwns.src {seg : Segment} {planeSel : Nat → Nat} {w h spp effSpp ob i : Nat}
    (o : SegOwns seg planeSel w h spp effSpp ob i) (bw : Nat) : Nat :=
  ((o.dy * bw + o.dx) * effSpp + o.c) * ob + o.b

/-- Any two witnesses for the same destination byte point at the same source
byte (the destination map is injective). -/
theorem SegOwns.src_eq {seg : Segment} {planeSel : Nat → Nat} {w h spp effSpp ob i bw : Nat}
    (hsel : ∀ c < effSpp, planeSel c < spp)
    (hseli : ∀ c c', c < effSpp → c' < effSpp → planeSel c = planeSel c' → c = c')
    (hw : 0 < w) (hob : 0 < ob)
    (o1 o2 : SegOwns seg planeSel w h spp effSpp ob i) :
    o1.src bw = o2.src bw := by
  have h : dstSample seg planeSel w spp o1.dy o1.dx o1.c * ob + o1.b =
      dstSample seg planeSel w spp o2.dy o2.dx o2.c * ob + o2.b := by
    rw [← o1.hidx, ← o2.hidx]
  exact segSrc_eq hsel hseli hw hob o1.hc o2.hc o1.hx o2.hx o1.hb o2.hb h


theorem scatterBlockWith_size (planeSel : Nat → Nat) (out block : Array UInt8)
    (seg : Segment) (bw bh spp effSpp ob w h : Nat) :
    (scatterBlockWith planeSel out block seg bw bh spp effSpp ob w h).size = out.size := by
  unfold scatterBlockWith
  apply foldl_preserves_size
  · intro a dy
    apply foldl_preserves_size
    · intro a2 dx
      dsimp only
      split
      · apply foldl_preserves_size
        · intro a3 c
          split
          · exact copyBlockBytes_size _ _ _ _ _
          · rfl
      · rfl

theorem scatterBlock_size (out block : Array UInt8) (seg : Segment)
    (bw bh spp effSpp ob w h : Nat) (planar : Bool) :
    (scatterBlock out block seg bw bh spp effSpp ob w h planar).size = out.size := by
  unfold scatterBlock
  split
  · exact scatterBlockWith_size _ _ _ _ _ _ _ _ _ _ _
  · exact scatterBlockWith_size _ _ _ _ _ _ _ _ _ _ _

/-- A successful segment decode is exactly the scatter of the decoded block
into the output buffer. -/
theorem decodeSegment_eq_scatter (doc : Document) (img : ImageInfo) (out : Array UInt8)
    (seg : Segment) (block : Array UInt8)
    (hnz : ¬ ((seg.w.toNat == 0 || seg.h.toNat == 0) = true))
    (hplane : ¬ seg.plane.toNat ≥ img.samplesPerPixel.toNat)
    (hb : decodeBlock doc img seg seg.w.toNat seg.h.toNat
      (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
        else img.samplesPerPixel.toNat) = .ok block) :
    decodeSegment doc img out seg =
      .ok (scatterBlock out block seg seg.w.toNat seg.h.toNat img.samplesPerPixel.toNat
        (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
          else img.samplesPerPixel.toNat)
        (outBytesFor img.bitsPerSample.toNat) img.width.toNat img.height.toNat
        (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1)) := by
  unfold decodeSegment
  rw [if_neg hnz, if_neg hplane]
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hb]


theorem decodeSegment_size (doc : Document) (img : ImageInfo) (out : Array UInt8)
    (seg : Segment) {res : Array UInt8}
    (h : decodeSegment doc img out seg = .ok res) :
    res.size = out.size := by
  unfold decodeSegment at h
  simp only [bind, pure, Except.bind, decodeFail] at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq] at h
    cases h
    rfl
  · split at h
    · simp [decodeFail] at h
    · split at h
      · simp [decodeFail] at h
      · cases h
        rw [scatterBlock_size]

/-- `decodeImage` always produces `width * height * samplesPerPixel * outBytesFor bps` bytes. -/
theorem decodeSegment_get (doc : Document) (img : ImageInfo) (out : Array UInt8)
    (seg : Segment) (block : Array UInt8) (res : Array UInt8)
    (hout : img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
      outBytesFor img.bitsPerSample.toNat ≤ out.size)
    (hwp : 0 < img.width.toNat)
    (hnz : ¬ ((seg.w.toNat == 0 || seg.h.toNat == 0) = true))
    (hplane : ¬ seg.plane.toNat ≥ img.samplesPerPixel.toNat)
    (hb : decodeBlock doc img seg seg.w.toNat seg.h.toNat
      (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
        else img.samplesPerPixel.toNat) = .ok block)
    (h : decodeSegment doc img out seg = .ok res) :
    ∀ dy < seg.h.toNat, ∀ dx < seg.w.toNat,
      ∀ c < (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
        else img.samplesPerPixel.toNat),
      seg.x.toNat + dx < img.width.toNat → seg.y.toNat + dy < img.height.toNat →
      ((dy * seg.w.toNat + dx) *
        (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
          else img.samplesPerPixel.toNat) + c) * outBytesFor img.bitsPerSample.toNat +
        outBytesFor img.bitsPerSample.toNat ≤ block.size →
      ∀ b < outBytesFor img.bitsPerSample.toNat,
        res[(((seg.y.toNat + dy) * img.width.toNat + (seg.x.toNat + dx)) *
            img.samplesPerPixel.toNat +
            (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then
              seg.plane.toNat else c)) * outBytesFor img.bitsPerSample.toNat + b]! =
          block[((dy * seg.w.toNat + dx) *
            (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
              else img.samplesPerPixel.toNat) + c) * outBytesFor img.bitsPerSample.toNat + b]! := by
  rw [decodeSegment_eq_scatter doc img out seg block hnz hplane hb] at h
  simp only [Except.ok.injEq] at h
  subst h
  intro dy hdy dx hdx c hc hx hy hs b hb'
  unfold scatterBlock
  split
  · rename_i hpl
    rw [if_pos hpl] at hc hs
    have hc0 : c = 0 := by omega
    subst hc0
    exact (scatterBlockWith_get (fun _ => seg.plane.toNat) out block seg
      seg.w.toNat seg.h.toNat img.samplesPerPixel.toNat 1
      (outBytesFor img.bitsPerSample.toNat) img.width.toNat img.height.toNat hout
      (fun c hc => by have h1 : c < 1 := hc; have := hplane; omega)
      (fun c c' hc hc' he => by
        have h1 : c < 1 := hc
        have h2 : c' < 1 := hc'
        omega)
      hwp).1 dy hdy dx hdx 0 (by omega) hx hy (by simpa using hs) b hb'
  · rename_i hpl
    rw [if_neg hpl] at hc hs
    exact (scatterBlockWith_get (fun c => c) out block seg
      seg.w.toNat seg.h.toNat img.samplesPerPixel.toNat img.samplesPerPixel.toNat
      (outBytesFor img.bitsPerSample.toNat) img.width.toNat img.height.toNat hout
      (fun c hc => hc)
      (fun c c' _ _ he => he)
      hwp).1 dy hdy dx hdx c hc hx hy (by simpa using hs) b hb'


/-- With the geometry guards passing, `decodeImage` is the segment fold over
the zero-filled output buffer. -/
theorem decodeImage_fold (doc : Document) (img : ImageInfo)
    (hgeom : ¬ ((img.width.toNat == 0 || img.height.toNat == 0 ||
      img.samplesPerPixel.toNat == 0 || img.samplesPerPixel.toNat > 16) = true))
    (hplanar : ¬ ((img.planarConfiguration != 1 && img.planarConfiguration != 2) = true))
    (hbps : ¬ ((img.bitsPerSample.toNat == 0 ||
      (img.bitsPerSample.toNat > 16 && img.bitsPerSample.toNat != 32)) = true))
    (hbig : ¬ (img.width.toNat * img.height.toNat > (1 <<< 30))) :
    decodeImage doc img =
      foldlMError (decodeSegment doc img) img.segments.toList
        (Array.replicate (img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
          outBytesFor img.bitsPerSample.toNat) 0) := by
  unfold decodeImage
  rw [if_neg hgeom, if_neg hplanar, if_neg hbps, if_neg hbig]

/-- A single-segment image decodes by applying `decodeSegment` to the
zero-filled buffer. -/
theorem decodeImage_single (doc : Document) (img : ImageInfo) (seg : Segment)
    (hseg : img.segments.toList = [seg])
    (hgeom : ¬ ((img.width.toNat == 0 || img.height.toNat == 0 ||
      img.samplesPerPixel.toNat == 0 || img.samplesPerPixel.toNat > 16) = true))
    (hplanar : ¬ ((img.planarConfiguration != 1 && img.planarConfiguration != 2) = true))
    (hbps : ¬ ((img.bitsPerSample.toNat == 0 ||
      (img.bitsPerSample.toNat > 16 && img.bitsPerSample.toNat != 32)) = true))
    (hbig : ¬ (img.width.toNat * img.height.toNat > (1 <<< 30))) :
    decodeImage doc img =
      decodeSegment doc img
        (Array.replicate (img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
          outBytesFor img.bitsPerSample.toNat) 0) seg := by
  rw [decodeImage_fold doc img hgeom hplanar hbps hbig, hseg]
  simp only [foldlMError]
  cases decodeSegment doc img
    (Array.replicate (img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
      outBytesFor img.bitsPerSample.toNat) 0) seg <;> rfl


/-- End-to-end pixel value for a single-segment image: the decoded image byte
at a covered destination equals the decoded block byte. -/
theorem decodeImage_single_get (doc : Document) (img : ImageInfo) (seg : Segment)
    (block final : Array UInt8) (hseg : img.segments.toList = [seg])
    (hgeom : ¬ ((img.width.toNat == 0 || img.height.toNat == 0 ||
      img.samplesPerPixel.toNat == 0 || img.samplesPerPixel.toNat > 16) = true))
    (hplanar : ¬ ((img.planarConfiguration != 1 && img.planarConfiguration != 2) = true))
    (hbps : ¬ ((img.bitsPerSample.toNat == 0 ||
      (img.bitsPerSample.toNat > 16 && img.bitsPerSample.toNat != 32)) = true))
    (hbig : ¬ (img.width.toNat * img.height.toNat > (1 <<< 30)))
    (hwp : 0 < img.width.toNat)
    (hnz : ¬ ((seg.w.toNat == 0 || seg.h.toNat == 0) = true))
    (hplane : ¬ seg.plane.toNat ≥ img.samplesPerPixel.toNat)
    (hb : decodeBlock doc img seg seg.w.toNat seg.h.toNat
      (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
        else img.samplesPerPixel.toNat) = .ok block)
    (h : decodeImage doc img = .ok final) :
    ∀ dy < seg.h.toNat, ∀ dx < seg.w.toNat,
      ∀ c < (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
        else img.samplesPerPixel.toNat),
      seg.x.toNat + dx < img.width.toNat → seg.y.toNat + dy < img.height.toNat →
      ((dy * seg.w.toNat + dx) *
        (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
          else img.samplesPerPixel.toNat) + c) * outBytesFor img.bitsPerSample.toNat +
        outBytesFor img.bitsPerSample.toNat ≤ block.size →
      ∀ b < outBytesFor img.bitsPerSample.toNat,
        final[(((seg.y.toNat + dy) * img.width.toNat + (seg.x.toNat + dx)) *
            img.samplesPerPixel.toNat +
            (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then
              seg.plane.toNat else c)) * outBytesFor img.bitsPerSample.toNat + b]! =
          block[((dy * seg.w.toNat + dx) *
            (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
              else img.samplesPerPixel.toNat) + c) * outBytesFor img.bitsPerSample.toNat + b]! := by
  rw [decodeImage_single doc img seg hseg hgeom hplanar hbps hbig] at h
  exact decodeSegment_get doc img _ seg block final (by simp)
    hwp hnz hplane hb h


/-- Effective samples per pixel used by the segment decoder. -/
def effSppF (img : ImageInfo) : Nat :=
  if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then 1
  else img.samplesPerPixel.toNat

/-- Sample selector used by the segment decoder. -/
def planeSelF (img : ImageInfo) (seg : Segment) : Nat → Nat :=
  if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then
    (fun _ => seg.plane.toNat)
  else fun c => c

theorem planeSelF_lt (img : ImageInfo) (seg : Segment) (hplane : seg.plane.toNat < img.samplesPerPixel.toNat) :
    ∀ c < effSppF img, planeSelF img seg c < img.samplesPerPixel.toNat := by
  intro c hc
  by_cases hp : img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1
  · rw [effSppF, if_pos hp] at hc
    rw [planeSelF, if_pos hp]
    exact hplane
  · rw [effSppF, if_neg hp] at hc
    rw [planeSelF, if_neg hp]
    exact hc

theorem planeSelF_inj (img : ImageInfo) (seg : Segment) :
    ∀ c c', c < effSppF img → c' < effSppF img →
      planeSelF img seg c = planeSelF img seg c' → c = c' := by
  intro c c' hc hc' he
  by_cases hp : img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1
  · rw [planeSelF, if_pos hp] at he
    rw [effSppF, if_pos hp] at hc hc'
    omega
  · rw [planeSelF, if_neg hp] at he
    exact he

theorem effSppF_pos (img : ImageInfo) (h : 0 < img.samplesPerPixel.toNat) : 0 < effSppF img := by
  unfold effSppF
  split <;> omega


/-- The segment fold step sets covered destination bytes to the decoded block
bytes. -/
theorem decodeSegment_step (doc : Document) (img : ImageInfo) (acc : Array UInt8)
    (seg : Segment) (out : Array UInt8) (blk : Array UInt8) (i : Nat)
    (hout : img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
      outBytesFor img.bitsPerSample.toNat ≤ acc.size)
    (hdec : decodeSegment doc img acc seg = .ok out)
    (hb : decodeBlock doc img seg seg.w.toNat seg.h.toNat (effSppF img) = .ok blk)
    (hplane : seg.plane.toNat < img.samplesPerPixel.toNat)
    (hwp : 0 < img.width.toNat)
    (hbsz : ∀ (o : SegOwns seg (planeSelF img seg) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i),
      ((o.dy * seg.w.toNat + o.dx) * effSppF img + o.c) * outBytesFor img.bitsPerSample.toNat +
        outBytesFor img.bitsPerSample.toNat ≤ blk.size)
    (o : SegOwns seg (planeSelF img seg) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) :
    out[i]! = blk[o.src seg.w.toNat]! := by
  have hnz : ¬ ((seg.w.toNat == 0 || seg.h.toNat == 0) = true) := by
    intro hc
    rw [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · have := o.hdx; rw [beq_iff_eq] at hc; omega
    · have := o.hdy; rw [beq_iff_eq] at hc; omega
  have hob : 0 < outBytesFor img.bitsPerSample.toNat := by
    unfold outBytesFor
    by_cases h1 : img.bitsPerSample.toNat ≤ 8
    · rw [if_pos h1]; omega
    · rw [if_neg h1]
      by_cases h2 : img.bitsPerSample.toNat ≤ 16
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega
  have hres := decodeSegment_get doc img acc seg blk out hout hwp hnz (by omega) hb hdec
    o.dy o.hdy o.dx o.hdx o.c o.hc o.hx o.hy (hbsz o) o.b o.hb
  obtain ⟨dy, dx, cc, bb, hdy, hdx, hcc, hx, hy, hbb, hidx⟩ := o
  have hp : planeSelF img seg cc =
      (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then
        seg.plane.toNat else cc) := by
    by_cases hh : img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1
    · simp [planeSelF, hh]
    · simp [planeSelF, hh]
  have hidx' : i = (((seg.y.toNat + dy) * img.width.toNat + (seg.x.toNat + dx)) *
        img.samplesPerPixel.toNat +
        (if img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1 then
          seg.plane.toNat else cc)) * outBytesFor img.bitsPerSample.toNat + bb := by
    rw [hidx]
    unfold dstSample
    rw [hp]
  exact hidx'.symm ▸ hres


/-- Bytes outside a segment's owned set are preserved by its decode. -/
theorem decodeSegment_keep (doc : Document) (img : ImageInfo) (acc : Array UInt8)
    (seg : Segment) (res : Array UInt8) (i : Nat)
    (hout : img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
      outBytesFor img.bitsPerSample.toNat ≤ acc.size)
    (hdec : decodeSegment doc img acc seg = .ok res)
    (hplane : seg.plane.toNat < img.samplesPerPixel.toNat)
    (hwp : 0 < img.width.toNat)
    (hnot : ∀ (o : SegOwns seg (planeSelF img seg) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i), False) :
    res[i]! = acc[i]! := by
  unfold decodeSegment at hdec
  simp only [bind, Except.bind, pure, Except.pure] at hdec
  split at hdec
  · simp only [Except.ok.injEq] at hdec
    subst hdec
    rfl
  · split at hdec
    · simp [decodeFail, throw] at hdec
    · obtain ⟨block, _hb, hres⟩ := except_bind_ok hdec
      simp only [pure, Except.pure, Except.ok.injEq] at hres
      subst hres
      unfold scatterBlock
      split
      · rename_i hpl
        have hsel_lt : ∀ c < 1, (fun _ => seg.plane.toNat) c < img.samplesPerPixel.toNat := by
          intro c hc
          exact hplane
        have hsel_inj : ∀ c c', c < 1 → c' < 1 →
            (fun _ => seg.plane.toNat) c = (fun _ => seg.plane.toNat) c' → c = c' := by
          intro c c' hc hc' _
          omega
        exact (scatterBlockWith_get (fun _ => seg.plane.toNat) acc block seg seg.w.toNat seg.h.toNat
          img.samplesPerPixel.toNat 1 (outBytesFor img.bitsPerSample.toNat)
          img.width.toNat img.height.toNat hout hsel_lt hsel_inj hwp).2 i
          (fun dy hdy dx hdx c hc hx hy hs b hb => by
            intro he
            have he' : i = dstSample seg (planeSelF img seg) img.width.toNat
                img.samplesPerPixel.toNat dy dx c * outBytesFor img.bitsPerSample.toNat + b := by
              simpa [planeSelF, hpl] using he
            exact hnot ⟨dy, dx, c, b, hdy, hdx, by rw [effSppF, if_pos hpl]; exact hc, hx, hy, hb, he'⟩)
      · rename_i hpl
        have hsel_lt : ∀ c < img.samplesPerPixel.toNat,
            (fun c => c) c < img.samplesPerPixel.toNat := fun c hc => hc
        have hsel_inj : ∀ c c', c < img.samplesPerPixel.toNat →
            c' < img.samplesPerPixel.toNat → (fun c => c) c = (fun c => c) c' → c = c' :=
          fun c c' _ _ he => he
        exact (scatterBlockWith_get (fun c => c) acc block seg seg.w.toNat seg.h.toNat
          img.samplesPerPixel.toNat img.samplesPerPixel.toNat
          (outBytesFor img.bitsPerSample.toNat)
          img.width.toNat img.height.toNat hout hsel_lt hsel_inj hwp).2 i
          (fun dy hdy dx hdx c hc hx hy hs b hb => by
            intro he
            have he' : i = dstSample seg (planeSelF img seg) img.width.toNat
                img.samplesPerPixel.toNat dy dx c * outBytesFor img.bitsPerSample.toNat + b := by
              simpa [planeSelF, hpl] using he
            exact hnot ⟨dy, dx, c, b, hdy, hdx, by rw [effSppF, if_neg hpl]; exact hc, hx, hy, hb, he'⟩)


/-- Multi-segment decodeImage pixel value: with pairwise-disjoint segment
destinations, every destination byte covered by a segment's scatter equals the
decoded block byte at the witness source. -/
theorem decodeImage_get (doc : Document) (img : ImageInfo) (final : Array UInt8)
    (blk : Segment → Array UInt8)
    (h : decodeImage doc img = .ok final)
    (hgeom : ¬ ((img.width.toNat == 0 || img.height.toNat == 0 ||
      img.samplesPerPixel.toNat == 0 || img.samplesPerPixel.toNat > 16) = true))
    (hplanar : ¬ ((img.planarConfiguration != 1 && img.planarConfiguration != 2) = true))
    (hbps : ¬ ((img.bitsPerSample.toNat == 0 ||
      (img.bitsPerSample.toNat > 16 && img.bitsPerSample.toNat != 32)) = true))
    (hbig : ¬ (img.width.toNat * img.height.toNat > (1 <<< 30)))
    (hwp : 0 < img.width.toNat)
    (hblk : ∀ s : Segment, decodeBlock doc img s s.w.toNat s.h.toNat (effSppF img) = .ok (blk s))
    (hplane : ∀ s : Segment, s.plane.toNat < img.samplesPerPixel.toNat)
    (hnodup : img.segments.toList.Nodup)
    (hdisj : ∀ s1 ∈ img.segments.toList, ∀ s2 ∈ img.segments.toList, s1 ≠ s2 → ∀ i,
      Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
      ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i)) :
    ∀ s ∈ img.segments.toList, ∀ dy dx c b, dy < s.h.toNat → dx < s.w.toNat →
      c < effSppF img → s.x.toNat + dx < img.width.toNat →
      s.y.toNat + dy < img.height.toNat → b < outBytesFor img.bitsPerSample.toNat →
      final[dstSample s (planeSelF img s) img.width.toNat img.samplesPerPixel.toNat dy dx c *
          outBytesFor img.bitsPerSample.toNat + b]! =
        (blk s)[((dy * s.w.toNat + dx) * effSppF img + c) *
          outBytesFor img.bitsPerSample.toNat + b]! := by
  have hfold := decodeImage_fold doc img hgeom hplanar hbps hbig
  rw [hfold] at h
  have hinit : (Array.replicate (img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
      outBytesFor img.bitsPerSample.toNat) (0 : UInt8)).size =
      img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
        outBytesFor img.bitsPerSample.toNat := by simp
  have hout : img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
      outBytesFor img.bitsPerSample.toNat ≤
      (Array.replicate (img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
        outBytesFor img.bitsPerSample.toNat) (0 : UInt8)).size := Nat.le_of_eq hinit.symm
  have hob : 0 < outBytesFor img.bitsPerSample.toNat := by
    unfold outBytesFor
    by_cases h1 : img.bitsPerSample.toNat ≤ 8
    · rw [if_pos h1]; omega
    · rw [if_neg h1]
      by_cases h2 : img.bitsPerSample.toNat ≤ 16
      · rw [if_pos h2]; omega
      · rw [if_neg h2]; omega
  classical
  have htracks := foldlMError_tracks (decodeSegment doc img)
    (fun s i => Nonempty (SegOwns s (planeSelF img s) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i))
    (fun s i => if h : Nonempty (SegOwns s (planeSelF img s) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i)
      then (blk s)[SegOwns.src (bw := s.w.toNat) (Classical.choice h)]! else 0)
    (img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
      outBytesFor img.bitsPerSample.toNat)
    (fun acc x out hx => decodeSegment_size doc img acc x hx)
    img.segments.toList hnodup hdisj
    (fun acc seg out hsz hdec i hi => by
      have hacc : img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
          outBytesFor img.bitsPerSample.toNat ≤ acc.size := by
        rw [hsz]
        omega
      rw [dif_pos hi]
      refine decodeSegment_step doc img acc seg out (blk seg) i hacc hdec (hblk seg) (hplane seg)
        hwp ?_ (Classical.choice hi)
      intro o
      have hdy := o.hdy
      have hdx := o.hdx
      have hc := o.hc
      have hx := o.hx
      have hy := o.hy
      have hbb := o.hb
      have hbs := decodeBlock_size (hblk seg)
      have hm3 : (o.dy * seg.w.toNat + o.dx) *
          effSppF img + o.c + 1 ≤
          seg.w.toNat * seg.h.toNat * effSppF img := by
        have h3 : o.dy * seg.w.toNat + o.dx <
            seg.w.toNat * seg.h.toNat := by
          have hm := Nat.mul_le_mul_right seg.w.toNat (show o.dy + 1 ≤ seg.h.toNat by omega)
          rw [Nat.succ_mul] at hm
          have hc2 : seg.h.toNat * seg.w.toNat = seg.w.toNat * seg.h.toNat := Nat.mul_comm _ _
          omega
        have hm4 := Nat.mul_le_mul_right (effSppF img) (show
          o.dy * seg.w.toNat + o.dx + 1 ≤
            seg.w.toNat * seg.h.toNat by omega)
        rw [Nat.succ_mul] at hm4
        omega
      rw [hbs]
      have hm5 := Nat.mul_le_mul_right (outBytesFor img.bitsPerSample.toNat) hm3
      rw [Nat.succ_mul] at hm5
      exact hm5)
    (fun acc seg out hsz hdec i hi => by
      have hacc : img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
          outBytesFor img.bitsPerSample.toNat ≤ acc.size := by
        rw [hsz]
        omega
      exact decodeSegment_keep doc img acc seg out i hacc hdec (hplane seg) hwp (fun o => hi ⟨o⟩))
    _ final hinit h
  · intro s hseg dy dx c b hdy hdx hc hx hy hb
    have h1 := htracks.1 s hseg _ ⟨⟨dy, dx, c, b, hdy, hdx, hc, hx, hy, hb, rfl⟩⟩
    rw [h1, dif_pos ⟨⟨dy, dx, c, b, hdy, hdx, hc, hx, hy, hb, rfl⟩⟩]
    rw [SegOwns.src_eq (planeSelF_lt img s (hplane s)) (planeSelF_inj img s) hwp hob
      (Classical.choice ⟨⟨dy, dx, c, b, hdy, hdx, hc, hx, hy, hb, rfl⟩⟩) ⟨dy, dx, c, b, hdy, hdx, hc, hx, hy, hb, rfl⟩]
    rfl


theorem decodeImage_size {doc : Document} {img : ImageInfo} {out : Array UInt8}
    (h : decodeImage doc img = .ok out) :
    out.size = img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat *
      outBytesFor img.bitsPerSample.toNat := by
  simp only [decodeImage, bind, pure, Except.bind, decodeFail] at h
  by_cases h1 : (img.width.toNat == 0 || img.height.toNat == 0 || img.samplesPerPixel.toNat == 0 || img.samplesPerPixel.toNat > 16) = true
  · rw [if_pos h1] at h
    simp [decodeFail] at h
  · rw [if_neg h1] at h
    by_cases h2 : (img.planarConfiguration != 1 && img.planarConfiguration != 2) = true
    · rw [if_pos h2] at h
      simp [decodeFail] at h
    · rw [if_neg h2] at h
      by_cases h3 : (img.bitsPerSample.toNat == 0 || (img.bitsPerSample.toNat > 16 && img.bitsPerSample.toNat != 32)) = true
      · rw [if_pos h3] at h
        simp [decodeFail] at h
      · rw [if_neg h3] at h
        by_cases h4 : img.width.toNat * img.height.toNat > 1 <<< 30
        · rw [if_pos h4] at h
          simp [decodeFail] at h
        · rw [if_neg h4] at h
          have hsz := foldlMError_size (decodeSegment doc img) ?_ img.segments.toList
            (Array.replicate (img.width.toNat * img.height.toNat * img.samplesPerPixel.toNat * outBytesFor img.bitsPerSample.toNat) 0)
            out h
          · simpa using hsz
          · intro acc seg res hseg
            exact decodeSegment_size doc img acc seg hseg

/-- Two destination samples that coincide share the selected sample and the
linear pixel coordinate (the sample index separates modulo `spp`). -/
theorem dstSample_core {s1 s2 : Segment} {sel1 sel2 : Nat → Nat}
    {w spp dy1 dx1 c1 dy2 dx2 c2 : Nat}
    (h1 : sel1 c1 < spp) (h2 : sel2 c2 < spp)
    (h : dstSample s1 sel1 w spp dy1 dx1 c1 = dstSample s2 sel2 w spp dy2 dx2 c2) :
    sel1 c1 = sel2 c2 ∧
      (s1.y.toNat + dy1) * w + (s1.x.toNat + dx1) =
        (s2.y.toNat + dy2) * w + (s2.x.toNat + dx2) := by
  unfold dstSample at h
  have hsel : sel1 c1 = sel2 c2 := by
    have h5 : (((s1.y.toNat + dy1) * w + (s1.x.toNat + dx1)) * spp + sel1 c1) % spp =
        (((s2.y.toNat + dy2) * w + (s2.x.toNat + dx2)) * spp + sel2 c2) % spp := by rw [h]
    rw [mul_add_mod', mul_add_mod', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h5
    exact h5
  refine ⟨hsel, ?_⟩
  have hp : 0 < spp := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
  have hm : ((s1.y.toNat + dy1) * w + (s1.x.toNat + dx1)) * spp =
      ((s2.y.toNat + dy2) * w + (s2.x.toNat + dx2)) * spp :=
    Nat.add_right_cancel (hsel ▸ h)
  exact Nat.mul_right_cancel hp hm


/-- Base-`w` coordinates are injective below `w`. -/
theorem pixel_coord_inj {w x1 x2 y1 y2 : Nat} (hw : 0 < w) (hx1 : x1 < w) (hx2 : x2 < w)
    (h : y1 * w + x1 = y2 * w + x2) : y1 = y2 ∧ x1 = x2 := by
  have e1 : y1 = (y1 * w + x1) / w := by
    rw [mul_add_div' _ _ _ hw, Nat.div_eq_of_lt hx1, Nat.add_zero]
  have e2 : y2 = (y2 * w + x2) / w := by
    rw [mul_add_div' _ _ _ hw, Nat.div_eq_of_lt hx2, Nat.add_zero]
  have hx : x1 = x2 := by
    have h1 : x1 = (y1 * w + x1) % w := by rw [mul_add_mod', Nat.mod_eq_of_lt hx1]
    have h2 : x2 = (y2 * w + x2) % w := by rw [mul_add_mod', Nat.mod_eq_of_lt hx2]
    rw [h] at h1
    omega
  have hy : y1 = y2 := by
    rw [e1, e2, h]
  exact ⟨hy, hx⟩

/-- Two destination samples that coincide share the selected sample and the
absolute cell coordinates. -/
theorem dstSample_same_cell {s1 s2 : Segment} {sel1 sel2 : Nat → Nat}
    {w spp dy1 dx1 c1 dy2 dx2 c2 : Nat}
    (hw : 0 < w) (h1 : sel1 c1 < spp) (h2 : sel2 c2 < spp)
    (hx1 : s1.x.toNat + dx1 < w) (hx2 : s2.x.toNat + dx2 < w)
    (h : dstSample s1 sel1 w spp dy1 dx1 c1 = dstSample s2 sel2 w spp dy2 dx2 c2) :
    sel1 c1 = sel2 c2 ∧ s1.x.toNat + dx1 = s2.x.toNat + dx2 ∧
      s1.y.toNat + dy1 = s2.y.toNat + dy2 := by
  obtain ⟨hsel, hcell⟩ := dstSample_core h1 h2 h
  obtain ⟨hy, hx⟩ := pixel_coord_inj hw hx1 hx2 hcell
  exact ⟨hsel, hx, hy⟩


/-- Grid locations are injective within a stride block: two locations whose
cells contain the same offset are equal. -/
theorem gridLoc_inj {stride loc1 loc2 d1 d2 : Nat} (hstride : 0 < stride)
    (h : loc1 * stride + d1 = loc2 * stride + d2) (hd1 : d1 < stride) (hd2 : d2 < stride) :
    loc1 = loc2 := by
  have e1 : loc1 = (loc1 * stride + d1) / stride := by
    rw [mul_add_div' _ _ _ hstride, Nat.div_eq_of_lt hd1, Nat.add_zero]
  have e2 : loc2 = (loc2 * stride + d2) / stride := by
    rw [mul_add_div' _ _ _ hstride, Nat.div_eq_of_lt hd2, Nat.add_zero]
  rw [e1, e2, h]


/-- A strip segment's index is determined by its plane and row:
`plane * stripsPerPlane + y / rows = i`. -/
theorem stripSegment_coords (st : ParsedIFD) (img : ImageInfo) (h rows strips i : Nat)
    (hrows : 0 < rows) (hstrips : 0 < strips)
    (hplane : i / strips < 2 ^ 16) (hy : (i % strips) * rows < 2 ^ 32) :
    (stripSegment st img h rows strips i).plane.toNat * strips +
        (stripSegment st img h rows strips i).y.toNat / rows = i := by
  unfold stripSegment
  dsimp only
  simp only [if_pos hstrips]
  rw [UInt16.toNat_ofNat', UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt hplane, Nat.mod_eq_of_lt hy,
    Nat.mul_comm (i % strips) rows, Nat.mul_div_cancel_left _ hrows]
  simpa [Nat.mul_comm] using Nat.div_add_mod i strips


theorem stripSegment_plane (st : ParsedIFD) (img : ImageInfo) (h rows strips i : Nat)
    (hstrips : 0 < strips) (hplane : i / strips < 2 ^ 16) :
    (stripSegment st img h rows strips i).plane.toNat = i / strips := by
  unfold stripSegment
  dsimp only
  rw [if_pos hstrips, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hplane]

theorem stripSegment_y (st : ParsedIFD) (img : ImageInfo) (h rows strips i : Nat)
    (hstrips : 0 < strips) (hy : (i % strips) * rows < 2 ^ 32) :
    (stripSegment st img h rows strips i).y.toNat = (i % strips) * rows := by
  unfold stripSegment
  dsimp only
  rw [if_pos hstrips, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hy]


theorem stripSegment_h_le (st : ParsedIFD) (img : ImageInfo) (h rows strips i : Nat)
    (hstrips : 0 < strips) (h32 : h < 2 ^ 32) (hrows32 : rows < 2 ^ 32) :
    (stripSegment st img h rows strips i).h.toNat ≤ rows := by
  unfold stripSegment
  dsimp only
  rw [if_pos hstrips]
  split
  · simp
  · split
    · rename_i hlt
      simp
      omega
    · simp
      omega

/-- Two destination witnesses on distinct strip segments cannot share a byte. -/
theorem stripSegment_overlap {st : ParsedIFD} {img : ImageInfo} {h rows strips i j dyi dyj : Nat}
    (hrows : 0 < rows) (hstrips : 0 < strips)
    (h32 : h < 2 ^ 32) (hrows32 : rows < 2 ^ 32)
    (hpi : i / strips < 2 ^ 16) (hpj : j / strips < 2 ^ 16)
    (hyi : (i % strips) * rows < 2 ^ 32) (hyj : (j % strips) * rows < 2 ^ 32)
    (hdyi : dyi < (stripSegment st img h rows strips i).h.toNat)
    (hdyj : dyj < (stripSegment st img h rows strips j).h.toNat)
    (hcell : (stripSegment st img h rows strips i).y.toNat + dyi =
      (stripSegment st img h rows strips j).y.toNat + dyj)
    (hplane : (stripSegment st img h rows strips i).plane.toNat =
      (stripSegment st img h rows strips j).plane.toNat) :
    i = j := by
  have hi := stripSegment_coords st img h rows strips i hrows hstrips hpi hyi
  have hj := stripSegment_coords st img h rows strips j hrows hstrips hpj hyj
  have hyl := stripSegment_y st img h rows strips i hstrips hyi
  have hyr := stripSegment_y st img h rows strips j hstrips hyj
  have hli : dyi < rows :=
    Nat.lt_of_lt_of_le hdyi (stripSegment_h_le st img h rows strips i hstrips h32 hrows32)
  have hlj : dyj < rows :=
    Nat.lt_of_lt_of_le hdyj (stripSegment_h_le st img h rows strips j hstrips h32 hrows32)
  have hloc : i % strips = j % strips := by
    rw [hyl, hyr] at hcell
    exact gridLoc_inj hrows hcell hli hlj
  have hloc' : (stripSegment st img h rows strips i).y.toNat / rows =
      (stripSegment st img h rows strips j).y.toNat / rows := by
    rw [hyl, hyr, Nat.mul_comm (i % strips) rows, Nat.mul_comm (j % strips) rows,
      Nat.mul_div_cancel_left _ hrows, Nat.mul_div_cancel_left _ hrows]
    exact hloc
  rw [← hi, ← hj, hplane, hloc']


theorem planeSelF_planar {img : ImageInfo} {seg : Segment} {c : Nat}
    (hp : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true) :
    planeSelF img seg c = seg.plane.toNat := by
  rw [planeSelF, if_pos hp]

theorem planeSelF_nonplanar {img : ImageInfo} {seg : Segment} {c : Nat}
    (hp : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = false) :
    planeSelF img seg c = c := by
  rw [planeSelF, if_neg (by simp [hp])]

/-- Distinct strip indices give distinct strip segments. -/
theorem stripSegment_eq_of_overlap {st : ParsedIFD} {img : ImageInfo} {h rows strips i j dyi dyj : Nat}
    (hrows : 0 < rows) (hstrips : 0 < strips)
    (h32 : h < 2 ^ 32) (hrows32 : rows < 2 ^ 32)
    (hpi : i / strips < 2 ^ 16) (hpj : j / strips < 2 ^ 16)
    (hyi : (i % strips) * rows < 2 ^ 32) (hyj : (j % strips) * rows < 2 ^ 32)
    (hdyi : dyi < (stripSegment st img h rows strips i).h.toNat)
    (hdyj : dyj < (stripSegment st img h rows strips j).h.toNat)
    (hcell : (stripSegment st img h rows strips i).y.toNat + dyi =
      (stripSegment st img h rows strips j).y.toNat + dyj)
    (hplane : (stripSegment st img h rows strips i).plane.toNat =
      (stripSegment st img h rows strips j).plane.toNat) :
    stripSegment st img h rows strips i = stripSegment st img h rows strips j := by
  rw [stripSegment_overlap hrows hstrips h32 hrows32 hpi hpj hyi hyj hdyi hdyj hcell hplane]


/-- Two destination witnesses on strip segments, one byte each, force the
same strip segment (given the layout cast bounds and the plane relation). -/
theorem strip_witness_eq (st : ParsedIFD) (img : ImageInfo) (h rows strips i j : Nat)
    (hrows : 0 < rows) (hstrips : 0 < strips)
    (h32 : h < 2 ^ 32) (hrows32 : rows < 2 ^ 32)
    (hpi : i / strips < 2 ^ 16) (hpj : j / strips < 2 ^ 16)
    (hyi : (i % strips) * rows < 2 ^ 32) (hyj : (j % strips) * rows < 2 ^ 32)
    (hpl : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      (i < strips ∧ j < strips))
    (hw : 0 < img.width.toNat)
    (hps1 : (stripSegment st img h rows strips i).plane.toNat < img.samplesPerPixel.toNat)
    (hps2 : (stripSegment st img h rows strips j).plane.toNat < img.samplesPerPixel.toNat)
    (k : Nat)
    (o1 : SegOwns (stripSegment st img h rows strips i)
      (planeSelF img (stripSegment st img h rows strips i)) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k)
    (o2 : SegOwns (stripSegment st img h rows strips j)
      (planeSelF img (stripSegment st img h rows strips j)) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k) :
    stripSegment st img h rows strips i = stripSegment st img h rows strips j := by
  have hdst : dstSample (stripSegment st img h rows strips i)
        (planeSelF img (stripSegment st img h rows strips i)) img.width.toNat
        img.samplesPerPixel.toNat o1.dy o1.dx o1.c =
      dstSample (stripSegment st img h rows strips j)
        (planeSelF img (stripSegment st img h rows strips j)) img.width.toNat
        img.samplesPerPixel.toNat o2.dy o2.dx o2.c := by
    have hob : 0 < outBytesFor img.bitsPerSample.toNat := by
      unfold outBytesFor
      by_cases h1 : img.bitsPerSample.toNat ≤ 8
      · rw [if_pos h1]; omega
      · rw [if_neg h1]
        by_cases h2 : img.bitsPerSample.toNat ≤ 16
        · rw [if_pos h2]; omega
        · rw [if_neg h2]; omega
    have h1 := o1.hidx.symm
    have h2 := o2.hidx.symm
    have hq := congrArg (fun n => n / outBytesFor img.bitsPerSample.toNat) (h1.trans h2.symm)
    rwa [mul_add_div' _ _ _ hob, Nat.div_eq_of_lt o1.hb, Nat.add_zero,
      mul_add_div' _ _ _ hob, Nat.div_eq_of_lt o2.hb, Nat.add_zero] at hq
  obtain ⟨hsel, hx, hy⟩ := dstSample_same_cell (w := img.width.toNat)
    (spp := img.samplesPerPixel.toNat) hw
    (planeSelF_lt img (stripSegment st img h rows strips i) hps1 o1.c o1.hc)
    (planeSelF_lt img (stripSegment st img h rows strips j) hps2 o2.c o2.hc) o1.hx o2.hx hdst
  have hplane : (stripSegment st img h rows strips i).plane.toNat =
      (stripSegment st img h rows strips j).plane.toNat := by
    rcases hpl with hpl | ⟨hi, hj⟩
    · rw [planeSelF_planar hpl, planeSelF_planar hpl] at hsel
      exact hsel
    · rw [stripSegment_plane st img h rows strips i hstrips hpi,
        stripSegment_plane st img h rows strips j hstrips hpj,
        Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]
  exact stripSegment_eq_of_overlap hrows hstrips h32 hrows32 hpi hpj hyi hyj o1.hdy o2.hdy hy hplane


/-- The checked push loop only ever adds the `f i` it was given. -/
theorem forIn_range_push_checked_mem {doc : Document} {ifdIndex : UInt32} {tag : UInt16}
    {n : Nat} (f : Nat → Segment) (init r : Array Segment)
    (h : forIn (List.range n) init (fun i segs => do
      let segs ← pushSegmentChecked doc ifdIndex tag segs (f i)
      pure (ForInStep.yield segs)) = .ok r)
    {s : Segment} (hs : s ∈ r) :
    (∃ i, s = f i) ∨ s ∈ init := by
  have hp := forIn_except_preserves (List.range n)
    (fun i segs => do
      let segs ← pushSegmentChecked doc ifdIndex tag segs (f i)
      pure (ForInStep.yield segs))
    (fun segs => ∀ s ∈ segs, (∃ i, s = f i) ∨ s ∈ init)
    (by
      intro i segs t hstep hP
      simp only [bind, Except.bind] at hstep
      obtain ⟨segs', hpush, hstep⟩ := except_bind_ok hstep
      cases hstep
      unfold pushSegmentChecked at hpush
      split at hpush
      · simp [throw] at hpush
      · simp only [pure, Except.pure, Except.ok.injEq] at hpush
        intro s hs
        rw [← hpush] at hs
        rw [Array.mem_push] at hs
        rcases hs with hs | rfl
        · exact hP s hs
        · exact Or.inl ⟨i, rfl⟩)
    (by
      intro i segs t hstep _
      simp only [bind, Except.bind] at hstep
      obtain ⟨segs', _hpush, hstep⟩ := except_bind_ok hstep
      injection hstep with h'
      exact nomatch h')
    init (fun s hs => Or.inr hs) r h
  exact hp s hs

theorem buildStripSegments_mem {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD}
    {img : ImageInfo} {h rows spp planar : Nat} {segs : Array Segment}
    (hd : buildStripSegments doc ifdIndex st img h rows spp planar.toUInt16 = .ok segs)
    {s : Segment} (hs : s ∈ segs) :
    ∃ i, s = stripSegment st img h rows (ceilDivU64 h rows) i := by
  unfold buildStripSegments at hd
  simp only [bind, Except.bind] at hd
  rcases forIn_range_push_checked_mem
    (fun i => stripSegment st img h rows (ceilDivU64 h rows) i) #[] segs hd hs with
    ⟨i, hi⟩ | hmem
  · exact ⟨i, hi⟩
  · exact absurd hmem (by simp)


/-- Two witnesses on distinct strip segments are contradictory. -/
theorem strip_hdisj {st : ParsedIFD} {img : ImageInfo} {h rows strips i1 i2 k : Nat}
    (hrows : 0 < rows) (hstrips : 0 < strips)
    (h32 : h < 2 ^ 32) (hrows32 : rows < 2 ^ 32)
    (hpi : i1 / strips < 2 ^ 16) (hpj : i2 / strips < 2 ^ 16)
    (hyi : (i1 % strips) * rows < 2 ^ 32) (hyj : (i2 % strips) * rows < 2 ^ 32)
    (hpl : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      (i1 < strips ∧ i2 < strips))
    (hw : 0 < img.width.toNat)
    (hps1 : (stripSegment st img h rows strips i1).plane.toNat < img.samplesPerPixel.toNat)
    (hps2 : (stripSegment st img h rows strips i2).plane.toNat < img.samplesPerPixel.toNat)
    (o1 : SegOwns (stripSegment st img h rows strips i1)
      (planeSelF img (stripSegment st img h rows strips i1)) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k)
    (o2 : SegOwns (stripSegment st img h rows strips i2)
      (planeSelF img (stripSegment st img h rows strips i2)) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k)
    (hne : stripSegment st img h rows strips i1 ≠ stripSegment st img h rows strips i2) :
    False :=
  hne (strip_witness_eq st img h rows strips i1 i2 hrows hstrips h32 hrows32 hpi hpj hyi hyj
    hpl hw hps1 hps2 k o1 o2)


theorem stripSegment_index (st : ParsedIFD) (img : ImageInfo) (h rows strips i : Nat)
    (hi : i < 2 ^ 32) :
    (stripSegment st img h rows strips i).index.toNat = i := by
  unfold stripSegment
  dsimp only
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hi]


theorem pushSegmentChecked_ok {doc : Document} {ifdIndex : UInt32} {tag : UInt16}
    {segs segs' : Array Segment} {seg : Segment}
    (h : pushSegmentChecked doc ifdIndex tag segs seg = .ok segs') :
    segs.push seg = segs' := by
  unfold pushSegmentChecked at h
  split at h
  · simp [throw] at h
  · simpa only [pure, Except.pure, Except.ok.injEq] using h

/-- The checked push loop only ever adds `f i` for `i` from its input list. -/
theorem forIn_push_checked_mem {doc : Document} {ifdIndex : UInt32} {tag : UInt16}
    (f : Nat → Segment) :
    ∀ (l : List Nat) (init r : Array Segment),
      forIn l init (fun i segs => do
        let segs ← pushSegmentChecked doc ifdIndex tag segs (f i)
        pure (ForInStep.yield segs)) = .ok r →
      ∀ s ∈ r, (∃ i ∈ l, s = f i) ∨ s ∈ init := by
  intro l
  induction l with
  | nil =>
    intro init r h
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact fun s hs => Or.inr hs
  | cons a as ih =>
    intro init r h
    rw [List.forIn_cons] at h
    simp only [bind, Except.bind] at h
    obtain ⟨t, ht, hcont⟩ := except_bind_ok h
    cases t with
    | yield segs1 =>
      cases hpush : pushSegmentChecked doc ifdIndex tag init (f a) with
      | error e =>
        rw [hpush] at ht
        simp [bind, Except.bind] at ht
      | ok segs1' =>
        rw [hpush] at ht
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          ForInStep.yield.injEq] at ht
        subst ht
        have hp := ih segs1' r hcont
        intro s hs
        rcases hp s hs with ⟨i, hi, hsi⟩ | hs
        · exact Or.inl ⟨i, List.mem_cons_of_mem _ hi, hsi⟩
        · rw [← pushSegmentChecked_ok hpush] at hs
          rw [Array.mem_push] at hs
          rcases hs with hs | rfl
          · exact Or.inr hs
          · exact Or.inl ⟨a, by simp, rfl⟩
    | done segs1 =>
      cases hpush : pushSegmentChecked doc ifdIndex tag init (f a) with
      | error e =>
        rw [hpush] at ht
        simp [bind, Except.bind] at ht
      | ok segs1' =>
        rw [hpush] at ht
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          ForInStep.yield.injEq] at ht
        nomatch ht


theorem buildStripSegments_mem_bounded {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD}
    {img : ImageInfo} {h rows spp planar : Nat} {segs : Array Segment}
    (hd : buildStripSegments doc ifdIndex st img h rows spp planar.toUInt16 = .ok segs)
    {s : Segment} (hs : s ∈ segs) :
    ∃ i, i < st.stripOffsets.size ∧ s = stripSegment st img h rows (ceilDivU64 h rows) i := by
  unfold buildStripSegments at hd
  simp only [bind, Except.bind] at hd
  rcases forIn_push_checked_mem (fun i => stripSegment st img h rows (ceilDivU64 h rows) i)
    (List.range st.stripOffsets.size) #[] segs hd s hs with ⟨i, hi, hsi⟩ | hmem
  · exact ⟨i, List.mem_range.mp hi, hsi⟩
  · exact absurd hmem (by simp)


/-- Distinct segments of a strip-built list cannot share a destination byte. -/
theorem strip_hdisj_mem {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD} {img : ImageInfo}
    {h rows spp planar : Nat} {segs : Array Segment}
    (hd : buildStripSegments doc ifdIndex st img h rows spp planar.toUInt16 = .ok segs)
    (hrows : 0 < rows) (hstrips : 0 < ceilDivU64 h rows)
    (h32 : h < 2 ^ 32) (hrows32 : rows < 2 ^ 32)
    (hsize : st.stripOffsets.size ≤ 2 ^ 32)
    (hpi : ∀ s ∈ segs, s.index.toNat / ceilDivU64 h rows < 2 ^ 16)
    (hyi : ∀ s ∈ segs, (s.index.toNat % ceilDivU64 h rows) * rows < 2 ^ 32)
    (hpl : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      ∀ s ∈ segs, s.index.toNat < ceilDivU64 h rows)
    (hw : 0 < img.width.toNat)
    (hps : ∀ s : Segment, s.plane.toNat < img.samplesPerPixel.toNat)
    {s1 s2 : Segment} (hs1 : s1 ∈ segs) (hs2 : s2 ∈ segs) (hne : s1 ≠ s2) (k : Nat)
    (o1 : SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k)
    (o2 : SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k) :
    False := by
  obtain ⟨i1, hi1, rfl⟩ := buildStripSegments_mem_bounded hd hs1
  obtain ⟨i2, hi2, rfl⟩ := buildStripSegments_mem_bounded hd hs2
  have hb1 : i1 < 2 ^ 32 := by omega
  have hb2 : i2 < 2 ^ 32 := by omega
  have hp1 : i1 / ceilDivU64 h rows < 2 ^ 16 := by
    have := hpi _ hs1
    rwa [stripSegment_index st img h rows (ceilDivU64 h rows) i1 hb1] at this
  have hp2 : i2 / ceilDivU64 h rows < 2 ^ 16 := by
    have := hpi _ hs2
    rwa [stripSegment_index st img h rows (ceilDivU64 h rows) i2 hb2] at this
  have hy1 : (i1 % ceilDivU64 h rows) * rows < 2 ^ 32 := by
    have := hyi _ hs1
    rwa [stripSegment_index st img h rows (ceilDivU64 h rows) i1 hb1] at this
  have hy2 : (i2 % ceilDivU64 h rows) * rows < 2 ^ 32 := by
    have := hyi _ hs2
    rwa [stripSegment_index st img h rows (ceilDivU64 h rows) i2 hb2] at this
  have hpl' : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      (i1 < ceilDivU64 h rows ∧ i2 < ceilDivU64 h rows) := by
    rcases hpl with hp | hp
    · exact Or.inl hp
    · refine Or.inr ⟨?_, ?_⟩
      · have := hp _ hs1
        rwa [stripSegment_index st img h rows (ceilDivU64 h rows) i1 hb1] at this
      · have := hp _ hs2
        rwa [stripSegment_index st img h rows (ceilDivU64 h rows) i2 hb2] at this
  exact strip_hdisj hrows hstrips h32 hrows32 hp1 hp2 hy1 hy2 hpl' hw (hps _) (hps _)
    o1 o2 hne


theorem tileSegment_x (st : ParsedIFD) (img : ImageInfo) (w h tw tl across perPlane i : Nat)
    (hacross : 0 < across) (hper : 0 < perPlane) (hx : (i % perPlane % across) * tw < 2 ^ 32) :
    (tileSegment st img w h tw tl across perPlane i).x.toNat = (i % perPlane % across) * tw := by
  unfold tileSegment
  dsimp only
  rw [if_pos hacross, if_pos hper, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hx]

theorem tileSegment_y (st : ParsedIFD) (img : ImageInfo) (w h tw tl across perPlane i : Nat)
    (hacross : 0 < across) (hper : 0 < perPlane) (hy : (i % perPlane / across) * tl < 2 ^ 32) :
    (tileSegment st img w h tw tl across perPlane i).y.toNat = (i % perPlane / across) * tl := by
  unfold tileSegment
  dsimp only
  rw [if_pos hacross, if_pos hper, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hy]

theorem tileSegment_plane (st : ParsedIFD) (img : ImageInfo) (w h tw tl across perPlane i : Nat)
    (hper : 0 < perPlane) (hp : i / perPlane < 2 ^ 16) :
    (tileSegment st img w h tw tl across perPlane i).plane.toNat = i / perPlane := by
  unfold tileSegment
  dsimp only
  rw [if_pos hper, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hp]


theorem tileSegment_coords (st : ParsedIFD) (img : ImageInfo) (w h tw tl across perPlane i : Nat)
    (htw : 0 < tw) (htl : 0 < tl) (hacross : 0 < across) (hper : 0 < perPlane)
    (hp : i / perPlane < 2 ^ 16) (hx : (i % perPlane % across) * tw < 2 ^ 32)
    (hy : (i % perPlane / across) * tl < 2 ^ 32) :
    (tileSegment st img w h tw tl across perPlane i).plane.toNat * perPlane +
        ((tileSegment st img w h tw tl across perPlane i).y.toNat / tl) * across +
        (tileSegment st img w h tw tl across perPlane i).x.toNat / tw = i := by
  rw [tileSegment_plane _ _ _ _ _ _ _ _ _ hper hp,
    tileSegment_y _ _ _ _ _ _ _ _ _ hacross hper hy,
    tileSegment_x _ _ _ _ _ _ _ _ _ hacross hper hx]
  rw [Nat.mul_comm (i % perPlane / across) tl, Nat.mul_comm (i % perPlane % across) tw,
    Nat.mul_div_cancel_left _ htl, Nat.mul_div_cancel_left _ htw]
  have h1 : i % perPlane / across * across + i % perPlane % across = i % perPlane := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (i % perPlane) across
  have h2 : i / perPlane * perPlane + i % perPlane = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i perPlane
  omega


theorem tileSegment_w_le (st : ParsedIFD) (img : ImageInfo) (w h tw tl across perPlane i : Nat)
    (hacross : 0 < across) (hper : 0 < perPlane)
    (hw32 : w < 2 ^ 32) (htw32 : tw < 2 ^ 32) :
    (tileSegment st img w h tw tl across perPlane i).w.toNat ≤ tw := by
  unfold tileSegment
  dsimp only
  rw [if_pos (show perPlane > 0 by omega), if_pos (show across > 0 by omega)]
  split
  · rename_i hlt
    rw [Bool.and_eq_true] at hlt
    simp only [UInt32.toNat_ofNat']
    have h2 : w - (i % perPlane % across) * tw < tw := by simpa using hlt.2
    have hmod := Nat.mod_le (w - (i % perPlane % across) * tw) (2 ^ 32)
    omega
  · simpa using Nat.mod_le tw (2 ^ 32)

theorem tileSegment_h_le (st : ParsedIFD) (img : ImageInfo) (w h tw tl across perPlane i : Nat)
    (hacross : 0 < across) (hper : 0 < perPlane)
    (hh32 : h < 2 ^ 32) (htl32 : tl < 2 ^ 32) :
    (tileSegment st img w h tw tl across perPlane i).h.toNat ≤ tl := by
  unfold tileSegment
  dsimp only
  rw [if_pos (show perPlane > 0 by omega), if_pos (show across > 0 by omega)]
  split
  · rename_i hlt
    rw [Bool.and_eq_true] at hlt
    simp only [UInt32.toNat_ofNat']
    have h2 : h - (i % perPlane / across) * tl < tl := by simpa using hlt.2
    have hmod := Nat.mod_le (h - (i % perPlane / across) * tl) (2 ^ 32)
    omega
  · simpa using Nat.mod_le tl (2 ^ 32)

/-- Two destination witnesses on distinct tile segments cannot share a byte. -/
theorem tileSegment_overlap {st : ParsedIFD} {img : ImageInfo}
    {w h tw tl across perPlane i j dxi dyi dxj dyj : Nat}
    (htw : 0 < tw) (htl : 0 < tl) (hacross : 0 < across) (hper : 0 < perPlane)
    (hw32 : w < 2 ^ 32) (hh32 : h < 2 ^ 32) (htw32 : tw < 2 ^ 32) (htl32 : tl < 2 ^ 32)
    (hpi : i / perPlane < 2 ^ 16) (hpj : j / perPlane < 2 ^ 16)
    (hxi : (i % perPlane % across) * tw < 2 ^ 32)
    (hxj : (j % perPlane % across) * tw < 2 ^ 32)
    (hyi : (i % perPlane / across) * tl < 2 ^ 32)
    (hyj : (j % perPlane / across) * tl < 2 ^ 32)
    (hdxi : dxi < (tileSegment st img w h tw tl across perPlane i).w.toNat)
    (hdyi : dyi < (tileSegment st img w h tw tl across perPlane i).h.toNat)
    (hdxj : dxj < (tileSegment st img w h tw tl across perPlane j).w.toNat)
    (hdyj : dyj < (tileSegment st img w h tw tl across perPlane j).h.toNat)
    (hxcell : (tileSegment st img w h tw tl across perPlane i).x.toNat + dxi =
      (tileSegment st img w h tw tl across perPlane j).x.toNat + dxj)
    (hycell : (tileSegment st img w h tw tl across perPlane i).y.toNat + dyi =
      (tileSegment st img w h tw tl across perPlane j).y.toNat + dyj)
    (hplane : (tileSegment st img w h tw tl across perPlane i).plane.toNat =
      (tileSegment st img w h tw tl across perPlane j).plane.toNat) :
    i = j := by
  have hwi := tileSegment_w_le st img w h tw tl across perPlane i hacross hper hw32 htw32
  have hwj := tileSegment_w_le st img w h tw tl across perPlane j hacross hper hw32 htw32
  have hhi := tileSegment_h_le st img w h tw tl across perPlane i hacross hper hh32 htl32
  have hhj := tileSegment_h_le st img w h tw tl across perPlane j hacross hper hh32 htl32
  have hxl := tileSegment_x st img w h tw tl across perPlane i hacross hper hxi
  have hxr := tileSegment_x st img w h tw tl across perPlane j hacross hper hxj
  have hyl := tileSegment_y st img w h tw tl across perPlane i hacross hper hyi
  have hyr := tileSegment_y st img w h tw tl across perPlane j hacross hper hyj
  have hcol : i % perPlane % across = j % perPlane % across := by
    rw [hxl, hxr] at hxcell
    exact gridLoc_inj htw hxcell (Nat.lt_of_lt_of_le hdxi hwi) (Nat.lt_of_lt_of_le hdxj hwj)
  have hrow : i % perPlane / across = j % perPlane / across := by
    rw [hyl, hyr] at hycell
    exact gridLoc_inj htl hycell (Nat.lt_of_lt_of_le hdyi hhi) (Nat.lt_of_lt_of_le hdyj hhj)
  have hloc : i % perPlane = j % perPlane := by
    rw [← Nat.div_add_mod (i % perPlane) across, ← Nat.div_add_mod (j % perPlane) across,
      hrow, hcol]
  have hp : i / perPlane = j / perPlane := by
    rw [tileSegment_plane st img w h tw tl across perPlane i hper hpi,
      tileSegment_plane st img w h tw tl across perPlane j hper hpj] at hplane
    exact hplane
  have e1 : i / perPlane * perPlane + i % perPlane = i := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i perPlane
  have e2 : j / perPlane * perPlane + j % perPlane = j := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j perPlane
  rw [hp, hloc] at e1
  exact e1.symm.trans e2


theorem buildTileSegments_mem_bounded {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD}
    {img : ImageInfo} {w h spp : Nat} {planar : UInt16} {segs : Array Segment}
    (hd : buildTileSegments doc ifdIndex st img w h spp planar = .ok segs)
    {s : Segment} (hs : s ∈ segs) :
    ∃ i, i < st.tileOffsets.size ∧
      s = tileSegment st img w h img.tileWidth.toNat img.tileLength.toNat
        (ceilDivU64 w img.tileWidth.toNat)
        (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) i := by
  unfold buildTileSegments at hd
  simp only [bind, Except.bind] at hd
  rcases forIn_push_checked_mem
    (fun i => tileSegment st img w h img.tileWidth.toNat img.tileLength.toNat
      (ceilDivU64 w img.tileWidth.toNat)
      (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) i)
    (List.range st.tileOffsets.size) #[] segs hd s hs with ⟨i, hi, hsi⟩ | hmem
  · exact ⟨i, List.mem_range.mp hi, hsi⟩
  · exact absurd hmem (by simp)


theorem tileSegment_index (st : ParsedIFD) (img : ImageInfo)
    (w h tw tl across perPlane i : Nat) (hi : i < 2 ^ 32) :
    (tileSegment st img w h tw tl across perPlane i).index.toNat = i := by
  unfold tileSegment
  dsimp only
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hi]

/-- Two destination witnesses on tile segments, one byte each, force the same
tile segment (given the layout cast bounds and the plane relation). -/
theorem tile_witness_eq (st : ParsedIFD) (img : ImageInfo) (w h tw tl across perPlane i j : Nat)
    (htw : 0 < tw) (htl : 0 < tl) (hacross : 0 < across) (hper : 0 < perPlane)
    (hw32 : w < 2 ^ 32) (hh32 : h < 2 ^ 32) (htw32 : tw < 2 ^ 32) (htl32 : tl < 2 ^ 32)
    (hpi : i / perPlane < 2 ^ 16) (hpj : j / perPlane < 2 ^ 16)
    (hxi : (i % perPlane % across) * tw < 2 ^ 32)
    (hxj : (j % perPlane % across) * tw < 2 ^ 32)
    (hyi : (i % perPlane / across) * tl < 2 ^ 32)
    (hyj : (j % perPlane / across) * tl < 2 ^ 32)
    (hpl : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      (i < perPlane ∧ j < perPlane))
    (hwp : 0 < img.width.toNat)
    (hps1 : (tileSegment st img w h tw tl across perPlane i).plane.toNat <
      img.samplesPerPixel.toNat)
    (hps2 : (tileSegment st img w h tw tl across perPlane j).plane.toNat <
      img.samplesPerPixel.toNat)
    (k : Nat)
    (o1 : SegOwns (tileSegment st img w h tw tl across perPlane i)
      (planeSelF img (tileSegment st img w h tw tl across perPlane i)) img.width.toNat
      img.height.toNat img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k)
    (o2 : SegOwns (tileSegment st img w h tw tl across perPlane j)
      (planeSelF img (tileSegment st img w h tw tl across perPlane j)) img.width.toNat
      img.height.toNat img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k) :
    tileSegment st img w h tw tl across perPlane i =
      tileSegment st img w h tw tl across perPlane j := by
  have hdst : dstSample (tileSegment st img w h tw tl across perPlane i)
        (planeSelF img (tileSegment st img w h tw tl across perPlane i)) img.width.toNat
        img.samplesPerPixel.toNat o1.dy o1.dx o1.c =
      dstSample (tileSegment st img w h tw tl across perPlane j)
        (planeSelF img (tileSegment st img w h tw tl across perPlane j)) img.width.toNat
        img.samplesPerPixel.toNat o2.dy o2.dx o2.c := by
    have hob : 0 < outBytesFor img.bitsPerSample.toNat := by
      unfold outBytesFor
      by_cases h1 : img.bitsPerSample.toNat ≤ 8
      · rw [if_pos h1]; omega
      · rw [if_neg h1]
        by_cases h2 : img.bitsPerSample.toNat ≤ 16
        · rw [if_pos h2]; omega
        · rw [if_neg h2]; omega
    have h1 := o1.hidx.symm
    have h2 := o2.hidx.symm
    have hq := congrArg (fun n => n / outBytesFor img.bitsPerSample.toNat) (h1.trans h2.symm)
    rwa [mul_add_div' _ _ _ hob, Nat.div_eq_of_lt o1.hb,
      mul_add_div' _ _ _ hob, Nat.div_eq_of_lt o2.hb, Nat.add_zero, Nat.add_zero] at hq
  obtain ⟨hsel, hx, hy⟩ := dstSample_same_cell (w := img.width.toNat)
    (spp := img.samplesPerPixel.toNat) hwp
    (planeSelF_lt img (tileSegment st img w h tw tl across perPlane i) hps1 o1.c o1.hc)
    (planeSelF_lt img (tileSegment st img w h tw tl across perPlane j) hps2 o2.c o2.hc)
    o1.hx o2.hx hdst
  have hplane : (tileSegment st img w h tw tl across perPlane i).plane.toNat =
      (tileSegment st img w h tw tl across perPlane j).plane.toNat := by
    rcases hpl with hpl | ⟨hi, hj⟩
    · rw [planeSelF_planar hpl, planeSelF_planar hpl] at hsel
      exact hsel
    · rw [tileSegment_plane st img w h tw tl across perPlane i hper hpi,
        tileSegment_plane st img w h tw tl across perPlane j hper hpj,
        Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]
  rw [tileSegment_overlap htw htl hacross hper hw32 hh32 htw32 htl32 hpi hpj hxi hxj hyi hyj
    o1.hdx o1.hdy o2.hdx o2.hdy hx hy hplane]


/-- Distinct segments of a tile-built list cannot share a destination byte. -/
theorem tile_hdisj_mem {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD} {img : ImageInfo}
    {w h spp : Nat} {planar : UInt16} {segs : Array Segment}
    (hd : buildTileSegments doc ifdIndex st img w h spp planar = .ok segs)
    (hsize : st.tileOffsets.size ≤ 2 ^ 32)
    (htw : 0 < img.tileWidth.toNat) (htl : 0 < img.tileLength.toNat)
    (hacross : 0 < ceilDivU64 w img.tileWidth.toNat)
    (hper : 0 < ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat)
    (hw32 : w < 2 ^ 32) (hh32 : h < 2 ^ 32)
    (htw32 : img.tileWidth.toNat < 2 ^ 32) (htl32 : img.tileLength.toNat < 2 ^ 32)
    (hpi : ∀ s ∈ segs, s.index.toNat /
      (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) < 2 ^ 16)
    (hxi : ∀ s ∈ segs, (s.index.toNat %
        (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) %
        ceilDivU64 w img.tileWidth.toNat) * img.tileWidth.toNat < 2 ^ 32)
    (hyi : ∀ s ∈ segs, (s.index.toNat %
        (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) /
        ceilDivU64 w img.tileWidth.toNat) * img.tileLength.toNat < 2 ^ 32)
    (hpl : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      ∀ s ∈ segs, s.index.toNat <
        ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat)
    (hwp : 0 < img.width.toNat)
    (hps : ∀ s : Segment, s.plane.toNat < img.samplesPerPixel.toNat)
    {s1 s2 : Segment} (hs1 : s1 ∈ segs) (hs2 : s2 ∈ segs) (hne : s1 ≠ s2) (k : Nat)
    (o1 : SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k)
    (o2 : SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) k) :
    False := by
  obtain ⟨i1, hi1, rfl⟩ := buildTileSegments_mem_bounded hd hs1
  obtain ⟨i2, hi2, rfl⟩ := buildTileSegments_mem_bounded hd hs2
  have hb1 : i1 < 2 ^ 32 := by omega
  have hb2 : i2 < 2 ^ 32 := by omega
  have hp1 : i1 / (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) <
      2 ^ 16 := by
    have := hpi _ hs1
    rwa [tileSegment_index st img w h img.tileWidth.toNat img.tileLength.toNat _ _ i1 hb1]
      at this
  have hp2 : i2 / (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) <
      2 ^ 16 := by
    have := hpi _ hs2
    rwa [tileSegment_index st img w h img.tileWidth.toNat img.tileLength.toNat _ _ i2 hb2]
      at this
  have hx1 : (i1 % (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) %
      ceilDivU64 w img.tileWidth.toNat) * img.tileWidth.toNat < 2 ^ 32 := by
    have := hxi _ hs1
    rwa [tileSegment_index st img w h img.tileWidth.toNat img.tileLength.toNat _ _ i1 hb1]
      at this
  have hx2 : (i2 % (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) %
      ceilDivU64 w img.tileWidth.toNat) * img.tileWidth.toNat < 2 ^ 32 := by
    have := hxi _ hs2
    rwa [tileSegment_index st img w h img.tileWidth.toNat img.tileLength.toNat _ _ i2 hb2]
      at this
  have hy1 : (i1 % (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) /
      ceilDivU64 w img.tileWidth.toNat) * img.tileLength.toNat < 2 ^ 32 := by
    have := hyi _ hs1
    rwa [tileSegment_index st img w h img.tileWidth.toNat img.tileLength.toNat _ _ i1 hb1]
      at this
  have hy2 : (i2 % (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) /
      ceilDivU64 w img.tileWidth.toNat) * img.tileLength.toNat < 2 ^ 32 := by
    have := hyi _ hs2
    rwa [tileSegment_index st img w h img.tileWidth.toNat img.tileLength.toNat _ _ i2 hb2]
      at this
  have hpl' : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      (i1 < ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat ∧
       i2 < ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) := by
    rcases hpl with hp | hp
    · exact Or.inl hp
    · refine Or.inr ⟨?_, ?_⟩
      · have := hp _ hs1
        rwa [tileSegment_index st img w h img.tileWidth.toNat img.tileLength.toNat _ _ i1 hb1]
          at this
      · have := hp _ hs2
        rwa [tileSegment_index st img w h img.tileWidth.toNat img.tileLength.toNat _ _ i2 hb2]
          at this
  exact hne (tile_witness_eq st img w h img.tileWidth.toNat img.tileLength.toNat
    (ceilDivU64 w img.tileWidth.toNat)
    (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) i1 i2
    htw htl hacross hper hw32 hh32 htw32 htl32 hp1 hp2 hx1 hx2 hy1 hy2 hpl' hwp (hps _) (hps _)
    k o1 o2)


theorem strip_hdisj_segs {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD} {img : ImageInfo}
    {h rows spp planar : Nat} {segs : Array Segment}
    (hd : buildStripSegments doc ifdIndex st img h rows spp planar.toUInt16 = .ok segs)
    (hrows : 0 < rows) (hstrips : 0 < ceilDivU64 h rows)
    (h32 : h < 2 ^ 32) (hrows32 : rows < 2 ^ 32)
    (hsize : st.stripOffsets.size ≤ 2 ^ 32)
    (hpi : ∀ s ∈ segs, s.index.toNat / ceilDivU64 h rows < 2 ^ 16)
    (hyi : ∀ s ∈ segs, (s.index.toNat % ceilDivU64 h rows) * rows < 2 ^ 32)
    (hpl : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      ∀ s ∈ segs, s.index.toNat < ceilDivU64 h rows)
    (hw : 0 < img.width.toNat)
    (hps : ∀ s : Segment, s.plane.toNat < img.samplesPerPixel.toNat)
    {s1 s2 : Segment} (hs1 : s1 ∈ segs.toList) (hs2 : s2 ∈ segs.toList) (hne : s1 ≠ s2)
    (i : Nat) :
    Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
    ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) := by
  intro h1 h2
  exact strip_hdisj_mem hd hrows hstrips h32 hrows32 hsize hpi hyi hpl hw hps
    (by simpa using hs1) (by simpa using hs2) hne i
    (Classical.choice h1) (Classical.choice h2)


theorem tile_hdisj_segs {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD} {img : ImageInfo}
    {w h spp : Nat} {planar : UInt16} {segs : Array Segment}
    (hd : buildTileSegments doc ifdIndex st img w h spp planar = .ok segs)
    (hsize : st.tileOffsets.size ≤ 2 ^ 32)
    (htw : 0 < img.tileWidth.toNat) (htl : 0 < img.tileLength.toNat)
    (hacross : 0 < ceilDivU64 w img.tileWidth.toNat)
    (hper : 0 < ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat)
    (hw32 : w < 2 ^ 32) (hh32 : h < 2 ^ 32)
    (htw32 : img.tileWidth.toNat < 2 ^ 32) (htl32 : img.tileLength.toNat < 2 ^ 32)
    (hpi : ∀ s ∈ segs, s.index.toNat /
      (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) < 2 ^ 16)
    (hxi : ∀ s ∈ segs, (s.index.toNat %
        (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) %
        ceilDivU64 w img.tileWidth.toNat) * img.tileWidth.toNat < 2 ^ 32)
    (hyi : ∀ s ∈ segs, (s.index.toNat %
        (ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat) /
        ceilDivU64 w img.tileWidth.toNat) * img.tileLength.toNat < 2 ^ 32)
    (hpl : (img.planarConfiguration == 2 && img.samplesPerPixel.toNat > 1) = true ∨
      ∀ s ∈ segs, s.index.toNat <
        ceilDivU64 w img.tileWidth.toNat * ceilDivU64 h img.tileLength.toNat)
    (hwp : 0 < img.width.toNat)
    (hps : ∀ s : Segment, s.plane.toNat < img.samplesPerPixel.toNat)
    {s1 s2 : Segment} (hs1 : s1 ∈ segs.toList) (hs2 : s2 ∈ segs.toList) (hne : s1 ≠ s2)
    (i : Nat) :
    Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
    ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
      img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) := by
  intro h1 h2
  exact tile_hdisj_mem hd hsize htw htl hacross hper hw32 hh32 htw32 htl32 hpi hxi hyi hpl hwp hps
    (by simpa using hs1) (by simpa using hs2) hne i (Classical.choice h1) (Classical.choice h2)


/-- A successful checked push onto the empty array yields the singleton list. -/
theorem pushSegmentChecked_empty {doc : Document} {ifdIndex : UInt32} {tag : UInt16}
    {seg : Segment} {segs : Array Segment}
    (h : pushSegmentChecked doc ifdIndex tag #[] seg = .ok segs) :
    segs.toList = [seg] := by
  rw [← pushSegmentChecked_ok h]
  simp


theorem segs_hdisj {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD} {img : ImageInfo}
    {w h spp : Nat} {planar : UInt16} {segs : Array Segment}
    (hd : buildSegmentsDispatch doc ifdIndex st img w h spp planar = .ok segs)
    (hstrip : ∀ (rows : Nat) (segs' : Array Segment),
      buildStripSegments doc ifdIndex st img h rows spp planar = .ok segs' →
      ∀ s1 ∈ segs'.toList, ∀ s2 ∈ segs'.toList, s1 ≠ s2 → ∀ i,
        Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
        ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i))
    (htile : ∀ (segs' : Array Segment),
      buildTileSegments doc ifdIndex st img w h spp planar = .ok segs' →
      ∀ s1 ∈ segs'.toList, ∀ s2 ∈ segs'.toList, s1 ≠ s2 → ∀ i,
        Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
        ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i)) :
    ∀ s1 ∈ segs.toList, ∀ s2 ∈ segs.toList, s1 ≠ s2 → ∀ i,
      Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
      ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) := by
  unfold buildSegmentsDispatch at hd
  dsimp only at hd
  split at hd <;> try split at hd <;> try split at hd <;> try split at hd <;>
    try split at hd <;> try split at hd <;> try split at hd <;> try split at hd <;>
    try split at hd <;> try split at hd <;> try split at hd <;> try split at hd
  all_goals (try (simp [throw] at hd))
  all_goals (first
    | (exact htile _ hd)
    | (exact hstrip _ _ hd)
    | (intro s1 hs1 s2 hs2 hne i _ _
       have hl := pushSegmentChecked_empty hd
       rw [hl] at hs1 hs2
       simp only [List.mem_singleton] at hs1 hs2
       exact hne (hs1.trans hs2.symm)))


/-- Retirement wrapper: the `hdisj` hypothesis of `decodeImage_get` follows
from the segment provenance (`img.segments = segs`), the dispatch result and
the per-layout disjointness lemmas. -/
theorem img_hdisj {doc : Document} {ifdIndex : UInt32} {st : ParsedIFD} {img : ImageInfo}
    {w h spp : Nat} {planar : UInt16} {segs : Array Segment}
    (hsegs : img.segments = segs)
    (hd : buildSegmentsDispatch doc ifdIndex st img w h spp planar = .ok segs)
    (hstrip : ∀ (rows : Nat) (segs' : Array Segment),
      buildStripSegments doc ifdIndex st img h rows spp planar = .ok segs' →
      ∀ s1 ∈ segs'.toList, ∀ s2 ∈ segs'.toList, s1 ≠ s2 → ∀ i,
        Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
        ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i))
    (htile : ∀ (segs' : Array Segment),
      buildTileSegments doc ifdIndex st img w h spp planar = .ok segs' →
      ∀ s1 ∈ segs'.toList, ∀ s2 ∈ segs'.toList, s1 ≠ s2 → ∀ i,
        Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
        ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i)) :
    ∀ s1 ∈ img.segments.toList, ∀ s2 ∈ img.segments.toList, s1 ≠ s2 → ∀ i,
      Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
      ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
        img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) := by
  rw [hsegs]
  exact segs_hdisj hd hstrip htile


/-- `decodeImage_get` with `hdisj` discharged through the dispatch-level
segment-disjointness chain (`img_hdisj`). -/
theorem decodeImage_get_nodisj (doc : Document) (img : ImageInfo) (final : Array UInt8)
    (blk : Segment → Array UInt8) (segs : Array Segment) (st : ParsedIFD)
    (w hh spp : Nat) (planar : UInt16) (ifdIndex : UInt32)
    (h : decodeImage doc img = .ok final)
    (hsegs : img.segments = segs)
    (hd : buildSegmentsDispatch doc ifdIndex st img w hh spp planar = .ok segs)
    (hstrip : ∀ (rows : Nat) (segs' : Array Segment),
      buildStripSegments doc ifdIndex st img hh rows spp planar = .ok segs' →
      ∀ s1 ∈ segs'.toList, ∀ s2 ∈ segs'.toList, s1 ≠ s2 → ∀ i,
        Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
        ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i))
    (htile : ∀ (segs' : Array Segment),
      buildTileSegments doc ifdIndex st img w hh spp planar = .ok segs' →
      ∀ s1 ∈ segs'.toList, ∀ s2 ∈ segs'.toList, s1 ≠ s2 → ∀ i,
        Nonempty (SegOwns s1 (planeSelF img s1) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i) →
        ¬ Nonempty (SegOwns s2 (planeSelF img s2) img.width.toNat img.height.toNat
          img.samplesPerPixel.toNat (effSppF img) (outBytesFor img.bitsPerSample.toNat) i))
    (hgeom : ¬ ((img.width.toNat == 0 || img.height.toNat == 0 ||
      img.samplesPerPixel.toNat == 0 || img.samplesPerPixel.toNat > 16) = true))
    (hplanar : ¬ ((img.planarConfiguration != 1 && img.planarConfiguration != 2) = true))
    (hbps : ¬ ((img.bitsPerSample.toNat == 0 ||
      (img.bitsPerSample.toNat > 16 && img.bitsPerSample.toNat != 32)) = true))
    (hbig : ¬ (img.width.toNat * img.height.toNat > (1 <<< 30)))
    (hwp : 0 < img.width.toNat)
    (hblk : ∀ s : Segment, decodeBlock doc img s s.w.toNat s.h.toNat (effSppF img) = .ok (blk s))
    (hplane : ∀ s : Segment, s.plane.toNat < img.samplesPerPixel.toNat)
    (hnodup : img.segments.toList.Nodup) :
    ∀ s ∈ img.segments.toList, ∀ dy dx c b, dy < s.h.toNat → dx < s.w.toNat →
      c < effSppF img → s.x.toNat + dx < img.width.toNat →
      s.y.toNat + dy < img.height.toNat → b < outBytesFor img.bitsPerSample.toNat →
      final[dstSample s (planeSelF img s) img.width.toNat img.samplesPerPixel.toNat dy dx c *
          outBytesFor img.bitsPerSample.toNat + b]! =
        (blk s)[((dy * s.w.toNat + dx) * effSppF img + c) *
          outBytesFor img.bitsPerSample.toNat + b]! :=
  decodeImage_get doc img final blk h hgeom hplanar hbps hbig hwp hblk hplane hnodup
    (img_hdisj hsegs hd hstrip htile)


end Dng