import Dng.Proofs.LjpegOutput

/-!
# Multi-component LJPEG round trip, reconstruction layer

`ljpegReconMulti` rebuilds every component plane from the per-component
residuals the multi-component encoder emits. The invariant `MInv` tracks,
after `k` scan elements, that each plane agrees with the original below `k`
(in scan order) and that the interleaved output bytes are the LE16 bytes of
the current planes.
-/

set_option linter.unusedSimpArgs false

namespace Dng

theorem planeOf_get (n spp c : Nat) (s : Array Nat) (j : Nat) (hj : j < n) :
    (planeOf n spp c s)[j]! = s[j * spp + c]! := by
  simp [planeOf, hj]

theorem planeOf_size (n spp c : Nat) (s : Array Nat) : (planeOf n spp c s).size = n := by
  simp [planeOf]

def MInv (n spp : Nat) (orig : Array Nat) (k : Nat) (s : Array (Array Nat) × Array UInt8) :
    Prop :=
  s.1.size = spp ∧ (∀ c, c < spp → (s.1[c]!).size = n) ∧
  (∀ c j, c < spp → j < n → j * spp + c < k → (s.1[c]!)[j]! = orig[j * spp + c]!) ∧
  s.2.size = 2 * (n * spp) ∧
  ∀ i, i < n * spp → s.2[2 * i]? = some (loB ((s.1[i % spp]!)[i / spp]!)) ∧
    s.2[2 * i + 1]? = some (hiB ((s.1[i % spp]!)[i / spp]!))

theorem get2_set (P : Array (Array Nat)) (c idx v c' j : Nat) (hc : c < P.size)
    (hidx : idx < (P[c]!).size) :
    ((P.set! c ((P[c]!).set! idx v))[c']!)[j]! =
      if c' = c ∧ j = idx then v else (P[c']!)[j]! := by
  by_cases h1 : c' = c
  · subst h1
    rw [Array.getElem!_set!_self _ _ _ hc]
    by_cases h2 : j = idx
    · subst h2; rw [Array.getElem!_set!_self _ _ _ hidx]; simp
    · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h2)]; simp [h2]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h1)]; simp [h1]

theorem size_get_set (P : Array (Array Nat)) (c idx v c' : Nat) :
    ((P.set! c ((P[c]!).set! idx v))[c']!).size = (P[c']!).size := by
  by_cases h1 : c' = c
  · subst h1
    by_cases hc : c' < P.size
    · rw [Array.getElem!_set!_self _ _ _ hc]; simp
    · simp [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hc]
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h1)]

theorem mInv_init (n spp : Nat) (orig : Array Nat) :
    MInv n spp orig 0 (Array.replicate spp (Array.replicate n 0),
      Array.replicate (n * spp * 2) 0) := by
  refine ⟨by simp, fun c hc => by simp [hc], fun c j _ _ h => absurd h (by omega),
    by simp; omega, fun i hi => ?_⟩
  have hm : i % spp < spp := Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos spp with h | h
    · subst h; simp at hi
    · exact h)
  have hd : i / spp < n := by
    rcases Nat.eq_zero_or_pos spp with h | h
    · subst h; simp at hi
    · exact (Nat.div_lt_iff_lt_mul h).mpr hi
  simp only [Array.getElem?_replicate, show 2 * i < n * spp * 2 by omega,
    show 2 * i + 1 < n * spp * 2 by omega, if_true]
  simp [hm, hd, loB, hiB]

theorem mInv_step (w n spp : Nat) (info : JpegInfo) (orig : Array Nat) (hw : 0 < w)
    (hval : ∀ i, i < n * spp → orig[i]! < 65536) (k : Nat) (hk : k < n * spp)
    (s : Array (Array Nat) × Array UInt8) (hs : MInv n spp orig k s) :
    MInv n spp orig (k + 1) (ljpegUpdMulti w spp info s k
      (ljpegResidual w info (planeOf n spp (k % spp) orig) (k / spp))) := by
  obtain ⟨P, out⟩ := s
  obtain ⟨hP, hPs, hagree, hout, hcpl⟩ := hs
  simp only at hP hPs hagree hout hcpl
  have hspp : 0 < spp := by
    rcases Nat.eq_zero_or_pos spp with h | h
    · subst h; simp at hk
    · exact h
  have hc : k % spp < spp := Nat.mod_lt _ hspp
  have hidx : k / spp < n := (Nat.div_lt_iff_lt_mul hspp).mpr hk
  have hkdec : k / spp * spp + k % spp = k := by
    have := Nat.div_add_mod k spp; rw [Nat.mul_comm] at this; exact this
  generalize hcd : k % spp = c at *
  generalize hid : k / spp = idx at *
  -- predictor agrees with the original plane
  have hpred : ljpegPredictor w info (P[c]!) idx =
      ljpegPredictor w info (planeOf n spp c orig) idx := by
    apply ljpegPredictor_local w info _ _ idx hw
    intro j hj
    rw [hagree c j hc (by omega) (by
      have : j * spp + c < idx * spp + c := by
        have := Nat.mul_lt_mul_of_pos_right hj hspp; omega
      omega), planeOf_get _ _ _ _ _ (by omega)]
  have hsample : ljpegWrap (ljpegPredictor w info (P[c]!) idx +
      ljpegResidual w info (planeOf n spp c orig) idx) = orig[k]! := by
    rw [hpred]
    unfold ljpegResidual ljpegWrap
    rw [planeOf_get _ _ _ _ _ hidx, show idx * spp + c = k by omega]
    have hv := hval k hk
    have : (ljpegPredictor w info (planeOf n spp c orig) idx + (((orig[k]! : Int) -
        ljpegPredictor w info (planeOf n spp c orig) idx + 32768) % 65536 - 32768)) % 65536 =
        (orig[k]! : Int) := by omega
    rw [this]
    simp
  have hPc : c < P.size := by omega
  have hPi : idx < (P[c]!).size := by rw [hPs c hc]; exact hidx
  unfold ljpegUpdMulti
  simp only [hcd, hid, hsample, hkdec]
  -- decomposition of an arbitrary index
  have dec : ∀ i, i / spp * spp + i % spp = i := by
    intro i; have := Nat.div_add_mod i spp; rw [Nat.mul_comm] at this; exact this
  have iff_k : ∀ i, (i % spp = c ∧ i / spp = idx) ↔ i = k := by
    intro i
    constructor
    · rintro ⟨h1, h2⟩; have := dec i; rw [h1, h2] at this; omega
    · rintro rfl; exact ⟨hcd, hid⟩
  refine ⟨by simp [hP], fun c' hc' => by rw [size_get_set, hPs c' hc'], ?_, ?_, ?_⟩
  · intro c' j hc' hj hlt
    rw [get2_set _ _ _ _ _ _ hPc hPi]
    by_cases he : c' = c ∧ j = idx
    · obtain ⟨rfl, rfl⟩ := he
      rw [if_pos ⟨rfl, rfl⟩, show j * spp + c' = k by omega]
    · rw [if_neg he]
      apply hagree c' j hc' hj
      rcases Nat.lt_or_ge (j * spp + c') k with h | h
      · exact h
      · exfalso; apply he
        have heq : j * spp + c' = k := by omega
        have h1 : (j * spp + c') % spp = c' := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hc'
        have h2 : (j * spp + c') / spp = j := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hspp, Nat.div_eq_of_lt hc']; simp
        rw [heq] at h1 h2
        exact ⟨by omega, by omega⟩
  · simp [hout]
  · intro i hi
    obtain ⟨hl, hh⟩ := hcpl i hi
    rw [get2_set _ _ _ _ _ _ hPc hPi]
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      Array.size_setIfInBounds, hout]
    by_cases he : i = k
    · subst he
      simp only [show (2 * i + 1 = (i * 2 + 1)) by omega, show 2 * i = i * 2 by omega,
        show i * 2 < 2 * (n * spp) by omega, show i * 2 + 1 < 2 * (n * spp) by omega,
        if_true, show (i * 2 + 1 = i * 2) = False by simp, if_false,
        (iff_k i).mpr rfl, and_self]
      simp [loB, hiB]
    · have hn : ¬ (i % spp = c ∧ i / spp = idx) := fun h => he ((iff_k i).mp h)
      rw [if_neg hn]
      simp only [show ¬ (k * 2 + 1 = 2 * i) by omega, show ¬ (k * 2 = 2 * i) by omega,
        show ¬ (k * 2 + 1 = 2 * i + 1) by omega, show ¬ (k * 2 = 2 * i + 1) by omega,
        if_false, Bool.false_eq_true, and_false]
      exact ⟨hl, hh⟩

theorem mInv_fold (w n spp : Nat) (info : JpegInfo) (orig : Array Nat) (hw : 0 < w)
    (hval : ∀ i, i < n * spp → orig[i]! < 65536) :
    ∀ (m k : Nat) (s : Array (Array Nat) × Array UInt8),
      k + m ≤ n * spp → MInv n spp orig k s →
      MInv n spp orig (k + m) (ljpegReconMulti w spp info
        ((List.range' k m).map (fun i =>
          (i, ljpegResidual w info (planeOf n spp (i % spp) orig) (i / spp)))) s) := by
  intro m
  induction m with
  | zero =>
    intro k s _ hs
    simp only [List.range'_zero, List.map_nil, ljpegReconMulti, Nat.add_zero]; exact hs
  | succ m ih =>
    intro k s hle hs
    simp only [List.range'_succ, List.map_cons, ljpegReconMulti]
    rw [show k + (m + 1) = k + 1 + m by omega]
    exact ih (k + 1) _ (by omega) (mInv_step w n spp info orig hw hval k (by omega) s hs)

/-- The final invariant pins the output bytes to `le16Bytes orig`. -/
theorem mInv_out (n spp : Nat) (orig : Array Nat) (hsz : orig.size = n * spp)
    (s : Array (Array Nat) × Array UInt8) (hs : MInv n spp orig (n * spp) s) :
    s.2 = le16Bytes orig := by
  obtain ⟨_, _, hagree, hout, hcpl⟩ := hs
  obtain ⟨_, hl2, hlc⟩ := le16Bytes_coupled orig
  have hspp : ∀ i, i < n * spp → 0 < spp := by
    intro i hi
    rcases Nat.eq_zero_or_pos spp with h | h
    · subst h; simp at hi
    · exact h
  have hv : ∀ i, i < n * spp → (s.1[i % spp]!)[i / spp]! = orig[i]! := by
    intro i hi
    have hp := hspp i hi
    have := hagree (i % spp) (i / spp) (Nat.mod_lt _ hp) ((Nat.div_lt_iff_lt_mul hp).mpr hi)
    have hd : i / spp * spp + i % spp = i := by
      have := Nat.div_add_mod i spp; rw [Nat.mul_comm] at this; exact this
    rw [hd] at this
    exact this hi
  apply Array.ext_getElem?
  intro k
  by_cases hk : k < 2 * (n * spp)
  · have hi : k / 2 < n * spp := by omega
    obtain ⟨a1, a2⟩ := hcpl (k / 2) hi
    obtain ⟨b1, b2⟩ := hlc (k / 2) (by omega)
    rw [hv _ hi] at a1 a2
    rw [getElem?_pos orig (k / 2) (by omega)] at b1 b2
    simp only [Option.map_some] at b1 b2
    rw [getElem!_pos orig (k / 2) (by omega)] at a1 a2
    rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · rw [show k = 2 * (k / 2) by omega, a1, b1]
    · rw [show k = 2 * (k / 2) + 1 by omega, a2, b2]
  · rw [Array.getElem?_eq_none (by rw [hout]; omega),
      Array.getElem?_eq_none (by rw [hl2, hsz]; omega)]

end Dng
