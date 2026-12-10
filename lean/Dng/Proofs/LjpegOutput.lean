import Dng.Proofs.LjpegSpec
import Dng.Encode.Ljpeg
import Dng.Proofs.LjpegEncode

/-!
# The decoder's byte output mirrors its sample array

`ljpegUpd` writes a sample and its two little-endian bytes together, so the
output buffer always holds the LE16 bytes of the sample array.
-/

namespace Dng

def loB (v : Nat) : UInt8 := UInt8.ofNat (v &&& 255)
def hiB (v : Nat) : UInt8 := UInt8.ofNat ((v >>> 8) &&& 255)

/-- Output bytes `2i, 2i+1` are the LE bytes of sample `i`. -/
def Coupled (n : Nat) (s : Array Nat × Array UInt8) : Prop :=
  s.1.size = n ∧ s.2.size = 2 * n ∧
    ∀ i, i < n → s.2[2 * i]? = s.1[i]?.map loB ∧ s.2[2 * i + 1]? = s.1[i]?.map hiB

theorem ljpegUpd_coupled (w : Nat) (info : JpegInfo) (n idx : Nat) (d : Int)
    (s : Array Nat × Array UInt8) (hs : Coupled n s) (hidx : idx < n) :
    Coupled n (ljpegUpd w info s idx d) := by
  obtain ⟨h1, h2, hc⟩ := hs
  unfold ljpegUpd
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  refine ⟨by simpa using h1, by simpa using h2, fun i hi => ?_⟩
  obtain ⟨hl, hh⟩ := hc i hi
  simp only [Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases he : idx = i
  · subst he
    simp only [h1, h2, hidx, if_true, show idx * 2 + 1 ≠ 2 * idx by omega,
      show idx * 2 + 1 = 2 * idx + 1 by omega, show idx * 2 = 2 * idx by omega,
      show 2 * idx < 2 * n by omega, show 2 * idx + 1 < 2 * n by omega, if_false,
      Option.map_some, loB, hiB, and_self]
    simp only [show 2 * idx + 1 ≠ 2 * idx by omega, if_false, and_true]
  · simp only [show idx * 2 + 1 ≠ 2 * i by omega, show idx * 2 ≠ 2 * i by omega,
      show idx * 2 + 1 ≠ 2 * i + 1 by omega, show idx * 2 ≠ 2 * i + 1 by omega, he, if_false]
    exact ⟨hl, hh⟩

theorem ljpegRecon_coupled (w : Nat) (info : JpegInfo) (n : Nat) :
    ∀ (l : List (Nat × Int)) (s : Array Nat × Array UInt8),
      (∀ p ∈ l, p.1 < n) → Coupled n s → Coupled n (ljpegRecon w info l s) := by
  intro l
  induction l with
  | nil => intro s _ hs; exact hs
  | cons p l ih =>
    intro s hl hs
    obtain ⟨idx, d⟩ := p
    exact ih _ (fun q hq => hl q (List.mem_cons_of_mem (idx, d) hq))
      (ljpegUpd_coupled w info n idx d s hs (hl (idx, d) List.mem_cons_self))

theorem coupled_init (n : Nat) :
    Coupled n (Array.replicate n 0, Array.replicate (n * 2) 0) := by
  refine ⟨by simp, by simp; omega, fun i hi => ?_⟩
  simp only [Array.getElem?_replicate, show 2 * i < n * 2 by omega,
    show 2 * i + 1 < n * 2 by omega, hi, if_true, Option.map_some]
  exact ⟨rfl, rfl⟩

/-- Coupling pins the output: equal sample arrays give equal byte arrays. -/
theorem coupled_out_unique (n : Nat) (smp : Array Nat) (o1 o2 : Array UInt8)
    (h1 : Coupled n (smp, o1)) (h2 : Coupled n (smp, o2)) : o1 = o2 := by
  obtain ⟨_, s1, c1⟩ := h1
  obtain ⟨_, s2, c2⟩ := h2
  apply Array.ext_getElem?
  intro k
  by_cases hk : k < 2 * n
  · rcases Nat.mod_two_eq_zero_or_one k with hm | hm
    · rw [show k = 2 * (k / 2) by omega, (c1 _ (by omega)).1, (c2 _ (by omega)).1]
    · rw [show k = 2 * (k / 2) + 1 by omega, (c1 _ (by omega)).2, (c2 _ (by omega)).2]
  · rw [Array.getElem?_eq_none (by simp at s1 ⊢; omega),
      Array.getElem?_eq_none (by simp at s2 ⊢; omega)]

theorem le16Step_coupled (n : Nat) (smp : Array Nat) (acc : Array UInt8) (v : Nat)
    (h : Coupled n (smp, acc)) :
    Coupled (n + 1) (smp.push v,
      (acc.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat (v / 256 % 256))) := by
  obtain ⟨h1, h2, hc⟩ := h
  simp only at h1 h2
  refine ⟨by simp [h1], by simp [h2]; omega, fun i hi => ?_⟩
  simp only [Array.getElem?_push]
  by_cases he : i = n
  · subst he
    simp only [Array.size_push, h1, h2, Nat.lt_irrefl, if_false,
      show 2 * i < 2 * i + 1 by omega, if_true, show ¬ 2 * i + 1 < 2 * i + 1 by omega,
      show ¬ 2 * i + 1 < 2 * i by omega, show ¬ 2 * i < 2 * i by omega, Option.map_some,
      loB, hiB]
    have e1 : (v &&& 255) = v % 256 := Nat.and_two_pow_sub_one_eq_mod v 8
    have e2 : (v >>> 8 &&& 255) = v / 256 % 256 := by
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.shiftRight_eq_div_pow]
    rw [e1, e2, if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  · have hi' : i < n := by omega
    have := hc i hi'
    simp [h1, h2, show ¬ i = n by omega, show ¬ 2 * i = 2 * n by omega,
      show ¬ 2 * i + 1 = 2 * n by omega, show ¬ 2 * i = 2 * n + 1 by omega,
      show ¬ 2 * i + 1 = 2 * n + 1 by omega]
    exact this

theorem le16_foldl_coupled (l : List Nat) :
    ∀ (pre : List Nat) (acc : Array UInt8), Coupled pre.length (pre.toArray, acc) →
      Coupled (pre ++ l).length ((pre ++ l).toArray,
        l.foldl (fun acc v => (acc.push (UInt8.ofNat (v % 256))).push
          (UInt8.ofNat (v / 256 % 256))) acc) := by
  induction l with
  | nil => intro pre acc h; simpa using h
  | cons v l ih =>
    intro pre acc h
    have := ih (pre ++ [v]) _ (by
      have hs := le16Step_coupled pre.length pre.toArray acc v h
      simpa using hs)
    simpa using this

theorem le16Bytes_coupled (orig : Array Nat) : Coupled orig.size (orig, le16Bytes orig) := by
  have h := le16_foldl_coupled orig.toList [] #[] ⟨rfl, rfl, fun i hi => by simp at hi⟩
  simp only [List.nil_append, Array.length_toList, Array.toArray_toList] at h
  unfold le16Bytes
  rw [← Array.foldl_toList]
  exact h

/-- The reconstruction layer's byte output is the LE16 image of its samples. -/
theorem ljpegRecon_out (w : Nat) (info : JpegInfo) (orig : Array Nat)
    (l : List (Nat × Int)) (hl : ∀ p ∈ l, p.1 < orig.size) (out : Array UInt8)
    (h : ljpegRecon w info l (Array.replicate orig.size 0, Array.replicate (orig.size * 2) 0)
      = (orig, out)) : out = le16Bytes orig := by
  have hc := ljpegRecon_coupled w info orig.size l _ hl (coupled_init orig.size)
  rw [h] at hc
  exact coupled_out_unique orig.size orig out _ hc (le16Bytes_coupled orig)

/-- **Scan round trip with output bytes.** Starting from the decoder's
zero-filled buffers, the scan over the encoder's packed bits ends with the
samples `orig`, the output bytes `le16Bytes orig`, and every bit consumed. -/
theorem ljpeg_encode_decode_scan_out (w : Nat) (info : JpegInfo) (orig : Array Nat)
    (hw : 0 < w) (hval : ∀ i, i < orig.size → orig[i]! < 65536) :
    let B := ((List.range orig.size).map (ljpegResidual w info orig)).flatMap encResidualBits
    forIn (List.range orig.size)
        (Array.replicate orig.size 0, Array.replicate (orig.size * 2) 0, 0)
        (fun idx s => ljpegStep w info encTable ⟨(packBytes B).toArray⟩ idx s) =
      some (orig, le16Bytes orig, B.length) := by
  intro B
  have hs := streamHolds_encode B ((List.range orig.size).map (ljpegResidual w info orig)) 0
    (by
      intro r hr
      simp only [List.mem_map] at hr
      obtain ⟨i, _, rfl⟩ := hr
      exact ljpegResidual_range w info orig i)
    (fun i hi => by simp [B, List.getElem?_eq_getElem hi])
    (by simp [B])
  simp only [Nat.zero_add] at hs
  rw [ljpegLoop_eq_spec, ljpegDiffs_of_stream encTable _ _ _ 0 _ (by simp) hs]
  have hz : (List.range orig.size).zip
      ((List.range orig.size).map (ljpegResidual w info orig)) =
      (List.range orig.size).map (fun i => (i, ljpegResidual w info orig i)) := by
    generalize List.range orig.size = l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [Option.map_some, hz]
  have h1 := ljpegRecon_roundtrip w info orig hw hval
    (Array.replicate orig.size 0, Array.replicate (orig.size * 2) 0) (by simp)
  generalize hr : ljpegRecon w info ((List.range orig.size).map
    (fun i => (i, ljpegResidual w info orig i)))
    (Array.replicate orig.size 0, Array.replicate (orig.size * 2) 0) = r at h1
  obtain ⟨r1, r2⟩ := r
  simp only at h1
  subst h1
  have := ljpegRecon_out w info r1 _ (by intro p hp; simp at hp; obtain ⟨i, hi, rfl⟩ := hp; exact hi) r2 hr
  rw [this]

end Dng
