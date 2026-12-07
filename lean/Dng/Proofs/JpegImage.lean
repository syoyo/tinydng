import Dng.Codec.JpegImage
import Dng.Proofs.BaselineJpeg
import Dng.Proofs.ProgressiveJpeg

namespace Dng

private theorem foldl_append_const_size {α : Type} (l : List α) (init : Array UInt8)
    (f : α → Array UInt8) (hf : ∀ x, (f x).size = 64) :
    (l.foldl (fun a x => a ++ f x) init).size = init.size + l.length * 64 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (init ++ f x)]
    simp [Array.size_append, hf]
    omega

theorem baselineImage_size (blocks : Array (Array Int)) (q : Array Int) :
    (baselineImage blocks q).size = blocks.size * 64 := by
  unfold baselineImage
  rw [foldl_append_const_size]
  · simp
  · intro c
    exact baselineAcBlock_size _

theorem progressiveImage_size (blocks : Array (Array Int)) (bits : Array (Array Bool)) :
    (progressiveImage blocks bits).size = blocks.size * 64 := by
  unfold progressiveImage
  rw [foldl_append_const_size]
  · simp [List.length_range]
  · intro i
    exact progressivePixels_size _ _


private theorem foldl_preserves_size {α : Type} (l : List α)
    (f : Array UInt8 → α → Array UInt8)
    (hf : ∀ a x, (f a x).size = a.size) (init : Array UInt8) :
    (l.foldl f init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (f init x), hf init x]



private theorem foldl_set_idx_size {α : Type} (l : List α) (init : Array UInt8)
    (idx : α → Nat) (val : α → UInt8) :
    (l.foldl (fun a x => a.set! (idx x) (val x)) init).size = init.size := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init.set! (idx x) (val x))]
    simp [Array.size_set!]



theorem baselineGridImage_size (bw bh : Nat) (blocks : Array (Array Int)) (q : Array Int) :
    (baselineGridImage bw bh blocks q).size = bw * 8 * bh * 8 := by
  unfold baselineGridImage
  rw [foldl_set_idx_size]
  simp

theorem progressiveGridImage_size (bw bh : Nat) (blocks : Array (Array Int))
    (bits : Array (Array Bool)) :
    (progressiveGridImage bw bh blocks bits).size = bw * 8 * bh * 8 := by
  unfold progressiveGridImage
  rw [foldl_set_idx_size]
  simp

theorem baselineGridImage_get_lt_256 (bw bh : Nat) (blocks : Array (Array Int))
    (q : Array Int) (i : Nat) (hi : i < (baselineGridImage bw bh blocks q).size) :
    ((baselineGridImage bw bh blocks q)[i]!).toNat < 256 := by
  exact UInt8.toNat_lt _

theorem progressiveGridImage_get_lt_256 (bw bh : Nat) (blocks : Array (Array Int))
    (bits : Array (Array Bool)) (i : Nat)
    (hi : i < (progressiveGridImage bw bh blocks bits).size) :
    ((progressiveGridImage bw bh blocks bits)[i]!).toNat < 256 := by
  exact UInt8.toNat_lt _


end Dng
