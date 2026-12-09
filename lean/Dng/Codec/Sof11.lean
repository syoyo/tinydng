import Dng.Codec.Ljpeg

/-!
# SOF11 / arithmetic-coded lossless differential pixel model

SOF11 is the arithmetic-coded differential (lossless) JPEG process.  This
module models the pixel-level reconstruction shared by that process: a
left/above predictor plus a signed differential, wrapped modulo 2^16, and a
sequential raster scan.  The arithmetic entropy decoder itself is outside
this subset; the marker is rejected by `parseJpeg`.
-/

namespace Dng

/-- Left/above predictor for the first DCT-free differential mode. -/
def sof11Predict (w : Nat) (samples : Array Nat) (idx : Nat) : Int :=
  let x := idx % w
  let y := idx / w
  let left : Int := if x == 0 then 0 else (samples[idx - 1]! : Int)
  let above : Int := if y == 0 then 0 else (samples[idx - w]! : Int)
  if x == 0 && y == 0 then 128
  else if x == 0 then above
  else left

/-- One SOF11 differential pixel: predictor + difference, wrapped to 16 bits. -/
def sof11Pixel (w : Nat) (samples : Array Nat) (idx : Nat) (diff : Int) : Nat :=
  ljpegWrap (sof11Predict w samples idx + diff)

private theorem foldl_push_size {α β : Type} (l : List α) (init : Array β)
    (f : Array β → α → β) :
    (l.foldl (fun a x => a.push (f a x)) init).size = init.size + l.length := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (init.push (f init x))]
    simp [Array.size_push]
    omega

/-- Sequential SOF11 raster reconstruction. -/
def sof11Scan (w : Nat) (diffs : Array Int) : Array Nat :=
  (List.range diffs.size).foldl
    (fun samples i => samples.push (sof11Pixel w samples i (diffs.getD i 0))) #[]

theorem sof11Scan_size (w : Nat) (diffs : Array Int) :
    (sof11Scan w diffs).size = diffs.size := by
  unfold sof11Scan
  rw [foldl_push_size]
  simp [List.length_range]

private theorem foldl_push_mem {α β : Type} (l : List α) (f : Array β → α → β)
    (P : β → Prop) (hstep : ∀ (a : Array β) (x : α), (∀ v ∈ a, P v) → P (f a x)) :
    ∀ (init : Array β), (∀ v ∈ init, P v) →
      ∀ v ∈ l.foldl (fun a x => a.push (f a x)) init, P v := by
  induction l with
  | nil => intro init hinit; exact hinit
  | cons x xs ih =>
    intro init hinit
    simp only [List.foldl_cons]
    apply ih
    intro v hv
    rw [Array.mem_push] at hv
    rcases hv with hv | rfl
    · exact hinit v hv
    · exact hstep init x hinit

theorem ljpegWrap_lt_65536 (v : Int) : ljpegWrap v < 65536 := by
  unfold ljpegWrap
  have hnn : 0 ≤ v % 65536 := Int.emod_nonneg _ (by decide)
  have hlt : v % 65536 < 65536 := Int.emod_lt_of_pos _ (by decide)
  exact (Int.toNat_lt (n := 65536) hnn).mpr hlt

private theorem foldl_push2_size {α β : Type} (l : List α) (init : Array β)
    (f g : α → β) :
    (l.foldl (fun a x => (a.push (f x)).push (g x)) init).size =
      init.size + 2 * l.length := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih ((init.push (f x)).push (g x))]
    simp [Array.size_push]
    omega

/-- End-to-end SOF11 pixel path: differential symbols -> sequential
predictor/reconstruction -> little-endian 16-bit sample bytes. -/
def sof11ScanBytes (w : Nat) (diffs : Array Int) : Array UInt8 :=
  (sof11Scan w diffs).toList.foldl (fun out v =>
    (out.push (UInt8.ofNat (v &&& 255))).push
      (UInt8.ofNat ((v >>> 8) &&& 255))) #[]

theorem sof11ScanBytes_size (w : Nat) (diffs : Array Int) :
    (sof11ScanBytes w diffs).size = 2 * diffs.size := by
  unfold sof11ScanBytes
  rw [foldl_push2_size]
  simp [sof11Scan_size]


theorem sof11Pixel_lt_65536 (w : Nat) (samples : Array Nat) (idx : Nat) (diff : Int) :
    sof11Pixel w samples idx diff < 65536 := by
  unfold sof11Pixel
  exact ljpegWrap_lt_65536 _


/-- Every reconstructed SOF11 sample stays in the 16-bit range. -/
theorem sof11Scan_lt_65536 (w : Nat) (diffs : Array Int) :
    ∀ v ∈ sof11Scan w diffs, v < 65536 := by
  unfold sof11Scan
  apply foldl_push_mem _ _ (fun v => v < 65536)
  · intro a x hmem
    exact sof11Pixel_lt_65536 w a x _
  · intro v hv
    simp at hv


/-- The predictor stays in the 16-bit range when every sample does. -/
theorem sof11Predict_bounds (w : Nat) (samples : Array Nat) (idx : Nat)
    (hbound : ∀ v ∈ samples, v < 65536) :
    0 ≤ sof11Predict w samples idx ∧ sof11Predict w samples idx < 65536 := by
  have hmem : ∀ (k : Nat), 0 ≤ (samples[k]! : Int) ∧ (samples[k]! : Int) < 65536 := by
    intro k
    have hlt : samples[k]! < 65536 := by
      by_cases hk : k < samples.size
      · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_eq_getElem hk]
        exact hbound _ (Array.getElem_mem hk)
      · rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
        rw [Array.getElem?_eq_none (by omega : samples.size ≤ k)]
        show 0 < 65536
        omega
    constructor
    · exact Int.natCast_nonneg _
    · omega
  unfold sof11Predict
  dsimp only
  by_cases hxy : (idx % w == 0 && idx / w == 0) = true
  · rw [if_pos hxy]
    omega
  · rw [if_neg hxy]
    by_cases hx : (idx % w == 0) = true
    · rw [if_pos hx]
      by_cases hy : (idx / w == 0) = true
      · simp [hy]
      · simp [hy]
        exact (hmem _).2
    · rw [if_neg hx]
      simp [hx]
      exact (hmem _).2

end Dng
