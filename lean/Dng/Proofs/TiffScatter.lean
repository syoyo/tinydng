import Dng.Decode

/-!
# Scattering one full-image, single-sample block is the identity
-/

set_option linter.unusedSimpArgs false

namespace Dng

/-- After `t` pixels: bytes below `2t` come from the block, the rest are 0. -/
def Filled (block out : Array UInt8) (t : Nat) : Prop :=
  out.size = block.size ∧ ∀ k, k < out.size → out[k]! = if k < 2 * t then block[k]! else 0

theorem copyBlockBytes_two (out block : Array UInt8) (off : Nat) :
    copyBlockBytes out block off off 2 =
      (out.set! off block[off]!).set! (off + 1) block[off + 1]! := by
  simp [copyBlockBytes, List.range_succ]

theorem filled_step (block out : Array UInt8) (t : Nat) (h : Filled block out t)
    (ht : 2 * t + 2 ≤ block.size) :
    Filled block ((out.set! (2 * t) block[2 * t]!).set! (2 * t + 1) block[2 * t + 1]!) (t + 1) := by
  obtain ⟨hs, hk⟩ := h
  refine ⟨by simp [hs], fun k hk' => ?_⟩
  simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hk'
  simp only [Array.set!_eq_setIfInBounds]
  have hk2 := hk k hk'
  simp only [getElem!_def, Array.getElem?_setIfInBounds, Array.size_setIfInBounds] at hk2 ⊢
  by_cases h1 : 2 * t + 1 = k
  · subst h1
    simp [hs, show 2 * t + 1 < block.size by omega, show 2 * t + 1 < 2 * (t + 1) by omega]
  · by_cases h0 : 2 * t = k
    · subst h0; simp [hs, show 2 * t < block.size by omega, h1]
    · rw [if_neg h1, if_neg h0, hk2]
      by_cases hlt : k < 2 * t
      · simp [hlt, show k < 2 * (t + 1) by omega]
      · simp [hlt, show ¬ k < 2 * (t + 1) by omega, show k ≠ 2 * t by omega]

theorem scatter_pixel (block out : Array UInt8) (seg : Segment) (W H dy dx : Nat)
    (hx : seg.x.toNat = 0) (hy : seg.y.toNat = 0) (hdx : dx < W) (hdy : dy < H)
    (hb : block.size = W * H * 2) (h : Filled block out (dy * W + dx)) :
    Filled block ((List.range 1).foldl (fun out c =>
          let srcOff := ((dy * W + dx) * 1 + c) * 2
          if srcOff + 2 <= block.size then
            let dstSample := ((seg.y.toNat + dy) * W + (seg.x.toNat + dx)) * 1 + c
            let dstOff := dstSample * 2
            copyBlockBytes out block dstOff srcOff 2
          else out) out) (dy * W + dx + 1) := by
  have hlt : (dy * W + dx) * 2 + 2 ≤ block.size := by
    rw [hb]
    have : dy * W + dx + 1 ≤ W * H := by
      have := Nat.mul_le_mul_right W (show dy + 1 ≤ H by omega)
      rw [Nat.succ_mul] at this; rw [Nat.mul_comm W H]; omega
    omega
  simp only [List.range_one, List.foldl_cons, List.foldl_nil, hx, hy, Nat.zero_add, Nat.mul_one,
    Nat.add_zero]
  rw [if_pos (by simpa using hlt), copyBlockBytes_two]
  rw [show (dy * W + dx) * 2 = 2 * (dy * W + dx) by omega]
  exact filled_step block out _ h (by omega)

theorem scatter_row (block : Array UInt8) (seg : Segment) (W H dy : Nat)
    (hx : seg.x.toNat = 0) (hy : seg.y.toNat = 0) (hdy : dy < H)
    (hb : block.size = W * H * 2) :
    ∀ n (out : Array UInt8), n ≤ W → Filled block out (dy * W) →
      Filled block ((List.range n).foldl (fun out dx =>
        let x := seg.x.toNat + dx
        let y := seg.y.toNat + dy
        if x < W && y < H then
          (List.range 1).foldl (fun out c =>
            let srcOff := ((dy * W + dx) * 1 + c) * 2
            if srcOff + 2 <= block.size then
              let dstSample := (y * W + x) * 1 + c
              let dstOff := dstSample * 2
              copyBlockBytes out block dstOff srcOff 2
            else out) out
        else out) out) (dy * W + n) := by
  intro n
  induction n with
  | zero => intro out _ h; simpa using h
  | succ n ih =>
    intro out hn h
    rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hf := ih out (by omega) h
    simp only [hx, hy, Nat.zero_add, show n < W by omega, show dy < H from hdy, decide_true,
      Bool.and_self, if_true]
    have := scatter_pixel block _ seg W H dy n hx hy (by omega) hdy hb hf
    rw [show dy * W + (n + 1) = dy * W + n + 1 by omega]
    simpa [hx, hy, hdy] using this

theorem scatter_rows (block : Array UInt8) (seg : Segment) (W H : Nat)
    (hx : seg.x.toNat = 0) (hy : seg.y.toNat = 0) (hb : block.size = W * H * 2) :
    ∀ m (out : Array UInt8), m ≤ H → Filled block out 0 →
      Filled block ((List.range m).foldl (fun out dy =>
        (List.range W).foldl (fun out dx =>
          let x := seg.x.toNat + dx
          let y := seg.y.toNat + dy
          if x < W && y < H then
            (List.range 1).foldl (fun out c =>
              let srcOff := ((dy * W + dx) * 1 + c) * 2
              if srcOff + 2 <= block.size then
                let dstSample := (y * W + x) * 1 + c
                let dstOff := dstSample * 2
                copyBlockBytes out block dstOff srcOff 2
              else out) out
          else out) out) out) (m * W) := by
  intro m
  induction m with
  | zero => intro out _ h; simpa using h
  | succ m ih =>
    intro out hm h
    rw [show List.range (m + 1) = List.range m ++ [m] from List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hf := ih out (by omega) h
    have := scatter_row block seg W H m hx hy (by omega) hb W _ (Nat.le_refl _) hf
    rw [show (m + 1) * W = m * W + W by rw [Nat.succ_mul]]
    exact this

theorem filled_full (block out : Array UInt8) (W H : Nat) (hb : block.size = W * H * 2)
    (h : Filled block out (H * W)) : out = block := by
  obtain ⟨hs, hk⟩ := h
  apply Array.ext hs
  intro k h1 h2
  have := hk k h1
  rw [getElem!_pos _ k h1, if_pos (by rw [Nat.mul_comm H W]; omega),
    getElem!_pos _ k h2] at this
  exact this

/-- **Scatter identity.** One full-image strip at the origin, one sample per
pixel, two bytes per sample: scattering into the zeroed output returns the
block. -/
theorem scatterBlock_full (block : Array UInt8) (seg : Segment) (W H : Nat)
    (hx : seg.x.toNat = 0) (hy : seg.y.toNat = 0) (hb : block.size = W * H * 2) :
    scatterBlock (Array.replicate (W * H * 1 * 2) 0) block seg W H 1 1 2 W H false = block := by
  apply filled_full block _ W H hb
  have h0 : Filled block (Array.replicate (W * H * 1 * 2) 0) 0 := by
    refine ⟨by simp [hb], fun k hk => ?_⟩
    simp only [Array.size_replicate] at hk
    rw [getElem!_pos _ k (by simpa using hk)]
    simp
  have := scatter_rows block seg W H hx hy hb H _ (Nat.le_refl _) h0
  unfold scatterBlock scatterBlockWith
  simpa using this

end Dng
