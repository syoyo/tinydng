import Dng.Codec.Lzw

/-!
# TIFF LZW decoder properties

Machine-checked bounds for `lzwReadCode`, `lzwExpand`, and `lzwDecode`:
* bit-reader cursor advances by exactly `codeSize` bits and returns a
  `codeSize`-bit value (`< 2 ^ codeSize`),
* dictionary expansion produces a non-empty byte array,
* `lzwDecode` never produces more than `outCap` bytes when `0 < outCap`.
-/

namespace Dng

private theorem foldl_push_array_size (s : Array UInt8) (out : Array UInt8) :
    (s.foldl (fun a v => a.push v) out).size = out.size + s.size := by
  rw [← Array.foldl_toList]
  have h : ∀ (l : List UInt8) (acc : Array UInt8),
      (l.foldl (fun a v => a.push v) acc).size = acc.size + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp [List.foldl_cons]
  simpa [Array.length_toList] using h s.toList out

theorem lzwReadCode_go_pos (input : ByteArray) :
    ∀ (fuel pos acc code pos' : Nat),
      lzwReadCode.go input fuel pos acc = some (code, pos') →
      pos' = pos + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos acc code pos' h
    simp [lzwReadCode.go] at h
    omega
  | succ f ih =>
    intro pos acc code pos' h
    unfold lzwReadCode.go at h
    cases hb : lzwBitAt input pos with
    | none => simp [hb] at h
    | some bit =>
      simp only [hb] at h
      have hp := ih (pos + 1) _ code pos' h
      omega

theorem lzwReadCode_pos {input : ByteArray} {bitpos codeSize code pos' : Nat}
    (h : lzwReadCode input bitpos codeSize = some (code, pos')) :
    pos' = bitpos + codeSize :=
  lzwReadCode_go_pos input codeSize bitpos 0 code pos' h

theorem lzwReadCode_go_lt (input : ByteArray) :
    ∀ (fuel pos acc code pos' : Nat),
      lzwReadCode.go input fuel pos acc = some (code, pos') →
      code < (acc + 1) * 2 ^ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro pos acc code pos' h
    simp [lzwReadCode.go] at h
    omega
  | succ f ih =>
    intro pos acc code pos' h
    unfold lzwReadCode.go at h
    cases hb : lzwBitAt input pos with
    | none => simp [hb] at h
    | some bit =>
      simp only [hb] at h
      have hlt := ih (pos + 1) (acc * 2 + if bit then 1 else 0) code pos' h
      have hbit : (if bit then 1 else 0) ≤ 1 := by cases bit <;> decide
      have hmul : (acc * 2 + (if bit then 1 else 0) + 1) ≤ (acc + 1) * 2 := by omega
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
      calc code < (acc * 2 + (if bit then 1 else 0) + 1) * 2 ^ f := hlt
        _ ≤ ((acc + 1) * 2) * 2 ^ f := Nat.mul_le_mul_right _ hmul
        _ = (acc + 1) * 2 ^ (f + 1) := by rw [hpow, Nat.mul_assoc]

theorem lzwReadCode_lt {input : ByteArray} {bitpos codeSize code pos' : Nat}
    (h : lzwReadCode input bitpos codeSize = some (code, pos')) :
    code < 2 ^ codeSize := by
  have hlt := lzwReadCode_go_lt input codeSize bitpos 0 code pos' h
  simpa using hlt

theorem lzwExpand_go_nonempty (pfx : Array Nat) (sfx : Array UInt8) :
    ∀ (fuel c : Nat) (acc s : Array UInt8),
      lzwExpand.go pfx sfx fuel c acc = some s →
      0 < s.size := by
  intro fuel
  induction fuel with
  | zero =>
    intro c acc s h
    simp [lzwExpand.go] at h
  | succ f ih =>
    intro c acc s h
    unfold lzwExpand.go at h
    by_cases h256 : c < 256
    · simp only [h256, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [Array.size_reverse]
      omega
    · simp only [h256, ↓reduceIte] at h
      by_cases h4096 : c < 4096
      · simp only [h4096, ↓reduceIte] at h
        exact ih (pfx[c]!) (acc.push (sfx[c]!)) s h
      · simp [h4096] at h

theorem lzwExpand_nonempty {pfx : Array Nat} {sfx : Array UInt8} {code : Nat}
    {s : Array UInt8} (h : lzwExpand pfx sfx code = some s) :
    0 < s.size :=
  lzwExpand_go_nonempty pfx sfx 4096 code #[] s h

theorem lzwDecode_go_size_le (input : ByteArray) (outCap : Nat) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat)
      (out : Array UInt8) (pfx : Array Nat) (sfx : Array UInt8) (out' : Array UInt8),
      out.size ≤ outCap →
      lzwDecode.go input outCap fuel bitpos nextCode codeSize prev out pfx sfx = some out' →
      out'.size ≤ outCap := by
  intro fuel
  induction fuel with
  | zero =>
    intro bitpos nextCode codeSize prev out pfx sfx out' hle h
    simp [lzwDecode.go] at h
    subst h
    exact hle
  | succ f ih =>
    intro bitpos nextCode codeSize prev out pfx sfx out' hle h
    unfold lzwDecode.go at h
    by_cases hdone : (out.size >= outCap && outCap != 0) = true
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hle
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at h
      cases hrc : lzwReadCode input bitpos codeSize with
      | none =>
        simp only [hrc, Option.some.injEq] at h
        subst h
        exact hle
      | some cp =>
        rcases cp with ⟨code, bitpos1⟩
        simp only [hrc] at h
        by_cases h257 : (code == 257) = true
        · simp only [h257, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact hle
        · simp only [h257, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h256 : (code == 256) = true
          · simp only [h256, ↓reduceIte] at h
            exact ih bitpos1 258 9 4096 out pfx sfx out' hle h
          · simp only [h256, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hprev : (prev == 4096) = true
            · simp only [hprev, ↓reduceIte] at h
              by_cases hc256 : code ≥ 256
              · simp [hc256] at h
              · simp only [hc256, ↓reduceIte] at h
                by_cases hfull : out.size + 1 > outCap
                · simp [hfull] at h
                · simp only [hfull, ↓reduceIte] at h
                  have hle1 : (out.push (UInt8.ofNat code)).size ≤ outCap := by
                    simp [Array.size_push]
                    omega
                  exact ih bitpos1 nextCode codeSize code (out.push (UInt8.ofNat code)) pfx sfx out' hle1 h
            · simp only [hprev, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hbad : (!(code == nextCode) && code > nextCode) = true
              · simp [hbad] at h
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hkw : (code == nextCode) = true
                · simp only [hkw, ↓reduceIte] at h
                  split at h
                  · contradiction
                  · rename_i s hexp
                    cases hfc : lzwFirstChar pfx prev <;> simp only [hfc] at h
                    · split at h
                      · contradiction
                      · rename_i hfull
                        have hle1 : (s.foldl (fun (a : Array UInt8) (v : UInt8) => a.push v) out).size ≤ outCap := by
                          rw [foldl_push_array_size]; omega
                        split at h
                        · exact ih bitpos1 (nextCode + 1) _ code _ _ _ out' hle1 h
                        · exact ih bitpos1 nextCode codeSize code _ pfx sfx out' hle1 h
                    · rename_i fc
                      split at h
                      · contradiction
                      · rename_i hfull
                        have hle1 : ((s.push fc).foldl (fun (a : Array UInt8) (v : UInt8) => a.push v) out).size ≤ outCap := by
                          rw [foldl_push_array_size]; omega
                        split at h
                        · exact ih bitpos1 (nextCode + 1) _ code _ _ _ out' hle1 h
                        · exact ih bitpos1 nextCode codeSize code _ pfx sfx out' hle1 h
                · simp only [hkw, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · contradiction
                  · rename_i s hexp
                    split at h
                    · contradiction
                    · rename_i hfull
                      have hle1 : (s.foldl (fun (a : Array UInt8) (v : UInt8) => a.push v) out).size ≤ outCap := by
                        rw [foldl_push_array_size]
                        omega
                      split at h
                      · exact ih bitpos1 (nextCode + 1) _ code _ _ _ out' hle1 h
                      · exact ih bitpos1 nextCode codeSize code _ pfx sfx out' hle1 h

/-- `lzwDecode` never produces more than `outCap` bytes. -/
theorem lzwDecode_size_le {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    out.size ≤ outCap := by
  exact lzwDecode_go_size_le input outCap (input.size * 8 + outCap + 16) 0 258 9 4096
    #[] (Array.replicate 4096 0) (Array.replicate 4096 0) out (Nat.zero_le _) h

/-- The first byte of an expansion is the dictionary chain's root character. -/
theorem lzw_first_eq (pfx : Array Nat) (sfx : Array UInt8) :
    ∀ (fuel c : Nat) (acc : Array UInt8),
      (lzwExpand.go pfx sfx fuel c acc).map (fun s => s[0]!) =
        lzwFirstChar.go pfx fuel c := by
  intro fuel
  induction fuel with
  | zero =>
    intro c acc
    rfl
  | succ f ih =>
    intro c acc
    unfold lzwExpand.go lzwFirstChar.go
    split
    · rename_i hc
      have h0 : (acc.push (UInt8.ofNat c)).reverse[0]! = UInt8.ofNat c := by
        rw [Array.reverse_push, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?,
          Array.getElem?_append_left (by simp)]
        simp
      show some ((acc.push (UInt8.ofNat c)).reverse[0]!) = some (UInt8.ofNat c)
      rw [h0]
    · split
      · exact ih _ _
      · rfl

/-- The first byte of the expansion is the first-character query. -/
theorem lzwFirstChar_expand (pfx : Array Nat) (sfx : Array UInt8) (code : Nat)
    (s : Array UInt8) (h : lzwExpand pfx sfx code = some s) :
    lzwFirstChar pfx code = some s[0]! := by
  have hmain := lzw_first_eq pfx sfx 4096 code #[]
  unfold lzwExpand at h
  rw [h] at hmain
  show lzwFirstChar.go pfx 4096 code = some s[0]!
  simpa using hmain.symm


/-- Fuel-bounded dictionary chain content: the bytes a code expands to,
following `pfx`/`sfx` until a root code. -/
def lzwChain (pfx : Array Nat) (sfx : Array UInt8) : Nat → Nat → List UInt8
  | 0, _ => []
  | f + 1, c =>
    if c < 256 then [UInt8.ofNat c]
    else if c < 4096 then lzwChain pfx sfx f (pfx[c]!) ++ [sfx[c]!]
    else []

theorem lzwChain_succ (pfx : Array Nat) (sfx : Array UInt8) (f c : Nat) :
    lzwChain pfx sfx (f + 1) c =
      (if c < 256 then [UInt8.ofNat c]
       else if c < 4096 then lzwChain pfx sfx f (pfx[c]!) ++ [sfx[c]!]
       else []) := rfl

/-- The expansion is the dictionary chain content followed by the reversed
accumulator. -/
theorem lzw_expand_content (pfx : Array Nat) (sfx : Array UInt8) :
    ∀ (fuel c : Nat) (acc s : Array UInt8),
      lzwExpand.go pfx sfx fuel c acc = some s →
      s.toList = lzwChain pfx sfx fuel c ++ acc.reverse.toList := by
  intro fuel
  induction fuel with
  | zero =>
    intro c acc s h
    simp [lzwExpand.go] at h
  | succ f ih =>
    intro c acc s h
    unfold lzwExpand.go at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      rw [lzwChain_succ, if_pos hc, Array.reverse_push]
      simp
    · split at h
      · rename_i hc1 hc2
        have hrec := ih (pfx[c]!) (acc.push (sfx[c]!)) s h
        rw [lzwChain_succ, if_neg hc1, if_pos hc2, hrec, Array.reverse_push]
        simp [List.append_assoc]
      · rename_i hc1 hc2
        simp [lzwExpand.go] at h

theorem lzwExpand_content (pfx : Array Nat) (sfx : Array UInt8) (code : Nat)
    (s : Array UInt8) (h : lzwExpand pfx sfx code = some s) :
    s.toList = lzwChain pfx sfx 4096 code := by
  have hmain := lzw_expand_content pfx sfx 4096 code #[] s
  unfold lzwExpand at h
  rw [h] at hmain
  simpa using hmain

/-- A well-formed dictionary (entries point at smaller codes) makes any code
below 4096 expand successfully. -/
theorem lzwExpand_some {pfx : Array Nat} {sfx : Array UInt8}
    (hwf : ∀ c, 256 ≤ c → c < 4096 → pfx[c]! < c) :
    ∀ c < 4096, ∃ s, lzwExpand pfx sfx c = some s := by
  have hgen : ∀ fuel c acc, c < 4096 → c + 1 ≤ fuel →
      ∃ s, lzwExpand.go pfx sfx fuel c acc = some s := by
    intro fuel
    induction fuel with
    | zero => intro c acc hc h; omega
    | succ f ih =>
      intro c acc hc hfuel
      unfold lzwExpand.go
      by_cases h1 : c < 256
      · rw [if_pos h1]
        exact ⟨_, rfl⟩
      · rw [if_neg h1]
        by_cases h2 : c < 4096
        · rw [if_pos h2]
          have hlt := hwf c (by omega) hc
          exact ih _ _ (by omega) (by omega)
        · rw [if_neg h2]
          exfalso
          omega
  intro c hc
  unfold lzwExpand
  exact hgen 4096 c #[] hc (by omega)


/-- A dictionary update `pfx[nextCode] := prev` with `prev < nextCode` keeps
well-formedness (entries above 255 point at smaller codes). -/
theorem dict_set_ok {pfx : Array Nat}
    (hwf : ∀ c, 256 ≤ c → c < 4096 → pfx[c]! < c)
    {nextCode prev : Nat} (hprev : prev < nextCode) (hnext : nextCode < 4096)
    (hsize : pfx.size = 4096) :
    ∀ c, 256 ≤ c → c < 4096 → (pfx.set! nextCode prev)[c]! < c := by
  intro c hc1 hc2
  by_cases h : c = nextCode
  · subst h
    rw [Array.getElem!_set!_self _ _ _ (by omega)]
    exact hprev
  · rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
    exact hwf c hc1 hc2


/-- The dictionary chain content has at most one byte per unit of fuel. -/
theorem lzwChain_length_le (pfx : Array Nat) (sfx : Array UInt8) :
    ∀ (fuel c : Nat), (lzwChain pfx sfx fuel c).length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro c
    simp [lzwChain]
  | succ f ih =>
    intro c
    rw [lzwChain_succ]
    split
    · simp
    · split
      · simp only [List.length_append, List.length_singleton]
        have := ih (pfx[c]!)
        omega
      · simp


end Dng
