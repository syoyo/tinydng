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
theorem lzwExpand_some {pfx : Array Nat} {sfx : Array UInt8} {nextCode : Nat}
    (hwf : ∀ c, 256 ≤ c → c < nextCode → pfx[c]! < c) (hle : nextCode ≤ 4096) :
    ∀ c < nextCode, ∃ s, lzwExpand pfx sfx c = some s := by
  have hgen : ∀ fuel c acc, c < nextCode → c + 1 ≤ fuel →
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
        · exfalso
          omega
  intro c hc
  unfold lzwExpand
  exact hgen 4096 c #[] hc (by omega)

/-- A dictionary update `pfx[nextCode] := prev` with `prev < nextCode` keeps
well-formedness (entries above 255 point at smaller codes). -/
theorem dict_set_ok {pfx : Array Nat} {nextCode prev : Nat}
    (hwf : ∀ c, 256 ≤ c → c < nextCode → pfx[c]! < c)
    (hprev : prev < nextCode) (hnext : nextCode < 4096)
    (hsize : pfx.size = 4096) :
    ∀ c, 256 ≤ c → c < nextCode + 1 → (pfx.set! nextCode prev)[c]! < c := by
  intro c hc1 hc2
  by_cases h : c = nextCode
  · subst h
    rw [Array.getElem!_set!_self _ _ _ (by omega)]
    exact hprev
  · rw [Array.getElem!_set!_ne _ _ _ _ (Ne.symm h)]
    have hle : c ≤ nextCode := Nat.lt_succ_iff.mp hc2
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact hwf c hc1 hlt
    · exact absurd heq h

/-- Loop invariant of the LZW decoder's dictionary: 4096 entries, codes in
range, and every entry above 255 points at a smaller code. -/
def LzwInv (nextCode prev : Nat) (pfx : Array Nat) : Prop :=
  pfx.size = 4096 ∧ 258 ≤ nextCode ∧ nextCode ≤ 4096 ∧
    (prev = 4096 ∨ prev < nextCode) ∧
    ∀ c, 256 ≤ c → c < nextCode → pfx[c]! < c

theorem lzwInv_init : LzwInv 258 4096 (Array.replicate 4096 0) := by
  refine ⟨by simp, by omega, by omega, Or.inl rfl, fun c hc hlt => ?_⟩
  have h1 : c < 4096 := by omega
  simp [h1]
  omega

/-- A clear-code reset restores the initial dictionary state. -/
theorem lzwInv_reset {nextCode prev : Nat} {pfx : Array Nat} (hinv : LzwInv nextCode prev pfx) :
    LzwInv 258 4096 pfx := by
  obtain ⟨hsz, hge, _, _, hwf⟩ := hinv
  exact ⟨hsz, by omega, by omega, Or.inl rfl, fun c hc hlt => hwf c hc (by omega)⟩

/-- Adding a dictionary entry keeps the invariant. -/
theorem lzwInv_set {nextCode prev code : Nat} {pfx : Array Nat}
    (hinv : LzwInv nextCode prev pfx) (hprev : prev < nextCode) (hnext : nextCode < 4096)
    (hcode : code ≤ nextCode) :
    LzwInv (nextCode + 1) code (pfx.set! nextCode prev) := by
  obtain ⟨hsz, hge, hle, hpv, hwf⟩ := hinv
  refine ⟨?_, by omega, by omega, Or.inr (by omega), ?_⟩
  · rw [Array.size_set!]
    exact hsz
  · intro c hc hlt
    exact dict_set_ok (pfx := pfx) hwf hprev hnext hsz c hc (by omega)

/-- Advancing `prev` without a dictionary update. -/
theorem lzwInv_prev {nextCode prev code : Nat} {pfx : Array Nat}
    (hinv : LzwInv nextCode prev pfx) (hnext : nextCode = 4096) (hcode : code ≤ nextCode) :
    LzwInv nextCode code pfx := by
  obtain ⟨hsz, hge, hle, hpv, hwf⟩ := hinv
  by_cases hc : code < nextCode
  · exact ⟨hsz, hge, hle, Or.inr hc, hwf⟩
  · exact ⟨hsz, hge, hle, Or.inl (by omega), hwf⟩


/-- Under the loop invariant the decoder's expansion always succeeds: the code
being expanded is below the dictionary's valid range. -/
theorem lzw_expand_some {pfx : Array Nat} {sfx : Array UInt8} {nextCode prev code : Nat}
    (hinv : LzwInv nextCode prev pfx) (hprev : prev ≠ 4096) (hcode : code ≤ nextCode) :
    ∃ s, lzwExpand pfx sfx (if code == nextCode then prev else code) = some s := by
  obtain ⟨hsz, hge, hle, hpv, hwf⟩ := hinv
  by_cases h : code == nextCode
  · rw [if_pos h]
    rcases hpv with hp | hp
    · exact absurd hp hprev
    · exact lzwExpand_some hwf hle prev (by omega)
  · rw [if_neg h]
    rw [beq_iff_eq] at h
    exact lzwExpand_some hwf hle code (by omega)


theorem foldl_push_array_toList (s : Array UInt8) (out : Array UInt8) :
    (s.foldl (fun a v => a.push v) out).toList = out.toList ++ s.toList := by
  rw [← Array.foldl_toList]
  have h : ∀ (l : List UInt8) (acc : Array UInt8),
      (l.foldl (fun a v => a.push v) acc).toList = acc.toList ++ l := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp
  exact h s.toList out


/-- The LZW decoder only appends to its output buffer. -/
theorem lzwDecode_go_prefix (input : ByteArray) (outCap : Nat) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat)
      (out : Array UInt8) (pfx : Array Nat) (sfx : Array UInt8) (out' : Array UInt8),
      lzwDecode.go input outCap fuel bitpos nextCode codeSize prev out pfx sfx = some out' →
      ∃ l, out'.toList = out.toList ++ l := by
  intro fuel
  induction fuel with
  | zero =>
    intro bitpos nextCode codeSize prev out pfx sfx out' h
    simp [lzwDecode.go] at h
    subst h
    exact ⟨[], by simp⟩
  | succ f ih =>
    intro bitpos nextCode codeSize prev out pfx sfx out' h
    unfold lzwDecode.go at h
    by_cases hdone : (out.size >= outCap && outCap != 0) = true
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at h
      cases hrc : lzwReadCode input bitpos codeSize with
      | none =>
        simp only [hrc, Option.some.injEq] at h
        subst h
        exact ⟨[], by simp⟩
      | some cp =>
        rcases cp with ⟨code, bitpos1⟩
        simp only [hrc] at h
        by_cases h257 : (code == 257) = true
        · simp only [h257, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨[], by simp⟩
        · simp only [h257, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h256 : (code == 256) = true
          · simp only [h256, ↓reduceIte] at h
            exact ih bitpos1 258 9 4096 out pfx sfx out' h
          · simp only [h256, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hprev : (prev == 4096) = true
            · simp only [hprev, ↓reduceIte] at h
              by_cases hc256 : code ≥ 256
              · simp [hc256] at h
              · simp only [hc256, ↓reduceIte] at h
                by_cases hfull : out.size + 1 > outCap
                · simp [hfull] at h
                · simp only [hfull, ↓reduceIte] at h
                  obtain ⟨l, hl⟩ := ih bitpos1 nextCode codeSize code
                    (out.push (UInt8.ofNat code)) pfx sfx out' h
                  exact ⟨UInt8.ofNat code :: l, by rw [hl]; simp⟩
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
                        split at h
                        · obtain ⟨l, hl⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                          exact ⟨s.toList ++ l, by rw [hl]; rw [foldl_push_array_toList]; rw [List.append_assoc]⟩
                        · obtain ⟨l, hl⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                          exact ⟨s.toList ++ l, by rw [hl]; rw [foldl_push_array_toList]; rw [List.append_assoc]⟩
                    · rename_i fc
                      split at h
                      · contradiction
                      · rename_i hfull
                        split at h
                        · obtain ⟨l, hl⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                          exact ⟨(s.push fc).toList ++ l, by rw [hl]; rw [foldl_push_array_toList]; rw [List.append_assoc]⟩
                        · obtain ⟨l, hl⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                          exact ⟨(s.push fc).toList ++ l, by rw [hl]; rw [foldl_push_array_toList]; rw [List.append_assoc]⟩
                · simp only [hkw, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · contradiction
                  · rename_i s hexp
                    split at h
                    · contradiction
                    · rename_i hfull
                      split at h
                      · obtain ⟨l, hl⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                        exact ⟨s.toList ++ l, by rw [hl]; rw [foldl_push_array_toList]; rw [List.append_assoc]⟩
                      · obtain ⟨l, hl⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                        exact ⟨s.toList ++ l, by rw [hl]; rw [foldl_push_array_toList]; rw [List.append_assoc]⟩


/-- A code below 256 expands to its single byte. -/
theorem lzwExpand_byte (pfx : Array Nat) (sfx : Array UInt8) (c : Nat) (hc : c < 256) :
    lzwExpand pfx sfx c = some #[UInt8.ofNat c] := by
  unfold lzwExpand lzwExpand.go
  rw [if_pos hc]
  rw [Array.reverse_push]
  simp

/-- A chunk of a decoded stream is a dictionary expansion, possibly with the
KwKwK first character appended. -/
def ChunkOk (c : List UInt8) : Prop :=
  (∃ pfx0 sfx0 code, lzwExpand pfx0 sfx0 code = some c.toArray) ∨
  (∃ pfx0 sfx0 code s fc, lzwExpand pfx0 sfx0 code = some s ∧
    lzwFirstChar pfx0 code = some fc ∧ c = s.toList ++ [fc])

theorem lzwDecode_go_chunks (input : ByteArray) (outCap : Nat) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat)
      (out : Array UInt8) (pfx : Array Nat) (sfx : Array UInt8) (out' : Array UInt8),
      lzwDecode.go input outCap fuel bitpos nextCode codeSize prev out pfx sfx = some out' →
      ∃ chunks : List (List UInt8), out'.toList = out.toList ++ chunks.flatten ∧ ∀ c ∈ chunks, ChunkOk c := by
  intro fuel
  induction fuel with
  | zero =>
    intro bitpos nextCode codeSize prev out pfx sfx out' h
    simp [lzwDecode.go] at h
    subst h
    exact ⟨[], by simp, fun c hc => absurd hc (by simp)⟩
  | succ f ih =>
    intro bitpos nextCode codeSize prev out pfx sfx out' h
    unfold lzwDecode.go at h
    by_cases hdone : (out.size >= outCap && outCap != 0) = true
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp, fun c hc => absurd hc (by simp)⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at h
      cases hrc : lzwReadCode input bitpos codeSize with
      | none =>
        simp only [hrc, Option.some.injEq] at h
        subst h
        exact ⟨[], by simp, fun c hc => absurd hc (by simp)⟩
      | some cp =>
        rcases cp with ⟨code, bitpos1⟩
        simp only [hrc] at h
        by_cases h257 : (code == 257) = true
        · simp only [h257, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨[], by simp, fun c hc => absurd hc (by simp)⟩
        · simp only [h257, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h256 : (code == 256) = true
          · simp only [h256, ↓reduceIte] at h
            exact ih bitpos1 258 9 4096 out pfx sfx out' h
          · simp only [h256, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hprev : (prev == 4096) = true
            · simp only [hprev, ↓reduceIte] at h
              by_cases hc256 : code ≥ 256
              · simp [hc256] at h
              · simp only [hc256, ↓reduceIte] at h
                by_cases hfull : out.size + 1 > outCap
                · simp [hfull] at h
                · simp only [hfull, ↓reduceIte] at h
                  obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 nextCode codeSize code
                    (out.push (UInt8.ofNat code)) pfx sfx out' h
                  exact ⟨[UInt8.ofNat code] :: chunks, by rw [hc1]; simp [List.flatten_cons], fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hc
                    · exact Or.inl ⟨pfx, sfx, code, lzwExpand_byte pfx sfx code (by omega)⟩
                    · exact hc2 c hc⟩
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
                        split at h
                        · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                          exact ⟨s.toList :: chunks, by rw [hc1]; rw [foldl_push_array_toList]; rw [List.flatten_cons]; rw [List.append_assoc], fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inl ⟨pfx, sfx, _, by simpa using hexp⟩
                          · exact hc2 c hc⟩
                        · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                          exact ⟨s.toList :: chunks, by rw [hc1]; rw [foldl_push_array_toList]; rw [List.flatten_cons]; rw [List.append_assoc], fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inl ⟨pfx, sfx, _, by simpa using hexp⟩
                          · exact hc2 c hc⟩
                    · rename_i fc
                      split at h
                      · contradiction
                      · rename_i hfull
                        split at h
                        · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                          exact ⟨(s.push fc).toList :: chunks, by rw [hc1]; rw [foldl_push_array_toList]; rw [List.flatten_cons]; rw [List.append_assoc], fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inr ⟨pfx, sfx, _, s, fc, hexp, hfc, Array.toList_push⟩
                          · exact hc2 c hc⟩
                        · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                          exact ⟨(s.push fc).toList :: chunks, by rw [hc1]; rw [foldl_push_array_toList]; rw [List.flatten_cons]; rw [List.append_assoc], fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inr ⟨pfx, sfx, _, s, fc, hexp, hfc, Array.toList_push⟩
                          · exact hc2 c hc⟩
                · simp only [hkw, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · contradiction
                  · rename_i s hexp
                    split at h
                    · contradiction
                    · rename_i hfull
                      split at h
                      · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                        exact ⟨s.toList :: chunks, by rw [hc1]; rw [foldl_push_array_toList]; rw [List.flatten_cons]; rw [List.append_assoc], fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inl ⟨pfx, sfx, _, by simpa using hexp⟩
                          · exact hc2 c hc⟩
                      · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                        exact ⟨s.toList :: chunks, by rw [hc1]; rw [foldl_push_array_toList]; rw [List.flatten_cons]; rw [List.append_assoc], fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inl ⟨pfx, sfx, _, by simpa using hexp⟩
                          · exact hc2 c hc⟩


/-- The public LZW decoder's output is a concatenation of expansion chunks. -/
theorem lzwDecode_chunks {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8), out.toList = chunks.flatten ∧ ∀ c ∈ chunks, ChunkOk c := by
  rw [lzwDecode] at h
  obtain ⟨chunks, hc1, hc2⟩ := lzwDecode_go_chunks input outCap _ 0 258 9 4096 #[] _ _ out h
  exact ⟨chunks, by simpa using hc1, hc2⟩

/-- A chunk of a decoded stream is a dictionary expansion, possibly with the
KwKwK first character appended. -/
def ChunkOkCode (code : Nat) (c : List UInt8) : Prop :=
  (∃ pfx0 sfx0, lzwExpand pfx0 sfx0 code = some c.toArray) ∨
  (∃ pfx0 sfx0 s fc, lzwExpand pfx0 sfx0 code = some s ∧
    lzwFirstChar pfx0 code = some fc ∧ c = s.toList ++ [fc])

theorem lzwDecode_go_chunks_code (input : ByteArray) (outCap : Nat) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat)
      (out : Array UInt8) (pfx : Array Nat) (sfx : Array UInt8) (out' : Array UInt8),
      lzwDecode.go input outCap fuel bitpos nextCode codeSize prev out pfx sfx = some out' →
      ∃ chunks : List (List UInt8 × Nat), out'.toList = out.toList ++ (chunks.map Prod.fst).flatten ∧ ∀ p ∈ chunks, ChunkOkCode p.2 p.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro bitpos nextCode codeSize prev out pfx sfx out' h
    simp [lzwDecode.go] at h
    subst h
    exact ⟨[], by simp, fun p hp => absurd hp (by simp)⟩
  | succ f ih =>
    intro bitpos nextCode codeSize prev out pfx sfx out' h
    unfold lzwDecode.go at h
    by_cases hdone : (out.size >= outCap && outCap != 0) = true
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp, fun p hp => absurd hp (by simp)⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at h
      cases hrc : lzwReadCode input bitpos codeSize with
      | none =>
        simp only [hrc, Option.some.injEq] at h
        subst h
        exact ⟨[], by simp, fun p hp => absurd hp (by simp)⟩
      | some cp =>
        rcases cp with ⟨code, bitpos1⟩
        simp only [hrc] at h
        by_cases h257 : (code == 257) = true
        · simp only [h257, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨[], by simp, fun p hp => absurd hp (by simp)⟩
        · simp only [h257, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h256 : (code == 256) = true
          · simp only [h256, ↓reduceIte] at h
            exact ih bitpos1 258 9 4096 out pfx sfx out' h
          · simp only [h256, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hprev : (prev == 4096) = true
            · simp only [hprev, ↓reduceIte] at h
              by_cases hc256 : code ≥ 256
              · simp [hc256] at h
              · simp only [hc256, ↓reduceIte] at h
                by_cases hfull : out.size + 1 > outCap
                · simp [hfull] at h
                · simp only [hfull, ↓reduceIte] at h
                  obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 nextCode codeSize code
                    (out.push (UInt8.ofNat code)) pfx sfx out' h
                  exact ⟨([UInt8.ofNat code], code) :: chunks, by rw [hc1, Array.toList_push, List.append_assoc]; rfl, fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hc
                    · exact Or.inl ⟨pfx, sfx, lzwExpand_byte pfx sfx code (by omega)⟩
                    · exact hc2 c hc⟩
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
                        split at h
                        · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                          exact ⟨(s.toList, _) :: chunks, by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl, fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inl ⟨pfx, sfx, by simpa using hexp⟩
                          · exact hc2 c hc⟩
                        · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                          exact ⟨(s.toList, _) :: chunks, by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl, fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inl ⟨pfx, sfx, by simpa using hexp⟩
                          · exact hc2 c hc⟩
                    · rename_i fc
                      split at h
                      · contradiction
                      · rename_i hfull
                        split at h
                        · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                          exact ⟨((s.push fc).toList, prev) :: chunks, by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl, fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inr ⟨pfx, sfx, s, fc, hexp, hfc, Array.toList_push⟩
                          · exact hc2 c hc⟩
                        · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                          exact ⟨((s.push fc).toList, prev) :: chunks, by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl, fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inr ⟨pfx, sfx, s, fc, hexp, hfc, Array.toList_push⟩
                          · exact hc2 c hc⟩
                · simp only [hkw, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · contradiction
                  · rename_i s hexp
                    split at h
                    · contradiction
                    · rename_i hfull
                      split at h
                      · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out' h
                        exact ⟨(s.toList, _) :: chunks, by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl, fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inl ⟨pfx, sfx, by simpa using hexp⟩
                          · exact hc2 c hc⟩
                      · obtain ⟨chunks, hc1, hc2⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out' h
                        exact ⟨(s.toList, _) :: chunks, by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl, fun c hc => by
                          rcases List.mem_cons.mp hc with rfl | hc
                          · exact Or.inl ⟨pfx, sfx, by simpa using hexp⟩
                          · exact hc2 c hc⟩
/-- The public LZW decoder's output is a concatenation of expansion chunks,
each tagged with a code it is derived from. -/
theorem lzwDecode_chunks_code {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat), out.toList = (chunks.map Prod.fst).flatten ∧
      ∀ p ∈ chunks, ChunkOkCode p.2 p.1 := by
  rw [lzwDecode] at h
  obtain ⟨chunks, hc1, hc2⟩ := lzwDecode_go_chunks_code input outCap _ 0 258 9 4096 #[] _ _ out h
  exact ⟨chunks, by simpa using hc1, hc2⟩

/-- The decoder's bad-code check failing bounds the read code by `nextCode`. -/
theorem code_le_of_not_bad {code nextCode : Nat}
    (hbad : ¬ ((!(code == nextCode) && code > nextCode) = true)) : code ≤ nextCode := by
  by_cases hle : code ≤ nextCode
  · exact hle
  · exfalso
    have hgt : code > nextCode := by omega
    have hne : (code == nextCode) = false := by
      rw [Bool.eq_false_iff]
      simpa [beq_iff_eq] using (show code ≠ nextCode by omega)
    exact hbad (by simp [hgt, hne])

/-- Under the dictionary invariant and a non-initial `prev`, the previous code
is below `nextCode`. -/
theorem prev_lt_of_lzwInv {pfx : Array Nat} {nextCode prev : Nat}
    (hinv : LzwInv nextCode prev pfx) (hprev : ¬ (prev == 4096) = true) :
    prev < nextCode := by
  obtain ⟨_, _, _, hpv, _⟩ := hinv
  rcases hpv with e | lt
  · exact absurd (by simp [e]) hprev
  · exact lt



/-- With a well-formed dictionary, extra fuel does not change a chain: every
chain from `c` terminates within `c + 1` steps. -/
theorem lzwChain_stable {pfx : Array Nat} {sfx : Array UInt8} {nextCode : Nat}
    (hwf : ∀ c, 256 ≤ c → c < nextCode → pfx[c]! < c) (hle : nextCode ≤ 4096) :
    ∀ (c fuel : Nat), c < nextCode → c + 1 ≤ fuel →
      lzwChain pfx sfx fuel c = lzwChain pfx sfx (c + 1) c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro fuel hc hfuel
    by_cases h256 : c < 256
    · have h1 : lzwChain pfx sfx fuel c = [UInt8.ofNat c] := by
        cases fuel with
        | zero => omega
        | succ f => rw [show f + 1 = Nat.succ f from rfl, lzwChain_succ, if_pos h256]
      have h2 : lzwChain pfx sfx (c + 1) c = [UInt8.ofNat c] := by
        rw [lzwChain_succ, if_pos h256]
      rw [h1, h2]
    · have hc' : 256 ≤ c := by omega
      have hlt := hwf c hc' hc
      cases fuel with
      | zero => omega
      | succ f =>
        have h2 : lzwChain pfx sfx (c + 1) c = lzwChain pfx sfx c pfx[c]! ++ [sfx[c]!] := by
          rw [lzwChain_succ]
          rw [if_neg h256, if_pos (by omega : c < 4096)]
        rw [lzwChain_succ]
        rw [if_neg h256, if_pos (by omega : c < 4096)]
        rw [h2]
        exact congrArg (fun t => t ++ [sfx[c]!])
          ((ih (pfx[c]!) hlt f (by omega) (by omega)).trans
            (ih (pfx[c]!) hlt c (by omega) (by omega)).symm)

/-- Setting an entry above the reachable chain does not change the chain. -/
theorem lzwChain_set_eq {pfx : Array Nat} {sfx : Array UInt8} {nextCode prev : Nat}
    {fc : UInt8}
    (hwf : ∀ c, 256 ≤ c → c < nextCode → pfx[c]! < c) :
    ∀ (fuel c : Nat), c < nextCode →
      lzwChain (pfx.set! nextCode prev) (sfx.set! nextCode fc) fuel c =
        lzwChain pfx sfx fuel c := by
  intro fuel
  induction fuel with
  | zero => intro c _; rfl
  | succ f ih =>
    intro c hc
    rw [lzwChain_succ, lzwChain_succ]
    by_cases h256 : c < 256
    · rw [if_pos h256, if_pos h256]
    · rw [if_neg h256, if_neg h256]
      by_cases h4096 : c < 4096
      · rw [if_pos h4096, if_pos h4096]
        rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
        rw [Array.getElem!_set!_ne _ _ _ _ (by omega)]
        rw [ih (pfx[c]!) (by have := hwf c (by omega) hc; omega)]
      · rw [if_neg h4096, if_neg h4096]

/-- The KwKwK chunk: after inserting `pfx[nextCode] := prev` and
`sfx[nextCode] := fc`, expanding `nextCode` yields the expansion of `prev`
with `fc` appended. -/
theorem lzwExpand_kwkwk {pfx : Array Nat} {sfx : Array UInt8} {nextCode prev : Nat}
    (hinv : LzwInv nextCode prev pfx) (hnext : nextCode < 4096) (hprev : prev ≠ 4096)
    (hszf : sfx.size = 4096)
    {s : Array UInt8} (hexp : lzwExpand pfx sfx prev = some s)
    {fc : UInt8} (hfc : lzwFirstChar pfx prev = some fc) :
    lzwExpand (pfx.set! nextCode prev) (sfx.set! nextCode fc) nextCode = some (s.push fc) := by
  obtain ⟨hsz, hge, hle, hpv, hwf⟩ := hinv
  have hpl : prev < nextCode := by
    rcases hpv with hp | hp
    · exact absurd hp hprev
    · exact hp
  have hwf' : ∀ c, 256 ≤ c → c < nextCode + 1 → (pfx.set! nextCode prev)[c]! < c :=
    dict_set_ok hwf hpl hnext hsz
  obtain ⟨s', hs'⟩ := lzwExpand_some hwf' (by omega) nextCode (by omega)
  have hcont1 : s'.toList =
      lzwChain (pfx.set! nextCode prev) (sfx.set! nextCode fc) 4096 nextCode :=
    lzwExpand_content _ _ _ _ hs'
  have hcont2 : s.toList = lzwChain pfx sfx 4096 prev := lzwExpand_content _ _ _ _ hexp
  have hstable1 : lzwChain (pfx.set! nextCode prev) (sfx.set! nextCode fc) 4096 nextCode =
      lzwChain (pfx.set! nextCode prev) (sfx.set! nextCode fc) (nextCode + 1) nextCode :=
    lzwChain_stable hwf' (by omega) nextCode 4096 (by omega) (by omega)
  have hstep : lzwChain (pfx.set! nextCode prev) (sfx.set! nextCode fc) (nextCode + 1) nextCode =
      lzwChain (pfx.set! nextCode prev) (sfx.set! nextCode fc) nextCode prev ++ [fc] := by
    rw [lzwChain_succ, if_neg (by omega : ¬ nextCode < 256),
      if_pos (by omega : nextCode < 4096),
      Array.getElem!_set!_self _ _ _ (by omega),
      Array.getElem!_set!_self _ _ _ (by omega)]
  have hset : lzwChain (pfx.set! nextCode prev) (sfx.set! nextCode fc) nextCode prev =
      lzwChain pfx sfx nextCode prev :=
    lzwChain_set_eq (sfx := sfx) hwf nextCode prev hpl
  have e1 : lzwChain pfx sfx nextCode prev = lzwChain pfx sfx (prev + 1) prev :=
    lzwChain_stable hwf (by omega) prev nextCode (by omega) (by omega)
  have e2 : lzwChain pfx sfx 4096 prev = lzwChain pfx sfx (prev + 1) prev :=
    lzwChain_stable hwf (by omega) prev 4096 (by omega) (by omega)
  have hs'list : s'.toList = (s.push fc).toList := by
    rw [Array.toList_push, hcont1, hstable1, hstep, hset, e1, ← e2, ← hcont2]
  have hs'' : s' = s.push fc := Array.toList_inj.mp hs'list
  rw [hs''] at hs'
  exact hs'


/-- The KwKwK chunk is tagged with the dictionary's next code. -/
theorem chunkOk_kwkwk {pfx : Array Nat} {sfx : Array UInt8} {nextCode prev : Nat}
    (hinv : LzwInv nextCode prev pfx) (hnext : nextCode < 4096) (hprev : prev ≠ 4096)
    (hszf : sfx.size = 4096)
    {s : Array UInt8} (hexp : lzwExpand pfx sfx prev = some s)
    {fc : UInt8} (hfc : lzwFirstChar pfx prev = some fc) :
    ChunkOkCode nextCode (s.push fc).toList :=
  Or.inl ⟨pfx.set! nextCode prev, sfx.set! nextCode fc, by
    simpa [Array.set!_eq_setIfInBounds, ← Array.toList_push, Array.toArray_toList] using
      lzwExpand_kwkwk (sfx := sfx) (s := s) (fc := fc) hinv hnext hprev hszf hexp hfc⟩



/-- The idealized chunk-tag sequence: mirrors the decoder's cursor (bit
position, dictionary size, code width, previous code) but ignores the output
buffer and assumes every expansion succeeds. A real run's chunk tags are a
prefix of this list. -/
def lzwCodes (input : ByteArray) : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _, _ => []
  | fuel + 1, bitpos, nextCode, codeSize, prev =>
    match lzwReadCode input bitpos codeSize with
    | none => []
    | some (code, bitpos1) =>
      if code == 257 then []
      else if code == 256 then lzwCodes input fuel bitpos1 258 9 4096
      else if prev == 4096 then
        if code >= 256 then []
        else code :: lzwCodes input fuel bitpos1 nextCode codeSize code
      else if (!(code == nextCode) && code > nextCode) then []
      else
        code :: lzwCodes input fuel bitpos1
          (if nextCode < 4096 then nextCode + 1 else nextCode)
          (if nextCode < 4096 && codeSize < 12 && nextCode + 1 == (1 <<< codeSize) - 1
            then codeSize + 1 else codeSize)
          code

/-- One-step unfolding of `lzwCodes`, as a plain match. -/
theorem lzwCodes_succ (input : ByteArray) (f bitpos nextCode codeSize prev : Nat) :
    lzwCodes input (f + 1) bitpos nextCode codeSize prev =
      (match lzwReadCode input bitpos codeSize with
       | none => []
       | some (code, bitpos1) =>
         if code == 257 then []
         else if code == 256 then lzwCodes input f bitpos1 258 9 4096
         else if prev == 4096 then
           if code >= 256 then []
           else code :: lzwCodes input f bitpos1 nextCode codeSize code
         else if (!(code == nextCode) && code > nextCode) then []
         else code :: lzwCodes input f bitpos1
           (if nextCode < 4096 then nextCode + 1 else nextCode)
           (if nextCode < 4096 && codeSize < 12 && nextCode + 1 == (1 <<< codeSize) - 1
             then codeSize + 1 else codeSize) code) := rfl

theorem lzwCodes_length_le (input : ByteArray) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat),
      (lzwCodes input fuel bitpos nextCode codeSize prev).length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro; simp [lzwCodes]
  | succ f ih =>
    intro bitpos nextCode codeSize prev
    rw [lzwCodes]
    cases hrc : lzwReadCode input bitpos codeSize with
    | none => simp
    | some cp =>
      rcases cp with ⟨code, bitpos1⟩
      simp only [hrc]
      by_cases h257 : (code == 257) = true
      · simp [h257]
      · simp only [h257, Bool.false_eq_true, ↓reduceIte]
        by_cases h256 : (code == 256) = true
        · simp only [h256, ↓reduceIte]
          have := ih bitpos1 258 9 4096
          omega
        · simp only [h256, Bool.false_eq_true, ↓reduceIte]
          by_cases hprev : (prev == 4096) = true
          · simp only [hprev, ↓reduceIte]
            by_cases hc256 : code ≥ 256
            · simp [hc256]
            · simp only [hc256, ↓reduceIte, List.length_cons]
              have := ih bitpos1 nextCode codeSize code
              omega
          · simp only [hprev, Bool.false_eq_true, ↓reduceIte]
            by_cases hbad : (!(code == nextCode) && code > nextCode) = true
            · simp [hbad]
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have := ih bitpos1
                (if nextCode < 4096 then nextCode + 1 else nextCode)
                (if nextCode < 4096 && codeSize < 12 && nextCode + 1 == (1 <<< codeSize) - 1
                  then codeSize + 1 else codeSize) code
              omega

theorem lzwCodes_lt_4096 (input : ByteArray) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat), codeSize ≤ 12 →
      ∀ c ∈ lzwCodes input fuel bitpos nextCode codeSize prev, c < 4096 := by
  intro fuel
  induction fuel with
  | zero => intro; simp [lzwCodes]
  | succ f ih =>
    intro bitpos nextCode codeSize prev hcs
    rw [lzwCodes]
    cases hrc : lzwReadCode input bitpos codeSize with
    | none => simp
    | some cp =>
      rcases cp with ⟨code, bitpos1⟩
      simp only [hrc]
      have hcode : code < 4096 := by
        have hlt := lzwReadCode_lt hrc
        have hpow : 2 ^ codeSize ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) hcs
        omega
      by_cases h257 : (code == 257) = true
      · simp [h257]
      · simp only [h257, Bool.false_eq_true, ↓reduceIte]
        by_cases h256 : (code == 256) = true
        · simp only [h256, ↓reduceIte]
          exact ih bitpos1 258 9 4096 (by omega)
        · simp only [h256, Bool.false_eq_true, ↓reduceIte]
          by_cases hprev : (prev == 4096) = true
          · simp only [hprev, ↓reduceIte]
            by_cases hc256 : code ≥ 256
            · simp [hc256]
            · simp only [hc256, ↓reduceIte]
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · exact hcode
              · exact ih bitpos1 nextCode codeSize code hcs c hc
          · simp only [hprev, Bool.false_eq_true, ↓reduceIte]
            by_cases hbad : (!(code == nextCode) && code > nextCode) = true
            · simp [hbad]
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
              have hcs' : (if nextCode < 4096 && codeSize < 12 &&
                    nextCode + 1 == (1 <<< codeSize) - 1 then codeSize + 1 else codeSize) ≤ 12 := by
                split
                · rename_i hc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  omega
                · omega
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc
              · exact hcode
              · exact ih bitpos1 _ _ _ hcs' c hc

/-- The mirrored code sequence with more fuel extends the shorter one. -/
theorem lzwCodes_prefix_succ (input : ByteArray) :
    ∀ (f bitpos nextCode codeSize prev : Nat),
      lzwCodes input f bitpos nextCode codeSize prev <+:
        lzwCodes input (f + 1) bitpos nextCode codeSize prev := by
  intro f
  induction f with
  | zero => intros; exact List.nil_prefix
  | succ f ih =>
    intro bitpos nextCode codeSize prev
    rw [lzwCodes_succ input f bitpos nextCode codeSize prev,
      lzwCodes_succ input (f + 1) bitpos nextCode codeSize prev]
    cases hrc : lzwReadCode input bitpos codeSize with
    | none => exact List.nil_prefix
    | some cp =>
      rcases cp with ⟨code, bitpos1⟩
      simp only [hrc]
      by_cases h257 : (code == 257) = true
      · simp [h257]
      · simp only [h257, Bool.false_eq_true, ↓reduceIte]
        by_cases h256 : (code == 256) = true
        · simp only [h256, ↓reduceIte]
          exact ih bitpos1 258 9 4096
        · simp only [h256, Bool.false_eq_true, ↓reduceIte]
          by_cases hprev : (prev == 4096) = true
          · simp only [hprev, ↓reduceIte]
            by_cases hc256 : code ≥ 256
            · simp [hc256]
            · simp only [hc256, ↓reduceIte]
              exact List.cons_prefix_cons.mpr ⟨rfl, ih bitpos1 nextCode codeSize code⟩
          · simp only [hprev, Bool.false_eq_true, ↓reduceIte]
            by_cases hbad : (!(code == nextCode) && code > nextCode) = true
            · simp [hbad]
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
              exact List.cons_prefix_cons.mpr ⟨rfl, ih bitpos1 _ _ _⟩

/-- The mirrored code sequence extends to any larger fuel. -/
theorem lzwCodes_prefix_add (input : ByteArray) :
    ∀ (k f bitpos nextCode codeSize prev : Nat),
      lzwCodes input f bitpos nextCode codeSize prev <+:
        lzwCodes input (f + k) bitpos nextCode codeSize prev := by
  intro k
  induction k with
  | zero =>
    intro f bitpos nextCode codeSize prev
    simp
  | succ k ih =>
    intro f bitpos nextCode codeSize prev
    exact (ih f bitpos nextCode codeSize prev).trans
      (lzwCodes_prefix_succ input (f + k) bitpos nextCode codeSize prev)

/-- Cons-prefix from an equal head and a tail prefix. -/
theorem prefix_cons_of_eq {a b : Nat} {l l' : List Nat} (h : a = b) (hl : l <+: l') :
    a :: l <+: b :: l' :=
  List.cons_prefix_cons.mpr ⟨h, hl⟩

theorem lzwDecode_go_chunks_codes (input : ByteArray) (outCap : Nat) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat)
      (out : Array UInt8) (pfx : Array Nat) (sfx : Array UInt8) (out' : Array UInt8),
      LzwInv nextCode prev pfx → sfx.size = 4096 → codeSize ≤ 12 →
      lzwDecode.go input outCap fuel bitpos nextCode codeSize prev out pfx sfx = some out' →
      ∃ chunks : List (List UInt8 × Nat),
        out'.toList = out.toList ++ (chunks.map Prod.fst).flatten ∧
        (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
        (chunks.map Prod.snd) <+: lzwCodes input fuel bitpos nextCode codeSize prev := by
  intro fuel
  induction fuel with
  | zero =>
    intro bitpos nextCode codeSize prev out pfx sfx out' hinv hszf hcs h
    simp [lzwDecode.go] at h
    subst h
    exact ⟨[], by simp, fun p hp => absurd hp (by simp), List.nil_prefix⟩
  | succ f ih =>
    intro bitpos nextCode codeSize prev out pfx sfx out' hinv hszf hcs h
    have hinvB : LzwInv nextCode prev pfx := hinv
    obtain ⟨hszp, hge, hle, hpv, hwf⟩ := hinv
    unfold lzwDecode.go at h
    by_cases hdone : (out.size >= outCap && outCap != 0) = true
    · simp only [hdone, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨[], by simp, fun p hp => absurd hp (by simp), List.nil_prefix⟩
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte] at h
      cases hrc : lzwReadCode input bitpos codeSize with
      | none =>
        simp only [hrc, Option.some.injEq] at h
        subst h
        exact ⟨[], by simp, fun p hp => absurd hp (by simp), List.nil_prefix⟩
      | some cp =>
        rcases cp with ⟨code, bitpos1⟩
        simp only [hrc] at h
        by_cases h257 : (code == 257) = true
        · simp only [h257, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨[], by simp, fun p hp => absurd hp (by simp), List.nil_prefix⟩
        · simp only [h257, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h256 : (code == 256) = true
          · simp only [h256, ↓reduceIte] at h
            have hres := ih bitpos1 258 9 4096 out pfx sfx out' (lzwInv_reset hinvB) hszf (by omega) h
            simpa [lzwCodes, hrc, h257, h256] using hres
          · simp only [h256, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hprev : (prev == 4096) = true
            · simp only [hprev, ↓reduceIte] at h
              by_cases hc256 : code ≥ 256
              · simp [hc256] at h
              · simp only [hc256, ↓reduceIte] at h
                by_cases hfull : out.size + 1 > outCap
                · simp [hfull] at h
                · simp only [hfull, ↓reduceIte] at h
                  obtain ⟨chunks, hc1, hc2, hcp⟩ := ih bitpos1 nextCode codeSize code
                    (out.push (UInt8.ofNat code)) pfx sfx out'
                    ⟨hszp, hge, hle, Or.inr (by omega), hwf⟩ hszf hcs h
                  exact ⟨([UInt8.ofNat code], code) :: chunks,
                    by rw [hc1, Array.toList_push, List.append_assoc]; rfl,
                    fun p hp => by
                      rcases List.mem_cons.mp hp with rfl | hp
                      · exact Or.inl ⟨pfx, sfx, lzwExpand_byte pfx sfx code (by omega)⟩
                      · exact hc2 p hp,
                    by
                      show code :: chunks.map Prod.snd <+: lzwCodes input (f + 1) bitpos nextCode codeSize prev
                      have hgoal : lzwCodes input (f + 1) bitpos nextCode codeSize prev =
                          code :: lzwCodes input f bitpos1 nextCode codeSize code := by
                        simp [lzwCodes, hrc, h257, h256, hprev, hc256]
                      rw [hgoal]
                      exact prefix_cons_of_eq rfl hcp⟩
            · simp only [hprev, Bool.false_eq_true, ↓reduceIte] at h
              have hprevlt : prev < nextCode := prev_lt_of_lzwInv hinvB hprev
              have hprevne : prev ≠ 4096 := fun he => hprev (by simp [he])
              by_cases hbad : (!(code == nextCode) && code > nextCode) = true
              · simp [hbad] at h
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
                have hcode : code ≤ nextCode := code_le_of_not_bad hbad
                by_cases hkw : (code == nextCode) = true
                · simp only [hkw, ↓reduceIte] at h
                  split at h
                  · contradiction
                  · rename_i s hexp
                    cases hfc : lzwFirstChar pfx prev <;> simp only [hfc] at h
                    · exfalso
                      have h1 := lzwFirstChar_expand pfx sfx prev s hexp
                      rw [hfc] at h1
                      exact nomatch h1
                    · rename_i fc
                      split at h
                      · contradiction
                      · rename_i hfull
                        split at h
                        · rename_i hnext
                          have hchunk : ChunkOkCode nextCode (s.push fc).toList :=
                            chunkOk_kwkwk hinvB hnext hprevne hszf hexp hfc
                          have hceq : code = nextCode := by simpa using hkw
                          obtain ⟨chunks, hc1, hc2, hcp⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out'
                            (lzwInv_set hinvB hprevlt hnext hcode)
                            (by rw [Array.size_set!]; exact hszf) (by
                              split
                              · rename_i hc
                                simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                                omega
                              · omega) h
                          exact ⟨((s.push fc).toList, nextCode) :: chunks,
                            by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl,
                            fun p hp => by
                              rcases List.mem_cons.mp hp with rfl | hp
                              · exact hchunk
                              · exact hc2 p hp,
                            by
                              show nextCode :: chunks.map Prod.snd <+: lzwCodes input (f + 1) bitpos nextCode codeSize prev
                              have hgoal : lzwCodes input (f + 1) bitpos nextCode codeSize prev =
                                  code :: lzwCodes input f bitpos1 (nextCode + 1)
                                    (if codeSize < 12 && (nextCode + 1) == (1 <<< codeSize) - 1
                                      then codeSize + 1 else codeSize) code := by
                                simp [lzwCodes, hrc, h257, h256, hprev, hbad, hkw, hcode, hnext]
                              rw [hgoal]
                              exact prefix_cons_of_eq hceq.symm hcp⟩
                        · rename_i hnf
                          have h4096 : nextCode = 4096 := by omega
                          have hcode4096 : code = 4096 := by
                            rw [beq_iff_eq] at hkw
                            omega
                          have hlt := lzwReadCode_lt hrc
                          have hpow : 2 ^ codeSize ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) hcs
                          omega
                · simp only [hkw, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · contradiction
                  · rename_i s hexp
                    split at h
                    · contradiction
                    · rename_i hfull
                      split at h
                      · rename_i hnext
                        obtain ⟨chunks, hc1, hc2, hcp⟩ := ih bitpos1 (nextCode + 1) _ code _ _ _ out'
                          (lzwInv_set hinvB hprevlt hnext hcode)
                          (by rw [Array.size_set!]; exact hszf) (by
                            split
                            · rename_i hc
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                              omega
                            · omega) h
                        exact ⟨(s.toList, code) :: chunks,
                          by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl,
                          fun p hp => by
                            rcases List.mem_cons.mp hp with rfl | hp
                            · exact Or.inl ⟨pfx, sfx, by simpa using hexp⟩
                            · exact hc2 p hp,
                          by
                            show code :: chunks.map Prod.snd <+: lzwCodes input (f + 1) bitpos nextCode codeSize prev
                            have hgoal : lzwCodes input (f + 1) bitpos nextCode codeSize prev =
                                code :: lzwCodes input f bitpos1 (nextCode + 1)
                                  (if codeSize < 12 && (nextCode + 1) == (1 <<< codeSize) - 1
                                    then codeSize + 1 else codeSize) code := by
                              simp [lzwCodes, hrc, h257, h256, hprev, hbad, hkw, hcode, hnext]
                            rw [hgoal]
                            exact prefix_cons_of_eq rfl hcp⟩
                      · rename_i hnf
                        have h4096 : nextCode = 4096 := by omega
                        obtain ⟨chunks, hc1, hc2, hcp⟩ := ih bitpos1 nextCode codeSize code _ pfx sfx out'
                          (lzwInv_prev hinvB h4096 hcode) hszf hcs h
                        exact ⟨(s.toList, code) :: chunks,
                          by rw [hc1, foldl_push_array_toList, List.append_assoc]; rfl,
                          fun p hp => by
                            rcases List.mem_cons.mp hp with rfl | hp
                            · exact Or.inl ⟨pfx, sfx, by simpa using hexp⟩
                            · exact hc2 p hp,
                          by
                            show code :: chunks.map Prod.snd <+: lzwCodes input (f + 1) bitpos nextCode codeSize prev
                            have hgoal : lzwCodes input (f + 1) bitpos nextCode codeSize prev =
                                code :: lzwCodes input f bitpos1 nextCode codeSize code := by
                              simp [lzwCodes, hrc, h257, h256, hprev, hbad, hkw, hcode, hnf]
                            rw [hgoal]
                            exact prefix_cons_of_eq rfl hcp⟩

/-- The public LZW decoder's chunk tags are a prefix of the idealized code
sequence, every chunk is a valid expansion of its tag, and the KwKwK chunk
is tagged with the code being defined. -/
theorem lzwDecode_chunks_codes {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      (chunks.map Prod.snd) <+: lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096 := by
  rw [lzwDecode] at h
  obtain ⟨chunks, hc1, hc2, hcp⟩ :=
    lzwDecode_go_chunks_codes input outCap (input.size * 8 + outCap + 16) 0 258 9 4096
      #[] _ _ out lzwInv_init (by simp) (by omega) h
  exact ⟨chunks, by simpa using hc1, hc2, hcp⟩

/-- Every code tag in the chunk sequence of a successful LZW decode is a
valid 12-bit code. -/
theorem lzwDecode_chunk_tags_lt_4096 {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      (∀ p ∈ chunks, p.2 < 4096) := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := lzwDecode_chunks_codes h
  exact ⟨chunks, hc1, hc2, fun p hp => by
    have hmem : p.2 ∈ chunks.map Prod.snd := by
      rw [List.mem_map]
      exact ⟨p, hp, rfl⟩
    exact lzwCodes_lt_4096 input _ 0 258 9 4096 (by omega) p.2 (List.IsPrefix.mem hmem hcp)⟩

/-- The chunk sequence of a successful LZW decode has at most one chunk per
unit of decoder fuel. -/
theorem lzwDecode_chunks_length_le {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.length ≤ input.size * 8 + outCap + 16 := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := lzwDecode_chunks_codes h
  refine ⟨chunks, hc1, hc2, ?_⟩
  have hlen := List.IsPrefix.length_le hcp
  rw [List.length_map] at hlen
  have := lzwCodes_length_le input (input.size * 8 + outCap + 16) 0 258 9 4096
  omega

/-- The chunk tags are exactly the first `chunks.length` codes of the
idealized sequence. -/
theorem lzwDecode_chunk_tags_eq_take {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.map Prod.snd =
        (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).take chunks.length := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := lzwDecode_chunks_codes h
  refine ⟨chunks, hc1, hc2, ?_⟩
  rcases hcp with ⟨t, ht⟩
  rw [← ht, ← List.length_map (f := Prod.snd), List.take_left]

/-- At every index, the chunk tag is the corresponding entry of the
idealized code sequence. -/
theorem lzwDecode_chunk_tags_getElem {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.length ≤ (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).length ∧
      (∀ (i : Nat) (hi : i < chunks.length)
        (hi' : i < (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).length),
        (chunks[i]'hi).2 =
          (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096)[i]'hi') := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := lzwDecode_chunk_tags_eq_take h
  refine ⟨chunks, hc1, hc2, ?_, ?_⟩
  · have hlen := congrArg List.length htake
    simp only [List.length_map, List.length_take] at hlen
    omega
  · intro i hi hi'
    have hsome : (chunks.map Prod.snd)[i]? =
        (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096)[i]? := by
      rw [htake, List.getElem?_take, if_pos hi]
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at hsome
    simpa using hsome


/-- No chunk of a successful LZW decode is empty: every chunk is a
dictionary expansion (possibly with one appended first character). -/
theorem lzwDecode_chunks_nonempty {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      (∀ p ∈ chunks, p.1 ≠ []) := by
  obtain ⟨chunks, hc1, hc2, _⟩ := lzwDecode_chunks_codes h
  refine ⟨chunks, hc1, hc2, fun p hp => ?_⟩
  rcases hc2 p hp with ⟨pfx, sfx, hexp⟩ | ⟨pfx, sfx, s, fc, hexp, hfc, heq⟩
  · intro hnil
    have hne := lzwExpand_nonempty hexp
    rw [hnil] at hne
    simp at hne
  · intro hnil
    rw [heq] at hnil
    simp at hnil


/-- Every output byte of the LZW decoder belongs to a recorded expansion
(or is the KwKwK first character appended to one). -/
theorem lzwDecode_mem_chunk {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) (v : UInt8) (hv : v ∈ out.toList) :
    ∃ (pfx : Array Nat) (sfx : Array UInt8) (code : Nat) (s : Array UInt8),
      lzwExpand pfx sfx code = some s ∧
        (v ∈ s.toList ∨ lzwFirstChar pfx code = some v) := by
  obtain ⟨chunks, hflat, hok⟩ := lzwDecode_chunks_code h
  rw [hflat] at hv
  rw [List.mem_flatten] at hv
  obtain ⟨c, hc, hvc⟩ := hv
  rw [List.mem_map] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  rcases hok p hp with ⟨pfx, sfx, hexp⟩ | ⟨pfx, sfx, s, fc, hexp, hfc, heq⟩
  · exact ⟨pfx, sfx, _, _, hexp, Or.inl (by simpa using hvc)⟩
  · rw [heq] at hvc
    rcases List.mem_append.mp hvc with hvs | hvf
    · exact ⟨pfx, sfx, _, s, hexp, Or.inl hvs⟩
    · rw [List.mem_singleton] at hvf
      subst hvf
      exact ⟨pfx, sfx, _, s, hexp, Or.inr hfc⟩

/-- Every output byte of the LZW decoder belongs to a recorded expansion of
a valid 12-bit code (or is the KwKwK first character appended to one). -/
theorem lzwDecode_mem_chunk_code {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) (v : UInt8) (hv : v ∈ out.toList) :
    ∃ (pfx : Array Nat) (sfx : Array UInt8) (code : Nat) (s : Array UInt8),
      code < 4096 ∧ lzwExpand pfx sfx code = some s ∧
        (v ∈ s.toList ∨ lzwFirstChar pfx code = some v) := by
  obtain ⟨chunks, hflat, hok, htags⟩ := lzwDecode_chunk_tags_lt_4096 h
  rw [hflat] at hv
  rw [List.mem_flatten] at hv
  obtain ⟨c, hc, hvc⟩ := hv
  rw [List.mem_map] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  rcases hok p hp with ⟨pfx, sfx, hexp⟩ | ⟨pfx, sfx, s, fc, hexp, hfc, heq⟩
  · exact ⟨pfx, sfx, p.2, _, htags p hp, hexp, Or.inl (by simpa using hvc)⟩
  · rw [heq] at hvc
    rcases List.mem_append.mp hvc with hvs | hvf
    · exact ⟨pfx, sfx, p.2, s, htags p hp, hexp, Or.inl hvs⟩
    · rw [List.mem_singleton] at hvf
      subst hvf
      exact ⟨pfx, sfx, p.2, s, htags p hp, hexp, Or.inr hfc⟩


/-- The tag list is also the take of the code sequence at any larger fuel. -/
theorem lzwDecode_chunk_tags_eq_take_add {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) (k : Nat) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.map Prod.snd =
        (lzwCodes input (input.size * 8 + outCap + 16 + k) 0 258 9 4096).take chunks.length := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := lzwDecode_chunk_tags_eq_take h
  refine ⟨chunks, hc1, hc2, ?_⟩
  have hlen : chunks.length ≤
      (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).length := by
    have := congrArg List.length htake
    simp only [List.length_map, List.length_take] at this
    omega
  rw [htake]
  rcases lzwCodes_prefix_add input k (input.size * 8 + outCap + 16) 0 258 9 4096 with ⟨t, ht⟩
  rw [← ht]
  exact (List.take_append_of_le_length hlen).symm


theorem lzwBitAt_some_lt {input : ByteArray} {pos : Nat} {bit : Bool}
    (h : lzwBitAt input pos = some bit) : pos < input.size * 8 := by
  unfold lzwBitAt at h
  split at h
  · rename_i hlt
    omega
  · simp at h

theorem lzwReadCode_go_bound (input : ByteArray) :
    ∀ (fuel pos acc code pos'), lzwReadCode.go input fuel pos acc = some (code, pos') →
      ∀ k < fuel, pos + k < input.size * 8 := by
  intro fuel
  induction fuel with
  | zero => intro pos acc code pos' h k hk; omega
  | succ f ih =>
    intro pos acc code pos' h k hk
    unfold lzwReadCode.go at h
    cases hb : lzwBitAt input pos with
    | none => simp [hb] at h
    | some bit =>
      simp only [hb] at h
      have hlt := lzwBitAt_some_lt hb
      cases k with
      | zero => exact hlt
      | succ k =>
        have := ih (pos + 1) _ code pos' h k (by omega)
        omega

theorem lzwReadCode_bound {input : ByteArray} {bitpos codeSize code pos'}
    (h : lzwReadCode input bitpos codeSize = some (code, pos')) (hcs : 0 < codeSize) :
    bitpos + codeSize ≤ input.size * 8 := by
  have := lzwReadCode_go_bound input codeSize bitpos 0 code pos' h (codeSize - 1) (by omega)
  omega

theorem lzwCodes_length_bound (input : ByteArray) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat), 9 ≤ codeSize → bitpos ≤ input.size * 8 →
      bitpos + 9 * (lzwCodes input fuel bitpos nextCode codeSize prev).length ≤
        input.size * 8 := by
  intro fuel
  induction fuel with
  | zero =>
    intro bitpos nextCode codeSize prev hcs hb
    simpa [lzwCodes] using hb
  | succ f ih =>
    intro bitpos nextCode codeSize prev hcs hb
    rw [lzwCodes_succ input f bitpos nextCode codeSize prev]
    cases hrc : lzwReadCode input bitpos codeSize with
    | none => simpa using hb
    | some cp =>
      rcases cp with ⟨code, bitpos1⟩
      have hbound := lzwReadCode_bound hrc (by omega)
      have hpos := lzwReadCode_pos hrc
      by_cases h257 : (code == 257) = true
      · simpa [h257] using hb
      · simp only [h257, Bool.false_eq_true, ↓reduceIte]
        by_cases h256 : (code == 256) = true
        · simp only [h256, ↓reduceIte]
          have := ih bitpos1 258 9 4096 (by omega) (by omega)
          omega
        · simp only [h256, Bool.false_eq_true, ↓reduceIte]
          by_cases hprev : (prev == 4096) = true
          · simp only [hprev, ↓reduceIte]
            by_cases hc256 : code ≥ 256
            · simpa [hc256] using hb
            · simp only [hc256, ↓reduceIte, List.length_cons]
              have := ih bitpos1 nextCode codeSize code hcs (by omega)
              omega
          · simp only [hprev, Bool.false_eq_true, ↓reduceIte]
            by_cases hbad : (!(code == nextCode) && code > nextCode) = true
            · simpa [hbad] using hb
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              have hcs' : 9 ≤ (if nextCode < 4096 && codeSize < 12 &&
                    nextCode + 1 == (1 <<< codeSize) - 1 then codeSize + 1 else codeSize) := by
                split
                · omega
                · omega
              have := ih bitpos1 (if nextCode < 4096 then nextCode + 1 else nextCode)
                (if nextCode < 4096 && codeSize < 12 && nextCode + 1 == (1 <<< codeSize) - 1
                  then codeSize + 1 else codeSize) code hcs' (by omega)
              omega


/-- A full decode emits at most `input.size * 8 / 9` chunks: every code
consumes at least nine bits. -/
theorem lzwDecode_chunks_length_bound {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.length ≤ input.size * 8 / 9 := by
  obtain ⟨chunks, hc1, hc2, hcp⟩ := lzwDecode_chunks_codes h
  refine ⟨chunks, hc1, hc2, ?_⟩
  have hlen := List.IsPrefix.length_le hcp
  rw [List.length_map] at hlen
  have hb := lzwCodes_length_bound input (input.size * 8 + outCap + 16) 0 258 9 4096
    (by omega) (by omega)
  omega


private theorem get!_eq_getElem_of_lt {α : Type} [Inhabited α] {l : List α} {i : Nat}
    (h : i < l.length) : l[i]! = l[i] := by
  rw [LawfulGetElem.getElem!_def, List.getElem?_eq_getElem h]

/-- Every entry of the code sequence is a valid 12-bit code. -/
theorem lzwCodes_get!_lt_4096 (input : ByteArray) :
    ∀ (fuel bitpos nextCode codeSize prev j : Nat), codeSize ≤ 12 →
      j < (lzwCodes input fuel bitpos nextCode codeSize prev).length →
      (lzwCodes input fuel bitpos nextCode codeSize prev)[j]! < 4096 := by
  intro fuel bitpos nextCode codeSize prev j hcs hj
  rw [get!_eq_getElem_of_lt hj]
  exact lzwCodes_lt_4096 input fuel bitpos nextCode codeSize prev hcs _
    (List.getElem_mem hj)


/-- Every chunk tag (as a get! index) is a valid 12-bit code that occurs in
the mirrored code sequence. -/
theorem lzwDecode_chunk_tags_get!_spec {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      ∀ (i : Nat) (hi : i < chunks.length),
        (chunks[i]!).2 < 4096 ∧
          (chunks[i]!).2 ∈ lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096 := by
  obtain ⟨chunks, hc1, hc2, hlen, hget⟩ := lzwDecode_chunk_tags_getElem h
  refine ⟨chunks, hc1, hc2, fun i hi => ?_⟩
  have hi' : i < (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).length := by
    omega
  have htag : (chunks[i]!).2 =
      (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096)[i]'hi' := by
    rw [get!_eq_getElem_of_lt hi]
    exact hget i hi hi'
  constructor
  · rw [htag]
    exact lzwCodes_lt_4096 input _ _ _ _ _ (by omega) _ (List.getElem_mem hi')
  · rw [htag]
    exact List.getElem_mem hi'


/-- Pointwise get! form of the take characterization for the chunk tags. -/
theorem lzwDecode_chunk_tags_map_get! {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      ∀ (i : Nat) (hi : i < (chunks.map Prod.snd).length),
        (chunks.map Prod.snd)[i]! =
          (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096)[i]! := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := lzwDecode_chunk_tags_eq_take h
  refine ⟨chunks, hc1, hc2, fun i hi => ?_⟩
  have hmin : i < min chunks.length
      (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).length := by
    have h0 : i < (List.take chunks.length
        (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096)).length := by
      rw [← htake]
      exact hi
    rwa [List.length_take] at h0
  have hlen : i < (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).length :=
    Nat.lt_of_lt_of_le hmin (Nat.min_le_right _ _)
  have htake_i : i < (List.take chunks.length
      (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096)).length := by
    rw [List.length_take]
    exact hmin
  rw [htake, get!_eq_getElem_of_lt htake_i, get!_eq_getElem_of_lt hlen]
  exact List.getElem_take


/-- getElem-indexed interval form: every chunk tag is a valid 12-bit code
that occurs in the mirrored code sequence. -/
theorem lzwDecode_chunk_tags_interval {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.length ≤ (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).length ∧
      ∀ (i : Nat) (hi : i < chunks.length),
        (chunks[i]'hi).2 < 4096 ∧
          (chunks[i]'hi).2 ∈ lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096 := by
  obtain ⟨chunks, hc1, hc2, hlen, hget⟩ := lzwDecode_chunk_tags_getElem h
  refine ⟨chunks, hc1, hc2, hlen, fun i hi => ?_⟩
  have hi' : i < (lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096).length := by
    omega
  rw [hget i hi hi']
  exact ⟨lzwCodes_lt_4096 input _ _ _ _ _ (by omega) _ (List.getElem_mem hi'),
    List.getElem_mem hi'⟩

/-- The decoded size is the sum of the chunk sizes. -/
theorem lzwDecode_chunks_sum {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      out.size = (chunks.map (fun p => p.1.length)).sum := by
  obtain ⟨chunks, hc1, hc2⟩ := lzwDecode_chunks_code h
  refine ⟨chunks, hc1, hc2, ?_⟩
  have hlen := congrArg List.length hc1
  simpa [List.length_flatten, List.length_map, Array.length_toList, Function.comp_def] using hlen


/-- Once the remaining fuel exceeds the remaining bits, the code sequence no
longer changes. -/
theorem lzwCodes_stable_of_fuel (input : ByteArray) :
    ∀ (fuel bitpos nextCode codeSize prev : Nat), 9 ≤ codeSize →
      input.size * 8 < bitpos + 9 * fuel →
      lzwCodes input fuel bitpos nextCode codeSize prev =
        lzwCodes input (fuel + 1) bitpos nextCode codeSize prev := by
  intro fuel
  induction fuel with
  | zero =>
    intro bitpos nextCode codeSize prev hcs hbig
    rw [lzwCodes_succ input 0 bitpos nextCode codeSize prev]
    have hnone : lzwReadCode input bitpos codeSize = none := by
      cases h : lzwReadCode input bitpos codeSize with
      | none => rfl
      | some cp =>
        rcases cp with ⟨code, pos'⟩
        have := lzwReadCode_bound h (by omega)
        omega
    simp [lzwCodes, hnone]
  | succ f ih =>
    intro bitpos nextCode codeSize prev hcs hbig
    rw [lzwCodes_succ input f bitpos nextCode codeSize prev]
    rw [lzwCodes_succ input (f + 1) bitpos nextCode codeSize prev]
    cases hrc : lzwReadCode input bitpos codeSize with
    | none => simp
    | some cp =>
      rcases cp with ⟨code, bitpos1⟩
      have hpos := lzwReadCode_pos hrc
      have hbig' : input.size * 8 < bitpos1 + 9 * f := by omega
      have hcs' : 9 ≤ (if nextCode < 4096 && codeSize < 12 &&
            nextCode + 1 == (1 <<< codeSize) - 1 then codeSize + 1 else codeSize) := by
        split <;> omega
      by_cases h257 : (code == 257) = true
      · simp [h257]
      · simp only [h257, Bool.false_eq_true, ↓reduceIte]
        by_cases h256 : (code == 256) = true
        · simp only [h256, ↓reduceIte]
          rw [ih bitpos1 258 9 4096 (by omega) (by omega)]
        · simp only [h256, Bool.false_eq_true, ↓reduceIte]
          by_cases hprev : (prev == 4096) = true
          · simp only [hprev, ↓reduceIte]
            by_cases hc256 : code ≥ 256
            · simp [hc256]
            · simp only [hc256, ↓reduceIte]
              rw [ih bitpos1 nextCode codeSize code hcs hbig']
          · simp only [hprev, Bool.false_eq_true, ↓reduceIte]
            by_cases hbad : (!(code == nextCode) && code > nextCode) = true
            · simp [hbad]
            · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
              rw [ih bitpos1 (if nextCode < 4096 then nextCode + 1 else nextCode)
                (if nextCode < 4096 && codeSize < 12 && nextCode + 1 == (1 <<< codeSize) - 1
                  then codeSize + 1 else codeSize) code hcs' hbig']

theorem lzwCodes_stable_of (input : ByteArray) :
    ∀ (k fuel bitpos nextCode codeSize prev : Nat), 9 ≤ codeSize →
      input.size * 8 < bitpos + 9 * fuel →
      lzwCodes input fuel bitpos nextCode codeSize prev =
        lzwCodes input (fuel + k) bitpos nextCode codeSize prev := by
  intro k
  induction k with
  | zero => intro fuel bitpos nextCode codeSize prev hcs hbig; simp
  | succ k ih =>
    intro fuel bitpos nextCode codeSize prev hcs hbig
    rw [ih fuel bitpos nextCode codeSize prev hcs hbig]
    exact lzwCodes_stable_of_fuel input (fuel + k) bitpos nextCode codeSize prev hcs
      (by omega)

/-- The decoder's fuel gives the same code sequence as the stable fuel
`input.size * 8 + 1`. -/
theorem lzwCodes_eq_stable (input : ByteArray) (outCap : Nat) :
    lzwCodes input (input.size * 8 + outCap + 16) 0 258 9 4096 =
      lzwCodes input (input.size * 8 + 1) 0 258 9 4096 := by
  rw [show input.size * 8 + outCap + 16 = (input.size * 8 + 1) + (outCap + 15)
    from by omega]
  exact (lzwCodes_stable_of input (outCap + 15) (input.size * 8 + 1) 0 258 9 4096
    (by omega) (by omega)).symm

/-- The chunk tags are the take of the stable code sequence. -/
theorem lzwDecode_chunk_tags_eq_take_stable {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.map Prod.snd =
        (lzwCodes input (input.size * 8 + 1) 0 258 9 4096).take chunks.length := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := lzwDecode_chunk_tags_eq_take h
  refine ⟨chunks, hc1, hc2, ?_⟩
  rw [htake, lzwCodes_eq_stable]


/-- Any fuel past the threshold gives the stable code sequence. -/
theorem lzwCodes_eq_stable_of_le (input : ByteArray) {f : Nat}
    (hf : input.size * 8 + 1 ≤ f) :
    lzwCodes input f 0 258 9 4096 = lzwCodes input (input.size * 8 + 1) 0 258 9 4096 := by
  have h := lzwCodes_stable_of input (f - (input.size * 8 + 1)) (input.size * 8 + 1)
    0 258 9 4096 (by omega) (by omega)
  rw [Nat.add_sub_of_le hf] at h
  exact h.symm


/-- get! form of the stable take characterization. -/
theorem lzwDecode_chunk_tags_get!_stable {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      ∀ (i : Nat) (hi : i < (chunks.map Prod.snd).length),
        (chunks.map Prod.snd)[i]! =
          (lzwCodes input (input.size * 8 + 1) 0 258 9 4096)[i]! := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := lzwDecode_chunk_tags_eq_take_stable h
  refine ⟨chunks, hc1, hc2, fun i hi => ?_⟩
  have hmin : i < min chunks.length
      (lzwCodes input (input.size * 8 + 1) 0 258 9 4096).length := by
    have h0 : i < (List.take chunks.length
        (lzwCodes input (input.size * 8 + 1) 0 258 9 4096)).length := by
      rw [← htake]
      exact hi
    rwa [List.length_take] at h0
  have hlen : i < (lzwCodes input (input.size * 8 + 1) 0 258 9 4096).length :=
    Nat.lt_of_lt_of_le hmin (Nat.min_le_right _ _)
  have htake_i : i < (List.take chunks.length
      (lzwCodes input (input.size * 8 + 1) 0 258 9 4096)).length := by
    rw [List.length_take]
    exact hmin
  rw [htake, get!_eq_getElem_of_lt htake_i, get!_eq_getElem_of_lt hlen]
  exact List.getElem_take


/-- Interval form against the stable code sequence. -/
theorem lzwDecode_chunk_tags_interval_stable {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.length ≤ (lzwCodes input (input.size * 8 + 1) 0 258 9 4096).length ∧
      ∀ (i : Nat) (hi : i < chunks.length),
        (chunks[i]'hi).2 < 4096 ∧
          (chunks[i]'hi).2 ∈ lzwCodes input (input.size * 8 + 1) 0 258 9 4096 := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := lzwDecode_chunk_tags_eq_take_stable h
  have hlen : chunks.length ≤ (lzwCodes input (input.size * 8 + 1) 0 258 9 4096).length := by
    have h := congrArg List.length htake
    simp only [List.length_map, List.length_take] at h
    omega
  refine ⟨chunks, hc1, hc2, hlen, fun i hi => ?_⟩
  have hi' : i < (lzwCodes input (input.size * 8 + 1) 0 258 9 4096).length := by omega
  have htag : (chunks[i]'hi).2 =
      (lzwCodes input (input.size * 8 + 1) 0 258 9 4096)[i]'hi' := by
    have h := congrArg (fun l => l[i]?) htake
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_take, if_pos hi,
      List.getElem?_eq_getElem hi'] at h
    simpa using h
  rw [htag]
  exact ⟨lzwCodes_lt_4096 input _ 0 258 9 4096 (by omega) _ (List.getElem_mem hi'),
    List.getElem_mem hi'⟩


/-- The stable code sequence is at most one code per nine input bits. -/
theorem lzwCodes_stable_length_le (input : ByteArray) :
    (lzwCodes input (input.size * 8 + 1) 0 258 9 4096).length ≤ input.size * 8 / 9 := by
  have h := lzwCodes_length_bound input (input.size * 8 + 1) 0 258 9 4096
    (by omega) (by omega)
  omega

/-- A full LZW decode emits at most `input.size * 8 / 9` chunks. -/
theorem lzwDecode_chunks_length_stable {input : ByteArray} {outCap : Nat} {out : Array UInt8}
    (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      chunks.length ≤ input.size * 8 / 9 := by
  obtain ⟨chunks, hc1, hc2, hlen, _⟩ := lzwDecode_chunk_tags_interval_stable h
  exact ⟨chunks, hc1, hc2, Nat.le_trans hlen (lzwCodes_stable_length_le input)⟩


/-- getElem form of the stable tag equality. -/
theorem lzwDecode_chunk_tags_getElem_stable {input : ByteArray} {outCap : Nat}
    {out : Array UInt8} (h : lzwDecode input outCap = some out) :
    ∃ chunks : List (List UInt8 × Nat),
      out.toList = (chunks.map Prod.fst).flatten ∧
      (∀ p ∈ chunks, ChunkOkCode p.2 p.1) ∧
      ∀ (i : Nat) (hi : i < (chunks.map Prod.snd).length)
        (hi' : i < (lzwCodes input (input.size * 8 + 1) 0 258 9 4096).length),
        (chunks.map Prod.snd)[i]'hi =
          (lzwCodes input (input.size * 8 + 1) 0 258 9 4096)[i]'hi' := by
  obtain ⟨chunks, hc1, hc2, htake⟩ := lzwDecode_chunk_tags_eq_take_stable h
  refine ⟨chunks, hc1, hc2, fun i hi hi' => ?_⟩
  have hpre : (chunks.map Prod.snd) <+:
      lzwCodes input (input.size * 8 + 1) 0 258 9 4096 := by
    rw [htake]
    exact ⟨_, List.take_append_drop _ _⟩
  rcases hpre with ⟨t, ht⟩
  have hq : (chunks.map Prod.snd)[i]? =
      (lzwCodes input (input.size * 8 + 1) 0 258 9 4096)[i]? := by
    rw [← ht]
    exact (List.getElem?_append_left hi).symm
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at hq
  exact Option.some.inj hq

end Dng
