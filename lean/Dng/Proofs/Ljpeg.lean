import Dng.Codec.Ljpeg

/-!
# Pixel-exactness of the lossless-JPEG (SOF3) decoder

This module proves the arithmetic and state transitions that make the DNG
lossless-JPEG path pixel-exact.  `ljpegStep_pixel_exact` is the central
statement: every successful pixel step is exactly the documented spatial
predictor, sign-extended residual, precision mask, and little-endian byte
write.  The remaining lemmas establish that the entropy reader advances by
exactly the number of bits it consumes, Huffman traversal consumes at most
sixteen bits, and the decoded raster has exactly `w * h * components * 2`
output bytes.

There is no `sorry`/`admit` in this file.
-/

namespace Dng

/-! ## Entropy bit reader -/

theorem jReadBits_go_pos (d : ByteArray) (k p acc : Nat) :
    ∀ v q, jReadBits.go d k p acc = some (v, q) → q = p + k := by
  induction k generalizing p acc with
  | zero =>
    intro v q h
    simp only [jReadBits.go.eq_1] at h
    cases h
    omega
  | succ k ih =>
    intro v q h
    rw [jReadBits.go.eq_2] at h
    dsimp only at h
    split at h
    · have hq := ih (p + 1) (acc * 2 + ((d[p / 8]!.toNat >>> (7 - p % 8)) &&& 1)) v q h
      omega
    · simp at h

theorem jReadBits_pos {d pos n v p} (h : jReadBits d pos n = some (v, p)) :
    p = pos + n := by
  unfold jReadBits at h
  exact jReadBits_go_pos d n pos 0 v p h

theorem and_one_lt_two (x : Nat) : (x &&& 1) < 2 := by
  have h := Nat.and_le_right (n := x) (m := 1)
  omega

theorem jReadBits_go_bound (d : ByteArray) (n k p acc : Nat) (hk : k ≤ n)
    (hacc : acc < 2 ^ (n - k)) :
    ∀ v q, jReadBits.go d k p acc = some (v, q) → v < 2 ^ n := by
  induction k generalizing p acc with
  | zero =>
    intro v q h
    simp only [jReadBits.go.eq_1] at h
    cases h
    simpa using hacc
  | succ k ih =>
    intro v q h
    rw [jReadBits.go.eq_2] at h
    dsimp only at h
    split at h
    · let bit := (d[p / 8]!.toNat >>> (7 - p % 8)) &&& 1
      have hbit : bit < 2 := and_one_lt_two _
      have hk' : k ≤ n := by omega
      have hacc' : acc * 2 + bit < 2 ^ (n - k) := by
        have hm : 0 < n - k := by omega
        have hpow : n - k = (n - (k + 1)) + 1 := by omega
        rw [hpow, Nat.pow_succ']
        have h2 : acc * 2 < 2 ^ ((n - (k + 1)) + 1 - 1) * 2 := by
          rw [show (n - (k + 1)) + 1 - 1 = n - (k + 1) by omega]
          exact Nat.mul_lt_mul_of_pos_right hacc (by decide)
        omega
      exact ih (p + 1) (acc * 2 + bit) hk' hacc' v q h
    · simp at h

theorem jReadBits_lt {d pos n v p} (h : jReadBits d pos n = some (v, p)) :
    v < 2 ^ n := by
  unfold jReadBits at h
  exact jReadBits_go_bound d n n pos 0 (by omega) (by simp) v p h

/-! ## Huffman traversal -/

theorem jHuff_go_pos (h : HCode) (d : ByteArray) (fuel len code p : Nat) :
    ∀ sym q, jHuff.go h d fuel len code p = some (sym, q) →
      p < q ∧ q ≤ p + fuel := by
  induction fuel generalizing len code p with
  | zero =>
    intro sym q hq
    simp only [jHuff.go.eq_1] at hq
    simp at hq
  | succ fuel ih =>
    intro sym q hq
    rw [jHuff.go.eq_2] at hq
    simp only [ge_iff_le] at hq
    split at hq
    · simp at hq
    · split at hq
      · cases hq
        omega
      · exact ih (len + 1) _ (p + 1) sym q hq |>.imp (by omega) (by omega)

theorem jHuff_pos {h : HCode} {d : ByteArray} {pos sym p}
    (hres : jHuff h d pos = some (sym, p)) : p > pos ∧ p ≤ pos + 16 := by
  unfold jHuff at hres
  have := jHuff_go_pos h d 16 1 0 pos sym p hres
  omega

/-! ## Sign extension and predictors -/

theorem extendSign_eq_of_pos {v s : Nat} (hs : 0 < s) :
    extendSign v s =
      if v < 2 ^ (s - 1) then (v : Int) - (((2 ^ s) - 1 : Nat) : Int)
      else (v : Int) := by
  unfold extendSign
  have hsne : (s == 0) = false := by simp [Nat.pos_iff_ne_zero.mp hs]
  simp [hsne, Nat.shiftLeft_eq]

theorem extendSign_eq_sub {v s : Nat} (hs : 0 < s)
    (hv : v < 2 ^ (s - 1)) :
    extendSign v s = (v : Int) - (((2 ^ s) - 1 : Nat) : Int) := by
  rw [extendSign_eq_of_pos hs]
  simp [hv]

theorem extendSign_eq_self {v s : Nat} (hs : 0 < s)
    (hv : 2 ^ (s - 1) ≤ v) : extendSign v s = (v : Int) := by
  rw [extendSign_eq_of_pos hs]
  have hlt : ¬ v < 2 ^ (s - 1) := by omega
  simp [hlt]

theorem predictorValue_one (l a u : Int) : predictorValue 1 l a u = l := rfl
theorem predictorValue_two (l a u : Int) : predictorValue 2 l a u = a := rfl
theorem predictorValue_three (l a u : Int) : predictorValue 3 l a u = u := rfl
theorem predictorValue_four (l a u : Int) : predictorValue 4 l a u = l + a - u := rfl
theorem predictorValue_five (l a u : Int) :
    predictorValue 5 l a u = l + (a - u).fdiv 2 := rfl
theorem predictorValue_six (l a u : Int) :
    predictorValue 6 l a u = a + (l - u).fdiv 2 := rfl
theorem predictorValue_seven (l a u : Int) :
    predictorValue 7 l a u = (l + a).fdiv 2 := rfl

/-! ## Pixel step -/

theorem ljpegStep_pixel_exact (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.yield s')) :
    ∃ cat v p1 p2,
      jHuff tbl ent s.2.2 = some (cat, p1) ∧
      (if cat = 0 then v = 0 ∧ p2 = p1
       else jReadBits ent p1 cat = some (v, p2)) ∧
      s' =
        (s.1.set! idx
            (ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat)),
          (s.2.1.set! (idx * 2)
                (UInt8.ofNat
                  ((ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat)) &&& 255))).set!
            (idx * 2 + 1)
            (UInt8.ofNat
              (((ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat)) >>> 8) &&& 255)),
          p2) := by
  unfold ljpegStep at h
  dsimp only at h
  split at h
  · rename_i cat p1 hp
    by_cases hc : cat = 0
    · subst cat
      simp at h
      refine ⟨0, 0, p1, p1, hp, ?_, ?_⟩
      · simp
      · cases h
        simp [Array.set!_eq_setIfInBounds]
    · have hbeq : (cat == 0) = false := by simp [hc]
      simp [hbeq] at h
      split at h
      · rename_i v p2 hr
        refine ⟨cat, v, p1, p2, hp, ?_, ?_⟩
        · simp [hc, hr]
        · cases h
          simp [Array.set!_eq_setIfInBounds]
      · simp at h
  · simp at h

theorem ljpegStep_sample_exact (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.yield s'))
    (hidx : idx < s.1.size) :
    ∃ cat v, s'.1[idx]! =
      ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat) := by
  obtain ⟨cat, v, p1, p2, hp, hread, hs'⟩ := ljpegStep_pixel_exact w info tbl ent idx s s' h
  refine ⟨cat, v, ?_⟩
  rw [hs']
  simp [Array.set!_eq_setIfInBounds, hidx]

theorem ljpegStep_output_exact (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.yield s'))
    (hidx : idx * 2 + 1 < s.2.1.size) :
    ∃ cat v,
      s'.2.1[idx * 2]! = UInt8.ofNat
        ((ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat)) &&& 255) ∧
      s'.2.1[idx * 2 + 1]! = UInt8.ofNat
        (((ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat)) >>> 8) &&& 255) := by
  obtain ⟨cat, v, p1, p2, hp, hread, hs'⟩ :=
    ljpegStep_pixel_exact w info tbl ent idx s s' h
  refine ⟨cat, v, ?_, ?_⟩
  · rw [hs']
    dsimp only
    simp [show idx * 2 < s.2.1.size by omega]
  · rw [hs']
    dsimp only
    simp [hidx]

theorem ljpegStep_sample_lt (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.yield s'))
    (hidx : idx < s.1.size) :
    s'.1[idx]! < 65536 := by
  obtain ⟨cat, v, hsample⟩ := ljpegStep_sample_exact w info tbl ent idx s s' h hidx
  rw [hsample]
  unfold ljpegWrap
  have hlt : (ljpegPredictor w info s.1 idx + extendSign v cat) % 65536 < 65536 :=
    Int.emod_lt_of_pos _ (by decide)
  exact (Int.toNat_lt_toNat (m := (65536 : Int)) (by decide)).2 hlt

/-! ## Step and loop invariants -/

theorem ljpegStep_samples_size (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.yield s')) :
    s'.1.size = s.1.size := by
  obtain ⟨cat, v, p1, p2, hp, hread, hs'⟩ :=
    ljpegStep_pixel_exact w info tbl ent idx s s' h
  rw [hs']
  simp

theorem ljpegStep_size (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s : Array Nat × Array UInt8 × Nat)
    (s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.yield s')) :
    s'.2.1.size = s.2.1.size := by
  unfold ljpegStep at h
  dsimp only at h
  split at h <;> try simp at h
  · rename_i cat p1 hp
    by_cases hc : cat = 0
    · simp [hc] at h
      cases h
      simp
    · simp [hc] at h
      split at h <;> try simp at h
      · cases h
        simp

theorem ljpegStep_not_done (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s : Array Nat × Array UInt8 × Nat)
    (s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.done s')) : False := by
  unfold ljpegStep at h
  dsimp only at h
  split at h <;> try simp at h
  · rename_i cat p1 hp
    by_cases hc : cat = 0
    · simp [hc] at h
    · simp [hc] at h
      split at h <;> try simp at h

theorem forIn_preserves {α β : Type} (l : List α)
    (f : α → β → Option (ForInStep β)) (P : β → Prop)
    (hy : ∀ a b c, f a b = some (.yield c) → P b → P c)
    (hd : ∀ a b c, f a b = some (.done c) → P b → P c) :
    ∀ init, P init → ∀ r, forIn l init f = some r → P r := by
  induction l with
  | nil =>
    intro init h0 r h
    simp at h
    subst h
    exact h0
  | cons a as ih =>
    intro init h0 r h
    rw [List.forIn_cons] at h
    cases hf : f a init with
    | none => simp [hf] at h
    | some s =>
      cases s with
      | yield b =>
        simp [hf] at h
        exact ih b (hy a init b hf h0) r h
      | done b =>
        simp [hf] at h
        subst h
        exact hd a init b hf h0

theorem ljpegLoop_size (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (total : Nat)
    (init : Array Nat × Array UInt8 × Nat)
    (r : Array Nat × Array UInt8 × Nat)
    (h : forIn (List.range total) init
        (fun idx s => ljpegStep w info tbl ent idx s) = some r) :
    r.2.1.size = init.2.1.size := by
  exact forIn_preserves (List.range total)
    (fun idx s => ljpegStep w info tbl ent idx s)
    (fun s => s.2.1.size = init.2.1.size)
    (by
      intro idx b c hf hb
      exact (ljpegStep_size w info tbl ent idx b c hf).trans hb)
    (by
      intro idx b c hf _
      exact (ljpegStep_not_done w info tbl ent idx b c hf).elim)
    init rfl r h

theorem ljpegLoop_samples_size (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (total : Nat)
    (init : Array Nat × Array UInt8 × Nat)
    (r : Array Nat × Array UInt8 × Nat)
    (h : forIn (List.range total) init
        (fun idx s => ljpegStep w info tbl ent idx s) = some r) :
    r.1.size = init.1.size := by
  exact forIn_preserves (List.range total)
    (fun idx s => ljpegStep w info tbl ent idx s)
    (fun s => s.1.size = init.1.size)
    (by
      intro idx b c hf hb
      exact (ljpegStep_samples_size w info tbl ent idx b c hf).trans hb)
    (by
      intro idx b c hf _
      exact (ljpegStep_not_done w info tbl ent idx b c hf).elim)
    init rfl r h

theorem ljpegDecodeBytes_size (d : ByteArray) (w h comps : Nat)
    {out : Array UInt8} (hd : ljpegDecodeBytes d w h comps = some out) :
    out.size = w * h * comps * 2 := by
  unfold ljpegDecodeBytes at hd
  split at hd <;> try simp at hd
  split at hd <;> try simp at hd
  rename_i i1 info i2 i3 tbl i4
  cases hent : entropyStream d info.entropyStart with
  | none => simp [hent] at hd
  | some ent =>
    rw [hent] at hd
    have hbind : (forIn (List.range (w * h * comps))
          (Array.replicate (w * h * comps) 0,
            Array.replicate (w * h * comps * 2) 0, 0)
          (ljpegStep w info tbl ent)).bind
        (fun res => if ent.size * 8 < res.snd.snd ∨ 7 < ent.size * 8 - res.snd.snd
          then none else some res.snd.fst) =
        some out := hd.2.2.2.2.2.2
    rw [Option.bind_eq_some_iff] at hbind
    obtain ⟨res, hf, hcheck⟩ := hbind
    have hout : res.snd.fst = out := by
      by_cases hc : ent.size * 8 < res.snd.snd ∨ 7 < ent.size * 8 - res.snd.snd
      · simp [hc] at hcheck
      · simp only [hc, if_false, Option.some_inj] at hcheck
        exact hcheck
    have hsize := ljpegLoop_size w info tbl ent (w * h * comps)
      (Array.replicate (w * h * comps) 0,
        Array.replicate (w * h * comps * 2) 0, 0) res hf
    rw [← hout]
    simpa using hsize

/-! ## Loop trace (P3.12) -/

theorem forIn_yield_trace {α β : Type} [Inhabited α] [Inhabited β] :
    ∀ (l : List α) (init r : β) (f : α → β → Option (ForInStep β)),
      forIn l init f = some r →
      (∀ a b c, f a b = some (.done c) → False) →
      ∃ ss : List β, ss.length = l.length + 1 ∧ ss.head? = some init ∧
        ss.getLast? = some r ∧
        ∀ i, i < l.length → f l[i]! ss[i]! = some (ForInStep.yield ss[i + 1]!) := by
  intro l
  induction l with
  | nil =>
      intro init r f h _hnd
      simp at h
      subst h
      refine ⟨[init], by simp, by simp, by simp, ?_⟩
      intro i hi
      simp at hi
  | cons a as ih =>
      intro init r f h hnd
      rw [List.forIn_cons] at h
      cases hf : f a init with
      | none => simp [hf] at h
      | some s =>
          cases s with
          | done b => exact (hnd a init b hf).elim
          | yield b =>
              simp [hf] at h
              obtain ⟨ss, hlen, hhead, hlast, hstep⟩ := ih b r f h hnd
              refine ⟨init :: ss, by simp [hlen], by simp, ?_, ?_⟩
              · cases ss with
                | nil => simp at hlen
                | cons s0 rest =>
                  simp at hlast ⊢
                  exact hlast
              · intro i hi
                cases i with
                | zero =>
                    cases ss with
                    | nil => simp at hlen
                    | cons s0 rest =>
                      simp at hhead
                      subst hhead
                      simpa using hf
                | succ i =>
                    have hi' : i < as.length := by simpa using hi
                    simpa using hstep i hi'

/-- P3.12: the LJPEG decode loop yields a per-pixel step trace. -/
theorem ljpegLoop_trace (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (total : Nat)
    (init r : Array Nat × Array UInt8 × Nat)
    (h : forIn (List.range total) init (fun idx s => ljpegStep w info tbl ent idx s) = some r) :
    ∃ ss : List (Array Nat × Array UInt8 × Nat),
      ss.length = total + 1 ∧ ss.head? = some init ∧ ss.getLast? = some r ∧
      ∀ i, i < total → ljpegStep w info tbl ent i ss[i]! = some (ForInStep.yield ss[i + 1]!) := by
  have htr := forIn_yield_trace (List.range total) init r
    (fun idx s => ljpegStep w info tbl ent idx s) h
    (by intro a b c hd; exact ljpegStep_not_done w info tbl ent a b c hd)
  obtain ⟨ss, hlen, hhead, hlast, hstep⟩ := htr
  refine ⟨ss, by simpa using hlen, hhead, hlast, ?_⟩
  intro i hi
  have hi' : i < (List.range total).length := by simpa using hi
  have := hstep i hi'
  have hr : (List.range total)[i]! = i := by simp [hi]
  simpa [hr] using this

end Dng
