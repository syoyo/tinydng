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

private theorem none_eq_some_false {α : Type} {a : α}
    (h : (none : Option α) = some a) : False := by
  cases h

theorem ljpegDecodeSingle_size (d : ByteArray) (w h comps : Nat)
    {out : Array UInt8} (hd : ljpegDecodeSingle d w h comps = some out) :
    out.size = w * h * comps * 2 := by
  unfold ljpegDecodeSingle at hd
  split at hd <;> try simp at hd
  split at hd <;> try simp at hd
  split at hd <;> try simp at hd
  rename_i a info c e tbl j k m q
  have hbind : (forIn (List.range (w * h * comps))
        (Array.replicate (w * h * comps) 0,
          Array.replicate (w * h * comps * 2) 0, 0)
        (ljpegStep w info tbl m)).bind
      (fun res => if m.size * 8 < res.snd.snd ∨ 7 < m.size * 8 - res.snd.snd
        then none else some res.snd.fst) =
      some out := hd.2.2.2.2.2.2.2
  rw [Option.bind_eq_some_iff] at hbind
  obtain ⟨res, hf, hcheck⟩ := hbind
  have hout : res.snd.fst = out := by
    by_cases hc : m.size * 8 < res.snd.snd ∨ 7 < m.size * 8 - res.snd.snd
    · simp [hc] at hcheck
    · simp only [hc, if_false, Option.some_inj] at hcheck
      exact hcheck
  have hsize := ljpegLoop_size w info tbl m (w * h * comps)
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

/-- The loop trace refined with the Huffman symbol decoded at each step:
every step of the trace reads `(cat, p1)` from `jHuff` and writes the
predictor-plus-residual pixel into the sample and output buffers. -/
theorem ljpegLoop_trace_huff (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (total : Nat)
    (init r : Array Nat × Array UInt8 × Nat)
    (h : forIn (List.range total) init (fun idx s => ljpegStep w info tbl ent idx s) = some r) :
    ∃ ss : List (Array Nat × Array UInt8 × Nat),
      ss.length = total + 1 ∧ ss.head? = some init ∧ ss.getLast? = some r ∧
      ∀ i, i < total →
        ∃ cat v p1 p2,
          jHuff tbl ent ss[i]!.2.2 = some (cat, p1) ∧
          (if cat = 0 then v = 0 ∧ p2 = p1
           else jReadBits ent p1 cat = some (v, p2)) ∧
          ss[i + 1]! =
            (ss[i]!.1.set! i
                (ljpegWrap (ljpegPredictor w info ss[i]!.1 i + extendSign v cat)),
              (ss[i]!.2.1.set! (i * 2)
                    (UInt8.ofNat
                      ((ljpegWrap (ljpegPredictor w info ss[i]!.1 i + extendSign v cat)) &&& 255))).set!
                (i * 2 + 1)
                (UInt8.ofNat
                  (((ljpegWrap (ljpegPredictor w info ss[i]!.1 i + extendSign v cat)) >>> 8) &&& 255)),
              p2) := by
  obtain ⟨ss, hlen, hhead, hlast, hstep⟩ := ljpegLoop_trace w info tbl ent total init r h
  exact ⟨ss, hlen, hhead, hlast, fun i hi =>
    ljpegStep_pixel_exact w info tbl ent i ss[i]! ss[i + 1]! (hstep i hi)⟩


/-- A pixel step only writes its own two output words. -/
theorem ljpegStep_frame (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.yield s'))
    {k : Nat} (h1 : k ≠ idx * 2) (h2 : k ≠ idx * 2 + 1) :
    s'.2.1[k]! = s.2.1[k]! := by
  obtain ⟨cat, v, p1, p2, hp, hread, hs'⟩ := ljpegStep_pixel_exact w info tbl ent idx s s' h
  rw [hs']
  dsimp only
  rw [Array.getElem!_set!_ne _ (idx * 2 + 1) k _ (by omega),
    Array.getElem!_set!_ne _ (idx * 2) k _ (by omega)]

/-- Words written at step `i` survive to the final result: later steps only
write their own indices. -/
theorem ljpegLoop_trace_survives (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (total : Nat)
    (init r : Array Nat × Array UInt8 × Nat)
    (h : forIn (List.range total) init (fun idx s => ljpegStep w info tbl ent idx s) = some r) :
    ∃ ss : List (Array Nat × Array UInt8 × Nat),
      ss.length = total + 1 ∧ ss.head? = some init ∧ ss.getLast? = some r ∧
      ∀ i, i < total → ∀ k, k < 2 * i + 2 → r.2.1[k]! = ss[i + 1]!.2.1[k]! := by
  obtain ⟨ss, hlen, hhead, hlast, hstep⟩ := ljpegLoop_trace w info tbl ent total init r h
  refine ⟨ss, hlen, hhead, hlast, fun i hi k hk => ?_⟩
  have hsurv : ∀ d, i + 1 + d ≤ total →
      ss[i + 1 + d]!.2.1[k]! = ss[i + 1]!.2.1[k]! := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro hle
      have hs := hstep (i + 1 + d) (by omega)
      have hf := ljpegStep_frame w info tbl ent (i + 1 + d)
        ss[i + 1 + d]! ss[i + 1 + d + 1]! hs (k := k) (by omega) (by omega)
      rw [show i + 1 + (d + 1) = i + 1 + d + 1 from by omega]
      rw [hf, ihd (by omega)]
  have hq : ss[total]? = some r := by
    have h1 := hlast
    rw [List.getLast?_eq_getElem?] at h1
    rwa [show ss.length - 1 = total by omega] at h1
  have hsst : ss[total]! = r := by
    rw [LawfulGetElem.getElem!_def, hq]
  have hfin := hsurv (total - (i + 1)) (by omega)
  rw [show i + 1 + (total - (i + 1)) = total from by omega] at hfin
  rw [← hsst]
  exact hfin

/-- Final output words are tied to their step's Huffman symbol: each step
reads `(cat, p1)`, and the final buffer's two words for that pixel are the
low/high bytes of the predictor-plus-residual value. -/
theorem ljpegLoop_final_output_huff (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (total : Nat)
    (init r : Array Nat × Array UInt8 × Nat)
    (h : forIn (List.range total) init (fun idx s => ljpegStep w info tbl ent idx s) = some r)
    (hsize : 2 * total ≤ init.2.1.size) :
    ∃ ss : List (Array Nat × Array UInt8 × Nat),
      ss.length = total + 1 ∧ ss.head? = some init ∧ ss.getLast? = some r ∧
      ∀ i, i < total →
        ∃ cat v p1 p2,
          jHuff tbl ent ss[i]!.2.2 = some (cat, p1) ∧
          (if cat = 0 then v = 0 ∧ p2 = p1
           else jReadBits ent p1 cat = some (v, p2)) ∧
          r.2.1[i * 2]! = UInt8.ofNat
            ((ljpegWrap (ljpegPredictor w info ss[i]!.1 i + extendSign v cat)) &&& 255) ∧
          r.2.1[i * 2 + 1]! = UInt8.ofNat
            (((ljpegWrap (ljpegPredictor w info ss[i]!.1 i + extendSign v cat)) >>> 8) &&& 255) := by
  obtain ⟨ss, hlen, hhead, hlast, hstep⟩ := ljpegLoop_trace w info tbl ent total init r h
  have h0 : ss[0]! = init := by
    have h1 := hhead
    rw [List.head?_eq_getElem?] at h1
    rw [LawfulGetElem.getElem!_def, h1]
  have hq : ss[total]? = some r := by
    have h1 := hlast
    rw [List.getLast?_eq_getElem?] at h1
    rwa [show ss.length - 1 = total by omega] at h1
  have hsst : ss[total]! = r := by
    rw [LawfulGetElem.getElem!_def, hq]
  have hsz : ∀ j, j ≤ total → ss[j]!.2.1.size = init.2.1.size := by
    intro j hj
    induction j with
    | zero => rw [h0]
    | succ j ihj =>
      have hs := hstep j (by omega)
      have hstep_size := ljpegStep_size w info tbl ent j ss[j]! ss[j + 1]! hs
      rw [hstep_size, ihj (by omega)]
  refine ⟨ss, hlen, hhead, hlast, fun i hi => ?_⟩
  obtain ⟨cat, v, p1, p2, hp, hread, hs'⟩ :=
    ljpegStep_pixel_exact w info tbl ent i ss[i]! ss[i + 1]! (hstep i hi)
  have hsurv_all : ∀ k, k < 2 * i + 2 → r.2.1[k]! = ss[i + 1]!.2.1[k]! := by
    intro k hk
    have hsurv : ∀ d, i + 1 + d ≤ total →
        ss[i + 1 + d]!.2.1[k]! = ss[i + 1]!.2.1[k]! := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ihd =>
        intro hle
        have hs := hstep (i + 1 + d) (by omega)
        have hf := ljpegStep_frame w info tbl ent (i + 1 + d)
          ss[i + 1 + d]! ss[i + 1 + d + 1]! hs (k := k) (by omega) (by omega)
        rw [show i + 1 + (d + 1) = i + 1 + d + 1 from by omega]
        rw [hf, ihd (by omega)]
    have hfin := hsurv (total - (i + 1)) (by omega)
    rw [show i + 1 + (total - (i + 1)) = total from by omega] at hfin
    rw [← hsst]
    exact hfin
  refine ⟨cat, v, p1, p2, hp, hread, ?_, ?_⟩
  · rw [hsurv_all (i * 2) (by omega), hs']
    dsimp only
    rw [Array.getElem!_set!_ne _ (i * 2 + 1) (i * 2) _ (by omega)]
    rw [Array.getElem!_set!_self _ (i * 2) _ (by
      have := hsz i (by omega); omega)]
  · rw [hsurv_all (i * 2 + 1) (by omega), hs']
    dsimp only
    rw [Array.getElem!_set!_self _ (i * 2 + 1) _ (by
      rw [Array.size_set!]; have := hsz i (by omega); omega)]

/-- A pixel step only writes its own sample index. -/
theorem ljpegStep_frame_sample (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStep w info tbl ent idx s = some (ForInStep.yield s'))
    {k : Nat} (hk : k ≠ idx) : s'.1[k]! = s.1[k]! := by
  obtain ⟨cat, v, p1, p2, hp, hread, hs'⟩ := ljpegStep_pixel_exact w info tbl ent idx s s' h
  rw [hs']
  dsimp only
  rw [Array.getElem!_set!_ne _ idx k _ (by omega)]

/-- Samples written at step `i` survive to the final result. -/
theorem ljpegLoop_trace_sample_survives (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (total : Nat)
    (init r : Array Nat × Array UInt8 × Nat)
    (h : forIn (List.range total) init (fun idx s => ljpegStep w info tbl ent idx s) = some r) :
    ∃ ss : List (Array Nat × Array UInt8 × Nat),
      ss.length = total + 1 ∧ ss.head? = some init ∧ ss.getLast? = some r ∧
      ∀ i, i < total → ∀ k, k < i + 1 → r.1[k]! = ss[i + 1]!.1[k]! := by
  obtain ⟨ss, hlen, hhead, hlast, hstep⟩ := ljpegLoop_trace w info tbl ent total init r h
  refine ⟨ss, hlen, hhead, hlast, fun i hi k hk => ?_⟩
  have hsurv : ∀ d, i + 1 + d ≤ total →
      ss[i + 1 + d]!.1[k]! = ss[i + 1]!.1[k]! := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro hle
      have hs := hstep (i + 1 + d) (by omega)
      have hf := ljpegStep_frame_sample w info tbl ent (i + 1 + d)
        ss[i + 1 + d]! ss[i + 1 + d + 1]! hs (k := k) (by omega)
      rw [show i + 1 + (d + 1) = i + 1 + d + 1 from by omega]
      rw [hf, ihd (by omega)]
  have hq : ss[total]? = some r := by
    have h1 := hlast
    rw [List.getLast?_eq_getElem?] at h1
    rwa [show ss.length - 1 = total by omega] at h1
  have hsst : ss[total]! = r := by
    rw [LawfulGetElem.getElem!_def, hq]
  have hfin := hsurv (total - (i + 1)) (by omega)
  rw [show i + 1 + (total - (i + 1)) = total from by omega] at hfin
  rw [← hsst]
  exact hfin

/-- Baseline / progressive / arithmetic SOF markers are not lossless SOF3:
the model's `ljpegDecodeBytes` rejects a stream that starts with SOI + SOF0. -/
theorem ljpegDecodeBytes_rejects_sof0 :
    ljpegDecodeBytes (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xC0, 0x00, 0x02]) 1 1 1 = none := by
  decide


theorem ljpegDecodeBytes_rejects_sof1 :
    ljpegDecodeBytes (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xC1, 0x00, 0x02]) 1 1 1 = none := by
  decide

theorem ljpegDecodeBytes_rejects_sof2 :
    ljpegDecodeBytes (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xC2, 0x00, 0x02]) 1 1 1 = none := by
  decide

theorem ljpegDecodeBytes_rejects_sof11 :
    ljpegDecodeBytes (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xCB, 0x00, 0x02]) 1 1 1 = none := by
  decide

/-- A stream without the SOI marker is rejected, as in the C decoder. -/
theorem ljpegDecodeBytes_rejects_no_soi :
    ljpegDecodeBytes (ByteArray.mk #[0x08, 0xD8, 0xFF, 0xC3, 0x00, 0x02]) 1 1 1 = none := by
  decide


theorem ljpegStepComp_size (w spp c : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (idx : Nat) (s : Array Nat × Array UInt8 × Nat)
    (s' : Array Nat × Array UInt8 × Nat)
    (h : ljpegStepComp w spp c info tbl ent idx s = some (ForInStep.yield s')) :
    s'.2.1.size = s.2.1.size := by
  unfold ljpegStepComp at h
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

theorem ljpegStepMulti_size (w h spp : Nat) (info : JpegInfo) (tbls : Array HCode)
    (ent : ByteArray) (k : Nat) (s : Array (Array Nat) × Array UInt8 × Nat)
    (s' : Array (Array Nat) × Array UInt8 × Nat)
    (hs : ljpegStepMulti w h spp info tbls ent k s = some (ForInStep.yield s')) :
    s'.2.1.size = s.2.1.size := by
  unfold ljpegStepMulti at hs
  dsimp only at hs
  split at hs <;> try simp at hs
  · rename_i cat p1 hp
    by_cases hc : cat = 0
    · simp [hc] at hs
      cases hs
      simp
    · simp [hc] at hs
      split at hs <;> try simp at hs
      · cases hs
        simp

theorem ljpegStepMulti_not_done (w h spp : Nat) (info : JpegInfo) (tbls : Array HCode)
    (ent : ByteArray) (k : Nat) (s : Array (Array Nat) × Array UInt8 × Nat)
    (s' : Array (Array Nat) × Array UInt8 × Nat)
    (hs : ljpegStepMulti w h spp info tbls ent k s = some (ForInStep.done s')) : False := by
  unfold ljpegStepMulti at hs
  dsimp only at hs
  split at hs <;> try simp at hs
  · rename_i cat p1 hp
    by_cases hc : cat = 0
    · simp [hc] at hs
    · simp [hc] at hs
      split at hs <;> try simp at hs

theorem ljpegMultiScan_size (w h spp : Nat) (info : JpegInfo) (tbls : Array HCode)
    (ent : ByteArray) (samples : Array (Array Nat)) (out : Array UInt8) (bitpos : Nat)
    (r : Array (Array Nat) × Array UInt8 × Nat)
    (hr : ljpegMultiScan w h spp info tbls ent samples out bitpos = some r) :
    r.2.1.size = out.size := by
  unfold ljpegMultiScan at hr
  exact forIn_preserves _
    (ljpegStepMulti w h spp info tbls ent)
    (fun s => s.2.1.size = out.size)
    (by intro a b c hb hP; rw [ljpegStepMulti_size w h spp info tbls ent a b c hb]; exact hP)
    (by intro a b c hb hP; exact (ljpegStepMulti_not_done w h spp info tbls ent a b c hb).elim)
    (samples, out, bitpos) rfl r hr


/-- Per-component sample exactness: a successful interleaved step writes
exactly the wrapped predictor-plus-residual value into component
`k % spp` at pixel `k / spp`, and advances the entropy cursor to `p2`. -/
theorem ljpegStepMulti_sample_exact (w h spp : Nat) (info : JpegInfo)
    (tbls : Array HCode) (ent : ByteArray) (k : Nat)
    (s s' : Array (Array Nat) × Array UInt8 × Nat)
    (hs : ljpegStepMulti w h spp info tbls ent k s = some (ForInStep.yield s')) :
    ∃ cat v p1 p2,
      jHuff (tbls[k % spp]!) ent s.2.2 = some (cat, p1) ∧
      (if cat = 0 then v = 0 ∧ p2 = p1
       else jReadBits ent p1 cat = some (v, p2)) ∧
      s'.1 = s.1.set! (k % spp)
        ((s.1[k % spp]!).set! (k / spp)
          (ljpegWrap (ljpegPredictor w info (s.1[k % spp]!) (k / spp) + extendSign v cat))) ∧
      s'.2.2 = p2 := by
  unfold ljpegStepMulti at hs
  dsimp only at hs
  split at hs
  · rename_i cat p1 hp
    by_cases hc : cat = 0
    · subst cat
      simp at hs
      refine ⟨0, 0, p1, p1, hp, ?_, ?_, ?_⟩
      · simp
      · cases hs
        simp [Array.set!_eq_setIfInBounds]
      · cases hs
        rfl
    · have hbeq : (cat == 0) = false := by simp [hc]
      simp [hbeq] at hs
      split at hs
      · rename_i v p2 hr
        refine ⟨cat, v, p1, p2, hp, ?_, ?_, ?_⟩
        · simp [hc, hr]
        · cases hs
          simp [Array.set!_eq_setIfInBounds]
        · cases hs
          rfl
      · simp at hs
  · simp at hs


/-- Marker-level rejection: `parseJpeg` returns `none` on SOI + SOF0. -/
theorem parseJpeg_rejects_sof0 :
    parseJpeg (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xC0, 0x00, 0x02]) 0 1000 {} = none := by
  decide

theorem parseJpeg_rejects_sof1 :
    parseJpeg (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xC1, 0x00, 0x02]) 0 1000 {} = none := by
  decide

theorem parseJpeg_rejects_sof2 :
    parseJpeg (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xC2, 0x00, 0x02]) 0 1000 {} = none := by
  decide

theorem parseJpeg_rejects_sof11 :
    parseJpeg (ByteArray.mk #[0xFF, 0xD8, 0xFF, 0xCB, 0x00, 0x02]) 0 1000 {} = none := by
  decide


theorem ljpegDecodeMulti_size (d : ByteArray) (w h comps : Nat)
    {out : Array UInt8} (hd : ljpegDecodeMulti d w h comps = some out) :
    out.size = w * h * comps * 2 := by
  unfold ljpegDecodeMulti at hd
  cases hp : ljpegMultiParams d w h comps with
  | none => simp [hp] at hd
  | some p =>
    rcases p with ⟨info, tbls, ent⟩
    simp only [hp] at hd
    change (ljpegMultiScan w h comps info tbls ent
        (Array.replicate comps (Array.replicate (w * h) 0))
        (Array.replicate (w * h * comps * 2) 0) 0).bind
      (fun res => if (decide (res.snd.snd > ent.size * 8) ||
          decide (ent.size * 8 - res.snd.snd > 7)) = true then none else some res.snd.fst) = some out at hd
    rw [Option.bind_eq_some_iff] at hd
    obtain ⟨res, hms, hchk⟩ := hd
    have hout : res.2.1 = out := by
      split at hchk
      · simp at hchk
      · simp only [Option.some.injEq] at hchk
        exact hchk
    have hsize := ljpegMultiScan_size w h comps info tbls ent
      (Array.replicate comps (Array.replicate (w * h) 0))
      (Array.replicate (w * h * comps * 2) 0) 0 res hms
    rw [← hout]
    simpa using hsize

theorem ljpegDecodeBytes_size (d : ByteArray) (w h comps : Nat)
    {out : Array UInt8} (hd : ljpegDecodeBytes d w h comps = some out) :
    out.size = w * h * comps * 2 := by
  unfold ljpegDecodeBytes at hd
  split at hd
  · exact ljpegDecodeSingle_size d w h comps hd
  · exact ljpegDecodeMulti_size d w h comps hd


theorem parseJpeg_rejects_all_lossy_sof :
    lossySofMarkers.all (fun m =>
      (parseJpeg (ByteArray.mk #[0xFF, 0xD8, 0xFF, UInt8.ofNat m, 0x00, 0x02])
        0 1000 {}).isNone) = true := by
  decide

/-- Complete marker-level rejection for every lossy/progressive/arithmetic
SOF variant: baseline, extended, progressive, differential, and SOF11. -/
theorem parseJpeg_rejects_lossy_sof (m : Nat) (hm : m ∈ lossySofMarkers) :
    parseJpeg (ByteArray.mk #[0xFF, 0xD8, 0xFF, UInt8.ofNat m, 0x00, 0x02])
      0 1000 {} = none := by
  have h := parseJpeg_rejects_all_lossy_sof
  have hm' := (List.all_eq_true.mp h) m hm
  simpa [Option.isNone_iff_eq_none] using hm'



/-- Full pixel-step exactness for an interleaved multi-component scan:
the successful step writes the reconstructed sample into component
`k % spp` at pixel `k / spp`, writes its low/high bytes into the interleaved
output at `(k / spp * spp + k % spp) * 2`, and advances the cursor. -/
theorem ljpegStepMulti_pixel_exact (w h spp : Nat) (info : JpegInfo)
    (tbls : Array HCode) (ent : ByteArray) (k : Nat)
    (s s' : Array (Array Nat) × Array UInt8 × Nat)
    (hs : ljpegStepMulti w h spp info tbls ent k s = some (ForInStep.yield s')) :
    ∃ cat v p1 p2,
      jHuff (tbls[k % spp]!) ent s.2.2 = some (cat, p1) ∧
      (if cat = 0 then v = 0 ∧ p2 = p1
       else jReadBits ent p1 cat = some (v, p2)) ∧
      s' =
        (s.1.set! (k % spp)
            ((s.1[k % spp]!).set! (k / spp)
              (ljpegWrap (ljpegPredictor w info (s.1[k % spp]!) (k / spp) + extendSign v cat))),
          (s.2.1.set! (((k / spp) * spp + (k % spp)) * 2)
                (UInt8.ofNat
                  ((ljpegWrap (ljpegPredictor w info (s.1[k % spp]!) (k / spp) + extendSign v cat)) &&& 255))).set!
            (((k / spp) * spp + (k % spp)) * 2 + 1)
            (UInt8.ofNat
              (((ljpegWrap (ljpegPredictor w info (s.1[k % spp]!) (k / spp) + extendSign v cat)) >>> 8) &&& 255)),
          p2) := by
  unfold ljpegStepMulti at hs
  dsimp only at hs
  split at hs
  · rename_i cat p1 hp
    by_cases hc : cat = 0
    · subst cat
      simp at hs
      refine ⟨0, 0, p1, p1, hp, ?_, ?_⟩
      · simp
      · cases hs
        simp [Array.set!_eq_setIfInBounds]
    · have hbeq : (cat == 0) = false := by simp [hc]
      simp [hbeq] at hs
      split at hs
      · rename_i v p2 hr
        refine ⟨cat, v, p1, p2, hp, ?_, ?_⟩
        · simp [hc, hr]
        · cases hs
          simp [Array.set!_eq_setIfInBounds]
      · simp at hs
  · simp at hs


/-- Per-component pixel exactness for the single-plane multi-component
step: the sample is written at pixel `idx` of the component plane and its
low/high bytes at the interleaved output position `(idx * spp + c) * 2`. -/
theorem ljpegStepComp_pixel_exact (w spp c : Nat) (info : JpegInfo)
    (tbl : HCode) (ent : ByteArray) (idx : Nat)
    (s s' : Array Nat × Array UInt8 × Nat)
    (hs : ljpegStepComp w spp c info tbl ent idx s = some (ForInStep.yield s')) :
    ∃ cat v p1 p2,
      jHuff tbl ent s.2.2 = some (cat, p1) ∧
      (if cat = 0 then v = 0 ∧ p2 = p1
       else jReadBits ent p1 cat = some (v, p2)) ∧
      s' =
        (s.1.set! idx
            (ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat)),
          (s.2.1.set! ((idx * spp + c) * 2)
                (UInt8.ofNat
                  ((ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat)) &&& 255))).set!
            ((idx * spp + c) * 2 + 1)
            (UInt8.ofNat
              (((ljpegWrap (ljpegPredictor w info s.1 idx + extendSign v cat)) >>> 8) &&& 255)),
          p2) := by
  unfold ljpegStepComp at hs
  dsimp only at hs
  split at hs
  · rename_i cat p1 hp
    by_cases hc : cat = 0
    · subst cat
      simp at hs
      refine ⟨0, 0, p1, p1, hp, ?_, ?_⟩
      · simp
      · cases hs
        simp [Array.set!_eq_setIfInBounds]
    · have hbeq : (cat == 0) = false := by simp [hc]
      simp [hbeq] at hs
      split at hs
      · rename_i v p2 hr
        refine ⟨cat, v, p1, p2, hp, ?_, ?_⟩
        · simp [hc, hr]
        · cases hs
          simp [Array.set!_eq_setIfInBounds]
      · simp at hs
  · simp at hs


/-- Whole-scan interleaved trace: `ljpegMultiScan` has one state per scan
sample, starts at the initial planes/bit cursor, ends at the result, and each
step is exactly `ljpegStepMulti` on consecutive states. -/
theorem ljpegMultiScan_trace (w h spp : Nat) (info : JpegInfo)
    (tbls : Array HCode) (ent : ByteArray)
    (samples : Array (Array Nat)) (out : Array UInt8) (bitpos : Nat)
    (r : Array (Array Nat) × Array UInt8 × Nat)
    (hr : ljpegMultiScan w h spp info tbls ent samples out bitpos = some r) :
    ∃ ss : List (Array (Array Nat) × Array UInt8 × Nat),
      ss.length = w * h * spp + 1 ∧
      ss.head? = some (samples, out, bitpos) ∧
      ss.getLast? = some r ∧
      ∀ i, i < w * h * spp →
        ljpegStepMulti w h spp info tbls ent ((List.range (w * h * spp))[i]!) ss[i]! =
          some (ForInStep.yield ss[i + 1]!) := by
  unfold ljpegMultiScan at hr
  have h := forIn_yield_trace (List.range (w * h * spp))
    (samples, out, bitpos) r (ljpegStepMulti w h spp info tbls ent) hr
    (by intro a b c hd
        exact ljpegStepMulti_not_done w h spp info tbls ent a b c hd)
  obtain ⟨ss, hlen, hhead, hlast, hstep⟩ := h
  refine ⟨ss, ?_, hhead, hlast, ?_⟩
  · simpa using hlen
  · intro i hi
    exact hstep i (by simpa using hi)


end Dng
