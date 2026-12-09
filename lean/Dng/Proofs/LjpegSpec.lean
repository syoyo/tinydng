import Dng.Proofs.Trace

/-!
# LJPEG decode = entropy layer ∘ reconstruction (M1)

The executable scan loop (`forIn … ljpegStep`) interleaves Huffman/bit-reader
work with prediction.  Here it is split into two independent, declarative
layers:

* `ljpegDiffs` — the entropy layer: decodes one signed residual per scanned
  sample from the bit position, by structural recursion;
* `ljpegRecon` — the reconstruction layer: a pure fold that applies
  predictor + residual (mod 2^16) and stores the sample and its LE16 word.

`ljpegLoop_eq_spec` proves the loop equals "decode all residuals, then
reconstruct", for any index list and starting state.
-/

namespace Dng

/-- Entropy layer, one sample: Huffman category, then the residual bits. -/
def ljpegDiff (tbl : HCode) (ent : ByteArray) (pos : Nat) : Option (Int × Nat) :=
  match jHuff tbl ent pos with
  | some (cat, p1) =>
    match (if cat == 0 then some (0, p1) else jReadBits ent p1 cat) with
    | some (v, p2) => some (extendSign v cat, p2)
    | none => none
  | none => none

/-- Entropy layer, one residual per element of `l` (only its length matters). -/
def ljpegDiffs (tbl : HCode) (ent : ByteArray) : List Nat → Nat → Option (List Int × Nat)
  | [], p => some ([], p)
  | _ :: l, p =>
    match ljpegDiff tbl ent p with
    | some (d, p1) =>
      match ljpegDiffs tbl ent l p1 with
      | some (ds, p2) => some (d :: ds, p2)
      | none => none
    | none => none

/-- Reconstruction of one sample from its residual. -/
def ljpegUpd (w : Nat) (info : JpegInfo) (s : Array Nat × Array UInt8)
    (idx : Nat) (d : Int) : Array Nat × Array UInt8 :=
  let sample := ljpegWrap (ljpegPredictor w info s.1 idx + d)
  (s.1.set! idx sample,
    (s.2.set! (idx * 2) (UInt8.ofNat (sample &&& 255))).set! (idx * 2 + 1)
      (UInt8.ofNat ((sample >>> 8) &&& 255)))

/-- Reconstruction layer: a pure left fold over `(index, residual)` pairs. -/
def ljpegRecon (w : Nat) (info : JpegInfo) :
    List (Nat × Int) → Array Nat × Array UInt8 → Array Nat × Array UInt8
  | [], s => s
  | (idx, d) :: l, s => ljpegRecon w info l (ljpegUpd w info s idx d)

/-- One executable step = one entropy step followed by one reconstruction. -/
theorem ljpegStep_eq (w : Nat) (info : JpegInfo) (tbl : HCode) (ent : ByteArray)
    (idx : Nat) (s : Array Nat × Array UInt8 × Nat) :
    ljpegStep w info tbl ent idx s =
      (ljpegDiff tbl ent s.2.2).map (fun dp =>
        ForInStep.yield ((ljpegUpd w info (s.1, s.2.1) idx dp.1).1,
          (ljpegUpd w info (s.1, s.2.1) idx dp.1).2, dp.2)) := by
  obtain ⟨smp, out, p⟩ := s
  unfold ljpegStep ljpegDiff
  dsimp only
  rcases hj : jHuff tbl ent p with _ | ⟨cat, p1⟩
  · rfl
  · dsimp only
    rcases hr : (if cat == 0 then some (0, p1) else jReadBits ent p1 cat) with _ | ⟨v, p2⟩
    · rfl
    · rfl

/-- **M1 core theorem.** The LJPEG scan loop equals: decode every residual
with the entropy layer, then fold the reconstruction over them. -/
theorem ljpegLoop_eq_spec (w : Nat) (info : JpegInfo) (tbl : HCode) (ent : ByteArray) :
    ∀ (l : List Nat) (smp : Array Nat) (out : Array UInt8) (p : Nat),
      forIn l (smp, out, p) (fun idx s => ljpegStep w info tbl ent idx s) =
        (ljpegDiffs tbl ent l p).map (fun dsp =>
          ((ljpegRecon w info (l.zip dsp.1) (smp, out)).1,
            (ljpegRecon w info (l.zip dsp.1) (smp, out)).2, dsp.2)) := by
  intro l
  induction l with
  | nil => intro smp out p; rfl
  | cons a l ih =>
    intro smp out p
    rw [List.forIn_cons, ljpegStep_eq]
    simp only [ljpegDiffs]
    cases ljpegDiff tbl ent p with
    | none => rfl
    | some dp =>
      obtain ⟨d, p1⟩ := dp
      simp only [Option.map_some, Option.bind_some, Option.bind_eq_bind]
      show forIn l _ _ = _
      rw [ih]
      cases ljpegDiffs tbl ent l p1 with
      | none => rfl
      | some dsp => rfl

/-- **M1, decoder level.** A successful single-component LJPEG decode is
exactly the reconstruction fold over the residuals decoded by the entropy
layer, starting from zeroed buffers; the entropy layer also ends within the
last byte of the payload. -/
theorem ljpegDecodeSingle_eq_spec (d : ByteArray) (w h comps : Nat)
    {out : Array UInt8} (hd : ljpegDecodeSingle d w h comps = some out) :
    ∃ info tbl ent ds p,
      ljpegDiffs tbl ent (List.range (w * h * comps)) 0 = some (ds, p) ∧
      p ≤ ent.size * 8 ∧ ent.size * 8 - p ≤ 7 ∧
      out = (ljpegRecon w info ((List.range (w * h * comps)).zip ds)
        (Array.replicate (w * h * comps) 0,
          Array.replicate (w * h * comps * 2) 0)).2 := by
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
  have hspec := ljpegLoop_eq_spec w info tbl m (List.range (w * h * comps))
    (Array.replicate (w * h * comps) 0) (Array.replicate (w * h * comps * 2) 0) 0
  rw [show (fun idx s => ljpegStep w info tbl m idx s) = ljpegStep w info tbl m from rfl,
    hf] at hspec
  rcases hds : ljpegDiffs tbl m (List.range (w * h * comps)) 0 with _ | ⟨ds, p⟩
  · rw [hds] at hspec; simp at hspec
  · rw [hds] at hspec
    simp only [Option.map_some, Option.some_inj] at hspec
    by_cases hc : m.size * 8 < res.snd.snd ∨ 7 < m.size * 8 - res.snd.snd
    · simp [hc] at hcheck
    · simp only [hc, if_false, Option.some_inj] at hcheck
      subst hspec
      simp only [not_or, Nat.not_lt] at hc
      exact ⟨info, tbl, m, ds, p, hds, hc.1, hc.2, hcheck.symm⟩

/-! ## Multi-component (interleaved) scan -/

/-- Entropy layer for an interleaved scan: element `k` uses the Huffman
table of component `k % spp`. -/
def ljpegDiffsMulti (spp : Nat) (tbls : Array HCode) (ent : ByteArray) :
    List Nat → Nat → Option (List Int × Nat)
  | [], p => some ([], p)
  | k :: l, p =>
    match ljpegDiff (tbls[k % spp]!) ent p with
    | some (d, p1) =>
      match ljpegDiffsMulti spp tbls ent l p1 with
      | some (ds, p2) => some (d :: ds, p2)
      | none => none
    | none => none

/-- Reconstruction of scan element `k` (pixel `k / spp`, component `k % spp`). -/
def ljpegUpdMulti (w spp : Nat) (info : JpegInfo)
    (s : Array (Array Nat) × Array UInt8) (k : Nat) (d : Int) :
    Array (Array Nat) × Array UInt8 :=
  let idx := k / spp
  let c := k % spp
  let smp := s.1[c]!
  let sample := ljpegWrap (ljpegPredictor w info smp idx + d)
  let oi := idx * spp + c
  (s.1.set! c (smp.set! idx sample),
    (s.2.set! (oi * 2) (UInt8.ofNat (sample &&& 255))).set! (oi * 2 + 1)
      (UInt8.ofNat ((sample >>> 8) &&& 255)))

def ljpegReconMulti (w spp : Nat) (info : JpegInfo) :
    List (Nat × Int) → Array (Array Nat) × Array UInt8 → Array (Array Nat) × Array UInt8
  | [], s => s
  | (k, d) :: l, s => ljpegReconMulti w spp info l (ljpegUpdMulti w spp info s k d)

theorem ljpegStepMulti_eq (w h spp : Nat) (info : JpegInfo) (tbls : Array HCode)
    (ent : ByteArray) (k : Nat) (s : Array (Array Nat) × Array UInt8 × Nat) :
    ljpegStepMulti w h spp info tbls ent k s =
      (ljpegDiff (tbls[k % spp]!) ent s.2.2).map (fun dp =>
        ForInStep.yield ((ljpegUpdMulti w spp info (s.1, s.2.1) k dp.1).1,
          (ljpegUpdMulti w spp info (s.1, s.2.1) k dp.1).2, dp.2)) := by
  obtain ⟨smp, out, p⟩ := s
  unfold ljpegStepMulti ljpegDiff
  dsimp only
  rcases hj : jHuff (tbls[k % spp]!) ent p with _ | ⟨cat, p1⟩
  · rfl
  · dsimp only
    rcases hr : (if cat == 0 then some (0, p1) else jReadBits ent p1 cat) with _ | ⟨v, p2⟩
    · rfl
    · rfl

/-- Multi-component analogue of `ljpegLoop_eq_spec`. -/
theorem ljpegMultiLoop_eq_spec (w h spp : Nat) (info : JpegInfo) (tbls : Array HCode)
    (ent : ByteArray) :
    ∀ (l : List Nat) (smp : Array (Array Nat)) (out : Array UInt8) (p : Nat),
      forIn l (smp, out, p) (ljpegStepMulti w h spp info tbls ent) =
        (ljpegDiffsMulti spp tbls ent l p).map (fun dsp =>
          ((ljpegReconMulti w spp info (l.zip dsp.1) (smp, out)).1,
            (ljpegReconMulti w spp info (l.zip dsp.1) (smp, out)).2, dsp.2)) := by
  intro l
  induction l with
  | nil => intro smp out p; rfl
  | cons a l ih =>
    intro smp out p
    rw [List.forIn_cons, ljpegStepMulti_eq]
    simp only [ljpegDiffsMulti]
    cases ljpegDiff (tbls[a % spp]!) ent p with
    | none => rfl
    | some dp =>
      obtain ⟨d, p1⟩ := dp
      simp only [Option.map_some, Option.bind_some, Option.bind_eq_bind]
      show forIn l _ _ = _
      rw [ih]
      cases ljpegDiffsMulti spp tbls ent l p1 with
      | none => rfl
      | some dsp => rfl

/-- `ljpegMultiScan` as entropy layer followed by reconstruction. -/
theorem ljpegMultiScan_eq_spec (w h spp : Nat) (info : JpegInfo) (tbls : Array HCode)
    (ent : ByteArray) (smp : Array (Array Nat)) (out : Array UInt8) (p : Nat) :
    ljpegMultiScan w h spp info tbls ent smp out p =
      (ljpegDiffsMulti spp tbls ent (List.range (w * h * spp)) p).map (fun dsp =>
        ((ljpegReconMulti w spp info ((List.range (w * h * spp)).zip dsp.1) (smp, out)).1,
          (ljpegReconMulti w spp info ((List.range (w * h * spp)).zip dsp.1) (smp, out)).2,
          dsp.2)) :=
  ljpegMultiLoop_eq_spec w h spp info tbls ent _ smp out p

/-- **M1, multi-component decoder level.** -/
theorem ljpegDecodeMulti_eq_spec (d : ByteArray) (w h comps : Nat)
    {out : Array UInt8} (hd : ljpegDecodeMulti d w h comps = some out) :
    ∃ info tbls ent ds p,
      ljpegMultiParams d w h comps = some (info, tbls, ent) ∧
      ljpegDiffsMulti comps tbls ent (List.range (w * h * comps)) 0 = some (ds, p) ∧
      p ≤ ent.size * 8 ∧ ent.size * 8 - p ≤ 7 ∧
      out = (ljpegReconMulti w comps info ((List.range (w * h * comps)).zip ds)
        (Array.replicate comps (Array.replicate (w * h) 0),
          Array.replicate (w * h * comps * 2) 0)).2 := by
  unfold ljpegDecodeMulti at hd
  rcases hp : ljpegMultiParams d w h comps with _ | ⟨info, tbls, ent⟩
  · simp [hp] at hd
  · simp only [hp, ljpegMultiScan_eq_spec] at hd
    rcases hds : ljpegDiffsMulti comps tbls ent (List.range (w * h * comps)) 0 with _ | ⟨ds, p⟩
    · simp [hds] at hd
    · simp only [hds, Option.map_some] at hd
      by_cases hc : p > ent.size * 8 ∨ ent.size * 8 - p > 7
      · simp [hc] at hd
      · simp [hc] at hd
        simp only [not_or, Nat.not_lt, gt_iff_lt] at hc
        exact ⟨info, tbls, ent, ds, p, rfl, hds, hc.1, hc.2, hd.symm⟩

end Dng
