import Dng.Proofs.Ljpeg

/-!
# Generic loop-trace lemmas

`forIn_yield_trace` (in `Proofs/Ljpeg.lean`) turns a successful `forIn` into an
explicit state trace `ss`.  The lemmas here reason about such a trace once,
independent of the step function, so that per-codec "survives to the result"
arguments become one-line instantiations.
-/

namespace Dng

/-- The last element of a length-`total + 1` trace is `ss[total]!`. -/
theorem trace_last_getElem! {β : Type} [Inhabited β] (ss : List β) (total : Nat)
    (r : β) (hlen : ss.length = total + 1) (hlast : ss.getLast? = some r) :
    ss[total]! = r := by
  have hq : ss[total]? = some r := by
    rw [List.getLast?_eq_getElem?] at hlast
    rwa [show ss.length - 1 = total by omega] at hlast
  rw [LawfulGetElem.getElem!_def, hq]

/-- Frame-based survival: if every step after `i` leaves the observation `get`
unchanged, the final state observes what state `i + 1` observed. -/
theorem trace_get_survives {β γ : Type} [Inhabited β] (ss : List β)
    (total i : Nat) (r : β) (get : β → γ)
    (hlen : ss.length = total + 1) (hlast : ss.getLast? = some r) (hi : i < total)
    (hframe : ∀ j, i < j → j < total → get ss[j + 1]! = get ss[j]!) :
    get r = get ss[i + 1]! := by
  have hsurv : ∀ d, i + 1 + d ≤ total → get ss[i + 1 + d]! = get ss[i + 1]! := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ihd =>
      intro hle
      rw [show i + 1 + (d + 1) = i + 1 + d + 1 from by omega,
        hframe (i + 1 + d) (by omega) (by omega), ihd (by omega)]
  have hfin := hsurv (total - (i + 1)) (by omega)
  rw [show i + 1 + (total - (i + 1)) = total from by omega,
    trace_last_getElem! ss total r hlen hlast] at hfin
  exact hfin

/-- Re-derivation of `ljpegLoop_trace_survives` from the generic lemma. -/
theorem ljpegLoop_trace_survives' (w : Nat) (info : JpegInfo) (tbl : HCode)
    (ent : ByteArray) (total : Nat)
    (init r : Array Nat × Array UInt8 × Nat)
    (h : forIn (List.range total) init (fun idx s => ljpegStep w info tbl ent idx s) = some r) :
    ∃ ss : List (Array Nat × Array UInt8 × Nat),
      ss.length = total + 1 ∧ ss.head? = some init ∧ ss.getLast? = some r ∧
      ∀ i, i < total → ∀ k, k < 2 * i + 2 → r.2.1[k]! = ss[i + 1]!.2.1[k]! := by
  obtain ⟨ss, hlen, hhead, hlast, hstep⟩ := ljpegLoop_trace w info tbl ent total init r h
  exact ⟨ss, hlen, hhead, hlast, fun i hi k hk =>
    trace_get_survives ss total i r (fun s => s.2.1[k]!) hlen hlast hi
      (fun j hij hj => ljpegStep_frame w info tbl ent j ss[j]! ss[j + 1]! (hstep j hj)
        (by omega) (by omega))⟩

end Dng
