import Dng.Codec.PackBits

/-!
# PackBits decoder properties (P2)

Size/bound lemmas for the top-level `packbitsDecodeGo` helper.
-/

namespace Dng

theorem foldl_push_const_size (l : List Nat) (out : Array UInt8) (v : UInt8) :
    (l.foldl (fun out _ => out.push v) out).size = out.size + l.length := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons, ih, Array.size_push]

theorem foldl_push_get_size (l : List Nat) (out : Array UInt8) (input : ByteArray) (ip1 : Nat) :
    (l.foldl (fun out k => out.push (input.get! (ip1 + k))) out).size = out.size + l.length := by
  induction l generalizing out with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons, ih, Array.size_push]

end Dng

