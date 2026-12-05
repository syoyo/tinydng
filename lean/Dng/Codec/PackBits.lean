import Dng.Basic

/-!
# PackBits decoder (TIFF compression 32773)

PackBits stores a sequence of packets: a signed `n` in one byte, followed by
data.  `n >= 0` means the next `n+1` bytes are literal; `n >= -127` means the
next byte is repeated `1-n` times; `n = -128` is a no-op.  The output is
bounded by `outCap` exactly as in `td_packbits_decode`.
-/

namespace Dng

def packbitsDecodeGo (input : ByteArray) (outCap : Nat) : Nat → Nat → Array UInt8 → Option (Array UInt8)
  | 0, _, out => some out
  | fuel + 1, ip, out =>
    if _h : ip < input.size then
      let b := input.get! ip
      let n : Int := (b.toNat : Int) - (if b.toNat ≥ 128 then 256 else 0)
      if n ≥ 0 then
        let cnt := n.toNat + 1
        if ip + 1 + cnt > input.size || out.size + cnt > outCap then none
        else
          let out := (List.range cnt).foldl
            (fun out k => out.push (input.get! (ip + 1 + k))) out
          packbitsDecodeGo input outCap fuel (ip + 1 + cnt) out
      else if b.toNat == 128 then
        packbitsDecodeGo input outCap fuel (ip + 1) out
      else
        let cnt := (1 - n).toNat
        if ip + 1 >= input.size || out.size + cnt > outCap then none
        else
          let v := input.get! (ip + 1)
          let out := (List.range cnt).foldl (fun out _ => out.push v) out
          packbitsDecodeGo input outCap fuel (ip + 2) out
    else some out

def packbitsDecode (input : ByteArray) (outCap : Nat) : Option (Array UInt8) :=
  packbitsDecodeGo input outCap (input.size + 1) 0 #[]

end Dng
