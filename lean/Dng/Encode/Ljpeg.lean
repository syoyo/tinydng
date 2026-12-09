import Dng.Proofs.LjpegEntropy

/-!
# Executable lossless-JPEG (SOF3) encoder

Single-component, 16-bit precision, Annex-H predictor selector `pred`.
Residuals are `ljpegResidual` (the quantity the round-trip proof is about),
categories/bits are `ssssCat`/`ssssBits`, and the Huffman codes come from the
decoder's own `buildLjpegH` over a fixed table (all 17 categories at length
5, which is prefix-free and never uses the all-ones code).  Bits are packed
MSB-first, padded with 1s, and 0xFF bytes are stuffed with 0x00.
-/

namespace Dng

/-- DHT counts for the fixed table, indexed by code length (index 0 unused). -/
def encCounts : Array Nat := #[0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def encSyms : Array Nat := (List.range 17).toArray

/-- The canonical table `buildLjpegH encSyms encCounts` builds (pinned by
`dngunit`): category `i` has the 5-bit code `i`. -/
def encTable : HCode := { tab := (List.range 17).toArray.map (fun i => (5, i, i)) }

/-- `(length, code)` of a category under the fixed table. -/
def encCode (cat : Nat) : Nat × Nat := (5, cat)

/-- `n`-bit MSB-first bit list of `v`. -/
def natBitsMSB (v n : Nat) : List Bool :=
  (List.range n).map (fun i => v.testBit (n - 1 - i))

def encResidualBits (r : Int) : List Bool :=
  let cat := ssssCat r
  let (len, code) := encCode cat
  natBitsMSB code len ++ natBitsMSB (ssssBits r) cat

/-- MSB-first value of a bit list. -/
def bitsToNat (bs : List Bool) : Nat :=
  bs.foldl (fun a b => a * 2 + (if b then 1 else 0)) 0

/-- Bit `i` of a bit list, padding past the end with 1s (JPEG fill bits). -/
def padBit (bits : List Bool) (i : Nat) : Bool := bits.getD i true

/-- Byte `j`: bits `8j .. 8j+7`, MSB first. -/
def packByte (bits : List Bool) (j : Nat) : Nat :=
  bitsToNat ((List.range 8).map (fun i => padBit bits (8 * j + i)))

/-- Pack MSB-first into bytes, padding the last byte with 1s. -/
def packBytes (bits : List Bool) : List UInt8 :=
  (List.range ((bits.length + 7) / 8)).map (fun j => UInt8.ofNat (packByte bits j))

/-- Byte stuffing: every 0xFF is followed by 0x00. -/
def stuffBytes : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if b == 0xFF then b :: 0 :: stuffBytes bs else b :: stuffBytes bs

/-- Pack MSB-first, pad the last byte with 1s, stuff 0xFF with 0x00. -/
def packStuff (bits : List Bool) : ByteArray := ⟨(stuffBytes (packBytes bits)).toArray⟩

def be16 (v : Nat) : List UInt8 := [UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v % 256)]

/-- Encode a `w x h` single-component 16-bit image (row-major samples). -/
def ljpegEncode (w h pred : Nat) (samples : Array Nat) : ByteArray :=
  let info : JpegInfo := { precision := 16, predictor := pred }
  let bits := ((List.range (w * h)).map (ljpegResidual w info samples)).flatMap encResidualBits
  let sof : List UInt8 := [(0xFF : UInt8), 0xC3] ++ be16 11 ++ [(16 : UInt8)] ++ be16 h ++ be16 w ++
    [(1 : UInt8), 1, 0x11, 0]
  let dht : List UInt8 := [(0xFF : UInt8), 0xC4] ++ be16 (2 + 1 + 16 + 17) ++ [(0x00 : UInt8)] ++
    ((List.range 16).map (fun i => UInt8.ofNat (encCounts[i + 1]!))) ++
    (encSyms.toList.map UInt8.ofNat)
  let sos : List UInt8 := [(0xFF : UInt8), 0xDA] ++ be16 8 ++ [(1 : UInt8), 1, 0x00, UInt8.ofNat pred, 0, 0]
  let head : ByteArray := ⟨(([(0xFF : UInt8), 0xD8] ++ sof ++ dht ++ sos : List UInt8)).toArray⟩
  head ++ packStuff bits ++ ⟨#[0xFF, 0xD9]⟩

/-- Little-endian 16-bit bytes of the samples (the decoder's output layout). -/
def le16Bytes (samples : Array Nat) : Array UInt8 :=
  samples.foldl (fun acc v => (acc.push (UInt8.ofNat (v % 256))).push (UInt8.ofNat (v / 256 % 256))) #[]

end Dng
