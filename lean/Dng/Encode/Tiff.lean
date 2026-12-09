import Dng.Encode.Ljpeg

/-!
# Minimal TIFF writer (single strip, 16-bit mono)

Classic little-endian TIFF with one strip: header, strip payload at offset 8,
then a 9-entry IFD (tags ascending, as TIFF requires).  Compression 1
(uncompressed, little-endian samples) or 7 (lossless JPEG from
`ljpegEncode`).
-/

namespace Dng

def le16L (v : Nat) : List UInt8 := [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256)]
def le32L (v : Nat) : List UInt8 := le16L (v % 65536) ++ le16L (v / 65536 % 65536)

/-- One IFD entry of type SHORT (3) or LONG (4) with count 1. -/
def ifdEntry (tag typ val : Nat) : List UInt8 :=
  le16L tag ++ le16L typ ++ le32L 1 ++
    (if typ == 3 then le16L val ++ [0, 0] else le32L val)

/-- Write a `w x h` 16-bit mono image with compression 1 or 7. -/
def tiffWriteMono16 (w h comp pred : Nat) (samples : Array Nat) : ByteArray :=
  let strip : ByteArray :=
    if comp == 7 then ljpegEncode w h pred samples else ⟨le16Bytes samples⟩
  let stripOff := 8
  let ifdOff := stripOff + strip.size + strip.size % 2
  let entries : List (Nat × Nat × Nat) :=
    [(256, 4, w), (257, 4, h), (258, 3, 16), (259, 3, comp), (262, 3, 1),
     (273, 4, stripOff), (277, 3, 1), (278, 4, h), (279, 4, strip.size)]
  let ifd : List UInt8 := le16L entries.length ++
    (entries.flatMap (fun (t, ty, v) => ifdEntry t ty v)) ++ le32L 0
  let header : List UInt8 := [0x49, 0x49, 42, 0] ++ le32L ifdOff
  let pad : List UInt8 := if strip.size % 2 == 1 then [0] else []
  ⟨header.toArray⟩ ++ strip ++ ⟨(pad ++ ifd).toArray⟩

end Dng
