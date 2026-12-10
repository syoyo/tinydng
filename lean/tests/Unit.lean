import Dng
import Dng.Codec.Unpack
import Dng.Proofs.PackBits
import Dng.Proofs.Lzw
import Dng.Encode.Ljpeg

/-!
# Small executable regression suite

These checks pin the arithmetic, packing and predictor helpers that the
differential harness relies on. The corpus comparison itself lives in
`Diff.Main` (`dngdiff`).
-/

open Dng

def check (name : String) (ok : Bool) : IO Nat := do
  if ok then
    IO.println s!"[ok] {name}"
    return 0
  else
    IO.eprintln s!"[fail] {name}"
    return 1

def main : IO UInt32 := do
  let mut failures := 0
  failures := failures + (← check "checkedAdd 1 2" (checkedAdd 1 2 == some 3))
  failures := failures + (← check "checkedAdd overflow"
    (checkedAdd (2 ^ 64 - 1) 1 == none))
  failures := failures + (← check "checkedMul 7 9" (checkedMul 7 9 == some 63))
  failures := failures + (← check "checkedMul overflow"
    (checkedMul (2 ^ 32) (2 ^ 32) == none))
  failures := failures + (← check "ceilDiv 10 4" (ceilDiv 10 4 == 3))
  failures := failures + (← check "ceilDiv 8 4" (ceilDiv 8 4 == 2))
  failures := failures + (← check "outBytesFor 12" (outBytesFor 12 == 2))
  failures := failures + (← check "outBytesFor 32" (outBytesFor 32 == 4))
  failures := failures + (← check "packedRowBytes 3 3 12"
    (packedRowBytes 3 3 12 == 14))
  failures := failures + (← check "extendSign negative" (extendSign 3 3 == -4))
  failures := failures + (← check "extendSign positive" (extendSign 5 3 == 5))
  failures := failures + (← check "readLE16"
    (readLE16 #[0x34, 0x12] 0 == 0x1234))
  -- Predictor 2 (horizontal differencing): running masked sums per track.
  failures := failures + (← check "unpredictH 8-bit"
    ((unpredictH (#[1, 2, 3, 4] : Array UInt8) 4 1 1 1).toList == [1, 3, 6, 10]))
  failures := failures + (← check "unpredictH 16-bit"
    ((unpredictH (#[0x34, 0x12, 0x01, 0x00] : Array UInt8) 2 1 1 2).toList ==
      [0x34, 0x12, 0x35, 0x12]))
  failures := failures + (← check "unpredictH 32-bit"
    ((unpredictH (#[1, 0, 0, 0, 2, 0, 0, 0] : Array UInt8) 2 1 1 4).toList ==
      [1, 0, 0, 0, 3, 0, 0, 0]))
  -- Predictor 3: strided byte accumulation then byte-plane transpose.
  failures := failures + (← check "unpredictFP 2-byte"
    ((unpredictFP (#[1, 2, 3, 4] : Array UInt8) 2 1 1 2).toList == [6, 1, 10, 3]))
  failures := failures + (← check "unpredictFP 4-byte"
    ((unpredictFP (#[1, 2, 3, 4, 5, 6, 7, 8] : Array UInt8) 2 1 1 4).toList ==
      [28, 15, 6, 1, 36, 21, 10, 3]))
  let packed := unpackBlock (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]) 2 2 1 8 false false
  failures := failures + (← check "unpackBlock size" (packed.size == 4))
  failures := failures + (← check "unpackBlock bytes"
    (packed[0]! == 1 && packed[1]! == 2 && packed[2]! == 3 && packed[3]! == 4))
  -- Packed MSB-first sample decoding (the P4.6 code path).
  let p4 := unpackBlock (ByteArray.mk #[0xAB, 0xCD]) 4 1 1 4 false false
  failures := failures + (← check "packed bps4"
    (p4.toList == [0xA, 0xB, 0xC, 0xD]))
  let p12 := unpackBlock (ByteArray.mk #[0xAB, 0xCD, 0xEF]) 2 1 1 12 false false
  failures := failures + (← check "packed bps12"
    (p12.toList == [0xBC, 0x0A, 0xEF, 0x0D]))
  let p1 := unpackBlock (ByteArray.mk #[0x80]) 8 1 1 1 false false
  failures := failures + (← check "packed bps1"
    (p1.toList == [1, 0, 0, 0, 0, 0, 0, 0]))
  let p5 := unpackBlock (ByteArray.mk #[0xB4, 0x1A, 0x71]) 4 1 1 5 false false
  failures := failures + (← check "packed bps5"
    (p5.toList == [22, 16, 13, 7]))
  let p11 := unpackBlock
    (ByteArray.mk #[0x12, 0x34, 0x56, 0x78, 0x9A]) 3 1 1 11 false false
  failures := failures + (← check "packed bps11"
    (p11.toList == [0x91, 0x00, 0x15, 0x05, 0xF1, 0x04]))
  -- bps=16 LSB-first is a memcpy; bps=16 MSB-first swaps each pair.
  let p16 := unpackBlock (ByteArray.mk #[0x12, 0x34]) 1 1 1 16 false false
  failures := failures + (← check "bps16 le"
    (p16.toList == [0x12, 0x34]))
  let p16be := unpackBlock (ByteArray.mk #[0x12, 0x34]) 1 1 1 16 true false
  failures := failures + (← check "bps16 be"
    (p16be.toList == [0x34, 0x12]))
  -- SOF11 scan: first sample is the 128 seed, byte pair is little endian.
  let s11 := sof11Scan 4 (Array.mk ([0, 0, 0, 0] : List Int))
  failures := failures + (← check "sof11Scan samples"
    (s11.toList == [128, 128, 128, 128]))
  let b11 := sof11ScanBytes 4 (Array.mk ([0, 0, 0, 0] : List Int))
  let s4 : Array Nat := Array.mk [10, 20, 30, 40, 50, 60]
  failures := failures + (← check "sof11Predict seed" (sof11Predict 4 s4 0 == 128))
  failures := failures + (← check "sof11Predict first row" (sof11Predict 4 s4 1 == 10))
  failures := failures + (← check "sof11Predict first col" (sof11Predict 4 s4 4 == 10))
  failures := failures + (← check "sof11Predict interior" (sof11Predict 4 s4 5 == 50))
  failures := failures + (← check "sof11ScanBytes pairs"
    (b11.toList == [128, 0, 128, 0, 128, 0, 128, 0]))
  -- PackBits: literal packet then a repeat packet.
  let pb := packbitsDecode (ByteArray.mk #[2, 10, 11, 12, 0xFE, 7]) 16
  failures := failures + (← check "packbits literal+repeat"
    (pb == some (#[10, 11, 12, 7, 7, 7] : Array UInt8)))
  failures := failures + (← check "packbits packet"
    (packbitsPacket (ByteArray.mk #[2, 10, 11, 12]) 0 == ([10, 11, 12] : List UInt8)))
  failures := failures + (← check "packbits spec"
    (pb == some (packbitsSpec
      (ByteArray.mk #[2, 10, 11, 12, 0xFE, 7]).data.toList).toArray))
  -- PackBits tag cursor: literal then repeat, and a no-op is skipped.
  failures := failures + (← check "packbits tags"
    (packbitsTags (ByteArray.mk #[2, 10, 11, 12, 0xFE, 7]) 10 0 == [0, 4]))
  failures := failures + (← check "packbits tags skip no-op"
    (packbitsTags (ByteArray.mk #[0x80, 2, 10, 11]) 10 0 == [1]))
  -- Tag interval and half bound on concrete cursor sequences.
  let tiv := packbitsTags (ByteArray.mk #[2, 10, 11, 12, 0xFE, 7]) 10 0
  failures := failures + (← check "packbits tag interval"
    (tiv.length == 2 && (List.range tiv.length).all
      (fun j => 2 * j ≤ tiv[j]! && tiv[j]! < 6)))
  failures := failures + (← check "packbits tag half bound"
    (2 * tiv.length ≤ 6 + 1))
  -- LZW code mirror on clear + literal + EOI (9-bit codes, MSB first).
  let stream := ByteArray.mk #[0x80, 0x10, 0x60, 0x20]
  failures := failures + (← check "lzwCodes"
    (lzwCodes stream 10 0 258 9 4096 == [65]))
  failures := failures + (← check "lzwCodes bit bound"
    ((lzwCodes stream 10 0 258 9 4096).length ≤ stream.size * 8 / 9))
  failures := failures + (← check "lzwCodes 12-bit"
    ((lzwCodes stream 10 0 258 9 4096).all (fun c => c < 4096)))
  failures := failures + (← check "lzwDecode"
    (lzwDecode stream 10 == some (#[65] : Array UInt8)))
  failures := failures + (← check "lzwCodes stable"
    (lzwCodes stream (stream.size * 8 + 1) 0 258 9 4096 ==
      lzwCodes stream 10 0 258 9 4096))
  failures := failures + (← check "lzwCodes eventually constant"
    (lzwCodes stream 100 0 258 9 4096 ==
      lzwCodes stream (stream.size * 8 + 1) 0 258 9 4096))
  -- LZW: a root code expands to its single byte.
  failures := failures + (← check "lzwExpand root"
    (lzwExpand (Array.replicate 4096 0) (Array.replicate 4096 0) 5 ==
      some (#[5] : Array UInt8)))
  -- Arithmetic kernel: the range is one of the two split pieces.
  let ab1 := arithBit 2048 ({ range := 4096, code := 100 } : ArithState)
  failures := failures + (← check "arithBit split branch"
    (ab1.map (fun x => (x.1, x.2.range, x.2.code)) == some (false, 2048, 100)))
  let ab2 := arithBit 2048 ({ range := 4096, code := 3000 } : ArithState)
  failures := failures + (← check "arithBit range conservation"
    (ab1.map (fun x => x.2.range + (if x.1 then 2048 else 4096 - 2048)) == some 4096 &&
     ab2.map (fun x => x.2.range + (if x.1 then 2048 else 4096 - 2048)) == some 4096))
  failures := failures + (← check "arithBit remainder branch"
    (ab2.map (fun x => (x.1, x.2.range, x.2.code)) == some (true, 2048, 952)))
  -- Renormalisation restores the 256 floor.
  let rn := arithRenorm ({ data := ByteArray.mk #[7], pos := 0, range := 100, code := 5 } : ArithInput)
  failures := failures + (← check "arithRenorm range floor"
    (rn.range == 25600 && rn.pos == 1 && rn.code == 1287))
  -- A decision that renormalises advances the cursor and shifts the code.
  let ib := arithInputBit 2048
    ({ data := ByteArray.mk #[7], pos := 0, range := 100, code := 10 } : ArithInput)
  failures := failures + (← check "arithInputBit renormalises"
    (ib.map (fun x => (x.1, x.2.range, x.2.code, x.2.pos)) == some (true, 12800, 2567, 1)))
  let ib2 := arithInputBit 2048
    ({ data := ByteArray.mk #[7], pos := 0, range := 4096, code := 100 } : ArithInput)
  failures := failures + (← check "arithInputBit no renorm"
    (ib2.map (fun x => (x.1, x.2.range, x.2.code, x.2.pos)) == some (true, 2048, 100, 0)))
  -- The encoder's literal Huffman table is exactly what the decoder's
  -- canonical construction builds from the DHT the encoder emits.
  failures := failures + (← check "encTable = buildLjpegH encSyms encCounts"
    ((buildLjpegH encSyms encCounts).map (·.tab) == some encTable.tab))
  -- Encoder/decoder round trip on small images, every Annex-H selector.
  let rt := (List.range 7).all (fun p =>
    let smp : Array Nat := #[0, 65535, 1, 32768, 32767, 7, 65534, 2, 40000, 3, 9, 65535]
    ljpegDecodeBytes (ljpegEncode 4 3 (p + 1) smp) 4 3 1 == some (le16Bytes smp))
  failures := failures + (← check "ljpegEncode round trip, selectors 1..7" rt)
  -- Multi-component (interleaved) encoder, 2..4 components, every selector.
  let rtm := (List.range 3).all (fun s => (List.range 7).all (fun p =>
    let spp := s + 2
    let smp : Array Nat := (List.range (4 * 3 * spp)).toArray.map
      (fun i => (i * 40503 + spp * 977 + p * 13) % 65536)
    ljpegDecodeBytes (ljpegEncodeMulti 4 3 spp (p + 1) smp) 4 3 spp == some (le16Bytes smp)))
  failures := failures + (← check "ljpegEncodeMulti round trip, spp 2..4, selectors 1..7" rtm)
  -- Grid TIFF writer: strips / tiles, spp 1..4, raw and lossless JPEG.
  let rtg := [(7, 5), (33, 17)].all (fun (w, h) => [1, 3, 4].all (fun spp => [1, 7].all (fun comp =>
    [(false, 2, 0, 0), (false, h, 0, 0), (true, 0, 16, 16)].all (fun (tiled, rows, tw, tl) =>
      let smp : Array Nat := (List.range (w * h * spp)).toArray.map
        (fun i => (i * i * 2654435761 + w * 31 + spp * 977) % 65536)
      match parseDocument (tiffWriteGrid w h spp comp 1 rows tw tl tiled smp) with
      | .ok doc =>
        match decodeImage doc doc.images[0]! with
        | .ok px => px == le16Bytes smp
        | .error _ => false
      | .error _ => false))))
  failures := failures + (← check "tiffWriteGrid round trip, strips/tiles, spp 1..4, raw/LJPEG" rtg)
  if failures == 0 then
    IO.println "dngunit: all checks passed"
    return 0
  else
    IO.eprintln s!"dngunit: {failures} checks failed"
    return 1