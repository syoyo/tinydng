import Dng
import Dng.Codec.Unpack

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
  if failures == 0 then
    IO.println "dngunit: all checks passed"
    return 0
  else
    IO.eprintln s!"dngunit: {failures} checks failed"
    return 1