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
  let packed := unpackBlock (ByteArray.mk #[1, 2, 3, 4, 5, 6, 7, 8]) 2 2 1 8 false false
  failures := failures + (← check "unpackBlock size" (packed.size == 4))
  failures := failures + (← check "unpackBlock bytes"
    (packed[0]! == 1 && packed[1]! == 2 && packed[2]! == 3 && packed[3]! == 4))
  if failures == 0 then
    IO.println "dngunit: all checks passed"
    return 0
  else
    IO.eprintln s!"dngunit: {failures} checks failed"
    return 1