import Std

/-!
# Deterministic corpus mutation

`dngfuzz` compares the Lean model against the real C11 loader on *malformed*
inputs as well as on the valid corpus.  The mutants are produced here so that
a failing case can be reproduced from `(seed, index)` alone and so that the
sanitizer driver can replay exactly the same files.

The generator is a plain xorshift64* PRNG over `UInt64`; no randomness source
outside the process is used.
-/

namespace Diff

/-- xorshift64* step. -/
def nextRand (s : UInt64) : UInt64 × UInt64 :=
  let s := s ^^^ (s >>> 12)
  let s := s ^^^ (s <<< 25)
  let s := s ^^^ (s >>> 27)
  (s * 2685821657736338717, s)

/-- Draw `n` pseudo-random values, threading the state. -/
def randN (s : UInt64) (n : Nat) : Array UInt64 :=
  let rec go (fuel : Nat) (s : UInt64) (acc : Array UInt64) : Array UInt64 :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      let (v, s') := nextRand s
      go f s' (acc.push v)
  go n s #[]

/-- One mutation operator, described so failures can be reported. -/
def opName (op : Nat) : String :=
  match op with
  | 0 => "flip-bits"
  | 1 => "set-byte"
  | 2 => "truncate"
  | 3 => "u32-max"
  | 4 => "u32-zero"
  | 5 => "u16-max"
  | 6 => "zero-range"
  | 7 => "copy-byte"
  | 8 => "append"
  | _ => "unknown"

def putByte (d : ByteArray) (i v : Nat) : ByteArray :=
  if i < d.size then d.set! i (UInt8.ofNat (v % 256)) else d

/-- Apply mutation `op` using the supplied random words.  Every index is
clamped into the buffer, so a mutation can never read or write out of
bounds. -/
def applyOp (op : Nat) (d : ByteArray) (rs : Array UInt64) : ByteArray :=
  let n := d.size
  let r0 := if h : 0 < rs.size then rs[0] else 0
  let r1 := if h : 1 < rs.size then rs[1] else 0
  let r2 := if h : 2 < rs.size then rs[2] else 0
  let pos := if n == 0 then 0 else (r0.toNat % n)
  match op with
  | 0 => -- flip up to 4 bits
    let k := 1 + (r1.toNat % 4)
    (List.range k).foldl (fun acc i =>
      let p := if n == 0 then 0 else ((pos + i * 7) % n)
      let b := acc.get! p
      acc.set! p (b ^^^ (UInt8.ofNat (1 <<< ((r2.toNat + i) % 8)))) ) d
  | 1 => putByte d pos r1.toNat
  | 2 => -- truncate to a random length
    if n == 0 then d else d.extract 0 (r1.toNat % n)
  | 3 => -- overwrite a little-endian u32 with 0xFFFFFFFF
    (List.range 4).foldl (fun acc i => putByte acc (pos + i) 255) d
  | 4 => -- overwrite a little-endian u32 with 0
    (List.range 4).foldl (fun acc i => putByte acc (pos + i) 0) d
  | 5 => -- overwrite a little-endian u16 with 0xFFFF
    (List.range 2).foldl (fun acc i => putByte acc (pos + i) 255) d
  | 6 => -- zero a short range
    let k := 1 + (r1.toNat % 32)
    (List.range k).foldl (fun acc i => putByte acc (pos + i) 0) d
  | 7 => -- copy one byte over another
    let src := if n == 0 then 0 else (r1.toNat % n)
    putByte d pos (d.get! src).toNat
  | 8 => -- grow the file
    let k := 1 + (r1.toNat % 16)
    (List.range k).foldl (fun acc i => acc.push (UInt8.ofNat ((r2.toNat + i) % 256))) d
  | _ => d

/-- Mutant `i` of `data` for the given seed: operator, mutated bytes. -/
def mutate (seed : UInt64) (i : Nat) (data : ByteArray) : Nat × ByteArray :=
  let rs := randN (seed + i.toUInt64 * 2654435761 + 1) 4
  let op := (if h : 3 < rs.size then rs[3] else 0).toNat % 9
  (op, applyOp op data rs)

end Diff
