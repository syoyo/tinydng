import Std

/-!
# DNG/TIFF foundational types

Executable, bounds-checked byte reader plus the status/stage vocabulary shared by
the parser and the differential trace.  All offsets are modelled as `Nat` while
parsing; conversions to fixed-width 64-bit values go through the checked helpers
below so that the model cannot silently wrap.
-/

namespace Dng

deriving instance Repr for ByteArray

/-! ## Endianness -/

inductive Endian where
  | little
  | big
  deriving DecidableEq, Repr

/-! ## Status / stage (mirrors tinydng_status / tinydng_stage) -/

inductive Status where
  | ok
  | invalidArg
  | parse
  | unsupported
  | io
  | oom
  | bounds
  | decode
  | internal
  deriving DecidableEq, Repr

def Status.toUInt32 : Status → UInt32
  | .ok => 0
  | .invalidArg => 1
  | .parse => 2
  | .unsupported => 3
  | .io => 4
  | .oom => 5
  | .bounds => 6
  | .decode => 7
  | .internal => 8

inductive Stage where
  | none
  | alloc
  | io
  | header
  | ifd
  | geometry
  | metadata
  | decode
  | write
  deriving DecidableEq, Repr

def Stage.toUInt32 : Stage → UInt32
  | .none => 0
  | .alloc => 1
  | .io => 2
  | .header => 3
  | .ifd => 4
  | .geometry => 5
  | .metadata => 6
  | .decode => 7
  | .write => 8

/-! ## Structured error -/

structure Error where
  status : Status := .parse
  stage : Stage := .none
  ifd : UInt32 := 0
  tag : UInt16 := 0
  offset : UInt64 := 0
  message : String := ""
  deriving Repr, Inhabited

def Error.toString (e : Error) : String :=
  s!"error status={e.status.toUInt32} stage={e.stage.toUInt32} ifd={e.ifd} tag={e.tag} offset={e.offset}"

def fail (status : Status) (stage : Stage) (ifd : UInt32) (tag : UInt16)
    (offset : UInt64) (message : String := "") : Except Error α :=
  .error { status, stage, ifd, tag, offset, message }

/-! ## Reader -/

structure Reader where
  data : ByteArray
  pos : Nat := 0
  endian : Endian := .little

namespace Reader

/-- Read one byte.  Failure leaves the caller's view unchanged (the caller
sees the same `Reader` it passed in). -/
def readU8 (r : Reader) : Option (UInt8 × Reader) :=
  if h : r.pos < r.data.size then
    some (r.data.get r.pos h, { r with pos := r.pos + 1 })
  else
    none

/-- Read `n` bytes as a fresh byte array. -/
def readBytes (r : Reader) (n : Nat) : Option (ByteArray × Reader) :=
  if _h : r.pos + n ≤ r.data.size then
    some (r.data.extract r.pos (r.pos + n), { r with pos := r.pos + n })
  else
    none

def setPos (r : Reader) (off : Nat) : Reader := { r with pos := off }

def u16From (r : Reader) (b : ByteArray) : UInt16 :=
  let b0 : UInt16 := (b.get! 0).toUInt16
  let b1 : UInt16 := (b.get! 1).toUInt16
  match r.endian with
  | .little => b0 ||| (b1 <<< 8)
  | .big => (b0 <<< 8) ||| b1

def u32From (r : Reader) (b : ByteArray) : UInt32 :=
  let b0 : UInt32 := (b.get! 0).toUInt32
  let b1 : UInt32 := (b.get! 1).toUInt32
  let b2 : UInt32 := (b.get! 2).toUInt32
  let b3 : UInt32 := (b.get! 3).toUInt32
  match r.endian with
  | .little => b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
  | .big => (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def u64From (r : Reader) (b : ByteArray) : UInt64 :=
  let b0 : UInt64 := (b.get! 0).toUInt64
  let b1 : UInt64 := (b.get! 1).toUInt64
  let b2 : UInt64 := (b.get! 2).toUInt64
  let b3 : UInt64 := (b.get! 3).toUInt64
  let b4 : UInt64 := (b.get! 4).toUInt64
  let b5 : UInt64 := (b.get! 5).toUInt64
  let b6 : UInt64 := (b.get! 6).toUInt64
  let b7 : UInt64 := (b.get! 7).toUInt64
  match r.endian with
  | .little =>
      b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
      (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)
  | .big =>
      (b0 <<< 56) ||| (b1 <<< 48) ||| (b2 <<< 40) ||| (b3 <<< 32) |||
      (b4 <<< 24) ||| (b5 <<< 16) ||| (b6 <<< 8) ||| b7

def readU16 (r : Reader) : Option (UInt16 × Reader) :=
  match readBytes r 2 with
  | some (b, r') => some (u16From r b, r')
  | none => none

def readU32 (r : Reader) : Option (UInt32 × Reader) :=
  match readBytes r 4 with
  | some (b, r') => some (u32From r b, r')
  | none => none

def readU64 (r : Reader) : Option (UInt64 × Reader) :=
  match readBytes r 8 with
  | some (b, r') => some (u64From r b, r')
  | none => none

def readI32 (r : Reader) : Option (Int32 × Reader) :=
  match readU32 r with
  | some (v, r') => some (v.toInt32, r')
  | none => none

end Reader

/-! ## Checked fixed-width arithmetic -/

def checkedAdd (a b : UInt64) : Option UInt64 :=
  if a.toNat + b.toNat < 2 ^ 64 then
    some (UInt64.ofNat (a.toNat + b.toNat))
  else
    none

def checkedMul (a b : UInt64) : Option UInt64 :=
  if a.toNat * b.toNat < 2 ^ 64 then
    some (UInt64.ofNat (a.toNat * b.toNat))
  else
    none

theorem checkedAdd_sound {a b c : UInt64} (h : checkedAdd a b = some c) :
    a.toNat + b.toNat = c.toNat := by
  unfold checkedAdd at h
  split at h
  · injection h with hc
    subst hc
    simp [Nat.mod_eq_of_lt (by omega)]
  · contradiction

theorem checkedAdd_no_overflow {a b : UInt64} {c : UInt64}
    (h : checkedAdd a b = some c) : a.toNat + b.toNat < 2 ^ 64 := by
  unfold checkedAdd at h
  split at h
  · assumption
  · contradiction

theorem checkedMul_sound {a b c : UInt64} (h : checkedMul a b = some c) :
    a.toNat * b.toNat = c.toNat := by
  unfold checkedMul at h
  split at h
  · injection h with hc
    subst hc
    simp [Nat.mod_eq_of_lt (by omega)]
  · contradiction

theorem checkedMul_no_overflow {a b : UInt64} {c : UInt64}
    (h : checkedMul a b = some c) : a.toNat * b.toNat < 2 ^ 64 := by
  unfold checkedMul at h
  split at h
  · assumption
  · contradiction

end Dng
