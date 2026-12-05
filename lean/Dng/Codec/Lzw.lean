import Dng.Basic

/-!
# TIFF LZW decoder (compression 5, early change)

This mirrors `td_lzw_decode`: MSB-first codes, a 4096-entry pfx/sfx
dictionary, the `KwKwK` special case, and TIFF's early code-width change.
Decoding stops successfully if the input ends before a complete code (real
encoders sometimes omit EOI), but malformed codes and output overflow are
errors.
-/

namespace Dng

def lzwBitAt (input : ByteArray) (pos : Nat) : Option Bool :=
  if pos / 8 < input.size then
    let b := input.get! (pos / 8)
    some (((b.toNat >>> (7 - pos % 8)) &&& 1) == 1)
  else none

def lzwReadCode (input : ByteArray) (bitpos codeSize : Nat)
    : Option (Nat × Nat) :=
  let rec go (fuel pos acc : Nat) : Option (Nat × Nat) :=
    match fuel with
    | 0 => some (acc, pos)
    | f + 1 =>
      match lzwBitAt input pos with
      | some bit => go f (pos + 1) (acc * 2 + (if bit then 1 else 0))
      | none => none
  go codeSize bitpos 0

def lzwFirstChar (pfx : Array Nat) (code : Nat) : Option UInt8 :=
  let rec go (fuel c : Nat) : Option UInt8 :=
    match fuel with
    | 0 => none
    | f + 1 =>
      if c < 256 then some (UInt8.ofNat c)
      else if c < 4096 then go f (pfx[c]!)
      else none
  go 4096 code

def lzwExpand (pfx : Array Nat) (sfx : Array UInt8) (code : Nat)
    : Option (Array UInt8) :=
  let rec go (fuel c : Nat) (acc : Array UInt8) : Option (Array UInt8) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      if c < 256 then some ((acc.push (UInt8.ofNat c)).reverse)
      else if c < 4096 then go f (pfx[c]!) (acc.push (sfx[c]!))
      else none
  go 4096 code #[]

def lzwDecode (input : ByteArray) (outCap : Nat) : Option (Array UInt8) :=
  let rec go (fuel bitpos nextCode codeSize prev : Nat)
      (out : Array UInt8) (pfx : Array Nat) (sfx : Array UInt8)
      : Option (Array UInt8) :=
    match fuel with
    | 0 => some out
    | f + 1 =>
      if out.size >= outCap && outCap != 0 then some out
      else
        match lzwReadCode input bitpos codeSize with
        | none => some out
        | some (code, bitpos) =>
          if code == 257 then some out
          else if code == 256 then
            go f bitpos 258 9 4096 out pfx sfx
          else if prev == 4096 then
            if code >= 256 then none
            else if out.size + 1 > outCap then none
            else go f bitpos nextCode codeSize code
              (out.push (UInt8.ofNat code)) pfx sfx
          else
            let isKw := code == nextCode
            if !isKw && code > nextCode then none
            else
              match lzwExpand pfx sfx (if isKw then prev else code) with
              | none => none
              | some s =>
                let s :=
                  if isKw then
                    match lzwFirstChar pfx prev with
                    | some fc => s.push fc
                    | none => s
                  else s
                if out.size + s.size > outCap then none
                else
                  let out := s.foldl (fun a v => a.push v) out
                  if nextCode < 4096 then
                    let first := s[0]!
                    let pfx := pfx.set! nextCode prev
                    let sfx := sfx.set! nextCode first
                    let nextCode := nextCode + 1
                    let codeSize :=
                      if codeSize < 12 && nextCode == (1 <<< codeSize) - 1 then
                        codeSize + 1
                      else codeSize
                    go f bitpos nextCode codeSize code out pfx sfx
                  else
                    go f bitpos nextCode codeSize code out pfx sfx
  go (input.size * 8 + outCap + 16) 0 258 9 4096 #[]
    (Array.replicate 4096 0) (Array.replicate 4096 0)

end Dng
