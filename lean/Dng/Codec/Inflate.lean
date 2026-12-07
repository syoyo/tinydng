import Dng.Basic

/-!
# zlib / DEFLATE decoder (TIFF compression 8)

A complete, self-contained inflater for the zlib streams found in TIFF
`Compression=8` strips: stored, fixed-Huffman and dynamic-Huffman blocks,
with the standard length/distance tables.  Output is bounded by `outCap`;
malformed streams return `none` instead of reading out of bounds.
-/

namespace Dng

structure IBit where
  data : ByteArray
  pos : Nat

deriving instance Repr for IBit

def IBit.bit (r : IBit) : Option (Bool × IBit) :=
  if r.pos / 8 < r.data.size then
    let b := r.data[r.pos / 8]!
    some (((b.toNat >>> (r.pos % 8)) &&& 1) == 1, { r with pos := r.pos + 1 })
  else none

def IBit.bits (r : IBit) (n : Nat) : Option (Nat × IBit) :=
  let rec go (k : Nat) (r : IBit) (acc bitval : Nat) : Option (Nat × IBit) :=
    match k with
    | 0 => some (acc, r)
    | k + 1 =>
      match r.bit with
      | none => none
      | some (b, r) =>
        go k r (acc + (if b then bitval else 0)) (bitval * 2)
  go n r 0 1

def IBit.align (r : IBit) : IBit :=
  { r with pos := (r.pos + 7) / 8 * 8 }

def IBit.raw (r : IBit) (n : Nat) : Option (ByteArray × IBit) :=
  if r.pos % 8 == 0 && r.pos / 8 + n <= r.data.size then
    some (r.data.extract (r.pos / 8) (r.pos / 8 + n),
          { r with pos := r.pos + 8 * n })
  else none

/-! ## Canonical Huffman tables -/

structure HCode where
  tab : Array (Nat × Nat × Nat) -- (length, code, symbol)
  deriving Inhabited

def HCode.lookup (h : HCode) (len code : Nat) : Option Nat :=
  let rec go (i fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | f + 1 =>
      if i < h.tab.size then
        let e := h.tab[i]!
        if e.1 == len && e.2.1 == code then some e.2.2 else go (i + 1) f
      else none
  go 0 h.tab.size

def HCode.decode (h : HCode) (r : IBit) : Option (Nat × IBit) :=
  let rec go (len code : Nat) (r : IBit) : Option (Nat × IBit) :=
    if len > 15 then none
    else
      match r.bit with
      | none => none
      | some (b, r) =>
        let code := code * 2 + (if b then 1 else 0)
        match h.lookup len code with
        | some sym => some (sym, r)
        | none => go (len + 1) code r
  termination_by 16 - len
  decreasing_by omega
  go 1 0 r

def buildH (lens : Array Nat) : Option HCode :=
  let counts : Array Nat :=
    (List.range 16).foldl (fun a n => a.set! n 0) (Array.replicate 16 0)
  let counts : Array Nat :=
    lens.foldl (fun a l => if l > 0 && l < 16 then a.set! l (a[l]! + 1) else a) counts
  let leftOk : Bool :=
    ((List.range 15).foldl (fun (p : Bool × Nat) i =>
      let l : Int := (p.2 : Int) * 2 - (counts[i + 1]! : Int)
      (p.1 && l >= 0, if l >= 0 then l.toNat else 0)) (true, 1)).1
  let next : Array Nat :=
    ((List.range 15).foldl (fun (st : Nat × Array Nat) i =>
      let code := (st.1 + counts[i]!) * 2
      (code, st.2.set! (i + 1) code)) (0, Array.replicate 16 0)).2
  let tab : Array (Nat × Nat × Nat) :=
    ((List.range lens.size).foldl
      (fun (st : Array Nat × Array (Nat × Nat × Nat)) i =>
        let l := lens[i]!
        let c := st.1[l]!
        if l == 0 then st
        else (st.1.set! l (c + 1), st.2.push (l, c, i)))
      (next, #[])).2
  if !leftOk then none else some { tab := tab }

/-! ## DEFLATE constants -/

def lenBase : Array Nat :=
  #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,
    131,163,195,227,258]
def lenExtra : Array Nat :=
  #[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0]
def distBase : Array Nat :=
  #[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,
    2049,3073,4097,6145,8193,12289,16385,24577]
def distExtra : Array Nat :=
  #[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13]

def copyMatch (out : Array UInt8) (dist len cap : Nat) : Option (Array UInt8) :=
  if dist == 0 || dist > out.size || out.size + len > cap then none
  else
    let rec go (k : Nat) (out : Array UInt8) : Array UInt8 :=
      match k with
      | 0 => out
      | k + 1 => go k (out.push (out[out.size - dist]!))
    go len out

/-- One step of the fixed/dynamic Huffman block loop.  The recursive call is
passed explicitly so the step can be proved correct independently of the
induction over `fuel`. -/
def inflateCodesStep (r : IBit) (litH distH : HCode) (out : Array UInt8)
    (cap : Nat) (recur : IBit → Array UInt8 → Option (Array UInt8 × IBit)) :
    Option (Array UInt8 × IBit) :=
  match litH.decode r with
  | none => none
  | some (sym, r) =>
    if sym < 256 then
      if out.size + 1 > cap then none
      else recur r (out.push (UInt8.ofNat sym))
    else if sym == 256 then some (out, r)
    else if sym ≥ 257 ∧ sym ≤ 285 then
      let li := sym - 257
      match r.bits (lenExtra[li]!) with
      | none => none
      | some (ev, r) =>
        let len := lenBase[li]! + ev
        match distH.decode r with
        | none => none
        | some (dsym, r) =>
          if dsym ≥ 30 then none
          else
            match r.bits (distExtra[dsym]!) with
            | none => none
            | some (dv, r) =>
              let dist := distBase[dsym]! + dv
              match copyMatch out dist len cap with
              | none => none
              | some out => recur r out
    else none

def inflateCodes (r : IBit) (litH distH : HCode) (out : Array UInt8)
    (cap fuel : Nat) : Option (Array UInt8 × IBit) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    inflateCodesStep r litH distH out cap
      (fun r out => inflateCodes r litH distH out cap fuel)

def decodeDynamicHeader (r : IBit) (cap fuel : Nat)
    : Option (HCode × HCode × IBit) :=
  match r.bits 5 with
  | none => none
  | some (hlit, r) =>
    match r.bits 5 with
    | none => none
    | some (hdist, r) =>
      match r.bits 4 with
      | none => none
      | some (hclen, r) =>
        let nlit := 257 + hlit
        let ndist := 1 + hdist
        let nclen := 4 + hclen
        let order : Array Nat :=
          #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
        let clens : Array Nat := (List.range 19).foldl
          (fun a i => a.set! i 0) (Array.replicate 19 0)
        let rec readCL (i fuel : Nat) (r : IBit) (a : Array Nat)
            : Option (Array Nat × IBit) :=
          match fuel with
          | 0 => some (a, r)
          | f + 1 =>
            match r.bits 3 with
            | none => none
            | some (v, r) =>
              readCL (i + 1) f r (a.set! (order[i]!) v)
        match readCL 0 nclen r clens with
        | none => none
        | some (clens, r) =>
          match buildH clens with
          | none => none
          | some hcl =>
            let total := nlit + ndist
            let lens : Array Nat := (List.range total).foldl
              (fun a i => a.set! i 0) (Array.replicate total 0)
            let rec readLens (i prev fuel : Nat) (r : IBit) (a : Array Nat)
                : Option (Array Nat × IBit) :=
              match fuel with
              | 0 => none
              | f + 1 =>
                if i >= total then some (a, r)
                else
                  match hcl.decode r with
                  | none => none
                  | some (sym, r) =>
                    if sym ≤ 15 then
                      readLens (i + 1) sym f r (a.set! i sym)
                    else if sym == 16 then
                      if i == 0 then none
                      else
                        match r.bits 2 with
                        | none => none
                        | some (v, r) =>
                          let rep := 3 + v
                          if i + rep > total then none
                          else
                            let a := (List.range rep).foldl
                              (fun a k => a.set! (i + k) prev) a
                            readLens (i + rep) prev f r a
                    else if sym == 17 then
                      match r.bits 3 with
                      | none => none
                      | some (v, r) =>
                        let rep := 3 + v
                        if i + rep > total then none
                        else
                          let a := (List.range rep).foldl
                            (fun a k => a.set! (i + k) 0) a
                          readLens (i + rep) 0 f r a
                    else if sym == 18 then
                      match r.bits 7 with
                      | none => none
                      | some (v, r) =>
                        let rep := 11 + v
                        if i + rep > total then none
                        else
                          let a := (List.range rep).foldl
                            (fun a k => a.set! (i + k) 0) a
                          readLens (i + rep) 0 f r a
                    else none
            match readLens 0 0 (total * 2 + 16) r lens with
            | none => none
            | some (lens, r) =>
              let litLens := lens.extract 0 nlit
              let distLens := lens.extract nlit total
              match buildH litLens, buildH distLens with
              | some litH, some distH => some (litH, distH, r)
              | _, _ => none

def decodeDynamic (r : IBit) (cap fuel : Nat)
    : Option (Array UInt8 × IBit) :=
  match decodeDynamicHeader r cap fuel with
  | none => none
  | some (litH, distH, r) => inflateCodes r litH distH #[] cap fuel

def decodeStored (r : IBit) (out : Array UInt8) (cap _fuel : Nat)
    : Option (Array UInt8 × IBit) :=
  let r := r.align
  match r.bits 16 with
  | none => none
  | some (len, r) =>
    match r.bits 16 with
    | none => none
    | some (nlen, r) =>
      if (len ^^^ nlen) != 65535 then none
      else if out.size + len > cap then none
      else
        match r.raw len with
        | none => none
        | some (bytes, r) =>
          let out := bytes.foldl (fun a b => a.push b) out
          some (out, r)

def fixedLitH : HCode :=
  match buildH ((List.range 288).toArray.map (fun i =>
    if i ≤ 143 then 8 else if i ≤ 255 then 9 else if i ≤ 279 then 7 else 8)) with
  | some h => h
  | none => { tab := #[] }

def fixedDistH : HCode :=
  match buildH (Array.replicate 32 5) with
  | some h => h
  | none => { tab := #[] }

def decodeBlocksStep (r : IBit) (out : Array UInt8) (cap fuel : Nat)
    (recur : IBit → Array UInt8 → Option (Array UInt8)) : Option (Array UInt8) :=
  match r.bits 1 with
  | none => none
  | some (bfinal, r) =>
    match r.bits 2 with
    | none => none
    | some (btype, r) =>
      if btype == 0 then
        match decodeStored r out cap fuel with
        | none => none
        | some (out, r) =>
          if bfinal == 1 then some out else recur r out
      else if btype == 1 then
        match inflateCodes r fixedLitH fixedDistH out cap fuel with
        | none => none
        | some (out, r) =>
          if bfinal == 1 then some out else recur r out
      else if btype == 2 then
        match decodeDynamic r cap fuel with
        | none => none
        | some (out, r) =>
          if bfinal == 1 then some out else recur r out
      else none

def decodeBlocks (r : IBit) (out : Array UInt8) (cap fuel : Nat)
    : Option (Array UInt8) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    decodeBlocksStep r out cap fuel (fun r out => decodeBlocks r out cap fuel)

def adler32 (bytes : ByteArray) : UInt32 :=
  let st := bytes.foldl (init := ((1 : UInt32), (0 : UInt32))) fun st b =>
    let a := (st.1 + b.toUInt32) % 65521
    let s := (st.2 + a) % 65521
    (a, s)
  (st.2 <<< 16) ||| st.1

def inflateZlib (input : ByteArray) (cap : Nat) : Option (Array UInt8) :=
  if input.size < 6 then none
  else
    let cmf := input[0]!.toNat
    let flg := input[1]!.toNat
    if cmf &&& 15 != 8 || (cmf * 256 + flg) % 31 != 0 || flg &&& 32 != 0 then none
    else
      let raw := input.extract 2 (input.size - 4)
      match decodeBlocks { data := raw, pos := 0 } #[] cap
          (raw.size * 8 + cap + 64) with
      | none => none
      | some out =>
        let stored := (input[input.size - 4]!.toUInt32 <<< 24) |||
          (input[input.size - 3]!.toUInt32 <<< 16) |||
          (input[input.size - 2]!.toUInt32 <<< 8) |||
          input[input.size - 1]!.toUInt32
        if adler32 (ByteArray.mk out) == stored then some out else none

end Dng
