import Dng.Basic
import Dng.Format

/-!
# Sample unpacking and TIFF predictors

`unpackBlock` mirrors `td_fill_block_from_stored`: memory-for-memory for
8/16/32-bit samples (with big-endian conversion), and the MSB-first packed
decoder for sub-byte and 10/12/14-bit samples.  `unpredictH`
(TIFF predictor 2) and `unpredictFP` (predictor 3, `fpAcc`) mirror
`td_unpredict_h` / `td_unpredict_fp`.
-/

namespace Dng

def ceilDiv (a b : Nat) : Nat := a / b + (if a % b == 0 then 0 else 1)

def packedRowBytes (w spp bps : Nat) : Nat := ceilDiv (w * spp * bps) 8

def storedBytesFor (bps : Nat) : Nat :=
  if bps == 8 || bps == 16 || bps == 32 then bps / 8
  else ceilDiv bps 8

def outBytesFor (bps : Nat) : Nat :=
  if bps <= 8 then 1 else if bps <= 16 then 2 else 4

def readLE16 (a : Array UInt8) (off : Nat) : Nat :=
  (a[off]!.toNat) ||| (a[off + 1]!.toNat <<< 8)

def writeLE16 (a : Array UInt8) (off v : Nat) : Array UInt8 :=
  (a.set! off (UInt8.ofNat (v &&& 255))).set! (off + 1)
    (UInt8.ofNat ((v >>> 8) &&& 255))

def readLE32 (a : Array UInt8) (off : Nat) : Nat :=
  (a[off]!.toNat) ||| (a[off+1]!.toNat <<< 8) |||
  (a[off+2]!.toNat <<< 16) ||| (a[off+3]!.toNat <<< 24)

def writeLE32 (a : Array UInt8) (off v : Nat) : Array UInt8 :=
  let a := a.set! off (UInt8.ofNat (v &&& 255))
  let a := a.set! (off + 1) (UInt8.ofNat ((v >>> 8) &&& 255))
  let a := a.set! (off + 2) (UInt8.ofNat ((v >>> 16) &&& 255))
  a.set! (off + 3) (UInt8.ofNat ((v >>> 24) &&& 255))

/-- Bit-buffer refill for the packed branch: load whole source bytes
MSB-first until at least `bps` bits are buffered, at most `fuel` times.
`(rp, bb, nb)` is the result triple. -/
def packedRefill (src : ByteArray) (bps : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, rp, bb, nb => (rp, bb, nb)
  | f + 1, rp, bb, nb =>
    if nb >= bps then (rp, bb, nb)
    else packedRefill src bps f (rp + 1) (bb * 256 + src[rp]!.toNat) (nb + 8)
termination_by fuel _ _ _ => fuel

/-- One packed-sample loop step: refill the bit buffer, extract the top
`bps` bits as the sample value, then consume them.  `st` is the loop state
`(out, rp, bb, nb)`; `ob` is the output bytes per sample. -/
def packedSampleStep (src : ByteArray) (bps rowOut ob : Nat) (invert1bit : Bool)
    (st : Array UInt8 × Nat × Nat × Nat) (s : Nat) : Array UInt8 × Nat × Nat × Nat :=
  let (out, rp, bb, nb) := st
  let (rp, bb, nb) := packedRefill src bps 4 rp bb nb
  let v := (bb >>> (nb - bps)) &&& ((1 <<< bps) - 1)
  let nb := nb - bps
  let bb := bb &&& ((1 <<< nb) - 1)
  let v := if invert1bit && bps == 1 then (if v == 1 then 0 else 255) else v
  let out :=
    if ob == 1 then out.set! (rowOut + s) (UInt8.ofNat v)
    else writeLE16 out (rowOut + s * 2) v
  (out, rp, bb, nb)

/-- The packed-sample loop over one row: `n` refills-and-extracts starting
from state `st`. -/
def packedRowFold (src : ByteArray) (bps rowOut ob : Nat) (hinv : Bool)
    (st : Array UInt8 × Nat × Nat × Nat) (n : Nat) : Array UInt8 × Nat × Nat × Nat :=
  (List.range n).foldl (fun st i => packedSampleStep src bps rowOut ob hinv st i) st

/-- Unpack one `bw x bh` block of stored sample bytes into the decoded
sample layout used by the C implementation. -/
def unpackBlock (src : ByteArray) (bw bh spp bps : Nat) (bigEndian : Bool)
    (invert1bit : Bool) : Array UInt8 :=
  let ob := outBytesFor bps
  let rowSamples := bw * spp
  let rowSrcBytes :=
    if bps == 8 || bps == 16 || bps == 32 then rowSamples * (bps / 8)
    else packedRowBytes bw spp bps
  let out0 : Array UInt8 := Array.replicate (bw * bh * spp * ob) 0
  (List.range bh).foldl (fun (out : Array UInt8) y =>
    let rowOut := y * rowSamples * ob
    let rowSrc := y * rowSrcBytes
    if bps == 8 then
      (List.range rowSamples).foldl (fun out s =>
        let v := src[rowSrc + s]!.toNat
        out.set! (rowOut + s) (UInt8.ofNat v)) out
    else if bps == 16 then
      (List.range rowSamples).foldl (fun out s =>
        let o := rowSrc + s * 2
        let hi := src[o]!.toNat
        let lo := src[o + 1]!.toNat
        let v := if bigEndian then hi * 256 + lo else lo * 256 + hi
        writeLE16 out (rowOut + s * 2) v) out
    else if bps == 32 then
      (List.range rowSamples).foldl (fun out s =>
        let o := rowSrc + s * 4
        let b0 := src[o]!.toNat
        let b1 := src[o + 1]!.toNat
        let b2 := src[o + 2]!.toNat
        let b3 := src[o + 3]!.toNat
        let v := if bigEndian then
          b0 * 16777216 + b1 * 65536 + b2 * 256 + b3
        else b3 * 16777216 + b2 * 65536 + b1 * 256 + b0
        writeLE32 out (rowOut + s * 4) v) out
    else
      -- Packed MSB-first samples (1..15 bits), rows byte-aligned.
      (packedRowFold src bps rowOut ob invert1bit (out, rowSrc, 0, 0) rowSamples).1) out0

/-- TIFF predictor 2 (horizontal differencing), byte-wise on the decoded
sample layout. -/
def unpredictH (buf : Array UInt8) (w h spp bytes : Nat) : Array UInt8 :=
  if w < 2 then buf
  else
    (List.range h).foldl (fun (buf : Array UInt8) y =>
      let rowElems := w * spp
      let base := y * rowElems * bytes
      (List.range spp).foldl (fun (buf : Array UInt8) c =>
        if bytes == 1 then
          let rec go8 (x : Nat) (prev : Nat) (buf : Array UInt8) : Array UInt8 :=
            if h : x < w then
              let idx := base + x * spp + c
              let v := (buf[idx]!.toNat + prev) &&& 255
              go8 (x + 1) v (buf.set! idx (UInt8.ofNat v))
            else buf
          let p0 := buf[base + c]!.toNat
          go8 1 p0 buf
        else if bytes == 2 then
          let rec go16 (x : Nat) (prev : Nat) (buf : Array UInt8) : Array UInt8 :=
            if h : x < w then
              let idx := base + (x * spp + c) * 2
              let v := (readLE16 buf idx + prev) &&& 65535
              go16 (x + 1) v (writeLE16 buf idx v)
            else buf
          go16 1 (readLE16 buf (base + c * 2)) buf
        else if bytes == 4 then
          let rec go32 (x : Nat) (prev : Nat) (buf : Array UInt8) : Array UInt8 :=
            if h : x < w then
              let idx := base + (x * spp + c) * 4
              let v := (readLE32 buf idx + prev) &&& 4294967295
              go32 (x + 1) v (writeLE32 buf idx v)
            else buf
          go32 1 (readLE32 buf (base + c * 4)) buf
        else buf) buf) buf

/-- TIFF predictor 3 (`fpAcc`): horizontal byte accumulation followed by a
byte-plane transpose into native little-endian sample order. -/
def unpredictFP (buf : Array UInt8) (w h spp bytes : Nat) : Array UInt8 :=
  if bytes != 2 && bytes != 4 then buf
  else
    let wc := w * spp
    let cc := wc * bytes
    (List.range h).foldl (fun (buf : Array UInt8) y =>
      let base := y * cc
      let buf :=
        (List.range (cc - spp)).foldl (fun (buf : Array UInt8) k =>
          let i := base + spp + k
          buf.set! i (UInt8.ofNat ((buf[i]!.toNat + buf[i - spp]!.toNat) &&& 255)))
          buf
      let tmp := buf.extract base (base + cc)
      (List.range wc).foldl (fun (buf : Array UInt8) n =>
        (List.range bytes).foldl (fun (buf : Array UInt8) b =>
          let src := (bytes - 1 - b) * wc + n
          buf.set! (base + bytes * n + b) tmp[src]!) buf) buf) buf

end Dng
