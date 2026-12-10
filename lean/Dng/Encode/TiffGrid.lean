import Dng.Encode.Tiff
import Dng.Geometry
import Dng.Decode

/-!
# TIFF writer: multi-strip / tiled, 1..16 chunky 16-bit samples

Classic little-endian TIFF. Layout:

    header (8) | IFD at 8 (count, rows, next=0) | external arrays | payloads

Every IFD entry is written by `ifdEntryA`: its value bytes go inline when
they fit in 4 bytes, otherwise into the external area at `extOff`. Payloads
are raw little-endian samples (compression 1) or one lossless-JPEG stream per
segment (compression 7). Edge tiles are padded with zero samples.
-/

namespace Dng

def le16s (vals : List Nat) : List UInt8 := vals.flatMap le16L
def le32s (vals : List Nat) : List UInt8 := vals.flatMap le32L

/-- IFD entry with `cnt` values encoded as `vb`; inline if `vb` fits in 4
bytes, else a LONG pointer to `extOff`. -/
def ifdEntryA (tag typ cnt : Nat) (vb : List UInt8) (extOff : Nat) : List UInt8 :=
  le16L tag ++ le16L typ ++ le32L cnt ++
    (if vb.length ≤ 4 then vb ++ List.replicate (4 - vb.length) 0 else le32L extOff)

/-- External bytes an entry needs (empty when inline). -/
def extBytes (vb : List UInt8) : List UInt8 := if vb.length ≤ 4 then [] else vb

/-- Samples of the `bw x bh` block at `(x0, y0)`, zero outside the image. -/
def blockSamples (w h spp : Nat) (samples : Array Nat) (x0 y0 bw bh : Nat) : Array Nat :=
  (List.range (bw * bh * spp)).toArray.map (fun k =>
    let px := k / spp
    let x := x0 + px % bw
    let y := y0 + px / bw
    if x < w ∧ y < h then samples[(y * w + x) * spp + k % spp]! else 0)

def encodeBlock (comp spp pred bw bh : Nat) (s : Array Nat) : List UInt8 :=
  if comp == 7 then
    (if spp == 1 then ljpegEncode bw bh pred s else ljpegEncodeMulti bw bh spp pred s).data.toList
  else (le16Bytes s).toList

/-- Segment rectangles in file order: `(x0, y0, bw, bh)`. -/
def gridRects (w h rows tw tl : Nat) (tiled : Bool) : List (Nat × Nat × Nat × Nat) :=
  if tiled then
    let A := ceilDivU64 w tw
    let D := ceilDivU64 h tl
    (List.range (A * D)).map (fun i => ((i % A) * tw, (i / A) * tl, tw, tl))
  else
    (List.range (ceilDivU64 h rows)).map (fun i =>
      let y := i * rows
      (0, y, w, if h - y < rows then h - y else rows))

/-- Exclusive prefix sums offset by `base`. -/
def prefixOffs (base : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => base :: prefixOffs (base + n) ns

structure GridCfg where
  w : Nat
  h : Nat
  spp : Nat
  comp : Nat
  pred : Nat
  rows : Nat
  tw : Nat
  tl : Nat
  tiled : Bool

namespace GridCfg
variable (g : GridCfg) (samples : Array Nat)

def rects : List (Nat × Nat × Nat × Nat) := gridRects g.w g.h g.rows g.tw g.tl g.tiled

def payloads : List (List UInt8) := g.rects.map (fun r =>
  encodeBlock g.comp g.spp g.pred r.2.2.1 r.2.2.2
    (blockSamples g.w g.h g.spp samples r.1 r.2.1 r.2.2.1 r.2.2.2))

def nE : Nat := if g.tiled then 10 else 9
def extStart : Nat := 8 + 2 + 12 * g.nE + 4
def bpsB : List UInt8 := le16s (List.replicate g.spp 16)
def offStart : Nat := g.extStart + (extBytes g.bpsB).length
def arrLen : Nat := (extBytes (le32s (List.replicate g.rects.length 0))).length
def cntStart : Nat := g.offStart + g.arrLen
def payStart : Nat := g.cntStart + g.arrLen
def lens : List Nat := (g.payloads samples).map List.length
def offs : List Nat := prefixOffs g.payStart (g.lens samples)
def offB : List UInt8 := le32s (g.offs samples)
def cntB : List UInt8 := le32s (g.lens samples)
def photo : Nat := if g.spp == 1 then 1 else 2

def ents : List (Nat × Nat × Nat × List UInt8 × Nat) :=
  let n := g.rects.length
  if g.tiled then
    [(256, 4, 1, le32s [g.w], 0), (257, 4, 1, le32s [g.h], 0), (258, 3, g.spp, g.bpsB, g.extStart),
     (259, 3, 1, le16s [g.comp], 0), (262, 3, 1, le16s [g.photo], 0), (277, 3, 1, le16s [g.spp], 0),
     (322, 4, 1, le32s [g.tw], 0), (323, 4, 1, le32s [g.tl], 0),
     (324, 4, n, g.offB samples, g.offStart), (325, 4, n, g.cntB samples, g.cntStart)]
  else
    [(256, 4, 1, le32s [g.w], 0), (257, 4, 1, le32s [g.h], 0), (258, 3, g.spp, g.bpsB, g.extStart),
     (259, 3, 1, le16s [g.comp], 0), (262, 3, 1, le16s [g.photo], 0),
     (273, 4, n, g.offB samples, g.offStart),
     (277, 3, 1, le16s [g.spp], 0), (278, 4, 1, le32s [g.rows], 0),
     (279, 4, n, g.cntB samples, g.cntStart)]

def rowsB : List UInt8 :=
  (g.ents samples).flatMap (fun e => ifdEntryA e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2)

def pre : List UInt8 :=
  [(0x49 : UInt8), 0x49, 42, 0] ++ le32L 8 ++ le16L g.nE ++ g.rowsB samples ++ le32L 0 ++
    extBytes g.bpsB ++ extBytes (g.offB samples) ++ extBytes (g.cntB samples)

def write : ByteArray := ⟨(g.pre samples ++ (g.payloads samples).flatten).toArray⟩

end GridCfg

def tiffWriteGrid (w h spp comp pred rows tw tl : Nat) (tiled : Bool)
    (samples : Array Nat) : ByteArray :=
  GridCfg.write { w, h, spp, comp, pred, rows, tw, tl, tiled } samples

end Dng
