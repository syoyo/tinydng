import Dng
import Diff.Ffi
import Diff.Corpus
import Diff.Fnv

/-!
# `dngdiff` --- Lean/I/O model versus tinydng v3

Run from the `lean` package directory. With no arguments the bundled
corpus is checked; explicit paths override it. Every image is parsed and
decoded by `Dng.parseDocument` / `Dng.decodeImage`, then decoded again by
the real C11 loader through the scalar FFI oracle. Geometry, metadata,
segment structure, byte size and the FNV-1a-64 digest of the sample buffer
must agree.
-/

open Dng

namespace Diff

structure Summary where
  files : Nat := 0
  images : Nat := 0
  failures : Nat := 0
  deriving Inhabited

/-- Crop a decoded chunky image to a window (row-major, `ps` bytes/pixel). -/
def cropBytes (out : Array UInt8) (w ps x y rw rh : Nat) : ByteArray := Id.run do
  let mut acc := ByteArray.empty
  for r in [0:rh] do
    let base := ((y + r) * w + x) * ps
    for b in [0:rw * ps] do
      acc := acc.push out[base + b]!
  return acc

/-- Deterministic region windows for a `w x h` image: corners, a centre
block, a full row/column, and LCG-derived windows. -/
def regionWindows (w h : Nat) : List (Nat × Nat × Nat × Nat) := Id.run do
  let mut ws : List (Nat × Nat × Nat × Nat) :=
    [(0, 0, 1, 1), (w - 1, h - 1, 1, 1), (w / 3, h / 3, (w + 2) / 3, (h + 2) / 3),
     (0, h / 2, w, 1), (w / 2, 0, 1, h), (0, 0, w, h)]
  let mut s := w * 7919 + h * 104729 + 1
  for _ in [0:6] do
    s := (s * 1103515245 + 12345) % 2147483648
    let x := s % w
    s := (s * 1103515245 + 12345) % 2147483648
    let y := s % h
    s := (s * 1103515245 + 12345) % 2147483648
    let rw := 1 + s % (w - x)
    s := (s * 1103515245 + 12345) % 2147483648
    let rh := 1 + s % (h - y)
    ws := ws ++ [(x, y, rw, rh)]
  return ws

/-- `tinydng_decode_region` must equal the crop of the full decode. -/
def checkRegions (path : String) (idx : Nat) (out : Array UInt8)
    (w h ps : Nat) (segs : Array Segment := #[]) : IO Bool := do
  let mut ok := true
  -- Segment windows (what `tinydng_decode_segment` decodes), cropped to the
  -- image: padded tile blocks must crop exactly like the full decode.
  let segWins := segs.toList.filterMap (fun sg =>
    let x := sg.x.toNat; let y := sg.y.toNat
    if x < w && y < h then
      some (x, y, min sg.w.toNat (w - x), min sg.h.toNat (h - y))
    else none)
  for (x, y, rw, rh) in regionWindows w h ++ segWins do
    let st := cProbeRegion path idx.toUInt32 x.toUInt32 y.toUInt32 rw.toUInt32 rh.toUInt32
    let want := cropBytes out w ps x y rw rh
    if st != 0 then
      IO.eprintln s!"[region] {path} image {idx} ({x},{y},{rw}x{rh}): c status {statusName st}"
      ok := false
    else if cRegionSize st != want.size.toUInt64 || cRegionHash st != fnv1a want then
      IO.eprintln s!"[region] {path} image {idx} ({x},{y},{rw}x{rh}): c size={cRegionSize st} lean size={want.size}"
      ok := false
  return ok

def checkImage (path : String) (doc : Document) (idx : Nat) : IO Bool := do
  let c := probe path idx.toUInt32
  if c.status != 0 then
    IO.eprintln s!"[c-error] {path} image {idx}: {statusName c.status}"
    return false
  let img := doc.images[idx]!
  match decodeImage doc img with
  | .error e =>
    IO.eprintln s!"[lean-error] {path} image {idx}: {repr e.status} {e.message}"
    return false
  | .ok out =>
    let h := out.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 1469598103934665603
    let w := img.width.toNat
    let ht := img.height.toNat
    let spp := img.samplesPerPixel.toNat
    let bps := outBytesFor img.bitsPerSampleDecoded.toNat * 8
    let mut ok := true
    if w != c.width.toNat || ht != c.height.toNat ||
        spp != c.spp.toNat || bps != c.bps.toNat then
      IO.eprintln s!"[geometry] {path} image {idx}: lean {w}x{ht} spp={spp} bps={bps}, c {c.width}x{c.height} spp={c.spp} bps={c.bps}"
      ok := false
    if out.size.toUInt64 != c.size || h != c.hash then
      IO.eprintln s!"[pixels] {path} image {idx}: lean size={out.size} hash={h}, c size={c.size} hash={c.hash}"
      ok := false
    -- Metadata / structure (P4.14): compare parsed fields, not just pixels.
    if img.compression.toNat != c.compression.toNat then
      IO.eprintln s!"[meta] {path} image {idx}: compression lean={img.compression} c={c.compression}"
      ok := false
    if img.sampleFormat.toNat != c.sampleFormat.toNat then
      IO.eprintln s!"[meta] {path} image {idx}: sampleFormat lean={img.sampleFormat} c={c.sampleFormat}"
      ok := false
    if img.planarConfiguration.toNat != c.planar.toNat then
      IO.eprintln s!"[meta] {path} image {idx}: planar lean={img.planarConfiguration} c={c.planar}"
      ok := false
    if img.predictor.toNat != c.predictor.toNat then
      IO.eprintln s!"[meta] {path} image {idx}: predictor lean={img.predictor} c={c.predictor}"
      ok := false
    if img.rowsPerStrip.toNat != c.rowsPerStrip.toNat then
      IO.eprintln s!"[meta] {path} image {idx}: rowsPerStrip lean={img.rowsPerStrip} c={c.rowsPerStrip}"
      ok := false
    if img.tileWidth.toNat != c.tileWidth.toNat || img.tileLength.toNat != c.tileLength.toNat then
      IO.eprintln s!"[meta] {path} image {idx}: tile lean={img.tileWidth}x{img.tileLength} c={c.tileWidth}x{c.tileLength}"
      ok := false
    if img.segments.size != c.segmentCount.toNat then
      IO.eprintln s!"[meta] {path} image {idx}: segments lean={img.segments.size} c={c.segmentCount}"
      ok := false
    if img.exif.orientation.toNat != c.orientation.toNat then
      IO.eprintln s!"[meta] {path} image {idx}: orientation lean={img.exif.orientation} c={c.orientation}"
      ok := false
    if ok && w > 0 && ht > 0 then
      let ps := spp * (bps / 8)
      let segs := if img.planarConfiguration == 2 && spp > 1 then #[] else img.segments
      if !(← checkRegions path idx out w ht ps segs) then ok := false
    if ok then
      IO.println s!"[ok] {path} image {idx}: {w}x{ht} spp={spp} bps={bps} comp={img.compression} pred={img.predictor} segs={img.segments.size} size={out.size} hash={h}"
    return ok

def checkFile (path : String) : IO (Nat × Nat) := do
  let data ← IO.FS.readBinFile path
  match parseDocument data with
  | .error e =>
    IO.eprintln s!"[lean-parse] {path}: {repr e.status} {e.message}"
    return (0, 1)
  | .ok doc =>
    let first := probe path 0
    if first.openStatus != 0 then
      IO.eprintln s!"[c-open] {path}: {statusName first.openStatus}"
      return (0, 1)
    if first.decodeStatus != 0 then
      IO.eprintln s!"[c-decode] {path} image 0: {statusName first.decodeStatus}"
      return (0, 1)
    if doc.images.size != first.imageCount.toNat then
      IO.eprintln s!"[count] {path}: lean {doc.images.size}, c {first.imageCount}"
      return (0, 1)
    let mut ok := 0
    let mut bad := 0
    for idx in List.range doc.images.size do
      if ← checkImage path doc idx then
        ok := ok + 1
      else
        bad := bad + 1
    return (ok, bad)

def main (args : List String) : IO UInt32 := do
  let files := if args.isEmpty then corpus else args
  let mut totalImages := 0
  let mut bad := 0
  let mut skipped := 0
  for path in files do
    -- The corpus is not committed; default-corpus runs skip absent files
    -- (explicit paths must exist).
    if args.isEmpty then
      unless ← System.FilePath.pathExists path do
        IO.eprintln s!"dngdiff: skipping missing corpus file: {path}"
        skipped := skipped + 1
        continue
    let (ok, failed) ← checkFile path
    totalImages := totalImages + ok + failed
    bad := bad + failed
  if bad == 0 then
    if files.length == skipped then
      IO.eprintln "dngdiff: no corpus files found"
      return 1
    IO.println s!"dngdiff: {files.length - skipped} files, {totalImages} images matched"
    return 0
  else
    IO.eprintln s!"dngdiff: {bad} of {totalImages} images failed"
    return 1

end Diff
/-- Root entry point for the `dngdiff` executable. -/
def main (args : List String) : IO UInt32 :=
  Diff.main args
