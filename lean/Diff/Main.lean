import Dng
import Diff.Ffi
import Diff.Corpus
import Diff.Fnv

/-!
# `dngdiff` --- Lean/I/O model versus tinydng v3

Run from the `lean` package directory. With no arguments the bundled
corpus is checked; explicit paths override it. Every image is parsed and
decoded by `Dng.parseDocument` / `Dng.decodeImage`, then decoded again by
the real C11 loader through the scalar FFI oracle. Geometry, byte size and
the FNV-1a-64 digest of the sample buffer must agree.
-/

open Dng

namespace Diff

structure Summary where
  files : Nat := 0
  images : Nat := 0
  failures : Nat := 0
  deriving Inhabited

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
    if w != c.width.toNat || ht != c.height.toNat ||
        spp != c.spp.toNat || bps != c.bps.toNat then
      IO.eprintln s!"[geometry] {path} image {idx}: lean {w}x{ht} spp={spp} bps={bps}, c {c.width}x{c.height} spp={c.spp} bps={c.bps}"
      return false
    else if out.size.toUInt64 != c.size || h != c.hash then
      IO.eprintln s!"[pixels] {path} image {idx}: lean size={out.size} hash={h}, c size={c.size} hash={c.hash}"
      return false
    else
      IO.println s!"[ok] {path} image {idx}: {w}x{ht} spp={spp} bps={bps} size={out.size} hash={h}"
      return true

def checkFile (path : String) : IO (Nat × Nat) := do
  let data ← IO.FS.readBinFile path
  match parseDocument data with
  | .error e =>
    IO.eprintln s!"[lean-parse] {path}: {repr e.status} {e.message}"
    return (0, 1)
  | .ok doc =>
    let first := probe path 0
    if first.status != 0 then
      IO.eprintln s!"[c-open] {path}: {statusName first.status}"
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
  for path in files do
    let (ok, failed) ← checkFile path
    totalImages := totalImages + ok + failed
    bad := bad + failed
  if bad == 0 then
    IO.println s!"dngdiff: {files.length} files, {totalImages} images matched"
    return 0
  else
    IO.eprintln s!"dngdiff: {bad} of {totalImages} images failed"
    return 1

end Diff
/-- Root entry point for the `dngdiff` executable. -/
def main (args : List String) : IO UInt32 :=
  Diff.main args
