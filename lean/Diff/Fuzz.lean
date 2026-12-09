import Dng
import Diff.Ffi
import Diff.Corpus
import Diff.Mutate
import Diff.Fnv

/-!
# `dngfuzz` --- differential fuzzing of the Lean model against tinydng v3

Every mutant of every corpus file is parsed and decoded twice: once by the
Lean model (`Dng.parseDocument` / `Dng.decodeImage`) and once by the real C11
library through the scalar FFI oracle.  The two must agree on

* whether the file opens at all,
* how many images it contains,
* for each image, whether it decodes,
* and, when it decodes, the geometry, byte size and FNV-1a-64 digest of the
  pixel buffer.

Any disagreement is a finding: either the model is wrong (and the proof
statements about it do not describe the implementation) or the C11 loader
accepts or produces something the specification does not allow.  Mutants are
regenerated deterministically from `(seed, index)`, and every disagreeing
input is written to the keep directory so it can be replayed with `dngdiff`
or with the sanitizer driver.
-/

open Dng

namespace Diff

/-- How a single mutant was classified. -/
inductive Outcome where
  | agreeDecode      -- both decoded every image, pixels identical
  | agreeReject      -- both refused the file (open or decode)
  | leanOnly         -- model refused, C11 accepted
  | cOnly            -- C11 refused, model accepted
  | countMismatch
  | pixelMismatch
  deriving Repr, DecidableEq, Inhabited

def Outcome.name : Outcome → String
  | .agreeDecode => "agree-decode"
  | .agreeReject => "agree-reject"
  | .leanOnly => "DIVERGE lean-reject/c-accept"
  | .cOnly => "DIVERGE lean-accept/c-reject"
  | .countMismatch => "DIVERGE image-count"
  | .pixelMismatch => "DIVERGE pixels"

def Outcome.isDivergence : Outcome → Bool
  | .agreeDecode | .agreeReject => false
  | _ => true

structure Case where
  path : String
  index : Nat
  op : Nat
  outcome : Outcome
  detail : String := ""
  deriving Inhabited

/-- Decode one image with the model and with C11 and compare. -/
def compareImage (path : String) (doc : Document) (idx : Nat) : IO (Outcome × String) := do
  let c := probe path idx.toUInt32
  let img := doc.images[idx]!
  match decodeImage doc img with
  | .error e =>
    if c.decodeStatus == 0 then
      return (.leanOnly, s!"image {idx}: lean {repr e.status} ({e.message}), c decoded {c.width}x{c.height}")
    else
      return (.agreeReject, s!"image {idx}: both rejected (lean {repr e.status}, c {statusName c.decodeStatus})")
  | .ok out =>
    if c.decodeStatus != 0 then
      return (.cOnly, s!"image {idx}: lean decoded {out.size} bytes, c {statusName c.decodeStatus}")
    let h := fnv1a (ByteArray.mk out)
    let w := img.width.toNat
    let ht := img.height.toNat
    let spp := img.samplesPerPixel.toNat
    let bps := outBytesFor img.bitsPerSampleDecoded.toNat * 8
    if w != c.width.toNat || ht != c.height.toNat || spp != c.spp.toNat ||
        bps != c.bps.toNat then
      return (.pixelMismatch,
        s!"image {idx} geometry: lean {w}x{ht} spp={spp} bps={bps}, c {c.width}x{c.height} spp={c.spp} bps={c.bps}")
    else if out.size.toUInt64 != c.size || h != c.hash then
      return (.pixelMismatch,
        s!"image {idx} pixels: lean size={out.size} hash={h}, c size={c.size} hash={c.hash}")
    else
      return (.agreeDecode, s!"image {idx}: {w}x{ht} spp={spp} bps={bps} hash={h}")

/-- Compare one mutant file. -/
def compareFile (path : String) : IO (Outcome × String) := do
  let data ← IO.FS.readBinFile path
  let c := probe path 0
  match parseDocument data with
  | .error e =>
    if c.openStatus == 0 then
      return (.leanOnly, s!"open: lean {repr e.status} ({e.message}), c accepted {c.imageCount} images")
    else
      return (.agreeReject, s!"open: both rejected (lean {repr e.status}, c {statusName c.openStatus})")
  | .ok doc =>
    if c.openStatus != 0 then
      return (.cOnly, s!"open: lean accepted {doc.images.size} images, c {statusName c.openStatus}")
    if doc.images.size != c.imageCount.toNat then
      return (.countMismatch, s!"open: lean {doc.images.size} images, c {c.imageCount}")
    let mut worst : Outcome := .agreeDecode
    let mut detail := ""
    for idx in List.range doc.images.size do
      let (o, d) ← compareImage path doc idx
      if o.isDivergence then
        worst := o
        detail := d
      else if worst == .agreeDecode && o == .agreeReject then
        worst := .agreeReject
        detail := d
    return (worst, detail)

/-- Default fuzz corpus: the small fixtures, which keep each iteration cheap
while still covering every modelled codec. -/
def fuzzCorpus : List String :=
  [ "tests/corpus/generated/seed_00_u16_mono.tif"
  , "tests/corpus/generated/seed_01_f32.tif"
  , "tests/corpus/generated/seed_02_pred2_u16.tif"
  , "tests/corpus/generated/seed_03_pred3_f32.tif"
  , "tests/corpus/generated/seed_04_packed12.tif"
  , "tests/corpus/generated/seed_05_packed14.tif"
  , "tests/corpus/generated/seed_06_tiled_u8.tif"
  , "tests/corpus/generated/seed_07_bigtiff_u8.tif"
  , "tests/corpus/generated/seed_08_ljpeg16.dng"
  , "tests/corpus/generated/seed_09_lzw16.tif"
  , "tests/corpus/generated/seed_10_rgb8.tif"
  , "tests/corpus/tests_data/lzw_rgb8.tiff"
  , "tests/corpus/tests_data/packbits_rgb8.tiff"
  , "tests/corpus/tests_data/deflate_rgb8.tiff"
  , "tests/corpus/tests_data/planar_lzw_rgb8.tiff"
  , "tests/corpus/ljpeg/seed_01_lj_pred2.dng"
  , "tests/corpus/ljpeg/seed_06_lj_pred7.dng"
  , "tests/corpus/ljpeg/seed_08_lj_spp3.dng"
  , "tests/corpus/ljpeg/seed_12_lj_restart.dng"
  , "tests/corpus/ljpeg/seed_13_lj_tiled.dng"
  ]

structure Options where
  seed : UInt64 := 1
  perFile : Nat := 200
  dumpDir : Option String := none
  keepDir : Option String := some "fuzz-findings"
  files : List String := []
  deriving Inhabited

/-- Very small argument parser: `--seed N`, `--per-file N`, `--dump DIR`,
`--keep DIR`, `--no-keep`, and positional paths. -/
def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--seed" :: v :: rest, o =>
    match v.toNat? with
    | some n => parseArgs rest { o with seed := n.toUInt64 }
    | none => .error s!"bad --seed value: {v}"
  | "--per-file" :: v :: rest, o =>
    match v.toNat? with
    | some n => parseArgs rest { o with perFile := n }
    | none => .error s!"bad --per-file value: {v}"
  | "--dump" :: v :: rest, o => parseArgs rest { o with dumpDir := some v }
  | "--keep" :: v :: rest, o => parseArgs rest { o with keepDir := some v }
  | "--no-keep" :: rest, o => parseArgs rest { o with keepDir := none }
  | arg :: rest, o =>
    if arg.startsWith "--" then .error s!"unknown argument: {arg}"
    else parseArgs rest { o with files := o.files ++ [arg] }

def sanitizeName (s : String) : String :=
  s.map (fun c => if c.isAlphanum || c == '.' || c == '-' || c == '_' then c else '_')

def main (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"dngfuzz: {e}"
      return 2
  let files := if opts.files.isEmpty then fuzzCorpus else opts.files
  if let some d := opts.dumpDir then
    IO.FS.createDirAll d
  if let some d := opts.keepDir then
    IO.FS.createDirAll d
  let mut total := 0
  let mut agreeDecode := 0
  let mut agreeReject := 0
  let mut divergences : Array Case := #[]
  for path in files do
    unless ← System.FilePath.pathExists path do
      IO.eprintln s!"dngfuzz: skipping missing corpus file: {path}"
      continue
    let data ← IO.FS.readBinFile path
    for i in List.range opts.perFile do
      let (op, mutated) := mutate opts.seed i data
      let name := s!"{sanitizeName path}.{i}.{opName op}.bin"
      let target : String := match opts.dumpDir with
        | some d => s!"{d}/{name}"
        | none => s!".lake/fuzz/{name}"
      if opts.dumpDir.isNone then
        IO.FS.createDirAll ".lake/fuzz"
      IO.FS.writeBinFile target mutated
      -- Flush the case name before probing: if the C11 loader crashes, the
      -- last printed line identifies the input.
      IO.println s!"[case] {target} op={opName op}"
      -- Without an explicit flush a crash or OOM kill loses the buffered
      -- line and the reported case is several mutants stale.
      (← IO.getStdout).flush
      let (o, detail) ← compareFile target
      total := total + 1
      match o with
      | .agreeDecode => agreeDecode := agreeDecode + 1
      | .agreeReject => agreeReject := agreeReject + 1
      | _ =>
        divergences := divergences.push
          { path := target, index := i, op := op, outcome := o, detail := detail }
        IO.eprintln s!"[{o.name}] {target} op={opName op}: {detail}"
        if let some d := opts.keepDir then
          let keep := s!"{d}/{sanitizeName path}.{i}.{opName op}.bin"
          if keep != target then
            IO.FS.writeBinFile keep mutated
  IO.println s!"dngfuzz: {total} mutants ({agreeDecode} agree-decode, {agreeReject} agree-reject, {divergences.size} divergences)"
  if divergences.isEmpty then
    return 0
  else
    let mut byOutcome : Std.HashMap String Nat := {}
    for c in divergences do
      let k := c.outcome.name
      byOutcome := byOutcome.insert k ((byOutcome.getD k 0) + 1)
    for (k, v) in byOutcome.toList do
      IO.eprintln s!"  {k}: {v}"
    return 1

end Diff
