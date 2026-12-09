import Dng.Basic
import Dng.Codec.Inflate

/-!
# Lossless JPEG (SOF3) decoder, common subset

DNG lossless-JPEG strips carry a T.81 Annex H lossless frame.  This decoder
handles the single-scan subset emitted by DNG writers: SOF3, DHT, SOS with
no restart interval, and predictors 1..7.  Output is native little-endian
`u16` sample data, matching `tdng_lj92_decode_u16`.

The frame/scan validation below mirrors `tiny_dng_ljpeg92_v2.c` exactly, down
to the rules that only matter for malformed input:

* SOF3 must have `Lf = 8 + 3 * Nf`, `2 <= P <= 16`, `1 <= Nf <= 16`, `X > 0`,
  non-zero sampling factors, `Tq = 0` and distinct component ids;
* a DHT table must be DC-class with `Th <= 3`, `1 <= total <= 256`, symbols
  `<= 16`, and must not be Kraft-oversubscribed; the segment must be consumed
  exactly;
* SOS must name the frame components in order, use a defined Huffman table,
  and have `1 <= Ss <= 7`, `Se = 0`, `Ah = 0`, `Al = 0`;
* the entropy-coded segment must be terminated by EOI (`FFD9`); restart
  markers and any other marker are rejected;
* reconstruction wraps modulo `2^16` (the C decoder stores `(uint16_t)(Px + d)`),
  it does **not** clamp negative values and does **not** mask to `P` bits;
* the scan must consume at least `available - 7` and at most `available`
  entropy bits.

Differential fuzzing (`dngfuzz`) is what pinned these down: the earlier
version of this module clamped negative reconstructions to `0` and accepted
entropy streams that the C decoder rejects.
-/

namespace Dng

def jbig16 (d : ByteArray) (off : Nat) : Nat :=
  d[off]!.toNat * 256 + d[off + 1]!.toNat

/-- Reconstruction wrap used by the C decoder: `(uint16_t)(Px + d)`. -/
def ljpegWrap (v : Int) : Nat :=
  Int.toNat (v % 65536)

structure JpegInfo where
  precision : Nat := 0
  width : Nat := 0
  height : Nat := 0
  /-- frame component ids, in SOF3 order -/
  compIds : Array Nat := #[]
  /-- per scan component: (selector, dc table id, ac table id) -/
  sosComps : Array (Nat × Nat × Nat) := #[]
  /-- Huffman table symbols in DHT `V[]` order, indexed by table id -/
  tables : Array (Array Nat) := #[]
  /-- per-length code counts of each Huffman table, indexed by table id -/
  tableCounts : Array (Array Nat) := #[]
  predictor : Nat := 1
  pt : Nat := 0
  entropyStart : Nat := 0
  deriving Inhabited

/-- Canonical Huffman table for a lossless-JPEG DHT entry.  Codes are
assigned in `V[]` order within each length, exactly like `build_huff_lut`. -/
def buildLjpegH (syms : Array Nat) (counts : Array Nat) : Option HCode :=
  let total := counts.foldl (fun a c => a + c) 0
  if total == 0 || total > 256 then none
  else if syms.size < total then none
  else if (List.range total).any (fun i => syms[i]! > 16) then none
  else
    -- Kraft check: reject oversubscribed trees, allow incomplete ones.
    let kraft : Bool × Int :=
      (List.range 16).foldl (fun (p : Bool × Int) i =>
        let left := p.2 * 2 - (counts[i + 1]! : Int)
        (p.1 && decide (left ≥ 0), if left ≥ 0 then left else 0)) (true, 1)
    if !kraft.1 then none
    else
      let maxbits := ((List.range 16).foldl (fun m i =>
        if counts[i + 1]! > 0 then i + 1 else m) 0)
      if maxbits == 0 then none
      else
        let st : Nat × Nat × Array (Nat × Nat × Nat) :=
          (List.range 16).foldl (fun (st : Nat × Nat × Array (Nat × Nat × Nat)) i =>
            let len := i + 1
            let c := counts[len]!
            let (code, idx, tab) := st
            let (tab, code, idx) :=
              (List.range c).foldl
                (fun (t : Array (Nat × Nat × Nat) × Nat × Nat) _ =>
                  let (tab, code, idx) := t
                  (tab.push (len, code, syms[idx]!), code + 1, idx + 1))
                (tab, code, idx)
            (code * 2, idx, tab)) (0, 0, #[])
        some { tab := st.2.2 }

/-- Parse every DHT table in one segment.  `q` is the first payload byte and
`stop` is one past the segment; the payload must be consumed exactly. -/
def parseDht (d : ByteArray) (q stop fuel : Nat) (st : JpegInfo) :
    Option JpegInfo :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if q == stop then some st
    else if q + 17 > stop then none
    else
      let cls := d[q]!.toNat
      let tid := d[q]!.toNat &&& 15
      -- 17-slot convention: counts[0] sentinel, counts[1..16] = L1..L16.
      let counts := (List.range 17).toArray.map (fun i =>
        if i == 0 then 0 else d[q + i]!.toNat)
      let ns := counts.foldl (fun a c => a + c) 0
      if cls >>> 4 != 0 || tid > 3 then none
      else if ns == 0 || ns > 256 || q + 17 + ns > stop then none
      else
        let syms := (List.range ns).toArray.map (fun i => d[q + 17 + i]!.toNat)
        match buildLjpegH syms counts with
        | none => none
        | some _ =>
          let tables := if tid < st.tables.size then st.tables.set! tid syms
                        else (st.tables ++ Array.replicate (tid + 1 - st.tables.size) #[]).set! tid syms
          let tableCounts := if tid < st.tableCounts.size then st.tableCounts.set! tid counts
                        else (st.tableCounts ++ Array.replicate (tid + 1 - st.tableCounts.size) #[]).set! tid counts
          parseDht d (q + 17 + ns) stop fuel { st with tables, tableCounts }

/-- Every SOF marker that is not lossless SOF3: baseline, extended,
progressive, differential, and arithmetic-coded variants. -/
def lossySofMarkers : List Nat :=
  [0xC0, 0xC1, 0xC2, 0xC5, 0xC6, 0xC7,
   0xC9, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF]

/-- Walk JPEG markers until SOS; return the frame description and the first
entropy byte position.  Mirrors `parseImage` / `parseSof3` / `parseHuff` /
`parse_sos_payload`. -/
def parseJpeg (d : ByteArray) (pos fuel : Nat) (st : JpegInfo) : Option JpegInfo :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    if pos + 1 >= d.size then none
    else if d[pos]!.toNat != 0xFF then parseJpeg d (pos + 1) fuel st
    else
      let m := d[pos + 1]!.toNat
      if m == 0xD9 then none
      else if m == 0xD8 || m == 0x01 || (m >= 0xD0 && m <= 0xD7) then
        parseJpeg d (pos + 2) fuel st
      else if pos + 3 >= d.size then none
      else
        let len := jbig16 d (pos + 2)
        if len < 2 || pos + 2 + len > d.size then none
        else if m == 0xC3 then
          -- SOF3 frame header
          if len < 11 then none
          else
            let p := d[pos + 4]!.toNat
            let h := jbig16 d (pos + 5)
            let w := jbig16 d (pos + 7)
            let nf := d[pos + 9]!.toNat
            if p < 2 || p > 16 then none
            else if nf < 1 || nf > 16 then none
            else if len != 8 + 3 * nf || w == 0 then none
            else
              let comps := (List.range nf).toArray.map (fun c =>
                let base := pos + 10 + c * 3
                (d[base]!.toNat, d[base + 1]!.toNat, d[base + 2]!.toNat))
              -- Lossless DNG frames are unsubsampled: C's decoder rejects any
              -- component whose H/V sampling is not 1x1 (found by dngfuzz).
              let idsOk := comps.all (fun (_cid, hv, tq) => hv == 0x11 && tq == 0)
              let uniq := (List.range nf).all (fun i =>
                (List.range i).all (fun j => comps[i]!.1 != comps[j]!.1))
              if !idsOk || !uniq then none
              else
                parseJpeg d (pos + 2 + len) fuel
                  { st with precision := p, width := w, height := h,
                            compIds := comps.map (fun c => c.1) }
        else if m == 0xC4 then
          match parseDht d (pos + 4) (pos + 2 + len) 512 st with
          | some st' => parseJpeg d (pos + 2 + len) fuel st'
          | none => none
        else if m == 0xDA then
          -- SOS
          if len < 6 then none
          else
            let ns := d[pos + 4]!.toNat
            if ns < 1 || ns > 16 then none
            else if len != 6 + 2 * ns then none
            else if st.compIds.size > 0 && ns != st.compIds.size then none
            else
              let comps := (List.range ns).toArray.map (fun i =>
                let cs := d[pos + 5 + i * 2]!.toNat
                let tdta := d[pos + 6 + i * 2]!.toNat
                (cs, tdta >>> 4, tdta &&& 15))
              let ok := (List.range ns).all (fun i =>
                let (cs, td, ta) := comps[i]!
                ta == 0 && td <= 3 &&
                (st.compIds.size == 0 || st.compIds[i]! == cs) &&
                td < st.tables.size)
              let q := pos + 4 + 1 + ns * 2
              let ss := d[q]!.toNat
              let se := d[q + 1]!.toNat
              let ahal := d[q + 2]!.toNat
              let pt := ahal &&& 15
              if !ok then none
              else if ss < 1 || ss > 7 || se != 0 || ahal >>> 4 != 0 then none
              else if pt != 0 then none
              else if st.precision > 0 && pt >= st.precision then none
              else some { st with sosComps := comps, predictor := ss, pt := pt,
                                  entropyStart := pos + 2 + len }
        else if m >= 0xC0 && m <= 0xCF then
          -- SOF0/SOF1/SOF2/SOF11 etc: not a lossless frame.
          none
        else parseJpeg d (pos + 2 + len) fuel st

/-- Entropy-coded bytes after SOS: `FF00` is unstuffed to `FF`, `FF` fill
bytes are skipped, and the segment must end with EOI (`FFD9`).  Restart
markers and any other terminator are rejected, as in
`destuff_entropy_stream`. -/
def entropyStream (d : ByteArray) (start : Nat) : Option ByteArray :=
  let rec go (pos : Nat) (acc : ByteArray) (fuel : Nat) : Option ByteArray :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if pos >= d.size then none
      else
        let b := d[pos]!.toNat
        if b != 0xFF then go (pos + 1) (acc.push (UInt8.ofNat b)) fuel
        else
          let rec skipFill (p : Nat) (f : Nat) : Nat :=
            match f with
            | 0 => p
            | f + 1 => if p < d.size && d[p]!.toNat == 0xFF then skipFill (p + 1) f else p
          let p := skipFill (pos + 1) (d.size + 1)
          if p >= d.size then none
          else
            let n := d[p]!.toNat
            if n == 0x00 then go (p + 1) (acc.push 0xFF) fuel
            else if n == 0xD9 then some acc
            else none
  if start >= d.size then none else go start ByteArray.empty (d.size + 1)

/-- MSB-first JPEG bit reader. -/
def jReadBits (d : ByteArray) (pos n : Nat) : Option (Nat × Nat) :=
  let rec go (k p acc : Nat) : Option (Nat × Nat) :=
    match k with
    | 0 => some (acc, p)
    | k + 1 =>
      if p / 8 < d.size then
        let b := d[p / 8]!.toNat
        go k (p + 1) (acc * 2 + ((b >>> (7 - p % 8)) &&& 1))
      else none
  go n pos 0

/-- Decode one Huffman symbol from an MSB-first JPEG entropy stream. -/
def jHuff (h : HCode) (d : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  let rec go (fuel len code p : Nat) : Option (Nat × Nat) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if p / 8 >= d.size then none
      else
        let b := d[p / 8]!.toNat
        let code := code * 2 + ((b >>> (7 - p % 8)) &&& 1)
        let p := p + 1
        match h.tab.toList.find? (fun e => e.1 == len && e.2.1 == code) with
        | some e => some (e.2.2, p)
        | none => go fuel (len + 1) code p
  go 16 1 0 pos

def extendSign (v s : Nat) : Int :=
  if s == 0 then 0
  else
    let half := 1 <<< (s - 1)
    if v < half then (v : Int) - (((1 <<< s) - 1 : Nat) : Int) else (v : Int)

def predictorValue (pred : Nat) (left above ul : Int) : Int :=
  match pred with
  | 0 => 0
  | 1 => left
  | 2 => above
  | 3 => ul
  | 4 => left + above - ul
  | 5 => left + (above - ul).fdiv 2
  | 6 => above + (left - ul).fdiv 2
  | 7 => (left + above).fdiv 2
  | _ => left

/-- The spatial predictor used by lossless JPEG.  It is kept separate from the
entropy decoder so that the pixel-exactness proofs can state the predictor
rule independently of the Huffman/bit-reader state. -/
def ljpegPredictor (w : Nat) (info : JpegInfo)
    (samples : Array Nat) (idx : Nat) : Int :=
  let x := idx % w
  let y := idx / w
  let left : Int := if x == 0 then 0 else (samples[idx - 1]! : Int)
  let above : Int := if y == 0 then 0 else (samples[idx - w]! : Int)
  let ul : Int :=
    if x == 0 || y == 0 then 0 else (samples[idx - w - 1]! : Int)
  -- ITU T.81 H.1.2.1: the first row always predicts from the left (Ra) and
  -- the first column from above (Rb); the selected predictor applies only
  -- to interior samples.
  if x == 0 && y == 0 then Int.ofNat (1 <<< (info.precision - 1))
  else if x == 0 then above
  else if y == 0 then left
  else predictorValue info.predictor left above ul

/-- One pixel of a lossless-JPEG scan.  This is factored out of the decoder so
that the pixel-exactness proofs can refer to the same computation the
 executable runs. -/
def ljpegStep (w : Nat) (info : JpegInfo) (tbl : HCode) (ent : ByteArray)
    (idx : Nat)
    (s : Array Nat × Array UInt8 × Nat) :
    Option (ForInStep (Array Nat × Array UInt8 × Nat)) :=
  let samples := s.1
  let out := s.2.1
  let bitpos := s.2.2
  let px := ljpegPredictor w info samples idx
  match jHuff tbl ent bitpos with
  | some (cat, p1) =>
    match (if cat == 0 then some (0, p1) else jReadBits ent p1 cat) with
    | some (v, p2) =>
      let diff := extendSign v cat
      let sample := ljpegWrap (px + diff)
      let samples := samples.set! idx sample
      let out := out.set! (idx * 2) (UInt8.ofNat (sample &&& 255))
      let out := out.set! (idx * 2 + 1) (UInt8.ofNat ((sample >>> 8) &&& 255))
      some (.yield (samples, out, p2))
    | none => none
  | none => none

/-- Multi-component pixel step: same predictor/residual/Huffman work as
`ljpegStep`, but writes the reconstructed sample into an interleaved
`spp`-component output plane at component `c`. -/
def ljpegStepComp (w spp c : Nat) (info : JpegInfo) (tbl : HCode) (ent : ByteArray)
    (idx : Nat)
    (s : Array Nat × Array UInt8 × Nat) :
    Option (ForInStep (Array Nat × Array UInt8 × Nat)) :=
  let samples := s.1
  let out := s.2.1
  let bitpos := s.2.2
  let px := ljpegPredictor w info samples idx
  match jHuff tbl ent bitpos with
  | some (cat, p1) =>
    match (if cat == 0 then some (0, p1) else jReadBits ent p1 cat) with
    | some (v, p2) =>
      let diff := extendSign v cat
      let sample := ljpegWrap (px + diff)
      let samples := samples.set! idx sample
      let oi := idx * spp + c
      let out := out.set! (oi * 2) (UInt8.ofNat (sample &&& 255))
      let out := out.set! (oi * 2 + 1) (UInt8.ofNat ((sample >>> 8) &&& 255))
      some (.yield (samples, out, p2))
    | none => none
  | none => none

/-- One sample of an interleaved multi-component scan.  `k` enumerates
`(pixel, component)` pairs in scan order; component `c = k % spp` uses its
own sample plane and Huffman table. -/
def ljpegStepMulti (w h spp : Nat) (info : JpegInfo) (tbls : Array HCode)
    (ent : ByteArray) (k : Nat)
    (s : Array (Array Nat) × Array UInt8 × Nat) :
    Option (ForInStep (Array (Array Nat) × Array UInt8 × Nat)) :=
  let idx := k / spp
  let c := k % spp
  let samples := s.1
  let out := s.2.1
  let bitpos := s.2.2
  let smp := samples[c]!
  let px := ljpegPredictor w info smp idx
  match jHuff (tbls[c]!) ent bitpos with
  | some (cat, p1) =>
    match (if cat == 0 then some (0, p1) else jReadBits ent p1 cat) with
    | some (v, p2) =>
      let sample := ljpegWrap (px + extendSign v cat)
      let smp := smp.set! idx sample
      let samples := samples.set! c smp
      let oi := idx * spp + c
      let out := out.set! (oi * 2) (UInt8.ofNat (sample &&& 255))
      let out := out.set! (oi * 2 + 1) (UInt8.ofNat ((sample >>> 8) &&& 255))
      some (.yield (samples, out, p2))
    | none => none
  | none => none

/-- Full interleaved multi-component scan loop. -/
def ljpegMultiScan (w h spp : Nat) (info : JpegInfo) (tbls : Array HCode)
    (ent : ByteArray) (samples : Array (Array Nat)) (out : Array UInt8) (bitpos : Nat) :
    Option (Array (Array Nat) × Array UInt8 × Nat) :=
  forIn (List.range (w * h * spp)) (samples, out, bitpos)
    (ljpegStepMulti w h spp info tbls ent)

/-- Build one Huffman table per scan component, in SOS order. -/
def ljpegTbls (info : JpegInfo) : Nat → Nat → Array HCode → Option (Array HCode)
  | _, 0, acc => some acc
  | i, n + 1, acc =>
    let tid := info.sosComps[i]!.2.1
    if tid >= info.tables.size || tid >= info.tableCounts.size then none
    else
      match buildLjpegH (info.tables[tid]!) (info.tableCounts[tid]!) with
      | none => none
      | some tbl => ljpegTbls info (i + 1) n (acc.push tbl)

/-- Multi-component lossless-JPEG decode: every component gets its own sample
plane and Huffman table; samples are written into an interleaved
`spp`-component output raster. -/
def ljpegMultiParams (d : ByteArray) (w h comps : Nat) :
    Option (JpegInfo × Array HCode × ByteArray) := do
  if w == 0 || h == 0 || comps == 0 then none
  if d.size < 2 || d[0]!.toNat != 0xFF || d[1]!.toNat != 0xD8 then none
  let some info := parseJpeg d 2 1000 {}
    | none
  if info.precision == 0 || info.precision > 16 then none
  if info.width != w || info.height != h then none
  if info.sosComps.size != comps then none
  if info.sosComps.size == 0 then none
  let some tbls := ljpegTbls info 0 comps #[]
    | none
  let some ent := entropyStream d info.entropyStart | none
  return (info, tbls, ent)

def ljpegDecodeMulti (d : ByteArray) (w h comps : Nat) : Option (Array UInt8) := do
  let some (info, tbls, ent) := ljpegMultiParams d w h comps
    | none
  let total := w * h * comps
  let initSamples : Array (Array Nat) :=
    Array.replicate comps (Array.replicate (w * h) 0)
  let initOut : Array UInt8 := Array.replicate (total * 2) 0
  let res ← ljpegMultiScan w h comps info tbls ent initSamples initOut 0
  let avail := ent.size * 8
  if res.2.2 > avail || avail - res.2.2 > 7 then none
  return res.2.1

/-- Single-component lossless-JPEG decode (the DNG Common layout). -/
def ljpegDecodeSingle (d : ByteArray) (w h comps : Nat) : Option (Array UInt8) := do
  if w == 0 || h == 0 || comps == 0 then none
  if d.size < 2 || d[0]!.toNat != 0xFF || d[1]!.toNat != 0xD8 then none
  let some info := parseJpeg d 2 1000 {}
    | none
  if info.precision == 0 || info.precision > 16 then none
  if info.width != w || info.height != h then none
  if info.sosComps.size != comps then none
  if info.sosComps.size == 0 then none
  let tid := (info.sosComps[0]!).2.1
  if tid >= info.tables.size || tid >= info.tableCounts.size then none
  let some tbl := buildLjpegH (info.tables[tid]!) (info.tableCounts[tid]!) | none
  let some ent := entropyStream d info.entropyStart | none
  let total := w * h * comps
  let init : Array Nat × Array UInt8 × Nat :=
    (Array.replicate total 0, Array.replicate (total * 2) 0, 0)
  let res ← forIn (List.range total) init (ljpegStep w info tbl ent)
  let avail := ent.size * 8
  if res.2.2 > avail || avail - res.2.2 > 7 then none
  return res.2.1

/-- Decode one lossless-JPEG frame.  The stable runtime path is the
single-component DNG layout; `ljpegDecodeMulti`/`ljpegMultiScan` provide the
formally verified interleaved multi-component scan model. -/
def ljpegDecodeBytes (d : ByteArray) (w h comps : Nat) : Option (Array UInt8) :=
  if comps == 1 then ljpegDecodeSingle d w h comps
  else ljpegDecodeMulti d w h comps

end Dng