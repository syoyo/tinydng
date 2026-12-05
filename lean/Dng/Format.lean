import Dng.Basic

/-!
# DNG/TIFF document model

The model deliberately mirrors the public `tinydng_*` structs field by field.
Metadata arrays keep the fixed capacities used by the C library (4 black/white
levels, 3x3 matrices, 64 tone-curve samples, 8 noise-profile samples) so that
trace comparison is a straight structural comparison rather than a heuristic.
-/

namespace Dng

/-! ## Fixed-size helper -/

def pad (a : Array α) (n : Nat) (d : α) : Array α :=
  a.extract 0 n ++ Array.replicate (n - min n a.size) d

/-! ## EXIF -/

structure Exif where
  make : Option ByteArray := none
  model : Option ByteArray := none
  software : Option ByteArray := none
  datetime : Option ByteArray := none
  imageDescription : Option ByteArray := none
  orientation : UInt16 := 0
  shutterSpeed : Option (Int32 × Int32) := none
  apertureValue : Option (Int32 × Int32) := none
  exposureTime : Option (Int32 × Int32) := none
  iso : Option UInt32 := none
  deriving Repr, Inhabited

/-! ## CFA -/

inductive CfaLayout where
  | unknown
  | bayer
  | xtrans
  deriving DecidableEq, Repr

structure Cfa where
  patternDim : Array UInt16 := #[0, 0]
  pattern : Array UInt8 := Array.replicate 16 0
  patternSize : UInt8 := 0
  planeColor : Array UInt8 := Array.replicate 4 0
  planeColorCount : UInt8 := 0
  layout : CfaLayout := .unknown
  present : Bool := false
  deriving Repr, Inhabited

/-! ## Gain maps, opcodes, warp/vignette -/

structure Gainmap where
  list : UInt32 := 0
  top : UInt32 := 0
  left : UInt32 := 0
  bottom : UInt32 := 0
  right : UInt32 := 0
  plane : UInt32 := 0
  planes : UInt32 := 0
  rowPitch : UInt32 := 0
  colPitch : UInt32 := 0
  mapPointsV : UInt32 := 0
  mapPointsH : UInt32 := 0
  mapPlanes : UInt32 := 0
  mapSpacingV : Float := 0
  mapSpacingH : Float := 0
  mapOriginV : Float := 0
  mapOriginH : Float := 0
  pixels : ByteArray := .empty
  pixelCount : Nat := 0
  deriving Repr, Inhabited

structure Opcode where
  list : UInt32 := 0
  id : UInt32 := 0
  version : UInt32 := 0
  flags : UInt32 := 0
  params : ByteArray := .empty
  deriving Repr, Inhabited

structure Warp where
  list : UInt32 := 0
  planeCount : UInt32 := 0
  coeff : Array Float := Array.replicate 24 0
  center : Array Float := Array.replicate 2 0
  deriving Repr, Inhabited

structure Vignette where
  list : UInt32 := 0
  k : Array Float := Array.replicate 5 0
  center : Array Float := Array.replicate 2 0
  deriving Repr, Inhabited

/-! ## Raw / DNG metadata -/

structure RawInfo where
  blackLevel : Array Int32 := Array.replicate 4 0
  blackLevelPresent : Bool := false
  whiteLevel : Array Int32 := Array.replicate 4 0
  whiteLevelPresent : Bool := false
  colorMatrix1 : Array Float := Array.replicate 9 0
  colorMatrix2 : Array Float := Array.replicate 9 0
  forwardMatrix1 : Array Float := Array.replicate 9 0
  forwardMatrix2 : Array Float := Array.replicate 9 0
  cameraCalibration1 : Array Float := Array.replicate 9 0
  cameraCalibration2 : Array Float := Array.replicate 9 0
  colorMatrixPresent : Bool := false
  cameraCalibrationPresent : Bool := false
  analogBalance : Array Float := Array.replicate 3 0
  hasAnalogBalance : Bool := false
  asShotNeutral : Array Float := Array.replicate 3 0
  hasAsShotNeutral : Bool := false
  calibrationIlluminant1 : UInt16 := 0
  calibrationIlluminant2 : UInt16 := 0
  dngVersion : Array UInt8 := #[0, 0, 0, 0]
  hasDngVersion : Bool := false
  activeArea : Array UInt32 := Array.replicate 4 0
  hasActiveArea : Bool := false
  defaultBlackRender : UInt16 := 0
  hasDefaultBlackRender : Bool := false
  profileName : Option ByteArray := none
  profileToneCurve : Array Float := Array.replicate 64 0
  profileToneCurveCount : UInt16 := 0
  noiseProfile : Array Float := Array.replicate 8 0
  noiseProfileCount : UInt16 := 0
  cr2Slices : Array UInt16 := #[0, 0, 0]
  hasCr2Slices : Bool := false
  semanticName : Option ByteArray := none
  profileEmbedPolicy : Option Int8 := none
  linearizationTable : Array UInt16 := #[]
  gainmaps : Array Gainmap := #[]
  opcodes : Array Opcode := #[]
  warps : Array Warp := #[]
  vignettes : Array Vignette := #[]
  deriving Repr, Inhabited

/-! ## Segments -/

inductive SegmentKind where
  | strip
  | tile
  deriving DecidableEq, Repr

structure Segment where
  offset : UInt64 := 0
  byteCount : UInt64 := 0
  index : UInt32 := 0
  x : UInt32 := 0
  y : UInt32 := 0
  w : UInt32 := 0
  h : UInt32 := 0
  plane : UInt16 := 0
  kind : SegmentKind := .strip
  deriving Repr, Inhabited

/-! ## Image info -/

structure ImageInfo where
  width : UInt32 := 0
  height : UInt32 := 0
  samplesPerPixel : UInt16 := 1
  bitsPerSample : UInt16 := 1
  bitsPerSampleDecoded : UInt16 := 0
  compression : UInt16 := 1
  sampleFormat : UInt16 := 1
  planarConfiguration : UInt16 := 1
  predictor : UInt16 := 1
  rowsPerStrip : UInt32 := 0
  tileWidth : UInt32 := 0
  tileLength : UInt32 := 0
  jpegByteCount : UInt64 := 0
  segments : Array Segment := #[]
  exif : Exif := {}
  cfa : Cfa := {}
  raw : RawInfo := {}
  customFields : Array (UInt16 × UInt16 × UInt32 × ByteArray) := #[]
  deriving Repr, Inhabited

structure Document where
  data : ByteArray := .empty
  bigEndian : Bool := false
  bigtiff : Bool := false
  images : Array ImageInfo := #[]
  exif : Exif := {}
  deriving Repr, Inhabited

end Dng
