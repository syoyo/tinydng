import Std

/-!
# Scalar FFI oracle to tinydng v3

`tdl_probe` opens and decodes one image with the real C11 loader and caches
its scalar result; the getters return that cache. The C ABI is deliberately
scalar-only so the harness does not depend on Lean object layout.
-/

namespace Diff

@[extern "tdl_probe"]
opaque cProbe (path : @& String) (imageIdx : UInt32) : UInt32

@[extern "tdl_open_status"] opaque cOpenStatus (token : UInt32) : UInt32
@[extern "tdl_decode_status"] opaque cDecodeStatus (token : UInt32) : UInt32
@[extern "tdl_hash"] opaque cHash (token : UInt32) : UInt64
@[extern "tdl_size"] opaque cSize (token : UInt32) : UInt64
@[extern "tdl_width"] opaque cWidth (token : UInt32) : UInt32
@[extern "tdl_height"] opaque cHeight (token : UInt32) : UInt32
@[extern "tdl_spp"] opaque cSpp (token : UInt32) : UInt32
@[extern "tdl_bps"] opaque cBps (token : UInt32) : UInt32
@[extern "tdl_image_count"] opaque cImageCount (token : UInt32) : UInt32

structure CResult where
  status : UInt32
  openStatus : UInt32
  decodeStatus : UInt32
  width : UInt32
  height : UInt32
  spp : UInt32
  bps : UInt32
  size : UInt64
  hash : UInt64
  imageCount : UInt32
  deriving Inhabited, Repr

def probe (path : String) (imageIdx : UInt32) : CResult :=
  let status := cProbe path imageIdx
  { status := status,
    openStatus := cOpenStatus status,
    decodeStatus := cDecodeStatus status,
    width := cWidth status,
    height := cHeight status,
    spp := cSpp status,
    bps := cBps status,
    size := cSize status,
    hash := cHash status,
    imageCount := cImageCount status }

def statusName : UInt32 → String
  | 0 => "OK"
  | 1 => "INVALID_ARG"
  | 2 => "PARSE"
  | 3 => "UNSUPPORTED"
  | 4 => "IO"
  | 5 => "OOM"
  | 6 => "BOUNDS"
  | 7 => "DECODE"
  | 8 => "INTERNAL"
  | n => s!"status {n}"

end Diff