import Std

namespace Diff

/-- FNV-1a-64 over a byte array, matching td_fnv1a in ffi/tdl.c. -/
def fnv1a (data : ByteArray) : UInt64 :=
  data.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 1469598103934665603

end Diff