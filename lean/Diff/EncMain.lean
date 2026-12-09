import Dng
import Dng.Encode.Tiff
import Diff.Ffi
import Diff.Fnv

/-!
# dngencdiff: Lean writer -> {C, Lean} readers

Generates pseudo-random 16-bit mono images (noise, extremes, small values,
smooth ramps) over several sizes and all Annex-H selectors, writes them with
the Lean TIFF/LJPEG writer (`Dng.tiffWriteMono16`), and checks that both the
C library (via the FFI oracle) and the Lean model decode every file back to
the original samples (FNV-1a-64 of the little-endian sample bytes).
-/

open Dng Diff

def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def main (args : List String) : IO UInt32 := do
  let dir := args.headD ".lake/encdiff"
  IO.FS.createDirAll dir
  let mut seed := 2026
  let mut n := 0
  let mut bad := 0
  for (w, h) in [(1, 1), (2, 3), (16, 16), (37, 21), (5, 64), (130, 3)] do
    for comp in [1, 7] do
      for pred in (if comp == 7 then [1, 2, 3, 4, 5, 6, 7] else [1]) do
        for mode in [0, 1, 2, 3] do
          let mut smp : Array Nat := #[]
          for i in [0:w * h] do
            seed := lcg seed
            let v := match mode with
              | 0 => seed % 65536
              | 1 => (seed % 3) * 32767 + (seed / 3 % 2)
              | 2 => seed % 16
              | _ => (i * 257 + (i / w) * 4099) % 65536
            smp := smp.push v
          let bytes := tiffWriteMono16 w h comp pred smp
          let path := s!"{dir}/enc_{w}x{h}_c{comp}_p{pred}_m{mode}.tif"
          IO.FS.writeBinFile path bytes
          let want := fnv1a ⟨le16Bytes smp⟩
          n := n + 1
          let c := probe path 0
          let cOk := c.status == 0 && c.hash == want
          let leanOk := match parseDocument bytes with
            | .ok doc => match decodeImage doc doc.images[0]! with
              | .ok out => fnv1a ⟨out⟩ == want
              | .error _ => false
            | .error _ => false
          if !cOk || !leanOk then
            bad := bad + 1
            IO.eprintln s!"[encdiff] {path}: c={if cOk then "ok" else s!"FAIL(status {c.status})"} lean={if leanOk then "ok" else "FAIL"}"
  IO.println s!"dngencdiff: {n} files, {n - bad} round-tripped through C and Lean"
  return (if bad == 0 then 0 else 1)
