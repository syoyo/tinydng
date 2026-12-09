import Lake
open Lake DSL

package «tinydng-lean» where
  version := v!"0.1.0"

@[default_target]
lean_lib Dng where
  roots := #[`Dng]

lean_lib Diff where
  roots := #[`Diff.Main, `Diff.Ffi, `Diff.Corpus, `Diff.Fnv, `Diff.Mutate, `Diff.Fuzz]

@[default_target]
lean_exe dngdiff where
  root := `Diff.Main
  moreLinkArgs := #["-L", "ffi-build", "-ltdng_ffi", "-ltinydng_v3", "-pthread"]

@[default_target]
lean_exe dngunit where
  srcDir := "tests"
  root := `Unit

@[default_target]
lean_exe dngfuzz where
  root := `Diff.FuzzMain
  moreLinkArgs := #["-L", "ffi-build", "-ltdng_ffi", "-ltinydng_v3", "-pthread"]

@[default_target]
lean_exe dngencdiff where
  root := `Diff.EncMain
  moreLinkArgs := #["-L", "ffi-build", "-ltdng_ffi", "-ltinydng_v3", "-pthread"]
