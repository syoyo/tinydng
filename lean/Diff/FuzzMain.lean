import Diff.Fuzz

/-- Root entry point for the `dngfuzz` executable. -/
def main (args : List String) : IO UInt32 :=
  Diff.main args
