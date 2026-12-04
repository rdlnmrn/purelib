module
import TestPurelib.Data.Nat.Decimal
import TestPurelib.Data.String.Parsing
import Purelib.System.IO

/-- Run native decimal-rendering and parser comparisons on the retained fixed inputs. -/
public unsafe def main : IO Unit := do
  TestPurelib.Data.Nat.Decimal.check
  TestPurelib.Data.String.Parsing.check
  Purelib.System.IO.println "decimal rendering: original edge cases and all-input byte readbacks checked"
