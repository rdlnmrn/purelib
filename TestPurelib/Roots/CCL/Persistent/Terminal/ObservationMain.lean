module

import TestPurelib.Integration.Algebraic.SquareFactor.PreparationObservation

/-- Execute terminal refinement and replay controls from the original preparation fixture. -/
public def main : IO Unit :=
  TestPurelib.Integration.Algebraic.SquareFactor.PreparationObservation.runTerminal
