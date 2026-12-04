module

import TestPurelib.RootIsolation.SquareRoot.Newton.Observation
import TestPurelib.Integration.Algebraic.SquareFactor.CoefficientObservation
import TestPurelib.RootIsolation.CCL.Persistent.Terminal.Observation
import TestPurelib.Integration.Replay.Expansion
import TestPurelib.RootIsolation.SquareRoot.Newton.Search.Expansion
import TestPurelib.Integration.Algebraic.SquareFactor.OwnedCellObservation
import TestPurelib.Integration.Algebraic.SquareFactor.PreparationObservation
import TestPurelib.Integration.Algebraic.SquareFactor.ProgramObservation
import TestPurelib.Integration.Algebraic.SquareFactor.PathExpansion
import TestPurelib.Computation.Query.CheckedExpansion

/-! # Executed domain observer coverage regressions -/

open TestPurelib.Integration.Algebraic

/-- Run the actual root-checking and integrand callback boundaries. -/
private def runAll : IO Unit := do
  TestPurelib.RootIsolation.SquareRoot.Newton.Observation.run
  SquareFactor.CoefficientObservation.run
  TestPurelib.RootIsolation.CCL.Persistent.Terminal.Observation.run
  TestPurelib.Integration.Replay.Expansion.run
  TestPurelib.RootIsolation.SquareRoot.Newton.Search.Expansion.run
  SquareFactor.OwnedCellObservation.run
  SquareFactor.PreparationObservation.run
  SquareFactor.ProgramObservation.run
  SquareFactor.PathExpansion.run
  TestPurelib.Computation.Query.CheckedExpansion.run

/-- Run all observer controls, or one actual square-factor consumer group. -/
public def main (arguments : List String) : IO Unit :=
  match arguments with
  | [] => runAll
  | ["owned-cells"] => SquareFactor.OwnedCellObservation.run
  | ["preparation"] => SquareFactor.PreparationObservation.run
  | ["layers"] => SquareFactor.ProgramObservation.run
  | ["path-expansion"] => SquareFactor.PathExpansion.run
  | ["checked-composition"] => TestPurelib.Computation.Query.CheckedExpansion.run
  | _ => throw (IO.userError "usage: observer_coverage_regression \
      [owned-cells|preparation|layers|path-expansion|checked-composition]")
