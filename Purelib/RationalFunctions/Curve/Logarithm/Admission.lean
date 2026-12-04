module

public import Purelib.RationalFunctions.Curve.Logarithm.Reversal
import Purelib.RationalFunctions.Curve.Logarithm
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Ascending.Gaussian.Evaluation

/-!
# Original logarithm cell admissions on their retained maps

Actual singleton model evidence adopts the original whole-cell logarithmic
admission without changing its program, physical curve, rational map or
Jacobian. Forward and retained reversed occurrences use the same operation.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

namespace Admission

/-- Genuine original singleton cells adopt their same physical logarithmic differential and actual map Jacobian. -/
theorem admits {curve : RationalCurve} {differential : Differential curve}
    {program : RefinementProgram} {map : RationalPolynomial} (admission : Admission differential program map)
    (singletons : ∀ stage, ∃ cell, (program.model stage).cells = [cell]) :
    program.Admits (fun time =>
      (differential.tangent (map.eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        curve.point (map.eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
          map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time)) :=
  RefinementProgram.Admits.ofCells program _ singletons
    (fun stage time lower upper => (admission stage time lower upper).2.2)

end Admission

namespace Cell

/-- The actual forward source cell supplies its program admission without rebuilding its primitive edge. -/
theorem admits {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
    (cell : Cell differential source target)
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model]) :
    (primitive cell).program.Admits (fun time =>
      (differential.tangent ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        curve.point ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
          (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)) :=
  (admission cell).admits singletons

namespace Oriented

/-- Each selected original signed occurrence adopts the same retained source model and physical map Jacobian. -/
theorem admits {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}
    (cell : Oriented differential source target)
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model]) :
    (primitive cell).program.Admits (fun time =>
      (differential.tangent ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        curve.point ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
          (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)) :=
  (admission cell).admits singletons

end Oriented

end Cell

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
