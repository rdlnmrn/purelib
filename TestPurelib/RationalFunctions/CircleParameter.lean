module

import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond.Homography
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond.Program
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Original fractional quarter-circle parameter regressions

Three source intervals restore the original quarter's parameters from zero
to one. Each map retains its actual rational expression, point relation,
Jacobian and kernel pullback. Inverse witnesses cover the original intervals;
the source denominator domain remains an explicit condition.
-/

namespace TestPurelib.RationalFunctions.CircleParameter

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.Geometry.Plane (Quadrant)

/-- The images of `-1` and `1` under `(t + 1)/(2t)` span the quarter diamond across a pole at zero. -/
example :
    let matrix : Purelib.LinearAlgebra.Coordinates2.Matrix Rational := ⟨1, 1, 2, 0⟩
    (Parameter.Diamond.value 0 - Parameter.Diamond.value 1) ^ 2 ≤
      64 * Purelib.Geometry.Projective.Chordal.Transport.transportCoefficient
        (matrix.map Gaussian.RationalEmbedding.realPoint) * ((-1 : Rational) - 1) ^ 2 := by
  let matrix : Purelib.LinearAlgebra.Coordinates2.Matrix Rational := ⟨1, 1, 2, 0⟩
  have first : Purelib.Geometry.Projective.Homography.Parameter.value matrix (-1) = 0 := by decide +kernel
  have last : Purelib.Geometry.Projective.Homography.Parameter.value matrix 1 = 1 := by decide +kernel
  have bound := Parameter.Diamond.homography_displacement_bound_of_defined matrix (-1) 1
    (by decide +kernel) (by decide +kernel) (by rw [first]; decide +kernel) (by rw [last]; decide +kernel)
  rw [first, last] at bound
  exact bound

/-- The first actual restoring expression connects the original zero and one-third cuts. -/
theorem first_endpoints :
    (Parameter.restore 0).eval (Gaussian.Cast.Path.ofCoordinate 0) = coordinate 0 ∧
    (Parameter.restore 0).eval (Gaussian.Cast.Path.ofCoordinate (1 / 3)) = coordinate (1 / 3) := by
  constructor
  · rw [Parameter.restore_eval 0 0 (by decide)]
    decide
  · rw [Parameter.restore_eval 0 (1 / 3) (by decide)]
    decide

/-- The second original expression restores a new relative cap to the actual two-thirds cut. -/
theorem middle_endpoints :
    (Parameter.restore (1 / 3)).eval (Gaussian.Cast.Path.ofCoordinate 0) = coordinate (1 / 3) ∧
    (Parameter.restore (1 / 3)).eval (Gaussian.Cast.Path.ofCoordinate (3 / 11)) = coordinate (2 / 3) := by
  constructor
  · rw [Parameter.restore_eval (1 / 3) 0 (by decide)]
    decide
  · rw [Parameter.restore_eval (1 / 3) (3 / 11) (by decide)]
    decide

/-- The last original expression restores its one-fifth cap to the actual terminal axis parameter one. -/
theorem last_endpoints :
    (Parameter.restore (2 / 3)).eval (Gaussian.Cast.Path.ofCoordinate 0) = coordinate (2 / 3) ∧
    (Parameter.restore (2 / 3)).eval (Gaussian.Cast.Path.ofCoordinate (1 / 5)) = coordinate 1 := by
  constructor
  · rw [Parameter.restore_eval (2 / 3) 0 (by decide)]
    decide
  · rw [Parameter.restore_eval (2 / 3) (1 / 5) (by decide)]
    decide

/-- The original whole source intervals retain actual restoring denominator domains at every point. -/
theorem original_domains (time : Rational) (upper : time ≤ 1 / 3) :
    (Parameter.restore 0).Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
    (Parameter.restore (1 / 3)).Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
    (Parameter.restore (2 / 3)).Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Parameter.restore_defined
    exact (Parameter.restore_denominator_pos (by decide) (by decide) upper).ne'

/-- Every original middle-interval parameter has its relative preimage within the actual three-elevenths cap. -/
theorem middle_coverage (time : Rational) (lower : 1 / 3 ≤ time) (upper : time ≤ 2 / 3) :
    ∃ source : Rational, 0 ≤ source ∧ source ≤ 3 / 11 ∧
      (Parameter.restore (1 / 3)).Defined (Gaussian.Cast.Path.ofCoordinate source) ∧
      (Parameter.restore (1 / 3)).eval (Gaussian.Cast.Path.ofCoordinate source) =
        Gaussian.Cast.Path.ofCoordinate time := by
  have coverage := Parameter.restore_covers (by decide : (0 : Rational) ≤ 1 / 3) lower upper
  have cap : ((2 / 3 : Rational) - 1 / 3) / (1 + (1 / 3) * (2 / 3)) = 3 / 11 := by decide
  rw [cap] at coverage
  exact coverage

/-- The final source interval covers every original parameter up to the retained terminal axis. -/
theorem last_coverage (time : Rational) (lower : 2 / 3 ≤ time) (upper : time ≤ 1) :
    ∃ source : Rational, 0 ≤ source ∧ source ≤ 1 / 5 ∧
      (Parameter.restore (2 / 3)).Defined (Gaussian.Cast.Path.ofCoordinate source) ∧
      (Parameter.restore (2 / 3)).eval (Gaussian.Cast.Path.ofCoordinate source) =
        Gaussian.Cast.Path.ofCoordinate time := by
  have coverage := Parameter.restore_covers (by decide : (0 : Rational) ≤ 2 / 3) lower upper
  have cap : ((1 : Rational) - 2 / 3) / (1 + (2 / 3) * 1) = 1 / 5 := by decide
  rw [cap] at coverage
  exact coverage

/-- Actual original restoring and relative expressions recover every retained source parameter. -/
theorem original_inverse (time : Rational) (upper : time ≤ 1 / 3) :
    (RationalPolynomial.compose (Parameter.relative (1 / 3)) (Parameter.restore (1 / 3))).eval
      (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate time :=
  Parameter.relative_restore _ _
    (Parameter.restore_denominator_pos (by decide) (by decide) upper).ne'

/-- Reanchoring the same supplied circle base preserves its actual original point throughout the source interval. -/
theorem original_points (base : Canonical) (time : Rational) (upper : time ≤ 1 / 3) :
    (circle base).point (((1 / 3) + time) / (1 - (1 / 3) * time)) =
      (circle base).point (1 / 3) * (circle 1).point time :=
  Parameter.point_restore_base base _ _
    (Parameter.restore_denominator_pos (by decide) (by decide) upper).ne'

/-- The actual quotient-rule derivative retains its nontrivial original starting Jacobian. -/
theorem original_jacobian :
    (Parameter.restore (1 / 3)).derivativeEval (Gaussian.Cast.Path.ofCoordinate 0) = coordinate (10 / 9) := by
  rw [Parameter.restore_derivative _ _ (by decide)]
  decide

/-- The actual original kernel pullback includes the fractional map's checked Jacobian. -/
theorem original_kernel (time : Rational) (upper : time ≤ 1 / 3) :
    (RationalPolynomial.pullback kernel (Parameter.restore (1 / 3))).eval
      (Gaussian.Cast.Path.ofCoordinate time) = kernel.eval (Gaussian.Cast.Path.ofCoordinate time) :=
  Parameter.restore_pullback _ _
    (Parameter.restore_denominator_pos (by decide) (by decide) upper).ne'

/-- The pole of another actual restoring map is excluded rather than declared globally defined. -/
theorem actual_pole_excluded : ¬ (Parameter.restore 1).Defined (Gaussian.Cast.Path.ofCoordinate 1) := by
  intro defined
  apply defined
  rw [Parameter.restore_denominator]
  decide

/-- The actual three circle cuts map to the retained rational diamond cuts, including both endpoints. -/
theorem diamond_cuts :
    Parameter.Diamond.value 0 = 0 ∧ Parameter.Diamond.value (1 / 3) = 3 / 7 ∧
      Parameter.Diamond.value (2 / 3) = 12 / 17 ∧ Parameter.Diamond.value 1 = 1 := by decide

/-- The actual retained parameter table and quotient-rule derivative read the same nontrivial original cut. -/
theorem diamond_readback :
    Parameter.Diamond.parameter.eval (Gaussian.Cast.Path.ofCoordinate (1 / 3)) = coordinate (3 / 7) ∧
      Parameter.Diamond.parameter.derivativeEval (Gaussian.Cast.Path.ofCoordinate (1 / 3)) = coordinate (45 / 49) := by
  constructor
  · rewrite [Parameter.Diamond.eval _ (by decide)]
    decide
  · rewrite [Parameter.Diamond.derivative _ (by decide)]
    apply congrArg coordinate
    have denominator : Parameter.Diamond.denominator (1 / 3) = 14 / 9 := by decide
    have timeSquare : ((1 / 3 : Rational) ^ 2) = 1 / 9 := by decide
    have numerator : (2 : Rational) * (1 + 1 / 9) = 20 / 9 := by decide
    have denominatorSquare : ((14 / 9 : Rational) ^ 2) = 196 / 81 := by
      change ((((14 : Nat) : Rational) / ((9 : Nat) : Rational)) ^ 2) =
        ((196 : Nat) : Rational) / ((81 : Nat) : Rational)
      rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 14, Rat.Fraction.Cast.natCast_eq_fromInt 9,
        Rat.Fraction.Cast.natCast_eq_fromInt 196, Rat.Fraction.Cast.natCast_eq_fromInt 81]
      decide
    dsimp only [Parameter.Diamond.tangent]
    rewrite [denominator, timeSquare, numerator, denominatorSquare]
    change (((20 : Nat) : Rational) / ((9 : Nat) : Rational)) /
      (((196 : Nat) : Rational) / ((81 : Nat) : Rational)) =
        ((45 : Nat) : Rational) / ((49 : Nat) : Rational)
    rewrite [Rat.Fraction.Cast.natCast_eq_fromInt 20, Rat.Fraction.Cast.natCast_eq_fromInt 9,
      Rat.Fraction.Cast.natCast_eq_fromInt 196, Rat.Fraction.Cast.natCast_eq_fromInt 81,
      Rat.Fraction.Cast.natCast_eq_fromInt 45, Rat.Fraction.Cast.natCast_eq_fromInt 49]
    decide

/-- The same whole circle quarter retains its actual parameter domain, squared tangent bound and turning kernel. -/
theorem diamond_whole_cell (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Parameter.Diamond.parameter.Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
      Parameter.Diamond.tangent time ^ 2 ≤ 16 ∧
      (1 / ((1 - Parameter.Diamond.value time) ^ 2 + Parameter.Diamond.value time ^ 2)) *
        Parameter.Diamond.tangent time = 2 / (1 + time ^ 2) := by
  exact ⟨Parameter.Diamond.unit_defined lower upper, Parameter.Diamond.tangent_bound lower upper,
    Parameter.Diamond.kernel time
      ((show (0 : Rational) < 1 by decide).trans_le (Parameter.Diamond.denominator_bounds lower upper).1).ne'⟩

/-- Adopt the same original canonical kernel program shared by the independent source clients. -/
private def kernelProgram := Circle.Source.program

/-- The same retained original kernel program admits its genuine whole-unit coefficient. -/
private theorem kernelProgram_admitted :
    kernelProgram.Admits (fun time => kernel.eval (Gaussian.Cast.Path.ofCoordinate time)) := Circle.Source.admitted

/-- Every supplied original parameter-one side compares with the same independently constructed kernel program. -/
example (source : Source 1) (side : Quadrant) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (((source.programs side).model stage).integralSample -
      (kernelProgram.model stage).integralSample) ≤
        quarterRadius
          (4 * (16 * (source.programs side).errorScale + kernelProgram.errorScale)) stage :=
  Parameter.Diamond.source_sample_le source side kernelProgram kernelProgram_admitted stage

/-- Retain the actual independently admitted kernel program's output controller once. -/
private def kernelOutput : CoherentNamed := kernelProgram.output

/-- Request a finite comparison using the supplied actual source output and the same retained kernel controller.

The original source observation is supplied by its producer, not rebuilt by
this client. The output comparison retains both original starting indices
and the genuine positive tolerance in its finite request.
-/
private def requestedKernelComparison (source : Source 1) (side : Quadrant)
    (sourceOutput : CoherentNamed) (original : sourceOutput = (source.programs side).output)
    (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :=
  (Parameter.Diamond.source_output_equivalent source side kernelProgram kernelProgram_admitted
    sourceOutput kernelOutput original rfl).compare sourceStart targetStart tolerance positive

/-- Both original lower index bounds survive the actual finite comparison request. -/
example (source : Source 1) (side : Quadrant)
    (sourceOutput : CoherentNamed) (original : sourceOutput = (source.programs side).output)
    (sourceStart targetStart : Nat) (tolerance : Rational) (positive : 0 < tolerance) :
    sourceStart ≤ (requestedKernelComparison source side sourceOutput original
      sourceStart targetStart tolerance positive).leftIndex ∧
    targetStart ≤ (requestedKernelComparison source side sourceOutput original
      sourceStart targetStart tolerance positive).rightIndex :=
  ⟨(requestedKernelComparison source side sourceOutput original sourceStart targetStart tolerance positive).left_ge,
    (requestedKernelComparison source side sourceOutput original sourceStart targetStart tolerance positive).right_ge⟩

end TestPurelib.RationalFunctions.CircleParameter
