module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Anchored
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Bounds
public import Purelib.RationalFunctions.Curve.Logarithm
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

/-!
# Actual physical cells of original circle logarithm windows

The original restoring window has one actual rational matrix expression.
Its formal derivative, denominator, complete physical coverage and full
logarithmic admission retain the original circle, source program and chart
owners. No source integral, scanner count or endpoint reading is assumed.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm (Parameterization Admission)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Construct the actual matrix expression for one original restoring window, including zero relative span. -/
def sourceMap (anchor stop : Rational) : RationalPolynomial :=
  Homography.Parameter.expression (⟨stop, anchor, -(anchor * stop), 1⟩ : Matrix2 Rational)

/-- The actual source map retains both original affine coefficient tables literally. -/
theorem sourceMap_tables (anchor stop : Rational) :
    (sourceMap anchor stop).numerator = ⟨[anchor, stop]⟩ ∧
      (sourceMap anchor stop).denominator = ⟨[1, -(anchor * stop)]⟩ := ⟨rfl, rfl⟩

/-- The actual source map retains the same original restoring denominator domain. -/
theorem sourceMap_defined (change : RationalPolynomial) (anchor stop time : Rational)
    (same : change = sourceMap anchor stop) (guard : 1 - anchor * (stop * time) ≠ 0) :
    change.Defined (Cast.Path.ofCoordinate time) := by
  rewrite [same, sourceMap]
  apply (Homography.Parameter.expression_defined _ time).mpr
  change -(anchor * stop) * time + 1 ≠ 0
  exact (show -(anchor * stop) * time + 1 = 1 - anchor * (stop * time) by ring1).symm ▸ guard

/-- The actual source matrix reads the original restoring window value on its unchanged denominator domain. -/
theorem sourceMap_value (change : RationalPolynomial) (anchor stop time : Rational)
    (same : change = sourceMap anchor stop) (guard : 1 - anchor * (stop * time) ≠ 0) :
    change.eval (Cast.Path.ofCoordinate time) = (⟨Parameter.windowValue anchor stop time, 0⟩ : Canonical) := by
  let matrix : Matrix2 Rational := ⟨stop, anchor, -(anchor * stop), 1⟩
  have denominator : Homography.Parameter.denominator matrix time = 1 - anchor * (stop * time) := by
    dsimp only [matrix, Homography.Parameter.denominator]
    ring1
  have numerator : Homography.Parameter.numerator matrix time = anchor + stop * time := by
    dsimp only [matrix, Homography.Parameter.numerator]
    ring1
  rewrite [same]
  exact (Homography.Parameter.expression_value matrix time (denominator.symm ▸ guard)).trans (by
    rewrite [Homography.Parameter.value, numerator, denominator]
    rfl)

/-- The same actual source matrix formal derivative reads the original window tangent.

The determinant and original affine denominator supply the quotient rule.
This is an exact coefficient derivative calculation, independent of the
pointwise restoring-value equation.
-/
theorem sourceMap_tangent (change : RationalPolynomial) (anchor stop time : Rational)
    (same : change = sourceMap anchor stop) (guard : 1 - anchor * (stop * time) ≠ 0) :
    change.derivativeEval (Cast.Path.ofCoordinate time) =
      (⟨Parameter.windowTangent anchor stop time, 0⟩ : Canonical) := by
  let matrix : Matrix2 Rational := ⟨stop, anchor, -(anchor * stop), 1⟩
  have denominator : Homography.Parameter.denominator matrix time = 1 - anchor * (stop * time) := by
    dsimp only [matrix, Homography.Parameter.denominator]
    ring1
  have determinant : matrix.determinant = (1 + anchor ^ 2) * stop := by
    dsimp only [matrix, Matrix2.determinant]
    ring1
  rewrite [same]
  exact (Homography.Parameter.expression_derivative matrix time (denominator.symm ▸ guard)).trans (by
    rewrite [Homography.Parameter.derivative, determinant, denominator]
    apply Basic.ext
    · change ((1 + anchor ^ 2) * stop) / _ = Parameter.windowTangent anchor stop time
      dsimp only [Parameter.windowTangent]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    · rfl)

/-- A genuine bounded original restoring window supplies complete physical parameterization, including zero span.

The constructive preimage is the same original relative parameter divided
by its actual relative endpoint. The zero case instead retains parameter
zero. Original endpoint order, range, denominator and formal orientation
are all proved on this actual source map.
-/
theorem sourceMap_parameterization (change : RationalPolynomial) (anchor stop : Rational)
    (same : change = sourceMap anchor stop)
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3) :
    Parameterization change anchor ((anchor + stop) / (1 - anchor * stop)) := by
  let matrix : Matrix2 Rational := ⟨stop, anchor, -(anchor * stop), 1⟩
  have construction : change = Homography.Parameter.expression matrix := same
  have nonnegative : 0 ≤ matrix.determinant := by
    have original : matrix.determinant = (1 + anchor ^ 2) * stop := by
      dsimp only [matrix, Matrix2.determinant]
      ring1
    rewrite [original]
    exact Arithmetic.mul_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct anchor)).le stopLower
  have initialPositive : 0 < Homography.Parameter.denominator matrix 0 := by
    have original : Homography.Parameter.denominator matrix 0 = 1 := by
      dsimp only [matrix, Homography.Parameter.denominator]
      ring1
    rewrite [original]
    decide
  have terminalPositive : 0 < Homography.Parameter.denominator matrix 1 := by
    have original : Homography.Parameter.denominator matrix 1 = 1 - anchor * stop := by
      dsimp only [matrix, Homography.Parameter.denominator]
      ring1
    rewrite [original]
    exact Parameter.restore_denominator_pos anchorLower anchorUpper stopUpper
  have initial : Homography.Parameter.value matrix 0 = anchor := by
    have numerator : Homography.Parameter.numerator matrix 0 = anchor := by
      dsimp only [matrix, Homography.Parameter.numerator]
      ring1
    have denominator : Homography.Parameter.denominator matrix 0 = 1 := by
      dsimp only [matrix, Homography.Parameter.denominator]
      ring1
    rewrite [Homography.Parameter.value, numerator, denominator]
    exact (Fraction.Field.mul_one_direct _).symm.trans
      (Fraction.Field.div_mul_cancel_of_ne anchor 1 (by decide))
  have terminal : Homography.Parameter.value matrix 1 = (anchor + stop) / (1 - anchor * stop) := by
    apply congrArg₂ (fun numerator denominator : Rational => numerator / denominator)
    · dsimp only [matrix, Homography.Parameter.numerator]
      ring1
    · dsimp only [matrix, Homography.Parameter.denominator]
      ring1
  have actual := Parameterization.ofHomography change matrix construction nonnegative initialPositive terminalPositive
  rewrite [initial, terminal] at actual
  exact actual

/-- The restoring map pulls the full original circle logarithmic differential back to its source coefficient.

Both the map value and its formal Jacobian are those of the actual original
matrix expression. Orthogonality and the circle kernel identify its real
and imaginary coordinates before any source admission or integral is used.
-/
theorem sourceMap_coefficient (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (anchor stop : Rational)
    (change : RationalPolynomial) (same : change = sourceMap anchor stop)
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (differential.tangent (change.eval (Cast.Path.ofCoordinate time)).re /
      (circle base).point (change.eval (Cast.Path.ofCoordinate time)).re) *
        change.derivativeEval (Cast.Path.ofCoordinate time) =
          (⟨0, stop * restoredTurning base differential anchor (time * stop)⟩ : Canonical) := by
  have guard : 1 - anchor * (stop * time) ≠ 0 :=
    ((show (0 : Rational) < 1 / 2 by decide).trans_le
      (Parameter.restore_unit_denominator anchorLower anchorUpper stopLower stopUpper lower upper)).ne'
  have originalGuard : 1 - anchor * (time * stop) ≠ 0 :=
    (show 1 - anchor * (time * stop) = 1 - anchor * (stop * time) by ring1).symm ▸ guard
  rewrite [sourceMap_value change anchor stop time same guard]
  have scalar := congrArg Basic.re
    (Parameter.window_kernel anchorLower anchorUpper stopLower stopUpper lower upper)
  rewrite [kernel_eval, kernel_eval] at scalar
  change stop * (2 / (1 + (time * stop) ^ 2)) =
    (2 / (1 + Parameter.windowValue anchor stop time ^ 2)) * Parameter.windowTangent anchor stop time - 0 * 0
      at scalar
  have angular : stop * (2 / (1 + (time * stop) ^ 2)) =
      (2 / (1 + Parameter.windowValue anchor stop time ^ 2)) * Parameter.windowTangent anchor stop time :=
    scalar.trans (by ring1)
  have coefficient :
      (differential.tangent (Parameter.windowValue anchor stop time) /
        (circle base).point (Parameter.windowValue anchor stop time)) *
          change.derivativeEval (Cast.Path.ofCoordinate time) =
            (⟨0, stop * restoredTurning base differential anchor (time * stop)⟩ : Canonical) := by
    rewrite [sourceMap_tangent change anchor stop time same guard,
      logarithmic_derivative base baseNonzero differential _,
      restored_eta base baseNonzero differential anchor (time * stop) originalGuard, kernel_eval]
    apply Basic.ext
    · change 0 * _ - _ * 0 = (0 : Rational)
      ring1
    · change 0 * 0 + _ * _ = stop * (2 / (1 + (time * stop) ^ 2))
      exact (show 0 * 0 + (2 / (1 + Parameter.windowValue anchor stop time ^ 2)) *
        Parameter.windowTangent anchor stop time =
          (2 / (1 + Parameter.windowValue anchor stop time ^ 2)) *
            Parameter.windowTangent anchor stop time by ring1).trans angular.symm
  exact coefficient

/-- Original restoring admissions certify the same program's full logarithmic coefficient on its actual physical map.

The supplied circle differential, program, map and source allowances remain
unchanged. The map's genuine value and formal Jacobian derive its full
Gaussian logarithmic pullback. Neither an angular admission, endpoint
integral nor scanner correction is an input.
-/
theorem sourceMap_admission (base : Canonical) (baseNonzero : base ≠ 0)
    (differential : RationalCurve.Differential (circle base)) (program : RefinementProgram)
    (anchor stop : Rational) (admitted : RestoredAdmission differential program anchor stop)
    (change : RationalPolynomial) (same : change = sourceMap anchor stop)
    (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (stopLower : 0 ≤ stop) (stopUpper : stop ≤ 1 / 3) : Admission differential program change := by
  intro stage time lower upper
  have guard : 1 - anchor * (stop * time) ≠ 0 :=
    ((show (0 : Rational) < 1 / 2 by decide).trans_le
      (Parameter.restore_unit_denominator anchorLower anchorUpper stopLower stopUpper lower upper)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rewrite [sourceMap_value change anchor stop time same guard]
    exact circle_denominator_ne base _
  · rewrite [sourceMap_value change anchor stop time same guard]
    exact point_nonzero base baseNonzero _
  · intro cell member
    rewrite [sourceMap_coefficient base baseNonzero differential anchor stop change same
      anchorLower anchorUpper stopLower stopUpper time lower upper]
    exact (admitted stage time lower upper).2 cell member

end Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm
