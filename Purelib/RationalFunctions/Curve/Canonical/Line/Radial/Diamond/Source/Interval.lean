module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
import Purelib.RationalFunctions.Curve.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Plane.Quadrant
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Ascending.Rational.Basic
import Purelib.Polynomial.Ascending.Rational.Reciprocal
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-!
# Admitted intervals of the same original diamond source

Actual oriented endpoints in an original unit side retain its same supplied
curve and preparation. Genuine geometric bounds construct the rational
program, sharing the original source's floor, ceiling, reciprocal and block.
Neither an endpoint source reading nor a scanner or period equality is input.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {parameter : Rational}

/-- Affine interpolation retains the same original closed unit bounds, including reversed or equal endpoints. -/
private theorem unit_affine (first last time : Rational) (initial : 0 ≤ first ∧ first ≤ 1)
    (terminal : 0 ≤ last ∧ last ≤ 1) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ first + (last - first) * time ∧ first + (last - first) * time ≤ 1 := by
  have original := Purelib.Geometry.Rational.Box.coordinate_between initial terminal inside
  have argument : first + time * (last - first) = first + (last - first) * time := by ring1
  rewrite [argument] at original
  exact original

/-- Construct the same original side's true rational coefficient on its actual oriented subinterval. -/
def intervalExpression (_source : Source parameter) (index : Quadrant) (first last : Rational) : RationalPolynomial :=
  turningExpression ⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩
    ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩ parameter first last

/-- The same opaque expression retains the literal original affine-side coefficient procedure. -/
private theorem intervalExpression_readback (source : Source parameter) (index : Quadrant) (first last : Rational) :
    intervalExpression source index first last =
      turningExpression ⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩
        ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩ parameter first last := rfl

/-- Read the original oriented side coefficient without constructing a curve or derivative bank again. -/
theorem intervalExpression_eq (source : Source parameter) (index : Quadrant) (first last : Rational) :
    intervalExpression source index first last =
      turningExpression ⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩
        ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩ parameter first last :=
  intervalExpression_readback source index first last

/-- Every original consecutive axis pair has its true unit oriented determinant. -/
private theorem axis_determinant (index : Quadrant) :
    (Quadrant.axis index).x * (Quadrant.axis (Quadrant.next index)).y -
      (Quadrant.axis index).y * (Quadrant.axis (Quadrant.next index)).x = 1 := by
  have positions : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases positions index with rfl | rfl | rfl | rfl <;> decide

variable (source : Source parameter) (index : Quadrant) (first last : Rational)
  (initial : 0 ≤ first ∧ first ≤ 1) (terminal : 0 ≤ last ∧ last ≤ 1)
  (prepared : Prepared (source.curves index) first last)
  (expression : RationalPolynomial) (expression_original : expression = source.intervalExpression index first last)

include initial terminal prepared expression_original

/-- Genuine original side geometry gives the retained interval its same source floor and ceiling.

The original endpoint width determines the actual numerator bound. No
orientation or nonzero width is assumed, so equal and descending endpoints
are included without changing the supplied preparation or derivative cache.
-/
theorem intervalBounds :
    RefinementProgram.RationalBounds expression source.floor source.ceiling ((last - first) ^ 2) := by
  have uniform (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      source.floor ≤ (prepared.position parameter (first + (last - first) * time)).norm ∧
        (prepared.position parameter (first + (last - first) * time)).norm ≤ source.ceiling := by
    have actual := side_norm_bounds parameter source.positive index _
      (unit_affine first last time initial terminal ⟨lower, upper⟩).1
      (unit_affine first last time initial terminal ⟨lower, upper⟩).2
    dsimp only [Prepared.position]
    rewrite [source.curves_eq index, source.floor_eq, source.ceiling_eq]
    exact actual
  have bounds := turningExpression_bounds (source.curves index)
    ⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩
    ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩
    (source.curves_eq index) prepared parameter expression
    (expression_original.trans (intervalExpression_eq source index first last))
    source.floor source.ceiling source.floor_pos uniform
  rewrite [axis_determinant, Purelib.Data.Rat.Fraction.Field.mul_one_direct] at bounds
  exact bounds

/-- The genuine supplied tangent identifies the expression with the same original normalized turning coefficient. -/
theorem intervalCoefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    expression.eval ⟨time, 0⟩ = prepared.turningCoefficient parameter time := by
  have bounds := intervalBounds source index first last initial terminal prepared expression expression_original
  exact turningExpression_coefficient (source.curves index)
    ⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩
    ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩
    (source.curves_eq index) prepared parameter expression
    (expression_original.trans (intervalExpression_eq source index first last)) time
    (source.floor_pos.trans_le ((bounds.2.2 time lower upper).1.trans_eq
      (turningExpression_norm (source.curves index)
        ⟨(Quadrant.axis index).x, (Quadrant.axis index).y⟩
        ⟨(Quadrant.axis (Quadrant.next index)).x, (Quadrant.axis (Quadrant.next index)).y⟩
        (source.curves_eq index) prepared parameter expression
        (expression_original.trans (intervalExpression_eq source index first last)) time))).ne'

/-- Adopt actual original interval tables while sharing this same source's reciprocal and contraction block. -/
def intervalProgramOfCaches (scaledNumerator residual : CoefficientPolynomial)
    (scaled_original : scaledNumerator = Basic.scale source.reciprocal expression.numerator)
    (residual_original : residual = Reciprocal.residual expression.denominator source.reciprocal) :
    RefinementProgram :=
  RefinementProgram.ofRationalCaches expression source.floor source.ceiling ((last - first) ^ 2) source.reciprocal
    (intervalBounds source index first last initial terminal prepared expression expression_original)
    source.reciprocal_eq scaledNumerator residual scaled_original residual_original source.block source.block_eq

/-- Compute each interval numerator/residual table once from its supplied expression and same original source. -/
def intervalProgram : RefinementProgram :=
  let scaledNumerator := Basic.scale source.reciprocal expression.numerator
  let residual := Reciprocal.residual expression.denominator source.reciprocal
  intervalProgramOfCaches source index first last initial terminal prepared expression expression_original
    scaledNumerator residual rfl rfl

/-- The same adopted numerator and residual give a genuine admission for the supplied original preparation. -/
theorem intervalProgramOfCaches_admitted (scaledNumerator residual : CoefficientPolynomial)
    (scaled_original : scaledNumerator = Basic.scale source.reciprocal expression.numerator)
    (residual_original : residual = Reciprocal.residual expression.denominator source.reciprocal) :
    (intervalProgramOfCaches source index first last initial terminal prepared expression expression_original
      scaledNumerator residual scaled_original residual_original).Admits (prepared.turningCoefficient parameter) := by
  dsimp only [intervalProgramOfCaches]
  apply (RefinementProgram.ofRationalCaches_admits expression source.floor source.ceiling ((last - first) ^ 2)
    source.reciprocal (intervalBounds source index first last initial terminal prepared expression expression_original)
    source.reciprocal_eq scaledNumerator residual scaled_original residual_original source.block source.block_eq).congr
  exact intervalCoefficient source index first last initial terminal prepared expression expression_original

/-- The cache adopter retains the true interval width and same original floor in its geometric error scale. -/
theorem intervalProgramOfCaches_errorScale (scaledNumerator residual : CoefficientPolynomial)
    (scaled_original : scaledNumerator = Basic.scale source.reciprocal expression.numerator)
    (residual_original : residual = Reciprocal.residual expression.denominator source.reciprocal) :
    (intervalProgramOfCaches source index first last initial terminal prepared expression expression_original
      scaledNumerator residual scaled_original residual_original).errorScale =
        4 * ((last - first) ^ 2 * (source.floor⁻¹) ^ 2) :=
  RefinementProgram.ofRationalCaches_errorScale expression source.floor source.ceiling ((last - first) ^ 2)
    source.reciprocal (intervalBounds source index first last initial terminal prepared expression expression_original)
    source.reciprocal_eq scaledNumerator residual scaled_original residual_original source.block source.block_eq

/-- The actual computed interval program genuinely admits the same supplied curve and derivative bank's coefficient. -/
theorem interval_admitted :
    (intervalProgram source index first last initial terminal prepared expression expression_original).Admits
      (prepared.turningCoefficient parameter) :=
  intervalProgramOfCaches_admitted source index first last initial terminal prepared expression expression_original
    (Basic.scale source.reciprocal expression.numerator)
    (Reciprocal.residual expression.denominator source.reciprocal) rfl rfl

/-- The computing constructor has the same true source-derived geometric scale as its cache-adopting branch. -/
theorem intervalProgram_errorScale :
    (intervalProgram source index first last initial terminal prepared expression expression_original).errorScale =
      4 * ((last - first) ^ 2 * (source.floor⁻¹) ^ 2) :=
  intervalProgramOfCaches_errorScale source index first last initial terminal prepared expression expression_original
    (Basic.scale source.reciprocal expression.numerator)
    (Reciprocal.residual expression.denominator source.reciprocal) rfl rfl

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
