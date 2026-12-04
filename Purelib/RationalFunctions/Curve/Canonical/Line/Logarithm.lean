module

public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add

public import Purelib.RationalFunctions.Curve.Logarithm.Reversal
public import Purelib.RationalFunctions.Curve.Canonical.Line
public import Purelib.Integration.Program.Gaussian.Rational
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Partition.Interval
import Purelib.Integration.Partition.Affine
import Purelib.Data.List.Path
import Purelib.Data.Rat.Dyadic.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
public import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Polynomial.Dense.Basic
import Purelib.RationalFunctions.Ascending.Rational.Bounds.Coordinates
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Cast.Real
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Dyadic.Name
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Rat.Logarithm.Reduction
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent
import Purelib.Approximation.Gaussian.Name.DyadicScaling
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence

/-!
# Actual positive-line logarithm source cells

The physical parameter map is the actual inverse Cayley map based at the
original positive real source. Its coefficient derivative, complete range
and constructive inverse are checked against the same original horizontal
line, providing physical source-cell certificates for finite logarithm words.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Evaluation (scalarEval)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Riemann.Periods
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Partition (Interval)
open Purelib.Data.Rat.Dyadic
open Purelib.Data.Gaussian.Norm.Sum
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Algebra.FiniteSum.Rational

/-- The original rational physical parameter map for a reduced real source cell. -/
@[expose] def parameterMap (anchor stop : Rational) : RationalPolynomial :=
  ⟨Basic.linear anchor (anchor * stop), Basic.linear 1 (-stop)⟩

/-- The stored linear table evaluates to its same scalar affine formula. -/
private theorem linear_eval (origin slope time : Rational) :
    GaussianEvaluation.eval (Basic.linear origin slope) (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (origin + slope * time) := by
  change GaussianEvaluation.eval _ (ComplexLog.scalar time) = _
  rw [GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change origin + time * (slope + time * 0) = origin + slope * time
    ring1
  · rfl

/-- The retained physical denominator is exactly one minus reduced endpoint times the source parameter. -/
theorem denominator (anchor stop time : Rational) :
    GaussianEvaluation.eval (parameterMap anchor stop).denominator (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (1 - stop * time) := by
  rw [parameterMap, linear_eval]
  apply congrArg coordinate
  ring1

/-- The same retained map is defined whenever its actual affine denominator is nonzero. -/
theorem defined (anchor stop time : Rational) (nonzero : 1 - stop * time ≠ 0) :
    (parameterMap anchor stop).Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  dsimp only [RationalPolynomial.Defined]
  rw [denominator]
  intro zero
  exact nonzero (congrArg Gaussian.Basic.re zero)

/-- The original map reads its exact inverse Cayley fractional expression. -/
theorem eval (anchor stop time : Rational) (nonzero : 1 - stop * time ≠ 0) :
    (parameterMap anchor stop).eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate ((anchor + anchor * stop * time) / (1 - stop * time)) := by
  dsimp only [RationalPolynomial.eval, parameterMap]
  rw [linear_eval, linear_eval]
  have denominator_eq : (1 : Rational) + (-stop) * time = 1 - stop * time := by ring1
  rw [denominator_eq]
  exact (coordinate_div _ _ nonzero).symm

/-- Read the actual original coefficient derivative of the inverse Cayley parameter map. -/
theorem derivative (anchor stop time : Rational) (nonzero : 1 - stop * time ≠ 0) :
    (parameterMap anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate ((2 * anchor * stop) / (1 - stop * time) ^ 2) := by
  have numeratorDerivative : Derivative.derivative (parameterMap anchor stop).numerator =
      Basic.constant (anchor * stop) := by
    change (⟨[(1 : Rational) * (anchor * stop)]⟩ : Basic.CoefficientPolynomial) = ⟨[anchor * stop]⟩
    rw [Rat.Fraction.Field.one_mul]
  have denominatorDerivative : Derivative.derivative (parameterMap anchor stop).denominator =
      Basic.constant (-stop) := by
    change (⟨[(1 : Rational) * (-stop)]⟩ : Basic.CoefficientPolynomial) = ⟨[-stop]⟩
    rw [Rat.Fraction.Field.one_mul]
  have constant (value : Rational) :
      GaussianEvaluation.eval (Basic.constant value) (Gaussian.Cast.Path.ofCoordinate time) = coordinate value := by
    change Gaussian.Scale.scale value 1 + _ * 0 = _
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    exact (Gaussian.Scale.coordinate_scale_one value).symm
  dsimp only [RationalPolynomial.derivativeEval]
  rw [numeratorDerivative, denominatorDerivative]
  change (GaussianEvaluation.eval (Basic.constant (anchor * stop)) _ *
    GaussianEvaluation.eval (Basic.linear 1 (-stop)) _ -
    GaussianEvaluation.eval (Basic.linear anchor (anchor * stop)) _ *
      GaussianEvaluation.eval (Basic.constant (-stop)) _) / _ = _
  have subtract (first second : Rational) : coordinate first - coordinate second = coordinate (first - second) :=
    (Gaussian.Cast.ofCoordinate_sub first second).symm
  rw [constant, constant, linear_eval, linear_eval, denominator, ← coordinate_mul, ← coordinate_mul,
    subtract, ← coordinate_mul]
  have denominator_eq : (1 : Rational) + (-stop) * time = 1 - stop * time := by ring1
  rw [denominator_eq]
  have numerator_eq : anchor * stop * (1 - stop * time) -
      (anchor + (anchor * stop) * time) * (-stop) = 2 * anchor * stop := by ring1
  rw [numerator_eq, ← pow_two]
  exact (coordinate_div _ _ (by rw [pow_two]; exact Rat.Fraction.Field.mul_ne_zero_direct nonzero nonzero)).symm

/-- The actual source denominator is positive on the complete original unit cell. -/
theorem denominator_positive {stop time : Rational} (stopNonnegative : 0 ≤ stop) (stopSmall : stop < 1)
    (_lower : 0 ≤ time) (upper : time ≤ 1) : 0 < 1 - stop * time := by
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct upper stopNonnegative
  rw [Rat.Fraction.Field.mul_one_direct] at bound
  exact Arithmetic.sub_pos_direct (bound.trans_lt stopSmall)

/-- The original inverse Cayley map covers the same ordered positive physical interval constructively. -/
theorem parameterization (anchor stop target : Rational) (anchorPositive : 0 < anchor)
    (stopPositive : 0 < stop) (stopSmall : stop < 1) (ordered : anchor ≤ target)
    (endpoint : target * (1 - stop) = anchor + anchor * stop) :
    RationalCurve.Logarithm.Parameterization (parameterMap anchor stop) anchor target := by
  have nonnegative := stopPositive.le
  have denominatorPositive {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 < 1 - stop * time := denominator_positive nonnegative stopSmall lower upper
  have relation : stop * (target + anchor) = target - anchor := by
    calc
      _ = target - (target * (1 - stop) - anchor * stop) := by ring1
      _ = target - anchor := by rw [endpoint]; ring1
  refine ⟨ordered, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro time lower upper
    exact defined anchor stop time (denominatorPositive lower upper).ne'
  · intro time lower upper
    rw [eval anchor stop time (denominatorPositive lower upper).ne']
    rfl
  · rw [eval anchor stop 0 (by rw [Rat.Fraction.Field.mul_zero_direct]; decide)]
    apply congrArg coordinate
    have zero : anchor * stop * 0 = (0 : Rational) := Rat.Fraction.Field.mul_zero_direct _
    rw [zero, Rat.Fraction.Field.mul_zero_direct]
    change (anchor + 0) / (1 - 0) = anchor
    have numerator : anchor + 0 = anchor := by ring1
    have denominator : (1 : Rational) - 0 = 1 := by decide
    rw [numerator, denominator, Rat.Fraction.Field.div_eq_mul_inv_direct,
      show (1 : Rational)⁻¹ = 1 by decide, Rat.Fraction.Field.mul_one_direct]
  · rw [eval anchor stop 1 (by rw [Rat.Fraction.Field.mul_one_direct]; exact (Arithmetic.sub_pos_direct stopSmall).ne')]
    apply congrArg coordinate
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (Arithmetic.sub_pos_direct stopSmall).ne'
    rw [Rat.Fraction.Field.mul_one_direct, Rat.Fraction.Field.mul_one_direct,
      Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct stopSmall).ne']
    exact endpoint.symm
  · intro time lower upper
    rw [eval anchor stop time (denominatorPositive lower upper).ne']
    constructor
    · apply (Field.le_div_iff_pos (denominatorPositive lower upper)).mpr
      apply Arithmetic.le_of_sub_nonneg_direct
      have product := Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct anchorPositive.le nonnegative) lower
      have twice := Arithmetic.add_le_add_direct product product
      exact twice.trans_eq (by ring1)
    · apply (Field.div_le_iff_pos (denominatorPositive lower upper)).mpr
      apply Arithmetic.le_of_sub_nonneg_direct
      have product := Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct upper)
        (Arithmetic.sub_nonneg_direct ordered)
      have difference : target * (1 - stop * time) - (anchor + anchor * stop * time) =
          (1 - time) * (target - anchor) := by
        calc
          _ = (target - anchor) - time * (stop * (target + anchor)) := by ring1
          _ = _ := by rw [relation]; ring1
      exact difference.symm ▸ product
  · intro time lower upper
    have timePositive := anchorPositive.trans_le lower
    have sumPositive := Arithmetic.add_pos_of_pos_of_nonneg_direct timePositive anchorPositive.le
    have divisorPositive := Arithmetic.mul_pos_direct stopPositive sumPositive
    let parameter := (time - anchor) / (stop * (time + anchor))
    have parameterLower : 0 ≤ parameter :=
      Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct lower) divisorPositive.le
    have parameterUpper : parameter ≤ 1 := by
      apply (Field.div_le_iff_pos divisorPositive).mpr
      rw [Rat.Fraction.Field.one_mul]
      have physicalBound := Arithmetic.mul_le_mul_of_nonneg_left_direct upper
        (Arithmetic.sub_pos_direct stopSmall).le
      apply Arithmetic.le_of_sub_nonneg_direct
      have translated := Arithmetic.sub_nonneg_direct physicalBound
      have difference : stop * (time + anchor) - (time - anchor) =
          (1 - stop) * target - (1 - stop) * time := by
        calc
          _ = (stop * (target + anchor)) - (target - anchor) +
            ((1 - stop) * target - (1 - stop) * time) := by ring1
          _ = _ := by rw [relation]; ring1
      exact difference.symm ▸ translated
    refine ⟨parameter, parameterLower, parameterUpper, ?_⟩
    rw [eval anchor stop parameter (denominatorPositive parameterLower parameterUpper).ne']
    apply congrArg coordinate
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (denominatorPositive parameterLower parameterUpper).ne'
    rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (denominatorPositive parameterLower parameterUpper).ne']
    have normalized : parameter * (stop * (time + anchor)) = time - anchor :=
      Rat.Fraction.Field.div_mul_cancel_of_ne _ _ divisorPositive.ne'
    calc
      _ = anchor + parameter * (stop * (time + anchor)) - time * stop * parameter := by ring1
      _ = _ := by rw [normalized]; ring1

  · intro time lower upper
    rw [derivative anchor stop time (denominatorPositive lower upper).ne']
    change 0 ≤ (2 * anchor * stop) / (1 - stop * time) ^ 2
    exact Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide) anchorPositive.le) stopPositive.le)
      (Arithmetic.sq_nonneg_direct _)

/-- The actual retained horizontal-line quotient tangent is one at every original parameter. -/
theorem tangent (differential : Differential (imaginaryLine 0)) (time : Rational) :
    differential.tangent time = 1 := by
  have numerator : differential.numeratorDerivative = Polynomial.Dense.Basic.DensePolynomial.constant 1 := by
    rw [differential.numeratorDerivative_eq]
    decide
  have denominator : differential.denominatorDerivative =
      (⟨[]⟩ : Polynomial.Dense.Basic.DensePolynomial Canonical) := by
    rw [differential.denominatorDerivative_eq]
    decide
  have identity := differential.tangent_mul_denominator time (imaginaryLine_denominator_ne 0 time)
  rw [imaginaryLine_denominatorAt, numerator, denominator,
    Polynomial.Dense.Basic.DensePolynomial.eval_constant,
    Gaussian.Basic.mul_one] at identity
  change differential.tangent time = 1 - (imaginaryLine 0).point time * 0 at identity
  rw [Gaussian.Basic.mul_zero, Gaussian.Basic.sub_zero] at identity
  exact identity

/-- The actual affine reduced source coordinate reads the same real scalar multiple. -/
private theorem reduced_coordinate (stop time : Rational) :
    Affine.line 0 (coordinate stop) time = coordinate (stop * time) := by
  apply Gaussian.Basic.ext <;>
    simp only [Affine.line, coordinate, Gaussian.Cast.Path.ofCoordinate,
      Gaussian.Basic.add_re, Gaussian.Basic.add_im,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1

/-- A real reduced coordinate preserves the original one-minus expression. -/
private theorem one_sub_coordinate (value : Rational) :
    (1 : Canonical) - coordinate value = coordinate (1 - value) := by
  apply Gaussian.Basic.ext
  · rfl
  · change (0 : Rational) - 0 = 0
    decide

/-- A real reduced coordinate preserves the original one-plus expression. -/
private theorem one_add_coordinate (value : Rational) :
    (1 : Canonical) + coordinate value = coordinate (1 + value) := by
  apply Gaussian.Basic.ext
  · rfl
  · change (0 : Rational) + 0 = 0
    decide

/-- The actual inverse Cayley physical line cell has the checked original point and tangent pullback.

The same retained rational map supplies its quotient-rule derivative. The
cleared point and tangent identities derive the full dz/z source kernel,
including its real component, using the supplied original derivative cache.
-/
theorem pullback (differential : Differential (imaginaryLine 0))
    (source : RationalCurve.Logarithm.BranchAt (imaginaryLine 0)) (stop target : Rational)
    (positive : 0 < source.1) (stopNonnegative : 0 ≤ stop) (stopSmall : stop < 1)
    (bound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    (parameterization : RationalCurve.Logarithm.Parameterization (parameterMap source.1 stop) source.1 target) :
    RationalCurve.Logarithm.Pullback differential source (coordinate stop) (parameterMap source.1 stop) := by
  have denominatorPositive {time : Rational} (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 < 1 - stop * time := denominator_positive stopNonnegative stopSmall lower upper
  apply RationalCurve.Logarithm.Pullback.ofCleared differential source (coordinate stop) (parameterMap source.1 stop)
  · rw [imaginaryLine_point]
    intro zero
    exact positive.ne' (congrArg Gaussian.Basic.re zero)
  · exact bound
  · intro parameter _ _
    exact imaginaryLine_denominator_ne 0 _
  · intro parameter lower upper
    have range := parameterization.range parameter lower upper
    have mappedPositive := positive.trans_le range.1
    rw [imaginaryLine_point]
    intro zero
    exact mappedPositive.ne' (congrArg Gaussian.Basic.re zero)
  · intro parameter lower upper
    rw [imaginaryLine_point, imaginaryLine_point, reduced_coordinate,
      eval source.1 stop parameter (denominatorPositive lower upper).ne', one_sub_coordinate, one_add_coordinate]
    change coordinate ((source.1 + source.1 * stop * parameter) / (1 - stop * parameter)) *
      coordinate (1 - stop * parameter) = coordinate source.1 * coordinate (1 + stop * parameter)
    rw [← coordinate_mul, ← coordinate_mul]
    apply congrArg coordinate
    rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (denominatorPositive lower upper).ne']
    ring1
  · intro parameter lower upper
    rw [tangent, Gaussian.Basic.one_mul, derivative source.1 stop parameter (denominatorPositive lower upper).ne',
      reduced_coordinate, one_sub_coordinate]
    have two : (2 : Canonical) = coordinate 2 := by decide
    rw [two, imaginaryLine_point]
    change coordinate (2 * source.1 * stop / (1 - stop * parameter) ^ 2) *
      (coordinate (1 - stop * parameter)) ^ 2 = coordinate 2 * coordinate source.1 * coordinate stop
    have square : (coordinate (1 - stop * parameter)) ^ 2 = coordinate ((1 - stop * parameter) ^ 2) := by
      rw [pow_two, ← coordinate_mul]
      exact congrArg coordinate (pow_two _).symm
    rw [square, ← coordinate_mul, ← coordinate_mul, ← coordinate_mul]
    apply congrArg coordinate
    have squareNonzero : (1 - stop * parameter) ^ 2 ≠ 0 := by
      rw [pow_two]
      exact Rat.Fraction.Field.mul_ne_zero_direct
        (denominatorPositive lower upper).ne' (denominatorPositive lower upper).ne'
    exact Rat.Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero

/-- The retained map and formal derivative give the logarithmic coefficient under true scalar positivity. -/
private theorem parameterMap_logarithmic_positive (anchor stop : Rational)
    (bound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (denominatorPositive : 0 < 1 - stop * time)
    (numeratorPositive : 0 < anchor + anchor * stop * time) :
    (parameterMap anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) /
        (parameterMap anchor stop).eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate stop * (2 / (1 - (Affine.line 0 (coordinate stop) time) ^ 2)) := by
  let q := Affine.line 0 (coordinate stop) time
  let z := (parameterMap anchor stop).eval (Gaussian.Cast.Path.ofCoordinate time)
  let velocity := (parameterMap anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)
  have guard := Affine.normSq_line_le
    (start := (0 : Canonical)) (finish := coordinate stop) (by decide) bound lower upper
  rewrite [Gaussian.Basic.sub_zero] at guard
  have unitNonzero : 1 - q ≠ 0 :=
    Geometry.Projective.Homography.Cayley.Bounds.one_sub_ne_zero guard
  have kernelNonzero : 1 - q ^ 2 ≠ 0 :=
    Approximation.Gaussian.Logarithm.Local.Primitive.Stage.differential_denominator guard
  have pointNonzero : z ≠ 0 := by
    have positive := Field.div_pos_direct numeratorPositive denominatorPositive
    intro zero
    have actual := eval anchor stop time denominatorPositive.ne'
    change z = _ at actual
    rewrite [zero] at actual
    exact positive.ne' (congrArg Gaussian.Basic.re actual).symm
  have reconstructed : z * (1 - q) = coordinate anchor * (1 + q) := by
    dsimp only [z, q]
    rewrite [reduced_coordinate, eval anchor stop time denominatorPositive.ne',
      one_sub_coordinate, one_add_coordinate, ← coordinate_mul, ← coordinate_mul]
    apply congrArg coordinate
    rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne']
    ring1
  have tangent : velocity * (1 - q) ^ 2 = 2 * coordinate anchor * coordinate stop := by
    change (parameterMap anchor stop).derivativeEval _ *
      (1 - Affine.line 0 (coordinate stop) time) ^ 2 = _
    rewrite [derivative anchor stop time denominatorPositive.ne', reduced_coordinate, one_sub_coordinate]
    have two : (2 : Canonical) = coordinate 2 := by decide
    have square : (coordinate (1 - stop * time)) ^ 2 = coordinate ((1 - stop * time) ^ 2) := by
      rewrite [pow_two, ← coordinate_mul]
      exact congrArg coordinate (pow_two _).symm
    rewrite [two, square, ← coordinate_mul, ← coordinate_mul, ← coordinate_mul]
    apply congrArg coordinate
    apply Rat.Fraction.Field.div_mul_cancel_of_ne
    rewrite [pow_two]
    exact Rat.Fraction.Field.mul_ne_zero_direct denominatorPositive.ne' denominatorPositive.ne'
  have cleared : velocity * (1 - q ^ 2) = 2 * coordinate stop * z := by
    apply Gaussian.Field.mul_right_cancel_of_ne unitNonzero
    calc
      _ = (velocity * (1 - q) ^ 2) * (1 + q) := by ring1
      _ = (2 * coordinate anchor * coordinate stop) * (1 + q) := by rewrite [tangent]; rfl
      _ = 2 * coordinate stop * (z * (1 - q)) := by rewrite [reconstructed]; ring1
      _ = _ := by ring1
  change velocity / z = coordinate stop * (2 / (1 - q ^ 2))
  apply Gaussian.Field.mul_right_cancel_of_ne pointNonzero
  apply Gaussian.Field.mul_right_cancel_of_ne kernelNonzero
  calc
    _ = velocity * (1 - q ^ 2) := by
      rewrite [Gaussian.Division.gaussian_div_mul_cancel _ _ pointNonzero]
      rfl
    _ = 2 * coordinate stop * z := cleared
    _ = coordinate stop * ((2 / (1 - q ^ 2)) * (1 - q ^ 2)) * z := by
      rewrite [Gaussian.Division.gaussian_div_mul_cancel _ _ kernelNonzero]
      ring1
    _ = _ := by ring1

/-- The original positive inverse Cayley map has the retained reduced logarithmic coefficient.

The same finite numerator, denominator and formal derivative tables supply
both sides. Positive physical scale cancels through the actual point and
Jacobian identities on the guarded whole cell; no branch chart or source
integral is an input.
-/
theorem parameterMap_logarithmic (anchor stop : Rational) (anchorPositive : 0 < anchor)
    (stopNonnegative : 0 ≤ stop) (stopSmall : stop < 1)
    (bound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (parameterMap anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) /
        (parameterMap anchor stop).eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate stop * (2 / (1 - (Affine.line 0 (coordinate stop) time) ^ 2)) := by
  apply parameterMap_logarithmic_positive anchor stop bound time lower upper
    (denominator_positive stopNonnegative stopSmall lower upper)
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct anchorPositive
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct anchorPositive.le stopNonnegative) lower)

/-- The actual whole reduced segment retains its scalar signed third bounds. -/
private theorem parameter_guard_bounds (stop : Rational)
    (bound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    -(1 / 3 : Rational) ≤ stop * time ∧ stop * time ≤ 1 / 3 := by
  have guard := Affine.normSq_line_le
    (start := (0 : Canonical)) (finish := coordinate stop) (by decide) bound lower upper
  rewrite [Gaussian.Basic.sub_zero, reduced_coordinate] at guard
  have squares : (stop * time) ^ 2 ≤ (1 / 3 : Rational) ^ 2 := by
    calc
      _ = Gaussian.Norm.Basic.normSq (coordinate (stop * time)) := by
        change (stop * time) ^ 2 = (stop * time) ^ 2 + (0 : Rational) ^ 2
        ring1
      _ ≤ 1 / 9 := guard
      _ = _ := by decide
  exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct (by decide : (0 : Rational) ≤ 1 / 3) squares,
    Arithmetic.le_of_sq_le_sq_direct (by decide : (0 : Rational) ≤ 1 / 3) squares⟩

/-- A guarded original inverse-Cayley map has its true whole-cell floor and positive reference range.

The same retained reduced endpoint bounds the complete affine parameter
segment. Its actual denominator has squared floor one quarter, and the
original map remains defined with real radius between one half and two.
-/
theorem parameterMap_bounds_of_guard (stop : Rational)
    (bound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 4 : Rational) ≤ (1 - stop * time) ^ 2 ∧
      (parameterMap 1 stop).Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
      (1 / 2 ≤ ((parameterMap 1 stop).eval (Gaussian.Cast.Path.ofCoordinate time)).re ∧
        ((parameterMap 1 stop).eval (Gaussian.Cast.Path.ofCoordinate time)).re ≤ 2) := by
  have signed := parameter_guard_bounds stop bound time lower upper
  have denominatorLower : (1 / 2 : Rational) ≤ 1 - stop * time := by
    exact (by decide : (1 / 2 : Rational) ≤ 1 - 1 / 3).trans
      (Arithmetic.sub_le_sub_left_direct signed.2 1)
  have positive : 0 < 1 - stop * time := (by decide : (0 : Rational) < 1 / 2).trans_le denominatorLower
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 2) denominatorLower 2
  have scalarLower : (1 / 2 : Rational) ≤ (1 + stop * time) / (1 - stop * time) := by
    apply (Field.le_div_iff_pos positive).mpr
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := (2 : Rational)) _ (by decide)
    have cancelled : (1 / 2 * (1 - stop * time)) * (2 : Rational) = 1 - stop * time := by
      calc
        _ = ((1 / 2 : Rational) * 2) * (1 - stop * time) := by ring1
        _ = _ := by rewrite [show (1 / 2 : Rational) * 2 = 1 by decide, Rat.Fraction.Field.one_mul]; rfl
    rewrite [cancelled]
    apply Arithmetic.le_of_sub_nonneg_direct
    have triple := Arithmetic.mul_le_mul_of_nonneg_left_direct signed.1 (by decide : (0 : Rational) ≤ 3)
    calc
      0 ≤ 3 * (stop * time) - 3 * -(1 / 3 : Rational) := Arithmetic.sub_nonneg_direct triple
      _ = (1 + stop * time) * 2 - (1 - stop * time) := by
        rewrite [show (3 : Rational) * -(1 / 3) = -1 by decide]
        ring1
  have scalarUpper : (1 + stop * time) / (1 - stop * time) ≤ (2 : Rational) := by
    apply (Field.div_le_iff_pos positive).mpr
    apply Arithmetic.le_of_sub_nonneg_direct
    calc
      0 ≤ (3 : Rational) * (1 / 3 - stop * time) :=
        Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sub_nonneg_direct signed.2)
      _ = 3 * (1 / 3 : Rational) - 3 * (stop * time) := by ring1
      _ = 1 - 3 * (stop * time) := by rewrite [show (3 : Rational) * (1 / 3) = 1 by decide]; rfl
      _ = 2 * (1 - stop * time) - (1 + stop * time) := by ring1
  have original := eval 1 stop time positive.ne'
  have reading : ((parameterMap 1 stop).eval (Gaussian.Cast.Path.ofCoordinate time)).re =
      (1 + stop * time) / (1 - stop * time) := by
    have actual := congrArg Gaussian.Basic.re original
    change _ = (1 + 1 * stop * time) / (1 - stop * time) at actual
    rewrite [Rat.Fraction.Field.one_mul] at actual
    exact actual
  exact ⟨(show (1 / 4 : Rational) = (1 / 2) ^ 2 by decide).trans_le squared,
    defined 1 stop time positive.ne', ⟨scalarLower.trans_eq reading.symm, reading.trans_le scalarUpper⟩⟩

/-- A signed guarded reduced endpoint gives the same original inverse-Cayley logarithmic coefficient.

The actual whole-cell square guard yields both positive affine factors.
It admits negative and stationary reduced endpoints while retaining the
original map, point, derivative and physical positive scale.
-/
theorem parameterMap_logarithmic_of_guard (anchor stop : Rational) (anchorPositive : 0 < anchor)
    (bound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (parameterMap anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) /
        (parameterMap anchor stop).eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate stop * (2 / (1 - (Affine.line 0 (coordinate stop) time) ^ 2)) := by
  have signed := parameter_guard_bounds stop bound time lower upper
  have left := signed.1
  have right := signed.2
  have denominatorPositive : 0 < 1 - stop * time :=
    Arithmetic.sub_pos_direct (right.trans_lt (by decide : (1 / 3 : Rational) < 1))
  have numeratorPositive : 0 < anchor + anchor * stop * time := by
    have positive : 0 < 1 + stop * time := by
      have shifted := Arithmetic.add_le_add_direct (Rat.Fraction.Order.Basic.le_refl (1 : Rational)) left
      exact (by decide : (0 : Rational) < 1 + -(1 / 3)).trans_le shifted
    have actual := Arithmetic.mul_pos_direct anchorPositive positive
    have factor : anchor * (1 + stop * time) = anchor + anchor * stop * time := by ring1
    exact factor ▸ actual
  exact parameterMap_logarithmic_positive anchor stop bound time lower upper
    denominatorPositive numeratorPositive

/-- The actual inverse Cayley physical map with its original unit parameter reversed. -/
@[expose] def parameterMapReverse (anchor stop : Rational) : RationalPolynomial :=
  ⟨Basic.linear (anchor + anchor * stop) (-(anchor * stop)), Basic.linear (1 - stop) stop⟩

/-- The genuine descending physical map retains the original complementary-point denominator. -/
theorem parameterMapReverse_denominator (anchor stop time : Rational) :
    GaussianEvaluation.eval (parameterMapReverse anchor stop).denominator (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (1 - stop * (1 - time)) := by
  rw [parameterMapReverse, linear_eval]
  apply congrArg coordinate
  ring1

/-- The descending map is defined wherever the original complementary-point denominator is nonzero. -/
theorem parameterMapReverse_defined (anchor stop time : Rational) (nonzero : 1 - stop * (1 - time) ≠ 0) :
    (parameterMapReverse anchor stop).Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  dsimp only [RationalPolynomial.Defined]
  rw [parameterMapReverse_denominator]
  intro zero
  exact nonzero (congrArg Gaussian.Basic.re zero)

/-- The actual descending coefficient tables evaluate at the original complementary physical parameter. -/
theorem parameterMapReverse_eval (anchor stop time : Rational) (nonzero : 1 - stop * (1 - time) ≠ 0) :
    (parameterMapReverse anchor stop).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (parameterMap anchor stop).eval (Gaussian.Cast.Path.ofCoordinate (1 - time)) := by
  rw [eval anchor stop (1 - time) nonzero]
  dsimp only [RationalPolynomial.eval, parameterMapReverse]
  rw [linear_eval, linear_eval]
  have numerator : anchor + anchor * stop + -(anchor * stop) * time = anchor + anchor * stop * (1 - time) := by
    ring1
  have denominator : (1 - stop) + stop * time = 1 - stop * (1 - time) := by ring1
  rw [numerator, denominator]
  exact (coordinate_div _ _ nonzero).symm

/-- The genuine quotient derivative of the descending physical map negates the original complementary derivative. -/
theorem parameterMapReverse_derivative (anchor stop time : Rational) (nonzero : 1 - stop * (1 - time) ≠ 0) :
    (parameterMapReverse anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      -(parameterMap anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate (1 - time)) := by
  have numeratorDerivative : Derivative.derivative (parameterMapReverse anchor stop).numerator =
      Basic.constant (-(anchor * stop)) := by
    change (⟨[(1 : Rational) * (-(anchor * stop))]⟩ : Basic.CoefficientPolynomial) = ⟨[-(anchor * stop)]⟩
    rw [Rat.Fraction.Field.one_mul]
  have denominatorDerivative : Derivative.derivative (parameterMapReverse anchor stop).denominator =
      Basic.constant stop := by
    change (⟨[(1 : Rational) * stop]⟩ : Basic.CoefficientPolynomial) = ⟨[stop]⟩
    rw [Rat.Fraction.Field.one_mul]
  have constant (value : Rational) :
      GaussianEvaluation.eval (Basic.constant value) (Gaussian.Cast.Path.ofCoordinate time) = coordinate value := by
    change Gaussian.Scale.scale value 1 + _ * 0 = _
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    exact (Gaussian.Scale.coordinate_scale_one value).symm
  have subtract (first second : Rational) : coordinate first - coordinate second = coordinate (first - second) :=
    (Gaussian.Cast.ofCoordinate_sub first second).symm
  rw [derivative anchor stop (1 - time) nonzero]
  dsimp only [RationalPolynomial.derivativeEval]
  rw [numeratorDerivative, denominatorDerivative]
  change (GaussianEvaluation.eval (Basic.constant (-(anchor * stop))) _ *
    GaussianEvaluation.eval (Basic.linear (1 - stop) stop) _ -
    GaussianEvaluation.eval (Basic.linear (anchor + anchor * stop) (-(anchor * stop))) _ *
      GaussianEvaluation.eval (Basic.constant stop) _) / _ = _
  rw [constant, constant, linear_eval, linear_eval, parameterMapReverse_denominator,
    ← coordinate_mul, ← coordinate_mul, subtract, ← coordinate_mul]
  have numerator : -(anchor * stop) * (1 - stop + stop * time) -
      (anchor + anchor * stop + -(anchor * stop) * time) * stop = -(2 * anchor * stop) := by ring1
  rw [numerator, ← pow_two]
  have squareNonzero : (1 - stop * (1 - time)) ^ 2 ≠ 0 := by
    rw [pow_two]
    exact Rat.Fraction.Field.mul_ne_zero_direct nonzero nonzero
  rw [← coordinate_div _ _ squareNonzero]
  have negative : -(2 * anchor * stop) / (1 - stop * (1 - time)) ^ 2 =
      -((2 * anchor * stop) / (1 - stop * (1 - time)) ^ 2) := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct, Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [negative]
  exact Gaussian.Cast.ofCoordinate_neg _

/-- Positive inverse Cayley line cells have a constructive full-cell genuine parameter reversal. -/
theorem parameterMapReverse_law (anchor stop : Rational) (stopNonnegative : 0 ≤ stop) (stopSmall : stop < 1) :
    RationalCurve.Logarithm.Parameterization.ReversalLaw
      (parameterMap anchor stop) (parameterMapReverse anchor stop) := by
  intro time lower upper
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (show (1 : Rational) - 0 = 1 by ring1)
  have nonzero := (denominator_positive stopNonnegative stopSmall complementLower complementUpper).ne'
  exact ⟨parameterMapReverse_defined anchor stop time nonzero, parameterMapReverse_eval anchor stop time nonzero,
    parameterMapReverse_derivative anchor stop time nonzero⟩

/-- The signed logarithmic coefficient along the same straight interval between two positive radii.

The numerator retains the actual endpoint displacement. The denominator
is the original physical affine radius, so descending and coincident
endpoints keep their genuine signed or stationary coefficients.
-/
@[expose] def intervalCoefficient (first last : Rational) : RationalPolynomial :=
  ⟨Basic.constant (last - first), Basic.linear first (last - first)⟩

/-- Genuine positive endpoints give whole-cell denominator and signed-numerator bounds.

The same finite minimum and maximum bound every original affine radius.
No endpoint order is imposed, and the squared numerator bound preserves
the actual signed displacement without a division by that displacement.
-/
theorem interval_bounds (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last) :
    RefinementProgram.RationalBounds (intervalCoefficient first last)
      (min first last) (max first last) ((last - first) ^ 2) := by
  refine ⟨Basic.lt_min firstPositive lastPositive, Arithmetic.sq_nonneg_direct _, ?_⟩
  intro time lower upper
  have radius := Box.coordinate_between
    ⟨Basic.min_le_left first last, Basic.le_max_left first last⟩
    ⟨Basic.min_le_right first last, Basic.le_max_right first last⟩ ⟨lower, upper⟩
  change min first last ≤ first + time * ((last - first) + time * 0) ∧
    first + time * ((last - first) + time * 0) ≤ max first last ∧
      ((last - first) + time * 0) ^ 2 ≤ (last - first) ^ 2
  have coefficient : (last - first) + time * 0 = last - first := by ring1
  rewrite [coefficient]
  exact ⟨radius.1, radius.2, Basic.le_refl _⟩

/-- The retained positive-interval quotient reads its actual signed physical radius coefficient. -/
theorem interval_reading (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (intervalCoefficient first last).eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate ((last - first) / (first + (last - first) * time)) := by
  have bounds := interval_bounds first last firstPositive lastPositive
  have nonzero := (bounds.1.trans_le (bounds.2.2 time lower upper).1).ne'
  change (intervalCoefficient first last).eval (⟨time, 0⟩ : Canonical) = _
  rewrite [(intervalCoefficient first last).eval_scalar time nonzero]
  change coordinate (((last - first) + time * 0) /
    (first + time * ((last - first) + time * 0))) = _
  have numerator : (last - first) + time * 0 = last - first := by ring1
  rewrite [numerator]
  apply congrArg coordinate
  exact congrArg (fun denominator : Rational => (last - first) / denominator) (by ring1)

/-- Swapping the same positive endpoints gives the negative original coefficient at the complementary parameter.

This is an identity of the retained rational expressions and their actual
whole-cell domains. It does not choose a reversed program or assume a
source-output cancellation.
-/
theorem interval_reversed (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (intervalCoefficient last first).eval (Gaussian.Cast.Path.ofCoordinate time) =
      -(intervalCoefficient first last).eval (Gaussian.Cast.Path.ofCoordinate (1 - time)) := by
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  rewrite [interval_reading last first lastPositive firstPositive time lower upper,
    interval_reading first last firstPositive lastPositive (1 - time) complementLower complementUpper]
  have denominator : first + (last - first) * (1 - time) = last + (first - last) * time := by ring1
  rewrite [denominator]
  apply Gaussian.Basic.ext
  · change (first - last) / (last + (first - last) * time) =
      -((last - first) / (last + (first - last) * time))
    change (first - last) * (last + (first - last) * time)⁻¹ =
      -((last - first) * (last + (first - last) * time)⁻¹)
    ring1
  · change (0 : Rational) = -0
    decide

/-- Construct the original finite rational source caches for arbitrary positive interval endpoints.

The upper-bound reciprocal, scaled numerator, residual and contraction
block are each computed once. The original cache-adopting program is
constructed once and retained by its exact original RationalSource view.
-/
def intervalSource (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last) :
    RefinementProgram.RationalSource (intervalCoefficient first last)
      (min first last) (max first last) ((last - first) ^ 2)
        (interval_bounds first last firstPositive lastPositive) :=
  let expression := intervalCoefficient first last
  let bounds := interval_bounds first last firstPositive lastPositive
  let reciprocal := (max first last)⁻¹
  let scaledNumerator := Basic.scale reciprocal expression.numerator
  let residual := Reciprocal.residual expression.denominator reciprocal
  let block := Contraction.block (min first last) (max first last)
  let program := RefinementProgram.ofRationalCaches expression (min first last) (max first last)
    ((last - first) ^ 2) reciprocal bounds rfl scaledNumerator residual rfl rfl block rfl
  RefinementProgram.RationalSource.ofCaches expression (min first last) (max first last)
    ((last - first) ^ 2) bounds reciprocal rfl scaledNumerator residual rfl rfl block rfl program rfl

/-- The constructed source keeps the original rational program for the same signed interval coefficient. -/
theorem intervalSource_original (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last) :
    (intervalSource first last firstPositive lastPositive).program =
      RefinementProgram.ofRational (intervalCoefficient first last) (min first last) (max first last)
        ((last - first) ^ 2) (interval_bounds first last firstPositive lastPositive) := by
  let actual := intervalSource first last firstPositive lastPositive
  exact actual.program_original.trans
    (RefinementProgram.ofRationalCaches_eq _ _ _ _ _ _ actual.reciprocal_original
      _ _ actual.scaledNumerator_original actual.residual_original _ actual.block_original)

/-- The same retained source program admits the signed radius derivative divided by the physical radius. -/
theorem intervalSource_admitted (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last) :
    (intervalSource first last firstPositive lastPositive).program.Admits
      (fun time => coordinate ((last - first) / (first + (last - first) * time))) := by
  apply (intervalSource first last firstPositive lastPositive).admitted.congr
  intro time lower upper
  exact interval_reading first last firstPositive lastPositive time lower upper

/-- The exact original positive-interval source type for a supplied finite dyadic endpoint. -/
abbrev DyadicSource (count : Nat) :=
  RefinementProgram.RationalSource (intervalCoefficient 1 (Basic.power count))
    (min 1 (Basic.power count)) (max 1 (Basic.power count)) ((Basic.power count - 1) ^ 2)
      (interval_bounds 1 (Basic.power count) (by decide) (Basic.power_pos count))

/-- Compute the actual finite dyadic sample payment once outside all occurrence readers.

The empty path uses its genuine constant-source allowance. Positive counts
use the true positive physical span and one uniform affine tangent bound;
the zero branch performs no reciprocal of that span.
-/
def dyadicBudget (count : Nat) (reference unit : RefinementProgram) : Rational :=
  match count with
  | 0 => 4 * reference.errorScale
  | previous + 1 =>
      let count := previous + 1
      let endpoint := Basic.power count
      let tangentBound := (endpoint / (endpoint - 1)) ^ 2
      (count : Rational) ^ 2 * (4 * (tangentBound * reference.errorScale + unit.errorScale))

/-- The original zero-count payment branch retains the stationary source allowance. -/
private theorem dyadicBudget_zero_proof (reference unit : RefinementProgram) :
    dyadicBudget 0 reference unit = 4 * reference.errorScale := rfl

/-- The zero-count payment uses the actual stationary source allowance without evaluating a span reciprocal. -/
theorem dyadicBudget_zero (reference unit : RefinementProgram) :
    dyadicBudget 0 reference unit = 4 * reference.errorScale := dyadicBudget_zero_proof reference unit

/-- The original positive-count payment branch retains its exact scalar factors. -/
private theorem dyadicBudget_succ_proof (count : Nat) (reference unit : RefinementProgram) :
    dyadicBudget (count + 1) reference unit =
      ((count + 1 : Nat) : Rational) ^ 2 *
        (4 * ((Basic.power (count + 1) / (Basic.power (count + 1) - 1)) ^ 2 * reference.errorScale +
          unit.errorScale)) := rfl

/-- The positive-count payment retains its true span, uniform tangent bound and original occurrence count. -/
theorem dyadicBudget_succ (count : Nat) (reference unit : RefinementProgram) :
    dyadicBudget (count + 1) reference unit =
      ((count + 1 : Nat) : Rational) ^ 2 *
        (4 * ((Basic.power (count + 1) / (Basic.power (count + 1) - 1)) ^ 2 * reference.errorScale +
          unit.errorScale)) := dyadicBudget_succ_proof count reference unit

/-- The original unit doubling program admits its actual one-over-affine-radius coefficient. -/
private theorem unit_admitted (source : DyadicSource 1) :
    source.program.Admits (fun time => coordinate (1 / (1 + time))) := by
  apply source.admitted.congr
  intro time lower upper
  have reading := interval_reading 1 (Basic.power 1) (by decide) (Basic.power_pos 1) time lower upper
  change (intervalCoefficient 1 2).eval (Gaussian.Cast.Path.ofCoordinate time) = _ at reading ⊢
  rewrite [reading]
  apply congrArg coordinate
  change (2 - 1) / (1 + (2 - 1) * time) = 1 / (1 + time)
  rewrite [show (2 : Rational) - 1 = 1 by decide, Rat.Fraction.Field.one_mul]
  rfl

/-- The true normalized affine radius and its formal Jacobian give the same unit doubling coefficient. -/
private theorem normalized_chain (endpoint source time : Rational) (spanPositive : 0 < endpoint - 1)
    (sourcePositive : 0 < source) (lower : 0 ≤ time) :
    coordinate (1 / (1 + time)) =
      coordinate ((endpoint - 1) /
        (1 + (endpoint - 1) * ((source - 1 + source * time) / (endpoint - 1)))) *
          coordinate (source / (endpoint - 1)) := by
  have unitPositive : 0 < 1 + time :=
    (show (0 : Rational) < 1 by decide).trans_le
      ((show (1 : Rational) = 1 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) lower))
  have restored : (endpoint - 1) * ((source - 1 + source * time) / (endpoint - 1)) =
      source - 1 + source * time :=
    (show (endpoint - 1) * ((source - 1 + source * time) / (endpoint - 1)) =
      ((source - 1 + source * time) / (endpoint - 1)) * (endpoint - 1) by ring1).trans
        (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ spanPositive.ne')
  rewrite [← coordinate_mul, restored]
  apply congrArg coordinate
  have denominator : 1 + (source - 1 + source * time) = source * (1 + time) := by ring1
  rewrite [denominator, Rat.Fraction.Field.div_mul_div_direct]
  exact Rat.Fraction.Field.div_eq_div_of_cross_mul unitPositive.ne'
    (Rat.Fraction.Field.mul_ne_zero_direct
      (Rat.Fraction.Field.mul_ne_zero_direct sourcePositive.ne' unitPositive.ne') spanPositive.ne') (by ring1)

/-- Genuine positive-interval programs telescope every original finite dyadic path against the same unit source.

Both supplied source tuples retain their actual rational expressions,
bounds, reciprocal factors and programs. Their admissions, affine maps,
whole-cell C1 bounds, source-primitive cache and ordered endpoint
cancellation are derived internally. The coefficient count is the true
original path length; no source, output or period relation is assumed.
-/
theorem dyadic_sample_le (count : Nat) (reference : DyadicSource count) (unit : DyadicSource 1) (stage : Nat) :
    Norm.Basic.normSq ((reference.program.model stage).integralSample -
      Norm.Sum.Basic.gaussianSum ((Basic.path 1 (by decide) count).readSteps
        (fun _actual => (unit.program.model stage).integralSample))) ≤
      quarterRadius (dyadicBudget count reference.program unit.program) stage := by
  cases count with
  | zero =>
      have admitted : reference.program.Admits (fun _ => (0 : Canonical)) := by
        apply reference.admitted.congr
        intro time lower upper
        have reading := interval_reading 1 (Basic.power 0) (by decide) (Basic.power_pos 0) time lower upper
        change (intervalCoefficient 1 1).eval (Gaussian.Cast.Path.ofCoordinate time) = _ at reading ⊢
        rewrite [reading]
        change coordinate ((1 - 1) / (1 + (1 - 1) * time)) = 0
        rewrite [show (1 : Rational) - 1 = 0 by decide, Rat.Fraction.Field.zero_div_direct]
        rfl
      have length := Basic.path_readSteps_length 1 (by decide) 0
        (fun _actual => (unit.program.model stage).integralSample)
      have empty := List.eq_nil_of_length_eq_zero length
      rewrite [empty]
      exact admitted.constant_sample_le 0 stage
  | succ previous =>
      let count := previous + 1
      let endpoint := Basic.power count
      let span := endpoint - 1
      let actual := Basic.path 1 (by decide) count
      let normalPoint := fun point : Rational => (point - 1) / span
      let maps := fun index : Fin (Basic.vertices 1 count).length => fun time : Rational =>
        (actual.sourceIndex index - 1 + actual.sourceIndex index * time) / span
      let tangents := fun index : Fin (Basic.vertices 1 count).length => fun _time : Rational =>
        actual.sourceIndex index / span
      let tangentBound := (endpoint / span) ^ 2
      have spanPositive : 0 < span := Arithmetic.sub_pos_direct
        (Basic.one_lt_power count (Nat.succ_pos _))
      have bounds (index : Fin (Basic.vertices 1 count).length) := Basic.path_bounds 1 (by decide) count index
      have sourcePositive (index : Fin (Basic.vertices 1 count).length) : 0 < actual.sourceIndex index :=
        (actual.step index).down.1
      have targetOriginal (index : Fin (Basic.vertices 1 count).length) :
          actual.targetIndex index = actual.sourceIndex index * 2 := (actual.step index).down.2
      have initial (index : Fin (Basic.vertices 1 count).length) :
          maps index 0 = normalPoint (actual.sourceIndex index) := by
        dsimp only [maps, normalPoint]
        change _ * span⁻¹ = _ * span⁻¹
        ring1
      have terminal (index : Fin (Basic.vertices 1 count).length) :
          maps index 1 = normalPoint (actual.targetIndex index) := by
        rewrite [targetOriginal]
        dsimp only [maps, normalPoint]
        change _ * span⁻¹ = _ * span⁻¹
        ring1
      have inside (index : Fin (Basic.vertices 1 count).length) (time : Rational)
          (lower : 0 ≤ time) (upper : time ≤ 1) : 0 ≤ maps index time ∧ maps index time ≤ 1 := by
        have physical := Box.coordinate_between
          ⟨(bounds index).1, (bounds index).2.1.trans (bounds index).2.2⟩
          ⟨(bounds index).1.trans (bounds index).2.1, (bounds index).2.2⟩ ⟨lower, upper⟩
        have restored : actual.sourceIndex index + time *
            (actual.targetIndex index - actual.sourceIndex index) =
              actual.sourceIndex index + actual.sourceIndex index * time := by
          rewrite [targetOriginal]
          ring1
        rewrite [restored] at physical
        dsimp only [maps]
        constructor
        · exact Field.div_nonneg_direct
            ((show actual.sourceIndex index - 1 + actual.sourceIndex index * time =
                actual.sourceIndex index + actual.sourceIndex index * time - 1 by ring1).symm ▸
              Arithmetic.sub_nonneg_direct physical.1) spanPositive.le
        · apply (Field.div_le_iff_pos spanPositive).mpr
          exact (show actual.sourceIndex index - 1 + actual.sourceIndex index * time =
              actual.sourceIndex index + actual.sourceIndex index * time - 1 by ring1).trans_le
            ((Arithmetic.sub_le_sub_right_direct physical.2 1).trans_eq (by dsimp only [span]; ring1))
      have tangent_le (index : Fin (Basic.vertices 1 count).length) (time : Rational)
          (_lower : 0 ≤ time) (_upper : time ≤ 1) : (tangents index time) ^ 2 ≤ tangentBound := by
        have forward := Field.div_nonneg_direct (sourcePositive index).le spanPositive.le
        have upperPhysical : actual.sourceIndex index ≤ endpoint :=
          ((bounds index).2.1.trans (bounds index).2.2).trans_eq (Rat.Fraction.Field.one_mul _)
        have bounded := Arithmetic.mul_le_mul_of_nonneg_right_direct
          upperPhysical (Field.inv_pos_direct spanPositive).le
        exact Arithmetic.pow_le_pow_direct forward bounded 2
      have difference (index : Fin (Basic.vertices 1 count).length) (x y : Rational) :
          maps index x - maps index y = tangents index y * (x - y) := by
        dsimp only [maps, tangents]
        change _ * span⁻¹ - _ * span⁻¹ = (_ * span⁻¹) * _
        ring1
      have displacement (index : Fin (Basic.vertices 1 count).length) (x y : Rational)
          (_xLower : 0 ≤ x) (_xUpper : x ≤ 1) (yLower : 0 ≤ y) (yUpper : y ≤ 1) :
          (maps index x - maps index y) ^ 2 ≤ tangentBound * (x - y) ^ 2 := by
        rewrite [difference]
        exact (show (tangents index y * (x - y)) ^ 2 =
          (tangents index y) ^ 2 * (x - y) ^ 2 by ring1).trans_le
            (Arithmetic.mul_le_mul_of_nonneg_right_direct (tangent_le index y yLower yUpper)
              (Arithmetic.sq_nonneg_direct _))
      have remainder (index : Fin (Basic.vertices 1 count).length) (x y : Rational)
          (_xLower : 0 ≤ x) (_xUpper : x ≤ 1) (_yLower : 0 ≤ y) (_yUpper : y ≤ 1) :
          (maps index x - maps index y - tangents index y * (x - y)) ^ 2 ≤ 0 * (x - y) ^ 4 := by
        rewrite [difference]
        exact (show (tangents index y * (x - y) - tangents index y * (x - y)) ^ 2 =
          0 * (x - y) ^ 4 by ring1).le
      have chain (index : Fin (Basic.vertices 1 count).length) (time : Rational)
          (lower : 0 ≤ time) (upper : time ≤ 1) : coordinate (1 / (1 + time)) =
          (intervalCoefficient 1 endpoint).eval (Gaussian.Cast.Path.ofCoordinate (maps index time)) *
            coordinate (tangents index time) := by
        rewrite [interval_reading 1 endpoint (by decide) (Basic.power_pos count)
          (maps index time) (inside index time lower upper).1 (inside index time lower upper).2]
        exact normalized_chain endpoint (actual.sourceIndex index) time spanPositive (sourcePositive index) lower
      have first : normalPoint 1 = 0 := by dsimp only [normalPoint]; change _ * span⁻¹ = 0; ring1
      have last : normalPoint actual.terminal = 1 := by
        have endpointOriginal := Basic.path_terminal 1 (by decide) count
        change actual.terminal = 1 * endpoint at endpointOriginal
        rewrite [endpointOriginal]
        change ((1 * endpoint - 1) / span) = 1
        rewrite [Rat.Fraction.Field.one_mul]
        exact Rat.Fraction.Field.mul_inv_cancel span spanPositive.ne'
      obtain ⟨cell, original, paid⟩ := reference.admitted stage
      let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
      have estimate := RefinementProgram.Admits.reparameterization_path_whole_sample_le actual
        (fun _actual => unit.program) (fun _actual time => coordinate (1 / (1 + time)))
        (fun _index => unit_admitted unit) normalPoint maps tangents initial terminal inside
        (fun _index => tangentBound) (fun _index => tangentBound) (fun _index => 0)
        tangent_le displacement remainder reference.program
        (fun time => (intervalCoefficient 1 endpoint).eval (Gaussian.Cast.Path.ofCoordinate time))
        chain first last stage cell original paid primitive rfl
      rewrite [Squares.coordinateSum_map_const, actual.positions_length, Basic.vertices_length] at estimate
      exact estimate.trans_eq (by
        apply congrArg (fun scale : Rational => quarterRadius scale stage)
        dsimp only [dyadicBudget]; ring1)

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Integration.Program

/-- The genuine finite dyadic source estimate gives its actual comparison payment a nonnegative value. -/
private theorem dyadicBudget_nonnegative (count : Nat) (reference : DyadicSource count) (unit : DyadicSource 1) :
    0 ≤ dyadicBudget count reference.program unit.program := by
  have estimate := dyadic_sample_le count reference unit 0
  have nonnegative := (Gaussian.Norm.Basic.normSq_nonneg _).trans estimate
  exact nonnegative.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow]
    change dyadicBudget count reference.program unit.program * 1 = _
    exact Rat.Fraction.Field.mul_one_direct _)

/-- Adopt an actual whole dyadic programme output and supplied unit-source folds through their genuine finite estimates.

The same original RationalSource owners derive both programme admissions.
Actual ordered positions, heads, geometric folds and completed controllers
remain supplied caches with their original factory equations. The existing
finite source telescope pays the whole comparison; the existing observed
fold consumes only the saved unit controller and constructs proper tails.
-/
def dyadic_output_equivalent_ofObservations (count : Nat)
    (reference : DyadicSource count) (unit : DyadicSource 1)
    (positions : List (Fin (Basic.vertices 1 count).length))
    (positionsOriginal : positions = (Basic.path 1 (by decide) count).positions)
    (whole unitHead summed : CoherentNamed)
    (wholeGeometric unitGeometric summedGeometric : GeometricApproximation)
    (wholeOriginal : whole = reference.program.output)
    (unitOriginal : unitHead = unit.program.output)
    (wholeGeometricOriginal : wholeGeometric = reference.program.geometric)
    (unitGeometricOriginal : unitGeometric = unit.program.geometric)
    (summedOriginal : summed = Sum.sumList (positions.map fun _ => unitHead))
    (summedGeometricOriginal : summedGeometric = Sum.geometricList (positions.map fun _ => unitGeometric))
    (wholeCompared : NamedEquivalent whole.name wholeGeometric.toApproximation.toNamed)
    (unitCompared : NamedEquivalent unitHead.name unitGeometric.toApproximation.toNamed)
    (_wholeComparedOriginal : wholeCompared = Comparison.output_equivalent_geometric_ofObservations
      reference.program whole wholeGeometric wholeOriginal wholeGeometricOriginal)
    (_unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
      unit.program unitHead unitGeometric unitOriginal unitGeometricOriginal) :
    NamedEquivalent whole.name summed.name := by
  have targetSamples (stage : Nat) : summedGeometric.sample stage =
      Gaussian.Norm.Sum.Basic.gaussianSum ((Basic.path 1 (by decide) count).readSteps
        (fun _actual => (unit.program.model stage).integralSample)) := by
    have folded := Sum.geometricList_sample (positions.map fun _ => unitGeometric) stage
    have composed := Data.List.Map.map_map (fun geometric : GeometricApproximation => geometric.sample stage)
      (fun _index : Fin (Basic.vertices 1 count).length => unitGeometric) positions
    have sampleOriginal := congrArg (fun geometric : GeometricApproximation => geometric.sample stage)
      unitGeometricOriginal
    change unitGeometric.sample stage = (unit.program.model stage).integralSample at sampleOriginal
    have rows := Data.List.Map.map_congr_left
      (function := fun _index : Fin (Basic.vertices 1 count).length => unitGeometric.sample stage)
      (other := fun _index => (unit.program.model stage).integralSample)
      (values := positions) (fun _index _member => sampleOriginal)
    have order := congrArg
      (fun values : List (Fin (Basic.vertices 1 count).length) =>
        values.map fun _index => (unit.program.model stage).integralSample) positionsOriginal
    have actual := (Basic.path 1 (by decide) count).map_positions
      (fun _actual => (unit.program.model stage).integralSample)
    exact (congrArg (fun geometric : GeometricApproximation => geometric.sample stage)
      summedGeometricOriginal).trans
        (folded.trans (congrArg Gaussian.Norm.Sum.Basic.gaussianSum
          (composed.trans (rows.trans (order.trans actual)))))
  have paid (stage : Nat) : Gaussian.Norm.Basic.normSq
      (wholeGeometric.sample stage - summedGeometric.sample stage) ≤
        quarterRadius (dyadicBudget count reference.program unit.program) stage := by
    have sourceSample := congrArg (fun geometric : GeometricApproximation => geometric.sample stage)
      wholeGeometricOriginal
    change wholeGeometric.sample stage = (reference.program.model stage).integralSample at sourceSample
    rewrite [sourceSample, targetSamples stage]
    exact dyadic_sample_le count reference unit stage
  let targetCompared := Sum.equivalent_geometric_ofHeadComparisons
    (fun _index : Fin (Basic.vertices 1 count).length => unitHead)
    (fun _index => unitGeometric) (fun _index => unitCompared) positions summed summedGeometric
    summedOriginal summedGeometricOriginal
  let comparison := Comparison.geometricNamed_equivalent_of_samples_close wholeGeometric summedGeometric
    (dyadicBudget count reference.program unit.program) (dyadicBudget_nonnegative count reference unit) paid
  exact wholeCompared.trans (comparison.trans targetCompared.symm)

/-- Positive radial scaling preserves the original signed logarithmic interval coefficient.

The original two rational expressions retain their own positive endpoint
domains. Multiplication of both actual radii by the same positive scalar
cancels in their derivative-over-radius reading, including descending and
stationary endpoint pairs; no integral or output identity is assumed.
-/
theorem interval_scaled (first last scale : Rational)
    (firstPositive : 0 < first) (lastPositive : 0 < last) (scalePositive : 0 < scale)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (intervalCoefficient (scale * first) (scale * last)).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (intervalCoefficient first last).eval (Gaussian.Cast.Path.ofCoordinate time) := by
  rewrite [interval_reading (scale * first) (scale * last)
    (Arithmetic.mul_pos_direct scalePositive firstPositive)
    (Arithmetic.mul_pos_direct scalePositive lastPositive) time lower upper,
    interval_reading first last firstPositive lastPositive time lower upper]
  have between := Box.coordinate_between
    ⟨Basic.min_le_left first last, Basic.le_max_left first last⟩
    ⟨Basic.min_le_right first last, Basic.le_max_right first last⟩ ⟨lower, upper⟩
  have radiusPositive : 0 < first + (last - first) * time :=
    (Basic.lt_min firstPositive lastPositive).trans_le
      (between.1.trans_eq (by ring1))
  apply congrArg coordinate
  have scaledRadius : scale * first + (scale * last - scale * first) * time =
      scale * (first + (last - first) * time) := by ring1
  rewrite [scaledRadius]
  exact Rat.Fraction.Field.div_eq_div_of_cross_mul
    (Rat.Fraction.Field.mul_ne_zero_direct scalePositive.ne' radiusPositive.ne') radiusPositive.ne' (by ring1)

/-- Compare two retained positive-interval programmes through their genuine common radial scaling.

Both original quotient source tuples, completed output heads, geometric
observations and comparison controllers remain supplied caches. Their own
whole-cell bounds derive admission internally. Actual endpoint scaling
identifies the coefficients and pays the finite sample discrepancy; no
source, output, admission or logarithm relation is a premise.
-/
def interval_scale_output_equivalent_ofObservations (first last scale targetFirst targetLast : Rational)
    (firstPositive : 0 < first) (lastPositive : 0 < last) (scalePositive : 0 < scale)
    (targetFirstOriginal : targetFirst = scale * first) (targetLastOriginal : targetLast = scale * last)
    {sourceLower sourceUpper sourceNumeratorBound : Rational}
    {sourceBounds : RefinementProgram.RationalBounds (intervalCoefficient first last)
      sourceLower sourceUpper sourceNumeratorBound}
    {targetLower targetUpper targetNumeratorBound : Rational}
    {targetBounds : RefinementProgram.RationalBounds (intervalCoefficient targetFirst targetLast)
      targetLower targetUpper targetNumeratorBound}
    (source : RefinementProgram.RationalSource (intervalCoefficient first last)
      sourceLower sourceUpper sourceNumeratorBound sourceBounds)
    (target : RefinementProgram.RationalSource (intervalCoefficient targetFirst targetLast)
      targetLower targetUpper targetNumeratorBound targetBounds)
    (sourceOutput targetOutput : CoherentNamed)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = source.program.output)
    (targetOutputOriginal : targetOutput = target.program.output)
    (sourceGeometricOriginal : sourceGeometric = source.program.geometric)
    (targetGeometricOriginal : targetGeometric = target.program.geometric)
    (sourceCompared : NamedEquivalent sourceOutput.name sourceGeometric.toApproximation.toNamed)
    (targetCompared : NamedEquivalent targetOutput.name targetGeometric.toApproximation.toNamed)
    (_sourceComparedOriginal : sourceCompared = Comparison.output_equivalent_geometric_ofObservations
      source.program sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal)
    (_targetComparedOriginal : targetCompared = Comparison.output_equivalent_geometric_ofObservations
      target.program targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    NamedEquivalent sourceOutput.name targetOutput.name := by
  have targetAdmitted : target.program.Admits (fun time =>
      (intervalCoefficient first last).eval (Gaussian.Cast.Path.ofCoordinate time)) := by
    apply target.admitted.congr
    intro time lower upper
    rewrite [targetFirstOriginal, targetLastOriginal]
    exact interval_scaled first last scale firstPositive lastPositive scalePositive time lower upper
  let payment := 4 * (source.program.errorScale + target.program.errorScale)
  have nonnegative : 0 ≤ payment := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct source.program.errorScale_nonneg target.program.errorScale_nonneg)
  have samples (stage : Nat) : Norm.Basic.normSq
      (sourceGeometric.sample stage - targetGeometric.sample stage) ≤ quarterRadius payment stage := by
    have firstSample := congrArg (fun actual : GeometricApproximation => actual.sample stage)
      sourceGeometricOriginal
    have lastSample := congrArg (fun actual : GeometricApproximation => actual.sample stage)
      targetGeometricOriginal
    change sourceGeometric.sample stage = (source.program.model stage).integralSample at firstSample
    change targetGeometric.sample stage = (target.program.model stage).integralSample at lastSample
    rewrite [firstSample, lastSample]
    exact source.admitted.difference_sample_le targetAdmitted stage
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    sourceGeometric targetGeometric payment nonnegative samples
  exact sourceCompared.trans (compared.trans targetCompared.symm)

/-- Actual affine radius normalization gives the same signed logarithmic coefficient and constant Jacobian.

The original two rational expressions retain their own domains. The
nonzero outer span defines the actual affine normalization, and the same
physical radius certifies zero exclusion on both sides. Descending and
stationary physical occurrences are included; no derivative is inferred
from pointwise programme equality and no source reading is supplied.
-/
theorem interval_normalized_chain (outerFirst outerLast first last time : Rational)
    (spanNonzero : outerLast - outerFirst ≠ 0) (radiusNonzero : first + (last - first) * time ≠ 0) :
    (intervalCoefficient outerFirst outerLast).eval
        (Gaussian.Cast.Path.ofCoordinate ((first - outerFirst + (last - first) * time) /
          (outerLast - outerFirst))) * coordinate ((last - first) / (outerLast - outerFirst)) =
      (intervalCoefficient first last).eval (Gaussian.Cast.Path.ofCoordinate time) := by
  let span := outerLast - outerFirst
  let mapped := (first - outerFirst + (last - first) * time) / span
  have constant : span + mapped * 0 = span := by ring1
  have restored : outerFirst + mapped * span = first + (last - first) * time := by
    change outerFirst + ((first - outerFirst + (last - first) * time) / span) * span = _
    rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ spanNonzero]
    ring1
  have direct : first + time * ((last - first) + time * 0) = first + (last - first) * time := by ring1
  have outerDomain : scalarEval mapped (intervalCoefficient outerFirst outerLast).denominator ≠ 0 := by
    change outerFirst + mapped * (span + mapped * 0) ≠ 0
    rewrite [constant]
    exact restored.trans_ne radiusNonzero
  have directDomain : scalarEval time (intervalCoefficient first last).denominator ≠ 0 := by
    change first + time * ((last - first) + time * 0) ≠ 0
    exact direct.trans_ne radiusNonzero
  change (intervalCoefficient outerFirst outerLast).eval (⟨mapped, 0⟩ : Canonical) *
    coordinate ((last - first) / span) = (intervalCoefficient first last).eval (⟨time, 0⟩ : Canonical)
  rewrite [(intervalCoefficient outerFirst outerLast).eval_scalar mapped outerDomain,
    (intervalCoefficient first last).eval_scalar time directDomain]
  change coordinate ((span + mapped * 0) / (outerFirst + mapped * (span + mapped * 0))) *
    coordinate ((last - first) / span) =
      coordinate (((last - first) + time * 0) / (first + time * ((last - first) + time * 0)))
  rewrite [constant, restored, direct, show (last - first) + time * 0 = last - first by ring1,
    ← coordinate_mul, Rat.Fraction.Field.div_mul_div_direct]
  apply congrArg coordinate
  exact Rat.Fraction.Field.div_eq_div_of_cross_mul
    (Rat.Fraction.Field.mul_ne_zero_direct radiusNonzero spanNonzero) radiusNonzero (by ring1)

/-- A genuine enclosing radius interval places its actual normalized coordinate in the original unit interval. -/
private theorem normalized_inside (first last value : Rational) (ordered : first < last)
    (lower : first ≤ value) (upper : value ≤ last) :
    0 ≤ (value - first) / (last - first) ∧ (value - first) / (last - first) ≤ 1 := by
  have spanPositive := Arithmetic.sub_pos_direct ordered
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct lower) spanPositive.le
  · apply (Field.div_le_iff_pos spanPositive).mpr
    exact (Arithmetic.sub_le_sub_right_direct upper first).trans_eq (by ring1)

section

universe u v

/-- Direct positive-interval source programmes telescope an arbitrary signed path on one retained reference primitive.

Every original row and the whole endpoint programme retain their genuine
quotient caches and bounds. Actual endpoint incidence and enclosing
physical radius certificates derive the normalized affine maps, formal
constant Jacobians, domains and C1 bounds internally. The same supplied
reference stage and completed primitive feed the original path telescope;
no per-occurrence target programme or desired source relation is supplied.
Descending, stationary and empty path occurrences are included.
-/
theorem positive_interval_path_sample_le
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    {start : Point} {vertices : List Point} (path : Data.List.Path Step Included start vertices)
    (radius : Point → Rational) (physical : ∀ {first last}, Step first last → Interval)
    (program : ∀ {first last}, Step first last → RefinementProgram)
    (initial : ∀ index, (physical (path.step index)).start = radius (path.sourceIndex index))
    (finish : ∀ index, (physical (path.step index)).finish = radius (path.targetIndex index))
    (outerFirst outerLast : Rational) (positive : 0 < outerFirst) (ordered : outerFirst < outerLast)
    {referenceLower referenceUpper referenceNumeratorBound : Rational}
    {referenceBounds : RefinementProgram.RationalBounds (intervalCoefficient outerFirst outerLast)
      referenceLower referenceUpper referenceNumeratorBound}
    (reference : RefinementProgram.RationalSource (intervalCoefficient outerFirst outerLast)
      referenceLower referenceUpper referenceNumeratorBound referenceBounds)
    (rowLower rowUpper rowNumeratorBound : Fin vertices.length → Rational)
    (rowBounds : ∀ index, RefinementProgram.RationalBounds
      (intervalCoefficient (physical (path.step index)).start (physical (path.step index)).finish)
      (rowLower index) (rowUpper index) (rowNumeratorBound index))
    (rows : ∀ index, RefinementProgram.RationalSource
      (intervalCoefficient (physical (path.step index)).start (physical (path.step index)).finish)
      (rowLower index) (rowUpper index) (rowNumeratorBound index) (rowBounds index))
    (programOriginal : ∀ index, program (path.step index) = (rows index).program)
    (contained : ∀ index, (outerFirst ≤ (physical (path.step index)).start ∧
      (physical (path.step index)).start ≤ outerLast) ∧
      (outerFirst ≤ (physical (path.step index)).finish ∧ (physical (path.step index)).finish ≤ outerLast))
    (wholeInterval : Interval)
    {wholeLower wholeUpper wholeNumeratorBound : Rational}
    {wholeBounds : RefinementProgram.RationalBounds (intervalCoefficient wholeInterval.start wholeInterval.finish)
      wholeLower wholeUpper wholeNumeratorBound}
    (whole : RefinementProgram.RationalSource (intervalCoefficient wholeInterval.start wholeInterval.finish)
      wholeLower wholeUpper wholeNumeratorBound wholeBounds)
    (wholeInitial : wholeInterval.start = radius start)
    (wholeTerminal : wholeInterval.finish = radius path.terminal)
    (firstInside : outerFirst ≤ wholeInterval.start ∧ wholeInterval.start ≤ outerLast)
    (lastInside : outerFirst ≤ wholeInterval.finish ∧ wholeInterval.finish ≤ outerLast)
    (stage : Nat) (cache : RefinementProgram.RationalSource.PrimitiveStage reference stage) :
    Norm.Basic.normSq ((whole.program.model stage).integralSample -
      Norm.Sum.Basic.gaussianSum (path.readSteps (fun actual => ((program actual).model stage).integralSample))) ≤
      quarterRadius (2 * (4 * (((wholeInterval.finish - wholeInterval.start) / (outerLast - outerFirst)) ^ 2 *
        reference.program.errorScale + whole.program.errorScale) + (path.positions.length : Rational) *
          Squares.coordinateSum (path.positions.map (fun index =>
            4 * ((((physical (path.step index)).finish - (physical (path.step index)).start) /
              (outerLast - outerFirst)) ^ 2 * reference.program.errorScale +
                (program (path.step index)).errorScale))))) stage := by
  let span := outerLast - outerFirst
  let location := fun point : Point => (radius point - outerFirst) / span
  let coefficient := fun {first last} (actual : Step first last) (time : Rational) =>
    (intervalCoefficient (physical actual).start (physical actual).finish).eval (⟨time, 0⟩ : Canonical)
  let maps := fun index time => ((physical (path.step index)).start - outerFirst +
    ((physical (path.step index)).finish - (physical (path.step index)).start) * time) / span
  let tangents := fun index : Fin vertices.length =>
    ((physical (path.step index)).finish - (physical (path.step index)).start) / span
  have spanPositive : 0 < span := Arithmetic.sub_pos_direct ordered
  have admitted (index : Fin vertices.length) : (program (path.step index)).Admits (coefficient (path.step index)) := by
    have actual := (rows index).admitted
    rewrite [← programOriginal index] at actual
    exact actual
  have mapFirst (index : Fin vertices.length) : maps index 0 = location (path.sourceIndex index) := by
    dsimp only [maps, location]
    rewrite [← initial index]
    change _ * span⁻¹ = _ * span⁻¹
    ring1
  have mapLast (index : Fin vertices.length) : maps index 1 = location (path.targetIndex index) := by
    dsimp only [maps, location]
    rewrite [← finish index]
    change _ * span⁻¹ = _ * span⁻¹
    ring1
  have physicalBounds (index : Fin vertices.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      outerFirst ≤ (physical (path.step index)).start +
        ((physical (path.step index)).finish - (physical (path.step index)).start) * time ∧
      (physical (path.step index)).start +
        ((physical (path.step index)).finish - (physical (path.step index)).start) * time ≤ outerLast := by
    have actual := Box.coordinate_between (contained index).1 (contained index).2 ⟨lower, upper⟩
    exact Eq.mp (congrArg (fun value : Rational => outerFirst ≤ value ∧ value ≤ outerLast)
      (show (physical (path.step index)).start + time *
        ((physical (path.step index)).finish - (physical (path.step index)).start) =
          (physical (path.step index)).start +
            ((physical (path.step index)).finish - (physical (path.step index)).start) * time by ring1)) actual
  have inside (index : Fin vertices.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ maps index time ∧ maps index time ≤ 1 := by
    have normalized := normalized_inside outerFirst outerLast _ ordered
      (physicalBounds index time lower upper).1 (physicalBounds index time lower upper).2
    have point : (physical (path.step index)).start +
        ((physical (path.step index)).finish - (physical (path.step index)).start) * time - outerFirst =
      (physical (path.step index)).start - outerFirst +
        ((physical (path.step index)).finish - (physical (path.step index)).start) * time := by ring1
    rewrite [point] at normalized
    exact normalized
  have difference (index : Fin vertices.length) (x y : Rational) :
      maps index x - maps index y = tangents index * (x - y) := by
    dsimp only [maps, tangents]
    change _ * span⁻¹ - _ * span⁻¹ = (_ * span⁻¹) * _
    ring1
  have displacement (index : Fin vertices.length) (x y : Rational)
      (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (maps index x - maps index y) ^ 2 ≤ tangents index ^ 2 * (x - y) ^ 2 := by
    rewrite [difference]
    exact (show (tangents index * (x - y)) ^ 2 = tangents index ^ 2 * (x - y) ^ 2 by ring1).le
  have remainder (index : Fin vertices.length) (x y : Rational)
      (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (maps index x - maps index y - tangents index * (x - y)) ^ 2 ≤ 0 * (x - y) ^ 4 := by
    rewrite [difference]
    exact (show (tangents index * (x - y) - tangents index * (x - y)) ^ 2 = 0 * (x - y) ^ 4 by ring1).le
  have chain (index : Fin vertices.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      coefficient (path.step index) time =
        (intervalCoefficient outerFirst outerLast).eval (⟨maps index time, 0⟩ : Canonical) *
          (⟨tangents index, 0⟩ : Canonical) := by
    exact (interval_normalized_chain outerFirst outerLast
      (physical (path.step index)).start (physical (path.step index)).finish time spanPositive.ne'
      (positive.trans_le (physicalBounds index time lower upper).1).ne').symm
  have wholeBounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      outerFirst ≤ wholeInterval.start + (wholeInterval.finish - wholeInterval.start) * time ∧
        wholeInterval.start + (wholeInterval.finish - wholeInterval.start) * time ≤ outerLast := by
    have actual := Box.coordinate_between firstInside lastInside ⟨lower, upper⟩
    exact Eq.mp (congrArg (fun value : Rational => outerFirst ≤ value ∧ value ≤ outerLast)
      (show wholeInterval.start + time * (wholeInterval.finish - wholeInterval.start) =
        wholeInterval.start + (wholeInterval.finish - wholeInterval.start) * time by ring1)) actual
  have wholeTangent : location path.terminal - location start =
      (wholeInterval.finish - wholeInterval.start) / span := by
    dsimp only [location]
    rewrite [← wholeInitial, ← wholeTerminal]
    change _ * span⁻¹ - _ * span⁻¹ = _ * span⁻¹
    ring1
  have wholeChain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (intervalCoefficient wholeInterval.start wholeInterval.finish).eval (⟨time, 0⟩ : Canonical) =
        (intervalCoefficient outerFirst outerLast).eval
          (⟨location start + (location path.terminal - location start) * time, 0⟩ : Canonical) *
            (⟨location path.terminal - location start, 0⟩ : Canonical) := by
    have point : location start + (location path.terminal - location start) * time =
        (wholeInterval.start - outerFirst + (wholeInterval.finish - wholeInterval.start) * time) / span := by
      rewrite [wholeTangent]
      dsimp only [location]
      rewrite [← wholeInitial]
      change _ * span⁻¹ + (_ * span⁻¹) * _ = _ * span⁻¹
      ring1
    rewrite [point, wholeTangent]
    exact (interval_normalized_chain outerFirst outerLast wholeInterval.start wholeInterval.finish time
      spanPositive.ne' (positive.trans_le (wholeBounds time lower upper).1).ne').symm
  have startInside := normalized_inside outerFirst outerLast wholeInterval.start ordered firstInside.1 firstInside.2
  have terminalInside := normalized_inside outerFirst outerLast wholeInterval.finish ordered lastInside.1 lastInside.2
  rewrite [wholeInitial] at startInside
  rewrite [wholeTerminal] at terminalInside
  have estimate := RefinementProgram.Admits.reparameterization_path_interval_sample_le path program coefficient admitted
    location maps (fun index _time => tangents index) mapFirst mapLast inside
    (fun index => tangents index ^ 2) (fun index => tangents index ^ 2) (fun _index => 0)
    (fun _index _time _lower _upper => Basic.le_refl _) displacement remainder
    reference.program (fun time => (intervalCoefficient outerFirst outerLast).eval (⟨time, 0⟩ : Canonical)) chain
    startInside terminalInside whole.program _ whole.admitted wholeChain
    stage cache.cell cache.cell_original (fun time lower upper => cache.paid time lower upper)
      cache.primitive cache.primitive_original
  rewrite [wholeTangent] at estimate
  exact estimate

/-- Adopt direct positive-interval outputs through their original signed path and completed reference stages.

Genuine source bounds, physical endpoint incidence and enclosing positivity
derive the finite estimate internally. The same saved programme/head bank,
whole geometric folds and original controllers feed the shared observation
branch, with one retained span reciprocal and scalar budget factors outside
occurrence callbacks. No programme, observation or fold is rebuilt.
-/
def positive_interval_path_output_equivalent_ofObservations
    {Point : Type u} {Step : Point → Point → Type v} {Included : Point → Prop}
    {start : Point} {vertices : List Point} (path : Data.List.Path Step Included start vertices)
    (radius : Point → Rational) (physical : ∀ {first last}, Step first last → Interval)
    (program : ∀ {first last}, Step first last → RefinementProgram)
    (initial : ∀ index, (physical (path.step index)).start = radius (path.sourceIndex index))
    (finish : ∀ index, (physical (path.step index)).finish = radius (path.targetIndex index))
    (outerFirst outerLast : Rational) (positive : 0 < outerFirst) (ordered : outerFirst < outerLast)
    {referenceLower referenceUpper referenceNumeratorBound : Rational}
    {referenceBounds : RefinementProgram.RationalBounds (intervalCoefficient outerFirst outerLast)
      referenceLower referenceUpper referenceNumeratorBound}
    (reference : RefinementProgram.RationalSource (intervalCoefficient outerFirst outerLast)
      referenceLower referenceUpper referenceNumeratorBound referenceBounds)
    (rowLower rowUpper rowNumeratorBound : Fin vertices.length → Rational)
    (rowBounds : ∀ index, RefinementProgram.RationalBounds
      (intervalCoefficient (physical (path.step index)).start (physical (path.step index)).finish)
      (rowLower index) (rowUpper index) (rowNumeratorBound index))
    (rows : ∀ index, RefinementProgram.RationalSource
      (intervalCoefficient (physical (path.step index)).start (physical (path.step index)).finish)
      (rowLower index) (rowUpper index) (rowNumeratorBound index) (rowBounds index))
    (programOriginal : ∀ index, program (path.step index) = (rows index).program)
    (contained : ∀ index, (outerFirst ≤ (physical (path.step index)).start ∧
      (physical (path.step index)).start ≤ outerLast) ∧
      (outerFirst ≤ (physical (path.step index)).finish ∧ (physical (path.step index)).finish ≤ outerLast))
    (wholeInterval : Interval)
    {wholeLower wholeUpper wholeNumeratorBound : Rational}
    {wholeBounds : RefinementProgram.RationalBounds (intervalCoefficient wholeInterval.start wholeInterval.finish)
      wholeLower wholeUpper wholeNumeratorBound}
    (whole : RefinementProgram.RationalSource (intervalCoefficient wholeInterval.start wholeInterval.finish)
      wholeLower wholeUpper wholeNumeratorBound wholeBounds)
    (wholeInitial : wholeInterval.start = radius start)
    (wholeTerminal : wholeInterval.finish = radius path.terminal)
    (firstInside : outerFirst ≤ wholeInterval.start ∧ wholeInterval.start ≤ outerLast)
    (lastInside : outerFirst ≤ wholeInterval.finish ∧ wholeInterval.finish ≤ outerLast)
    (stages : ∀ depth, RefinementProgram.RationalSource.PrimitiveStage reference depth)
    (pathPositions : List (Fin vertices.length)) (pathPositionsOriginal : pathPositions = path.positions)
    {Index : Type} (sourcePrograms : Index → RefinementProgram) (positions : List Index)
    (wordOriginal : positions.map sourcePrograms = path.readSteps program)
    (wholeProgram : RefinementProgram) (wholeProgramOriginal : wholeProgram = whole.program)
    (heads : Index → CoherentNamed) (geometries : Index → GeometricApproximation)
    (headsOriginal : ∀ index, heads index = (sourcePrograms index).output)
    (geometriesOriginal : ∀ index, geometries index = (sourcePrograms index).geometric)
    (wholeHead summed : CoherentNamed) (wholeGeometric summedGeometric : GeometricApproximation)
    (wholeHeadOriginal : wholeHead = wholeProgram.output)
    (wholeGeometricOriginal : wholeGeometric = wholeProgram.geometric)
    (summedOriginal : summed = Sum.sumList (positions.map heads))
    (summedGeometricOriginal : summedGeometric = Sum.geometricList (positions.map geometries))
    (comparisons : ∀ index, NamedEquivalent (heads index).name (geometries index).toApproximation.toNamed)
    (_comparisonsOriginal : ∀ index, comparisons index = Comparison.output_equivalent_geometric_ofObservations
      (sourcePrograms index) (heads index) (geometries index) (headsOriginal index) (geometriesOriginal index))
    (wholeCompared : NamedEquivalent wholeHead.name wholeGeometric.toApproximation.toNamed)
    (_wholeComparedOriginal : wholeCompared = Comparison.output_equivalent_geometric_ofObservations
      wholeProgram wholeHead wholeGeometric wholeHeadOriginal wholeGeometricOriginal)
    (summedCompared : NamedEquivalent summed.name summedGeometric.toApproximation.toNamed)
    (_summedComparedOriginal : summedCompared = Sum.equivalent_geometric_ofHeadComparisons
      heads geometries comparisons positions summed summedGeometric summedOriginal summedGeometricOriginal) :
    NamedEquivalent wholeHead.name summed.name := by
  let inverseSpan := (outerLast - outerFirst)⁻¹
  let referenceScale := reference.program.errorScale
  let wholeScale := whole.program.errorScale
  let outerSpan := (wholeInterval.finish - wholeInterval.start) * inverseSpan
  let count := (pathPositions.length : Rational)
  let rates := pathPositions.map (fun index =>
    4 * ((((physical (path.step index)).finish - (physical (path.step index)).start) * inverseSpan) ^ 2 *
      referenceScale + (program (path.step index)).errorScale))
  let payment := 2 * (4 * (outerSpan ^ 2 * referenceScale + wholeScale) +
    count * Algebra.FiniteSum.Rational.Squares.coordinateSum rates)
  have finite (depth : Nat) (actual : RefinementProgram.RationalSource.PrimitiveStage reference depth) :
      Norm.Basic.normSq ((wholeProgram.model depth).integralSample -
        Norm.Sum.Basic.gaussianSum ((path.readSteps program).map
          fun entry => (entry.model depth).integralSample)) ≤ quarterRadius payment depth := by
    rewrite [wholeProgramOriginal,
      path.map_readSteps program (fun entry : RefinementProgram => (entry.model depth).integralSample)]
    have result := positive_interval_path_sample_le path radius physical program initial finish
      outerFirst outerLast positive ordered reference rowLower rowUpper rowNumeratorBound rowBounds rows
      programOriginal contained wholeInterval whole wholeInitial wholeTerminal firstInside lastInside depth actual
    rewrite [← pathPositionsOriginal] at result
    exact result
  have paid (depth : Nat) : Norm.Basic.normSq ((wholeProgram.model depth).integralSample -
      Norm.Sum.Basic.gaussianSum ((path.readSteps program).map
        fun entry => (entry.model depth).integralSample)) ≤ quarterRadius payment depth :=
    finite depth (stages depth)
  have nonnegative : 0 ≤ payment :=
    ((Norm.Basic.normSq_nonneg _).trans (paid 0)).trans_eq (by
      rewrite [quarterRadius_eq_mul_pow]
      change payment * 1 = payment
      exact Rat.Fraction.Field.mul_one_direct _)
  exact RefinementProgram.whole_word_output_equivalent_ofObservations wholeProgram sourcePrograms positions
    (path.readSteps program) wordOriginal heads geometries headsOriginal geometriesOriginal
    wholeHead summed wholeGeometric summedGeometric wholeHeadOriginal wholeGeometricOriginal
    summedOriginal summedGeometricOriginal comparisons _comparisonsOriginal wholeCompared _wholeComparedOriginal
    summedCompared _summedComparedOriginal payment nonnegative paid

end

/-- The actual signed Cayley denominator lies between its two original endpoint values.

This affine bound holds for both orientations and a stationary reduced
coordinate. It retains the same denominator polynomial; no inverse map,
source programme or desired admission is introduced.
-/
theorem denominator_bounds (stop time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    min 1 (1 - stop) ≤ 1 - stop * time ∧ 1 - stop * time ≤ max 1 (1 - stop) := by
  have actual := Box.coordinate_between
    (first := (1 : Rational)) (last := 1 - stop)
    ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
    ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩ ⟨lower, upper⟩
  exact (show (1 : Rational) + time * (1 - stop - 1) = 1 - stop * time by ring1) ▸ actual

/-- A true reduced endpoint below one gives a positive denominator on the entire signed source cell.

The positive minimum of the actual endpoint denominators supplies the
whole-cell floor. Negative and zero reduced coordinates are included
without changing the original formal rational expression.
-/
theorem denominator_positive_of_lt_one {stop time : Rational} (stopSmall : stop < 1)
    (lower : 0 ≤ time) (upper : time ≤ 1) : 0 < 1 - stop * time :=
  (Basic.lt_min (by decide : (0 : Rational) < 1)
    (Arithmetic.sub_pos_direct stopSmall)).trans_le (denominator_bounds stop time lower upper).1

/-- The same original signed Cayley map remains between its genuine physical endpoints.

The endpoint equation is the scalar numerator/denominator identity of the
actual map. Interpolating its two positive denominator endpoints derives
the physical range for either orientation and stationary occurrences,
without a target admission, integral or logarithm identity.
-/
theorem parameterMap_range (anchor stop target time : Rational) (stopSmall : stop < 1)
    (endpoint : target * (1 - stop) = anchor + anchor * stop) (lower : 0 ≤ time) (upper : time ≤ 1) :
    min anchor target ≤ ((parameterMap anchor stop).eval (Gaussian.Cast.Path.ofCoordinate time)).re ∧
      ((parameterMap anchor stop).eval (Gaussian.Cast.Path.ofCoordinate time)).re ≤ max anchor target := by
  have positive := Arithmetic.sub_pos_direct stopSmall
  have first : min anchor target ≤ anchor / 1 ∧ anchor / 1 ≤ max anchor target := by
    rewrite [Rat.Fraction.Field.div_eq_mul_inv_direct,
      show (1 : Rational)⁻¹ = 1 by decide, Rat.Fraction.Field.mul_one_direct]
    exact ⟨Basic.min_le_left _ _, Basic.le_max_left _ _⟩
  have last : (anchor + anchor * stop) / (1 - stop) = target := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne positive.ne'
    rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    exact endpoint.symm
  have lastInside : min anchor target ≤ (anchor + anchor * stop) / (1 - stop) ∧
      (anchor + anchor * stop) / (1 - stop) ≤ max anchor target := by
    rewrite [last]
    exact ⟨Basic.min_le_right _ _, Basic.le_max_right _ _⟩
  have actual := Box.coordinate_ratio_between first lastInside
    (show (0 : Rational) < 1 * (1 - stop) from
      positive.trans_eq (Rat.Fraction.Field.one_mul _).symm) ⟨lower, upper⟩
  have numerator : anchor + time * (anchor + anchor * stop - anchor) = anchor + anchor * stop * time := by
    ring1
  have denominator : (1 : Rational) + time * (1 - stop - 1) = 1 - stop * time := by ring1
  rewrite [numerator, denominator] at actual
  rewrite [eval anchor stop time (denominator_positive_of_lt_one stopSmall lower upper).ne']
  exact actual

/-- A retained direct positive-radius source compares with the same original rational logarithmic pullback.

Both genuine RationalSource tuples derive their reference and endpoint
admissions internally. Their coefficient tables give the exact normalized
endpoint chain; the raw quotient, formal derivatives and saved C1 caches
supply the actual physical source map. The two supplied programmes, heads,
geometric observations and controllers remain distinct retained owners.
No affine replacement target, endpoint-span reciprocal, desired admission
or source/output relation is introduced; stationary endpoints are included.
-/
def positive_pullback_output_equivalent_ofObservations
    (firstValue lastValue : Rational) (positive : 0 < firstValue) (ordered : firstValue < lastValue)
    {referenceLower referenceUpper referenceNumeratorBound : Rational}
    {referenceBounds : RefinementProgram.RationalBounds (intervalCoefficient firstValue lastValue)
      referenceLower referenceUpper referenceNumeratorBound}
    (reference : RefinementProgram.RationalSource (intervalCoefficient firstValue lastValue)
      referenceLower referenceUpper referenceNumeratorBound referenceBounds)
    (firstEndpoint lastEndpoint : Rational)
    {endpointLower endpointUpper endpointNumeratorBound : Rational}
    {endpointBounds : RefinementProgram.RationalBounds (intervalCoefficient firstEndpoint lastEndpoint)
      endpointLower endpointUpper endpointNumeratorBound}
    (endpoint : RefinementProgram.RationalSource (intervalCoefficient firstEndpoint lastEndpoint)
      endpointLower endpointUpper endpointNumeratorBound endpointBounds)
    (factor : Rational) (factorOriginal : factor = 1 / (lastValue - firstValue))
    (expression : RationalPolynomial) (numerator denominator numeratorDerivative denominatorDerivative :
      DensePolynomial Rational)
    (numeratorOriginal : numerator = Polynomial.Ascending.Rational.Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Polynomial.Ascending.Rational.Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Polynomial.Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Polynomial.Dense.Derivative.derivative denominator)
    (physical : Rat.Interval.Bounds)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative physical)
    (floor : Rational) (floorPositive : 0 < floor)
    (denominatorFloor : ∀ point, physical.Contains point → floor ≤ denominator.eval point ^ 2)
    (domain : ∀ point, physical.Contains point → expression.Defined ⟨point, 0⟩)
    (range : ∀ point, physical.Contains point → firstValue ≤ numerator.eval point / denominator.eval point ∧
      numerator.eval point / denominator.eval point ≤ lastValue)
    (initial : ((firstEndpoint - firstValue) / (lastValue - firstValue)) = Quotient.normalize numerator denominator
      physical (-firstValue) factor 0)
    (terminal : ((lastEndpoint - firstValue) / (lastValue - firstValue)) = Quotient.normalize numerator denominator
      physical (-firstValue) factor 1)
    (program : RefinementProgram)
    (admitted : program.Admits (fun time => coordinate (physical.upper - physical.lower) *
      (expression.derivativeEval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩ /
        expression.eval ⟨physical.lower + (physical.upper - physical.lower) * time, 0⟩)))
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = endpoint.program.output)
    (targetOutputOriginal : targetOutput = program.output)
    (sourceGeometricOriginal : sourceGeometric = endpoint.program.geometric)
    (targetGeometricOriginal : targetGeometric = program.geometric)
    (sourceComparison : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
      endpoint.program sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal)
    (targetComparison : NamedEquivalent targetOutput.name (PeriodMatrix.geometricNamed targetGeometric).name)
    (_targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      program targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    NamedEquivalent sourceOutput.name targetOutput.name := by
  let firstParameter := factor * (firstEndpoint - firstValue)
  let lastParameter := factor * (lastEndpoint - firstValue)
  have firstParameterOriginal : firstParameter = (firstEndpoint - firstValue) / (lastValue - firstValue) := by
    dsimp only [firstParameter]
    rewrite [factorOriginal]
    change (1 * (lastValue - firstValue)⁻¹) * (firstEndpoint - firstValue) =
      (firstEndpoint - firstValue) * (lastValue - firstValue)⁻¹
    ring1
  have lastParameterOriginal : lastParameter = (lastEndpoint - firstValue) / (lastValue - firstValue) := by
    dsimp only [lastParameter]
    rewrite [factorOriginal]
    change (1 * (lastValue - firstValue)⁻¹) * (lastEndpoint - firstValue) =
      (lastEndpoint - firstValue) * (lastValue - firstValue)⁻¹
    ring1
  have kernel (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (intervalCoefficient firstValue lastValue).eval ⟨time, 0⟩ =
        coordinate ((lastValue - firstValue) / (firstValue + (lastValue - firstValue) * time)) :=
    interval_reading firstValue lastValue positive (positive.trans ordered) time lower upper
  have endpointChain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (intervalCoefficient firstEndpoint lastEndpoint).eval ⟨time, 0⟩ =
        (intervalCoefficient firstValue lastValue).eval
          ⟨firstParameter + (lastParameter - firstParameter) * time, 0⟩ *
            (⟨lastParameter - firstParameter, 0⟩ : Canonical) := by
    have point : firstParameter + (lastParameter - firstParameter) * time =
        (firstEndpoint - firstValue + (lastEndpoint - firstEndpoint) * time) / (lastValue - firstValue) := by
      rewrite [firstParameterOriginal, lastParameterOriginal]
      change _ * (lastValue - firstValue)⁻¹ +
        (_ * (lastValue - firstValue)⁻¹ - _ * (lastValue - firstValue)⁻¹) * time =
          _ * (lastValue - firstValue)⁻¹
      ring1
    have tangent : lastParameter - firstParameter =
        (lastEndpoint - firstEndpoint) / (lastValue - firstValue) := by
      rewrite [firstParameterOriginal, lastParameterOriginal]
      change _ * (lastValue - firstValue)⁻¹ - _ * (lastValue - firstValue)⁻¹ =
        _ * (lastValue - firstValue)⁻¹
      ring1
    have actual := endpointBounds.1.trans_le (endpointBounds.2.2 time lower upper).1
    change 0 < firstEndpoint + time * ((lastEndpoint - firstEndpoint) + time * 0) at actual
    have radiusPositive := actual.trans_eq
      (show firstEndpoint + time * ((lastEndpoint - firstEndpoint) + time * 0) =
        firstEndpoint + (lastEndpoint - firstEndpoint) * time by ring1)
    rewrite [point, tangent]
    exact (interval_normalized_chain firstValue lastValue firstEndpoint lastEndpoint time
      (Arithmetic.sub_pos_direct ordered).ne' radiusPositive.ne').symm
  exact RefinementProgram.Admits.positive_pullback_output_equivalent_ofObservations
    reference.program reference.admitted firstParameter lastParameter endpoint.program endpoint.admitted endpointChain
    firstValue lastValue factor positive ordered factorOriginal kernel expression
    numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
    numeratorDerivativeOriginal denominatorDerivativeOriginal physical values floor floorPositive denominatorFloor
    domain range (firstParameterOriginal.trans initial) (lastParameterOriginal.trans terminal)
    program admitted sourceOutput targetOutput sourceGeometric targetGeometric
    sourceOutputOriginal targetOutputOriginal sourceGeometricOriginal targetGeometricOriginal
    sourceComparison _sourceComparisonOriginal targetComparison _targetComparisonOriginal

/-- A computed dyadic normalization retains the actual signed radius-correction source programme.

The original direction and finite exponent select the forward unit span
or its genuine backward span. The supplied normalized radius has its exact
original scalar provenance. Positive radial scaling derives the comparison
from the two original source admissions, retaining both programmes, heads,
geometric observations and completed controllers. No output, signed-count
or logarithm relation is supplied, including exponent zero.
-/
def normalization_output_equivalent_ofObservations
    (value : Rational) (valuePositive : 0 < value) (direction : Basic.Direction) (count : Nat)
    (normalized : Rational) (normalizedOriginal : normalized = Basic.normalized value direction count)
    (referenceInterval : Interval)
    (firstOriginal : referenceInterval.start =
      Basic.Direction.rec (motive := fun _ => Rational) 1 (Basic.power count) direction)
    (lastOriginal : referenceInterval.finish =
      Basic.Direction.rec (motive := fun _ => Rational) (Basic.power count) 1 direction)
    {referenceLower referenceUpper referenceNumeratorBound : Rational}
    {referenceBounds : RefinementProgram.RationalBounds
      (intervalCoefficient referenceInterval.start referenceInterval.finish)
      referenceLower referenceUpper referenceNumeratorBound}
    {sourceLower sourceUpper sourceNumeratorBound : Rational}
    {sourceBounds : RefinementProgram.RationalBounds (intervalCoefficient normalized value)
      sourceLower sourceUpper sourceNumeratorBound}
    (reference : RefinementProgram.RationalSource
      (intervalCoefficient referenceInterval.start referenceInterval.finish)
      referenceLower referenceUpper referenceNumeratorBound referenceBounds)
    (source : RefinementProgram.RationalSource (intervalCoefficient normalized value)
      sourceLower sourceUpper sourceNumeratorBound sourceBounds)
    (referenceOutput sourceOutput : CoherentNamed)
    (referenceGeometric sourceGeometric : GeometricApproximation)
    (referenceOutputOriginal : referenceOutput = reference.program.output)
    (sourceOutputOriginal : sourceOutput = source.program.output)
    (referenceGeometricOriginal : referenceGeometric = reference.program.geometric)
    (sourceGeometricOriginal : sourceGeometric = source.program.geometric)
    (referenceCompared : NamedEquivalent referenceOutput.name referenceGeometric.toApproximation.toNamed)
    (sourceCompared : NamedEquivalent sourceOutput.name sourceGeometric.toApproximation.toNamed)
    (referenceComparedOriginal : referenceCompared = Comparison.output_equivalent_geometric_ofObservations
      reference.program referenceOutput referenceGeometric referenceOutputOriginal referenceGeometricOriginal)
    (sourceComparedOriginal : sourceCompared = Comparison.output_equivalent_geometric_ofObservations
      source.program sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal) :
    NamedEquivalent sourceOutput.name referenceOutput.name := by
  have normalizedPositive : 0 < normalized :=
    (Arithmetic.mul_pos_direct (Basic.factor_pos direction count) valuePositive).trans_eq
      (normalizedOriginal.trans (Basic.normalized_eq_factor_mul value direction count)).symm
  let scale := match direction with | .down => normalized | .up => value
  have scalePositive : 0 < scale := by
    cases direction with
    | down => exact normalizedPositive
    | up => exact valuePositive
  have firstPositive : 0 < referenceInterval.start := by
    cases direction with
    | down => exact (show (0 : Rational) < 1 by decide).trans_eq firstOriginal.symm
    | up => exact (Basic.power_pos count).trans_eq firstOriginal.symm
  have lastPositive : 0 < referenceInterval.finish := by
    cases direction with
    | down => exact (Basic.power_pos count).trans_eq lastOriginal.symm
    | up => exact (show (0 : Rational) < 1 by decide).trans_eq lastOriginal.symm
  have endpoints : normalized = scale * referenceInterval.start ∧ value = scale * referenceInterval.finish := by
    cases direction with
    | down =>
        change normalized = normalized * referenceInterval.start ∧ value = normalized * referenceInterval.finish
        constructor
        · rewrite [firstOriginal]
          exact (Rat.Fraction.Field.mul_one_direct normalized).symm
        · rewrite [lastOriginal]
          change normalized = value / Basic.power count at normalizedOriginal
          exact ((congrArg (fun radius : Rational => radius * Basic.power count) normalizedOriginal).trans
            (Rat.Fraction.Field.div_mul_cancel_of_ne value _ (Basic.power_pos count).ne')).symm
    | up =>
        change normalized = value * referenceInterval.start ∧ value = value * referenceInterval.finish
        constructor
        · rewrite [firstOriginal]
          change normalized = Basic.power count * value at normalizedOriginal
          exact normalizedOriginal.trans (Rat.Fraction.Field.mul_comm _ _)
        · rewrite [lastOriginal]
          exact (Rat.Fraction.Field.mul_one_direct value).symm
  exact (interval_scale_output_equivalent_ofObservations
    referenceInterval.start referenceInterval.finish scale normalized value firstPositive lastPositive scalePositive
    endpoints.1 endpoints.2 reference source referenceOutput sourceOutput referenceGeometric sourceGeometric
    referenceOutputOriginal sourceOutputOriginal referenceGeometricOriginal sourceGeometricOriginal
    referenceCompared sourceCompared referenceComparedOriginal sourceComparedOriginal).symm

open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Polynomial

/-- Compare an original normalized positive-radius source with its same reduced primitive programme.

The retained Cayley coordinate and original source stages determine the
actual physical map, formal derivative and programme admission. Whole-cell
floor, domain, range and endpoint identities derive from the genuine scalar
guard and reduction equation. Both original heads, geometric observations
and completed controllers are consumed without another source factory.
-/
def reduced_output_equivalent_ofObservations
    {referenceLower referenceUpper referenceNumeratorBound : Rational}
    {referenceBounds : RefinementProgram.RationalBounds (intervalCoefficient (1 / 2) 2)
      referenceLower referenceUpper referenceNumeratorBound}
    (reference : RefinementProgram.RationalSource (intervalCoefficient (1 / 2) 2)
      referenceLower referenceUpper referenceNumeratorBound referenceBounds)
    (value stop : Rational) (halfLe : 1 / 2 ≤ value)
    (stopOriginal : stop = (value - 1) / (value + 1))
    (stopBound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    {endpointLower endpointUpper endpointNumeratorBound : Rational}
    {endpointBounds : RefinementProgram.RationalBounds (intervalCoefficient 1 value)
      endpointLower endpointUpper endpointNumeratorBound}
    (endpoint : RefinementProgram.RationalSource (intervalCoefficient 1 value)
      endpointLower endpointUpper endpointNumeratorBound endpointBounds)
    {sourceCoordinate : Spatial.Coordinate 0 (coordinate stop)}
    (stages : ∀ depth, Local.Primitive.Stage sourceCoordinate depth)
    (program : RefinementProgram)
    (programOriginal : program = Local.Primitive.program stages (of_decide_eq_true rfl) stopBound)
    (expression : RationalPolynomial) (expressionOriginal : expression = parameterMap 1 stop)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Ascending.Rational.Dense.toDense expression.numerator)
    (denominatorOriginal : denominator = Ascending.Rational.Dense.toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative Primitive.unitInterval)
    (sourceOutput targetOutput : CoherentNamed) (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = endpoint.program.output)
    (targetOutputOriginal : targetOutput = program.output)
    (sourceGeometricOriginal : sourceGeometric = endpoint.program.geometric)
    (targetGeometricOriginal : targetGeometric = program.geometric)
    (sourceComparison : NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name)
    (sourceComparisonOriginal : sourceComparison = Comparison.output_equivalent_geometric_ofObservations
      endpoint.program sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal)
    (targetComparison : NamedEquivalent targetOutput.name (PeriodMatrix.geometricNamed targetGeometric).name)
    (targetComparisonOriginal : targetComparison = Comparison.output_equivalent_geometric_ofObservations
      program targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    NamedEquivalent sourceOutput.name targetOutput.name := by
  have domain (time : Rational) (inside : Primitive.unitInterval.Contains time) : expression.Defined ⟨time, 0⟩ := by
    rewrite [expressionOriginal]
    exact (parameterMap_bounds_of_guard stop stopBound time inside.1 inside.2).2.1
  have denominatorReading (time : Rational) : denominator.eval time = 1 - stop * time := by
    rewrite [denominatorOriginal, expressionOriginal]
    change (Ascending.Rational.Dense.toDense (Basic.linear 1 (-stop))).eval time = _
    rewrite [Ascending.Rational.Dense.eval]
    change 1 + time * (-stop + time * 0) = _
    ring1
  have denominatorFloor (time : Rational) (inside : Primitive.unitInterval.Contains time) :
      (1 / 4 : Rational) ≤ denominator.eval time ^ 2 := by
    rewrite [denominatorReading]
    exact (parameterMap_bounds_of_guard stop stopBound time inside.1 inside.2).1
  have range (time : Rational) (inside : Primitive.unitInterval.Contains time) :
      1 / 2 ≤ numerator.eval time / denominator.eval time ∧ numerator.eval time / denominator.eval time ≤ 2 := by
    have bounded := (parameterMap_bounds_of_guard stop stopBound time inside.1 inside.2).2.2
    have reading := expression.dense_eval numerator denominator numeratorOriginal denominatorOriginal time
      (domain time inside)
    rewrite [expressionOriginal] at reading
    rewrite [reading] at bounded
    exact bounded
  have initialReading : numerator.eval 0 / denominator.eval 0 = 1 := by
    have reading := expression.dense_eval numerator denominator numeratorOriginal denominatorOriginal 0
      (domain 0 ⟨by decide, by decide⟩)
    rewrite [expressionOriginal, eval 1 stop 0 (by rewrite [Rat.Fraction.Field.mul_zero_direct]; decide)] at reading
    have initial : ((1 : Rational) + 1 * stop * 0) / (1 - stop * 0) = 1 := by
      rewrite [Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.mul_zero_direct]
      decide
    rewrite [initial] at reading
    exact (congrArg Gaussian.Basic.re reading).symm
  have terminalReading : numerator.eval 1 / denominator.eval 1 = value := by
    have positive : 0 < value + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct
      ((by decide : (0 : Rational) ≤ 1 / 2).trans halfLe) (by decide)
    have reduction : stop * (value + 1) = value - 1 := by
      rewrite [stopOriginal]
      exact Rat.Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'
    have endpointIdentity : value * (1 - stop) = 1 + stop := by
      calc
        _ = value - stop * (value + 1) + stop := by ring1
        _ = 1 + stop := by rewrite [reduction]; ring1
    have guard := parameter_guard_bounds stop stopBound 1 (by decide) (by decide)
    rewrite [Rat.Fraction.Field.mul_one_direct] at guard
    have denominatorPositive := Arithmetic.sub_pos_direct
      (guard.2.trans_lt (by decide : (1 / 3 : Rational) < 1))
    have scalar : ((1 : Rational) + 1 * stop * 1) / (1 - stop * 1) = value := by
      rewrite [Rat.Fraction.Field.one_mul, Rat.Fraction.Field.mul_one_direct]
      apply Rat.Fraction.Field.mul_right_cancel_of_ne denominatorPositive.ne'
      calc
        _ = 1 + stop := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
        _ = _ := endpointIdentity.symm
    have reading := expression.dense_eval numerator denominator numeratorOriginal denominatorOriginal 1
      (domain 1 ⟨by decide, by decide⟩)
    rewrite [expressionOriginal, eval 1 stop 1
      (by rewrite [Rat.Fraction.Field.mul_one_direct]; exact denominatorPositive.ne'), scalar] at reading
    exact (congrArg Gaussian.Basic.re reading).symm
  have initial : ((1 : Rational) - 1 / 2) / (2 - 1 / 2) = Quotient.normalize numerator denominator
      Primitive.unitInterval (-(1 / 2)) (2 / 3) 0 := by
    rewrite [Quotient.normalize_eq]
    change _ = (2 / 3) * (numerator.eval 0 / denominator.eval 0 + -(1 / 2))
    rewrite [initialReading]
    decide
  have terminal : (value - 1 / 2) / (2 - 1 / 2) = Quotient.normalize numerator denominator
      Primitive.unitInterval (-(1 / 2)) (2 / 3) 1 := by
    rewrite [Quotient.normalize_eq]
    change _ = (2 / 3) * (numerator.eval 1 / denominator.eval 1 + -(1 / 2))
    rewrite [terminalReading]
    change (value - 1 / 2) * (2 - 1 / 2)⁻¹ = _
    rewrite [show ((2 : Rational) - 1 / 2)⁻¹ = 2 / 3 by decide]
    ring1
  have admitted : program.Admits (fun time => coordinate stop *
      (2 / (1 - (Affine.line 0 (coordinate stop) time) ^ 2))) := by
    intro depth
    refine ⟨(stages depth).pullback.model, ?_, ?_⟩
    · rewrite [programOriginal]
      rfl
    · intro time lower upper
      have paid := (stages depth).weighted_cell_differential_error_le (by decide) stopBound time lower upper
      rewrite [Gaussian.Basic.sub_zero] at paid
      exact paid
  have physicalAdmitted : program.Admits (fun time => coordinate
      (Primitive.unitInterval.upper - Primitive.unitInterval.lower) *
        (expression.derivativeEval ⟨Primitive.unitInterval.lower +
            (Primitive.unitInterval.upper - Primitive.unitInterval.lower) * time, 0⟩ /
          expression.eval ⟨Primitive.unitInterval.lower +
            (Primitive.unitInterval.upper - Primitive.unitInterval.lower) * time, 0⟩)) := by
    apply admitted.congr
    intro time lower upper
    have point : Primitive.unitInterval.lower + (Primitive.unitInterval.upper - Primitive.unitInterval.lower) * time =
        time := by change (0 : Rational) + (1 - 0) * time = time; ring1
    rewrite [point, show Primitive.unitInterval.upper - Primitive.unitInterval.lower = (1 : Rational) by decide,
      expressionOriginal]
    change _ = (1 : Canonical) * _
    rewrite [Gaussian.Basic.one_mul]
    exact (parameterMap_logarithmic_of_guard 1 stop (by decide) stopBound time lower upper).symm
  exact positive_pullback_output_equivalent_ofObservations (1 / 2) 2 (by decide) (by decide)
    reference 1 value endpoint (2 / 3) (by decide) expression numerator denominator numeratorDerivative
    denominatorDerivative numeratorOriginal denominatorOriginal numeratorDerivativeOriginal
    denominatorDerivativeOriginal
    Primitive.unitInterval values (1 / 4) (by decide) denominatorFloor domain range initial terminal
    program physicalAdmitted
    sourceOutput targetOutput sourceGeometric targetGeometric sourceOutputOriginal targetOutputOriginal
    sourceGeometricOriginal targetGeometricOriginal sourceComparison sourceComparisonOriginal
    targetComparison targetComparisonOriginal

open Purelib.Data.Vector.Basic
open Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.RationalSource (PrimitiveStage)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic

/-- The original positive-radius source retains its exact quotient bounds and signed numerator index. -/
abbrev IntervalSource (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last) :=
  RefinementProgram.RationalSource (intervalCoefficient first last)
    (min first last) (max first last) ((last - first) ^ 2)
    (interval_bounds first last firstPositive lastPositive)

namespace IntervalSource

/-- A positive source with its completed original programme observation is an exact dependent tuple view. -/
abbrev Observed (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last) :=
  (source : IntervalSource first last firstPositive lastPositive) × RefinementProgram.Observation source.program

namespace Observed

variable {first last : Rational} {firstPositive : 0 < first} {lastPositive : 0 < last}

/-- Adopt the same original source and already completed programme observation without another factory. -/
def ofObservations (source : IntervalSource first last firstPositive lastPositive)
    (observation : RefinementProgram.Observation source.program) :
    Observed first last firstPositive lastPositive := ⟨source, observation⟩

/-- Adoption preserves the complete original source and supplied observation tuple on every input. -/
theorem ofObservations_original (source : IntervalSource first last firstPositive lastPositive)
    (observation : RefinementProgram.Observation source.program) :
    ofObservations source observation = (⟨source, observation⟩ : Observed first last firstPositive lastPositive) := by
  exact Eq.trans rfl rfl

/-- Complete only a missing original positive source and its observations through the same adoption branch. -/
def prepare (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last) :
    Observed first last firstPositive lastPositive :=
  let source := intervalSource first last firstPositive lastPositive
  ofObservations source (RefinementProgram.Observation.prepare source.program)

/-- Read the same retained original quotient source and all its coefficient caches. -/
def source (actual : Observed first last firstPositive lastPositive) :
    IntervalSource first last firstPositive lastPositive := actual.1

/-- Read the same completed original programme observation beside its retained source parent. -/
def observation (actual : Observed first last firstPositive lastPositive) :
    RefinementProgram.Observation (source actual).program := actual.2

/-- Read the actual retained original source output head. -/
def output (actual : Observed first last firstPositive lastPositive) : CoherentNamed :=
  (observation actual).output

/-- Read the actual retained original source geometric stream. -/
def geometric (actual : Observed first last firstPositive lastPositive) : GeometricApproximation :=
  (observation actual).geometric

/-- Read the actual completed programme comparison without rebuilding its controller. -/
def comparison (actual : Observed first last firstPositive lastPositive) :
    NamedEquivalent (output actual).name (geometric actual).toApproximation.toNamed :=
  (observation actual).comparison

/-- The retained head belongs to that same original programme. -/
theorem output_original (actual : Observed first last firstPositive lastPositive) :
    output actual = (source actual).program.output := (observation actual).output_original

/-- The retained geometric stream belongs to the same original programme. -/
theorem geometric_original (actual : Observed first last firstPositive lastPositive) :
    geometric actual = (source actual).program.geometric := (observation actual).geometric_original

/-- The completed source comparison retains its exact original programme-observation factory equation. -/
theorem comparison_original (actual : Observed first last firstPositive lastPositive) :
    comparison actual = Comparison.output_equivalent_geometric_ofObservations (source actual).program
      (output actual) (geometric actual) (output_original actual) (geometric_original actual) :=
  (observation actual).comparison_original

/-- Source adoption preserves the same complete original quotient source value. -/
theorem ofObservations_source (source : IntervalSource first last firstPositive lastPositive)
    (observation : RefinementProgram.Observation source.program) :
    (ofObservations source observation).source = source := by
  exact Eq.trans rfl rfl

/-- Source adoption preserves its complete supplied original programme observation. -/
theorem ofObservations_observation (source : IntervalSource first last firstPositive lastPositive)
    (observation : RefinementProgram.Observation source.program) :
    HEq (ofObservations source observation).observation observation := HEq.rfl

/-- Source adoption preserves the exact supplied original output head. -/
theorem ofObservations_output (source : IntervalSource first last firstPositive lastPositive)
    (observation : RefinementProgram.Observation source.program) :
    (ofObservations source observation).output = observation.output := by
  exact Eq.trans rfl rfl

/-- Source adoption preserves the exact supplied original geometric stream. -/
theorem ofObservations_geometric (source : IntervalSource first last firstPositive lastPositive)
    (observation : RefinementProgram.Observation source.program) :
    (ofObservations source observation).geometric = observation.geometric := by
  exact Eq.trans rfl rfl

/-- Source adoption preserves the same complete original comparison controller. -/
theorem ofObservations_comparison (source : IntervalSource first last firstPositive lastPositive)
    (observation : RefinementProgram.Observation source.program) :
    HEq (ofObservations source observation).comparison observation.comparison := HEq.rfl

/-- The complete prepared value agrees with the original source and three-cache construction on every input.

The same original quotient source is computed once. Its head, geometric
stream and comparison are each bound once before the exact nested tuple;
this equation preserves the whole value rather than only output readbacks.
-/
theorem prepare_original (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last) :
    prepare first last firstPositive lastPositive =
      (let source := intervalSource first last firstPositive lastPositive
       let head := source.program.output
       let view := source.program.geometric
       let compared := Comparison.output_equivalent_geometric_ofObservations source.program head view rfl rfl
       ⟨source, ⟨head, rfl, view, rfl, compared, rfl⟩⟩ :
        Observed first last firstPositive lastPositive) := by
  let source := intervalSource first last firstPositive lastPositive
  exact congrArg (fun actual : RefinementProgram.Observation source.program =>
    (⟨source, actual⟩ : Observed first last firstPositive lastPositive))
      (RefinementProgram.Observation.prepare_original source.program)

/-- The supplied original ordered rows determine the actual two-step endpoint path. -/
private def physical (middle last : Rational) : Data.Vector Interval 2 :=
  .cons ⟨1, middle⟩ (.cons ⟨middle, last⟩ .nil)

/-- Each step retains its actual row index and both original physical endpoint equations. -/
private abbrev Step (middle last first finish : Rational) :=
  {index : Fin 2 // (physical middle last |>.get index).start = first ∧
    (physical middle last |>.get index).finish = finish}

/-- The original finite path traverses one to its retained middle endpoint and then the actual input. -/
private def path (middle last : Rational) : Data.List.Path (Step middle last) (fun _ => True) 1 [middle, last] :=
  .cons ⟨0, ⟨rfl, rfl⟩⟩ (.cons ⟨1, ⟨rfl, rfl⟩⟩ (.nil last True.intro))

/-- Genuine positive row bounds sew both retained output heads against the same whole source.

The actual common-reference primitive stages and both original row banks
are supplied. Only the missing ordered whole folds and their observed-fold
controller are constructed; all admissions and the paid comparison derive
from the true enclosing interval and original quotient bounds.
-/
def joined_output_equivalent_ofObservations (middle last : Rational)
    (middlePositive : 0 < middle) (lastPositive : 0 < last)
    (left : Observed 1 middle (of_decide_eq_true rfl) middlePositive)
    (right : Observed middle last middlePositive lastPositive)
    (whole : Observed 1 last (of_decide_eq_true rfl) lastPositive)
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (reference : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (middleInside : outerFirst ≤ middle ∧ middle ≤ outerLast)
    (lastInside : outerFirst ≤ last ∧ last ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage reference depth) :
    NamedEquivalent (Observed.output whole).name
      (CoherentNamed.add (Observed.output left) (Observed.output right)).name := by
  let intervals := physical middle last
  let floors : Data.Vector Rational 2 := .cons (min 1 middle) (.cons (min middle last) .nil)
  let ceilings : Data.Vector Rational 2 := .cons (max 1 middle) (.cons (max middle last) .nil)
  let numeratorBounds : Data.Vector Rational 2 := .cons ((middle - 1) ^ 2) (.cons ((last - middle) ^ 2) .nil)
  let bounds (index : Fin 2) :
      RefinementProgram.RationalBounds
        (intervalCoefficient (intervals.get index).start
          (intervals.get index).finish)
        (floors.get index) (ceilings.get index) (numeratorBounds.get index) :=
    Fin.cases (interval_bounds 1 middle (of_decide_eq_true rfl) middlePositive)
      (fun rest => Fin.cases (interval_bounds middle last middlePositive lastPositive)
        (fun impossible => Fin.elim0 impossible) rest) index
  let sources : Data.Vector.DependentVector (fun index : Fin 2 =>
      RefinementProgram.RationalSource
        (intervalCoefficient (intervals.get index).start
          (intervals.get index).finish)
        (floors.get index) (ceilings.get index) (numeratorBounds.get index) (bounds index)) :=
    .cons (Observed.source left) (.cons (Observed.source right) .nil)
  let programs := vectorOfFn (fun index : Fin 2 => (sources.get index).program)
  let heads : Data.Vector CoherentNamed 2 := .cons (Observed.output left) (.cons (Observed.output right) .nil)
  let geometries : Data.Vector GeometricApproximation 2 :=
    .cons (Observed.geometric left) (.cons (Observed.geometric right) .nil)
  have headsOriginal (index : Fin 2) : heads.get index = (programs.get index).output := by
    rewrite [vectorOfFn_apply]
    exact Fin.cases (Observed.output_original left)
      (fun rest => Fin.cases (Observed.output_original right) (fun impossible => Fin.elim0 impossible) rest) index
  have geometriesOriginal (index : Fin 2) : geometries.get index = (programs.get index).geometric := by
    rewrite [vectorOfFn_apply]
    exact Fin.cases (Observed.geometric_original left)
      (fun rest => Fin.cases (Observed.geometric_original right) (fun impossible => Fin.elim0 impossible) rest) index
  let comparisons (index : Fin 2) : NamedEquivalent
      (heads.get index).name (geometries.get index).toApproximation.toNamed :=
    Fin.cases (Observed.comparison left)
      (fun rest => Fin.cases (Observed.comparison right) (fun impossible => Fin.elim0 impossible) rest) index
  have comparisonsOriginal (index : Fin 2) : comparisons index =
      Comparison.output_equivalent_geometric_ofObservations (programs.get index)
        (heads.get index) (geometries.get index) (headsOriginal index) (geometriesOriginal index) :=
    Fin.cases (Observed.comparison_original left)
      (fun rest => Fin.cases (Observed.comparison_original right) (fun impossible => Fin.elim0 impossible) rest) index
  have contained (index : Fin 2) :
      (outerFirst ≤ (intervals.get index).start ∧
        (intervals.get index).start ≤ outerLast) ∧
      (outerFirst ≤ (intervals.get index).finish ∧
        (intervals.get index).finish ≤ outerLast) :=
    Fin.cases ⟨oneInside, middleInside⟩
      (fun rest => Fin.cases ⟨middleInside, lastInside⟩ (fun impossible => Fin.elim0 impossible) rest) index
  let positions : List (Fin 2) := [0, 1]
  let output := Sum.sumList (positions.map heads.get)
  let geometric := Sum.geometricList (positions.map geometries.get)
  let compared := Sum.equivalent_geometric_ofHeadComparisons
    heads.get geometries.get comparisons positions output geometric rfl rfl
  have actual := positive_interval_path_output_equivalent_ofObservations
    (path middle last) (fun point => point)
    (fun entry => intervals.get entry.val) (fun entry => programs.get entry.val)
    (fun index => ((path middle last).step index).property.1)
    (fun index => ((path middle last).step index).property.2)
    outerFirst outerLast outerPositive outerOrdered reference
    (fun index => floors.get ((path middle last).step index).val)
    (fun index => ceilings.get ((path middle last).step index).val)
    (fun index => numeratorBounds.get ((path middle last).step index).val)
    (fun index => bounds ((path middle last).step index).val)
    (fun index => sources.get ((path middle last).step index).val)
    (fun index => vectorOfFn_apply _ ((path middle last).step index).val)
    (fun index => contained ((path middle last).step index).val)
    ⟨1, last⟩ (Observed.source whole) rfl rfl oneInside lastInside stages (path middle last).positions rfl
    programs.get positions rfl (Observed.source whole).program rfl
    heads.get geometries.get headsOriginal geometriesOriginal
    (Observed.output whole) output (Observed.geometric whole) geometric
    (Observed.output_original whole) (Observed.geometric_original whole) rfl rfl
    comparisons comparisonsOriginal (Observed.comparison whole) (Observed.comparison_original whole) compared rfl
  have tail := Congruence.coherentAdd_respects (Observed.output left) (Observed.output left)
    (CoherentNamed.add (Observed.output right) (CoherentNamed.Coherence.exact 0)) (Observed.output right)
    (NamedEquivalent.refl _) (Add.coherentAdd_zero_right (Observed.output right))
  exact actual.trans tail

end Observed

end IntervalSource

namespace DyadicSource

/-- A dyadic observation retains the nine original ordered source, programme and path caches.

The final controller carries its exact original finite-source factory
identity. The supplied unit source and its three completed observations
remain distinct inputs; this is a reducible tuple view, not another source,
path, output or logarithm model.
-/
abbrev Observed (unit : DyadicSource 1) (unitHead : CoherentNamed)
    (unitView : GeometricApproximation)
    (unitOriginal : unitHead = unit.program.output)
    (unitViewOriginal : unitView = unit.program.geometric)
    (unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed)
    (unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
      unit.program unitHead unitView unitOriginal unitViewOriginal) (count : Nat) :=
  (source : {actual : DyadicSource count // actual = intervalSource 1 (Basic.power count)
    (of_decide_eq_true rfl) (Basic.power_pos count)}) ×
  (head : {actual : CoherentNamed // actual = source.val.program.output}) ×
  (geometric : {actual : GeometricApproximation // actual = source.val.program.geometric}) ×
  (compared : {actual : NamedEquivalent head.val.name geometric.val.toApproximation.toNamed //
    actual = Comparison.output_equivalent_geometric_ofObservations
      source.val.program head.val geometric.val head.property geometric.property}) ×
  (path : {actual : Data.List.Path Basic.Doubling (fun _ => True) 1 (Basic.vertices 1 count) //
    actual = Basic.path 1 (of_decide_eq_true rfl) count}) ×
  (positions : {actual : List (Fin (Basic.vertices 1 count).length) // actual = path.val.positions}) ×
  (fold : {actual : CoherentNamed // actual = Sum.sumList (positions.val.map fun _ => unitHead)}) ×
  (view : {actual : GeometricApproximation //
    actual = Sum.geometricList (positions.val.map fun _ => unitView)}) ×
  {reading : NamedEquivalent head.val.name fold.val.name //
    reading = dyadic_output_equivalent_ofObservations count source.val unit positions.val
      (positions.property.trans (congrArg Data.List.Path.positions path.property))
      head.val unitHead fold.val geometric.val unitView view.val
      head.property unitOriginal geometric.property unitViewOriginal fold.property view.property
      compared.val unitCompared compared.property unitComparedOriginal}

namespace Observed

variable {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
variable {unitOriginal : unitHead = unit.program.output}
variable {unitViewOriginal : unitView = unit.program.geometric}
variable {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
variable {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitHead unitView unitOriginal unitViewOriginal}

/-- Adopt every completed original dyadic stage with its exact programme, order and factory certificates.

The supplied source, output, geometric stream, controllers, path and folds
are stored directly in their original order. No programme, observation,
ordered fold or finite-source comparison factory runs during adoption.
-/
def ofCaches {count : Nat} (source : DyadicSource count)
    (sourceOriginal : source = intervalSource 1 (Basic.power count)
      (of_decide_eq_true rfl) (Basic.power_pos count))
    (head : CoherentNamed) (geometric : GeometricApproximation)
    (headOriginal : head = source.program.output) (geometricOriginal : geometric = source.program.geometric)
    (compared : NamedEquivalent head.name geometric.toApproximation.toNamed)
    (comparedOriginal : compared = Comparison.output_equivalent_geometric_ofObservations
      source.program head geometric headOriginal geometricOriginal)
    (path : Data.List.Path Basic.Doubling (fun _ => True) 1 (Basic.vertices 1 count))
    (pathOriginal : path = Basic.path 1 (of_decide_eq_true rfl) count)
    (positions : List (Fin (Basic.vertices 1 count).length)) (positionsOriginal : positions = path.positions)
    (fold : CoherentNamed) (view : GeometricApproximation)
    (foldOriginal : fold = Sum.sumList (positions.map fun _ => unitHead))
    (viewOriginal : view = Sum.geometricList (positions.map fun _ => unitView))
    (reading : NamedEquivalent head.name fold.name)
    (readingOriginal : reading = dyadic_output_equivalent_ofObservations count source unit positions
      (positionsOriginal.trans (congrArg Data.List.Path.positions pathOriginal))
      head unitHead fold geometric unitView view headOriginal unitOriginal geometricOriginal unitViewOriginal
      foldOriginal viewOriginal compared unitCompared comparedOriginal unitComparedOriginal) :
    Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count :=
  ⟨⟨source, sourceOriginal⟩, ⟨head, headOriginal⟩, ⟨geometric, geometricOriginal⟩,
    ⟨compared, comparedOriginal⟩, ⟨path, pathOriginal⟩, ⟨positions, positionsOriginal⟩,
    ⟨fold, foldOriginal⟩, ⟨view, viewOriginal⟩, ⟨reading, readingOriginal⟩⟩

/-- Complete only missing original dyadic observations and their actual ordered unit folds once.

The programme head, geometric stream, controller, physical path, positions
and two folds are each bound once. The genuine original finite primitive
estimate constructs the final comparison from those same saved values.
-/
def prepare (count : Nat) :
    Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count :=
  let source := intervalSource 1 (Basic.power count) (of_decide_eq_true rfl) (Basic.power_pos count)
  let head := source.program.output
  let geometric := source.program.geometric
  let compared := Comparison.output_equivalent_geometric_ofObservations source.program head geometric rfl rfl
  let path := Basic.path 1 (of_decide_eq_true rfl) count
  let positions := path.positions
  let fold := Sum.sumList (positions.map fun _ => unitHead)
  let view := Sum.geometricList (positions.map fun _ => unitView)
  let reading := dyadic_output_equivalent_ofObservations count source unit positions rfl
    head unitHead fold geometric unitView view rfl unitOriginal rfl unitViewOriginal rfl rfl
    compared unitCompared rfl unitComparedOriginal
  ofCaches source rfl head geometric rfl rfl compared rfl path rfl positions rfl
    fold view rfl rfl reading rfl

/-- Read the retained original positive source and every rational constructor cache. -/
def source {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : DyadicSource count := actual.1.val

/-- Read the same completed original output head. -/
def output {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : CoherentNamed := actual.2.1.val

/-- Read the same retained original whole geometric stream. -/
def geometric {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : GeometricApproximation := actual.2.2.1.val

/-- Read the same completed original output-to-geometric controller. -/
def comparison {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    NamedEquivalent (output actual).name (geometric actual).toApproximation.toNamed := actual.2.2.2.1.val

/-- Read the original finite doubling path beside its original source. -/
def path {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    Data.List.Path Basic.Doubling (fun _ => True) 1 (Basic.vertices 1 count) := actual.2.2.2.2.1.val

/-- Read the same retained ordered bounded occurrences. -/
def positions {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : List (Fin (Basic.vertices 1 count).length) :=
  actual.2.2.2.2.2.1.val

/-- Read the same whole fold of the supplied original unit head. -/
def unitOutput {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : CoherentNamed := actual.2.2.2.2.2.2.1.val

/-- Read the same whole geometric fold of that original unit stream. -/
def unitGeometric {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : GeometricApproximation := actual.2.2.2.2.2.2.2.1.val

/-- The retained output belongs to the same original rational-source programme. -/
theorem output_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : output actual = (source actual).program.output := actual.2.1.property

/-- The retained geometric stream belongs to that same original programme. -/
theorem geometric_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    geometric actual = (source actual).program.geometric := actual.2.2.1.property

/-- The retained controller preserves its exact original saved-observation factory. -/
theorem comparison_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    comparison actual = Comparison.output_equivalent_geometric_ofObservations
      (source actual).program (output actual) (geometric actual) (output_original actual) (geometric_original actual) :=
  actual.2.2.2.1.property

/-- The original whole unit fold preserves its actual occurrence order and supplied head. -/
theorem unitOutput_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    unitOutput actual = Sum.sumList ((positions actual).map fun _ => unitHead) := actual.2.2.2.2.2.2.1.property

/-- Read the genuine already-completed source-to-unit-fold comparison. -/
def sourceComparison {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    NamedEquivalent (output actual).name (unitOutput actual).name := actual.2.2.2.2.2.2.2.2.val

/-- The retained rational source is the same original positive interval construction. -/
theorem source_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    source actual = intervalSource 1 (Basic.power count) (of_decide_eq_true rfl) (Basic.power_pos count) :=
  actual.1.property

/-- The retained physical path is the same original canonical finite doubling path. -/
theorem path_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : path actual = Basic.path 1 (of_decide_eq_true rfl) count :=
  actual.2.2.2.2.1.property

/-- The retained positions belong to that same saved physical path. -/
theorem positions_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) : positions actual = (path actual).positions :=
  actual.2.2.2.2.2.1.property

/-- The geometric unit fold preserves the same supplied stream and actual occurrence order. -/
theorem unitGeometric_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    unitGeometric actual = Sum.geometricList ((positions actual).map fun _ => unitView) :=
  actual.2.2.2.2.2.2.2.1.property

/-- The saved source-to-unit comparison retains its genuine original finite-source factory identity. -/
theorem sourceComparison_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    sourceComparison actual = dyadic_output_equivalent_ofObservations count (source actual) unit
      (positions actual) ((positions_original actual).trans (congrArg Data.List.Path.positions (path_original actual)))
      (output actual) unitHead (unitOutput actual) (geometric actual) unitView (unitGeometric actual)
      (output_original actual) unitOriginal (geometric_original actual) unitViewOriginal
      (unitOutput_original actual) (unitGeometric_original actual)
      (comparison actual) unitCompared (comparison_original actual) unitComparedOriginal :=
  actual.2.2.2.2.2.2.2.2.property

/-- An all-one occurrence word accumulates its actual finite length. -/
private theorem count_accumulator {Index : Type} : (values : List Index) → (initial : Int) →
    (values.map (fun _ => (1 : Int))).foldl Int.add initial = initial + (values.length : Int)
  | [], initial => by change initial = initial + 0; omega0
  | _head :: tail, initial => by
      change (tail.map (fun _ => (1 : Int))).foldl Int.add (initial + 1) = initial + ((tail.length + 1 : Nat) : Int)
      exact (count_accumulator tail (initial + 1)).trans (by omega0)

/-- The same retained physical positions derive their integer count internally. -/
theorem count_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count) :
    ((positions actual).map fun _ => (1 : Int)).foldl Int.add 0 = (count : Int) := by
  have length : (positions actual).length = count :=
    (congrArg List.length actual.2.2.2.2.2.1.property).trans
      ((path actual).positions_length.trans (Basic.vertices_length 1 count))
  exact (count_accumulator (positions actual) 0).trans
    ((Int.zero_add _).trans (congrArg (fun value : Nat => (value : Int)) length))

section

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {reference : RefinementProgram}
variable {localProgram : RefinementProgram}
variable {first : Rational → Canonical}
variable {second : Rational → Canonical}
variable {third : Rational → Canonical}
variable {referenceAdmitted : reference.Admits first}
variable {unitAdmitted : unit.program.Admits second}
variable {reduced : Canonical}
variable {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
variable {bound : normSq reduced ≤ 1 / 9}
variable {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
variable {localStages : ∀ depth, Primitive.Stage sourceCoordinate depth}
variable {localProgramOriginal : localProgram = Primitive.program localStages (of_decide_eq_true rfl) bound}
variable {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Affine.line 0 (reduced - 0) time) ^ 2)) = third time}
variable {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
variable {map : Rational → Rational}
variable {tangent : Rational → Rational}
variable {initial : Rational}
variable {terminal : Rational}
variable {initial_eq : map 0 = initial}
variable {terminal_eq : map 1 = terminal}
variable {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
variable {tangentBound : Rational}
variable {displacementBound : Rational}
variable {remainderBound : Rational}
variable {tangentNonnegative : 0 ≤ tangentBound}
variable {remainderNonnegative : 0 ≤ remainderBound}
variable {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
variable {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
variable {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
variable {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
variable {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
variable {payment : Rational}
variable {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
variable {localHead : CoherentNamed}
variable {localGeometric : GeometricApproximation}
variable {localHeadOriginal : localHead = localProgram.output}
variable {localGeometricOriginal : localGeometric = localProgram.geometric}
variable {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
variable {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
variable {localSource : GeometricApproximation}
variable {localSourceOriginal : localSource = Primitive.source reduced bound}
variable {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
variable {primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
variable {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
variable {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
variable {unitMeaning : NamedEquivalent unitHead.name localHead.name}
variable {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning}
variable {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
variable {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning}

/-- The saved original dyadic source reads its actual finite coefficient times the calibrated logarithm-of-two stream.

The retained physical path and positions derive the integer count. The
same completed source-to-unit controller and ordered unit output fold are
composed with a genuinely constructed original calibration; no desired
unit reading, count or programme/output equation is an input.
-/
def reading {count : Nat} (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count)
    (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (_rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal) :
    NamedEquivalent (output actual).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((count : Int) : Canonical)) periodName).name := by
  have period := Sum.periods_ofObservations
    (fun _index : Fin (Basic.vertices 1 count).length => unitHead) (fun _index => (1 : Int))
    periodName (fun _index => row) (positions actual) (unitOutput actual) (unitOutput_original actual)
  have coefficient := count_original actual
  exact (sourceComparison actual).trans
    (Eq.ndrec (motive := fun value : Int => NamedEquivalent (unitOutput actual).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (value : Canonical)) periodName).name)
      period coefficient)

/-- The all-input reading preserves the complete original source, ordered period-fold and integer-transport branch.

Both original observation banks and the genuine calibration are retained.
The equation identifies the entire operational comparison, including its
actual period-fold controller, rather than only its endpoints.
-/
theorem reading_original {count : Nat} (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
      unitCompared unitComparedOriginal count)
    (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal) :
    reading
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      actual calibration periodName periodOriginal row rowOriginal =
  (let row := Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal
   let period := Sum.periods_ofObservations
     (fun _index : Fin (Basic.vertices 1 count).length => unitHead) (fun _index => (1 : Int))
     periodName (fun _index => row) (positions actual) (unitOutput actual) (unitOutput_original actual)
   (sourceComparison actual).trans
     (Eq.ndrec (motive := fun value : Int => NamedEquivalent (unitOutput actual).name
       (CoherentNamed.mul (CoherentNamed.Coherence.exact (value : Canonical)) periodName).name)
       period (count_original actual))) := by
  cases rowOriginal
  exact Eq.trans rfl rfl

end

/-- Cache adoption agrees with the complete original nine-stage tuple for every input.

The equation retains all supplied values, their order and exact source,
programme, path and finite comparison provenance. It does not replace
original observations by merely equal programme readbacks.
-/
theorem ofCaches_original {count : Nat} (source : DyadicSource count)
    (sourceOriginal : source = intervalSource 1 (Basic.power count)
      (of_decide_eq_true rfl) (Basic.power_pos count))
    (head : CoherentNamed) (geometric : GeometricApproximation)
    (headOriginal : head = source.program.output) (geometricOriginal : geometric = source.program.geometric)
    (compared : NamedEquivalent head.name geometric.toApproximation.toNamed)
    (comparedOriginal : compared = Comparison.output_equivalent_geometric_ofObservations
      source.program head geometric headOriginal geometricOriginal)
    (path : Data.List.Path Basic.Doubling (fun _ => True) 1 (Basic.vertices 1 count))
    (pathOriginal : path = Basic.path 1 (of_decide_eq_true rfl) count)
    (positions : List (Fin (Basic.vertices 1 count).length)) (positionsOriginal : positions = path.positions)
    (fold : CoherentNamed) (view : GeometricApproximation)
    (foldOriginal : fold = Sum.sumList (positions.map fun _ => unitHead))
    (viewOriginal : view = Sum.geometricList (positions.map fun _ => unitView))
    (reading : NamedEquivalent head.name fold.name)
    (readingOriginal : reading = dyadic_output_equivalent_ofObservations count source unit positions
      (positionsOriginal.trans (congrArg Data.List.Path.positions pathOriginal))
      head unitHead fold geometric unitView view headOriginal unitOriginal geometricOriginal unitViewOriginal
      foldOriginal viewOriginal compared unitCompared comparedOriginal unitComparedOriginal) :
    ofCaches source sourceOriginal head geometric headOriginal geometricOriginal
      compared comparedOriginal path pathOriginal positions positionsOriginal
      fold view foldOriginal viewOriginal reading readingOriginal =
      (⟨⟨source, sourceOriginal⟩, ⟨head, headOriginal⟩, ⟨geometric, geometricOriginal⟩,
    ⟨compared, comparedOriginal⟩, ⟨path, pathOriginal⟩, ⟨positions, positionsOriginal⟩,
    ⟨fold, foldOriginal⟩, ⟨view, viewOriginal⟩, ⟨reading, readingOriginal⟩⟩ :
        Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count) := by
  exact Eq.trans rfl rfl

/-- Preparation preserves the complete original whole construction for every unit bank and count.

Every original executable stage remains let-bound once before it enters
the exact tuple. The completed comparison comes from the original finite
source estimate on the same saved path, heads and folds.
-/
theorem prepare_original (count : Nat) :
    prepare (unit := unit) (unitHead := unitHead) (unitView := unitView)
      (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal) count =
    (let source := intervalSource 1 (Basic.power count) (of_decide_eq_true rfl) (Basic.power_pos count)
  let head := source.program.output
  let geometric := source.program.geometric
  let compared := Comparison.output_equivalent_geometric_ofObservations source.program head geometric rfl rfl
  let path := Basic.path 1 (of_decide_eq_true rfl) count
  let positions := path.positions
  let fold := Sum.sumList (positions.map fun _ => unitHead)
  let view := Sum.geometricList (positions.map fun _ => unitView)
  let reading := dyadic_output_equivalent_ofObservations count source unit positions rfl
    head unitHead fold geometric unitView view rfl unitOriginal rfl unitViewOriginal rfl rfl
    compared unitCompared rfl unitComparedOriginal
  ⟨⟨source, rfl⟩, ⟨head, rfl⟩, ⟨geometric, rfl⟩, ⟨compared, rfl⟩, ⟨path, rfl⟩,
    ⟨positions, rfl⟩, ⟨fold, rfl⟩, ⟨view, rfl⟩, ⟨reading, rfl⟩⟩ :
      Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count) := by
  exact Eq.trans rfl rfl

end Observed

/-- A reversed dyadic observation retains its same forward parent and genuine original opposite source.

Both independent original programmes and their observations remain saved.
The final cancellation is certified by the actual coefficient-reversal
factory; neither a negative programme nor an output balance is an input.
-/
abbrev Reversed {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
    {unitOriginal : unitHead = unit.program.output} {unitViewOriginal : unitView = unit.program.geometric}
    {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
    {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
      unit.program unitHead unitView unitOriginal unitViewOriginal} {count : Nat}
    (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count) :=
  (source : {actual : IntervalSource (Basic.power count) 1 (Basic.power_pos count) (of_decide_eq_true rfl) //
    actual = intervalSource (Basic.power count) 1 (Basic.power_pos count) (of_decide_eq_true rfl)}) ×
  (head : {actual : CoherentNamed // actual = source.val.program.output}) ×
  (geometric : {actual : GeometricApproximation // actual = source.val.program.geometric}) ×
  (compared : {actual : NamedEquivalent head.val.name geometric.val.toApproximation.toNamed //
    actual = Comparison.output_equivalent_geometric_ofObservations
      source.val.program head.val geometric.val head.property geometric.property}) ×
  {cancelled : NamedEquivalent (CoherentNamed.add (Observed.output forward) head.val).name
      (CoherentNamed.Coherence.exact 0).name //
    cancelled = RefinementProgram.Admits.reverse_output_zero_ofHeadComparisons
      (Observed.source forward).admitted source.val.admitted
      (fun time lower upper => interval_reversed 1 (Basic.power count)
        (of_decide_eq_true rfl) (Basic.power_pos count) time lower upper)
      (Observed.output forward) head.val (Observed.geometric forward) geometric.val
      (Observed.output_original forward) head.property (Observed.geometric_original forward) geometric.property
      (Observed.comparison forward) compared.val (Observed.comparison_original forward) compared.property}

namespace Reversed

variable {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
variable {unitOriginal : unitHead = unit.program.output} {unitViewOriginal : unitView = unit.program.geometric}
variable {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
variable {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitHead unitView unitOriginal unitViewOriginal} {count : Nat}
variable (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal
  unitCompared unitComparedOriginal count)

/-- Adopt actual original reversed observations and derive cancellation through the same saved forward caches. -/
def ofCaches
    (source : IntervalSource (Basic.power count) 1 (Basic.power_pos count) (of_decide_eq_true rfl))
    (sourceOriginal : source = intervalSource (Basic.power count) 1
      (Basic.power_pos count) (of_decide_eq_true rfl))
    (head : CoherentNamed) (geometric : GeometricApproximation)
    (headOriginal : head = source.program.output) (geometricOriginal : geometric = source.program.geometric)
    (compared : NamedEquivalent head.name geometric.toApproximation.toNamed)
    (comparedOriginal : compared = Comparison.output_equivalent_geometric_ofObservations
      source.program head geometric headOriginal geometricOriginal) : Reversed forward :=
  let cancelled := RefinementProgram.Admits.reverse_output_zero_ofHeadComparisons
    (Observed.source forward).admitted source.admitted
    (fun time lower upper => interval_reversed 1 (Basic.power count)
      (of_decide_eq_true rfl) (Basic.power_pos count) time lower upper)
    (Observed.output forward) head (Observed.geometric forward) geometric
    (Observed.output_original forward) headOriginal (Observed.geometric_original forward) geometricOriginal
    (Observed.comparison forward) compared (Observed.comparison_original forward) comparedOriginal
  ⟨⟨source, sourceOriginal⟩, ⟨head, headOriginal⟩, ⟨geometric, geometricOriginal⟩,
    ⟨compared, comparedOriginal⟩, ⟨cancelled, rfl⟩⟩

/-- Complete only missing original reverse-source observations through the same retained-cache branch. -/
def prepare : Reversed forward :=
  let source := intervalSource (Basic.power count) 1 (Basic.power_pos count) (of_decide_eq_true rfl)
  let program := source.program
  let head := program.output
  let geometric := program.geometric
  let compared := Comparison.output_equivalent_geometric_ofObservations program head geometric rfl rfl
  ofCaches forward source rfl head geometric rfl rfl compared rfl

/-- Adoption preserves the complete original reversed-source and cancellation construction on every input. -/
theorem ofCaches_original
    (source : IntervalSource (Basic.power count) 1 (Basic.power_pos count) (of_decide_eq_true rfl))
    (sourceOriginal : source = intervalSource (Basic.power count) 1
      (Basic.power_pos count) (of_decide_eq_true rfl))
    (head : CoherentNamed) (geometric : GeometricApproximation)
    (headOriginal : head = source.program.output) (geometricOriginal : geometric = source.program.geometric)
    (compared : NamedEquivalent head.name geometric.toApproximation.toNamed)
    (comparedOriginal : compared = Comparison.output_equivalent_geometric_ofObservations
      source.program head geometric headOriginal geometricOriginal) :
    ofCaches forward source sourceOriginal head geometric headOriginal geometricOriginal compared comparedOriginal =
    (
      let cancelled := RefinementProgram.Admits.reverse_output_zero_ofHeadComparisons
        (Observed.source forward).admitted source.admitted
        (fun time lower upper => interval_reversed 1 (Basic.power count)
          (of_decide_eq_true rfl) (Basic.power_pos count) time lower upper)
        (Observed.output forward) head (Observed.geometric forward) geometric
        (Observed.output_original forward) headOriginal (Observed.geometric_original forward) geometricOriginal
        (Observed.comparison forward) compared (Observed.comparison_original forward) comparedOriginal
      ⟨⟨source, sourceOriginal⟩, ⟨head, headOriginal⟩, ⟨geometric, geometricOriginal⟩,
        ⟨compared, comparedOriginal⟩, ⟨cancelled, rfl⟩⟩ : Reversed forward) := by
  exact Eq.trans rfl rfl

/-- Preparation preserves the complete previous original reversed construction for every forward bank.

The independent backward source, output, geometric stream and controller
are each completed once before the actual coefficient-reversal factory.
The equation retains their exact values and original cancellation data.
-/
theorem prepare_original : prepare forward =
    (
      let source := intervalSource (Basic.power count) 1 (Basic.power_pos count) (of_decide_eq_true rfl)
      let program := source.program
      let head := program.output
      let geometric := program.geometric
      let compared := Comparison.output_equivalent_geometric_ofObservations program head geometric rfl rfl
      let cancelled := RefinementProgram.Admits.reverse_output_zero_ofHeadComparisons
        (Observed.source forward).admitted source.admitted
        (fun time lower upper => interval_reversed 1 (Basic.power count)
          (of_decide_eq_true rfl) (Basic.power_pos count) time lower upper)
        (Observed.output forward) head (Observed.geometric forward) geometric
        (Observed.output_original forward) rfl (Observed.geometric_original forward) rfl
        (Observed.comparison forward) compared (Observed.comparison_original forward) rfl
      ⟨⟨source, rfl⟩, ⟨head, rfl⟩, ⟨geometric, rfl⟩,
        ⟨compared, rfl⟩, ⟨cancelled, rfl⟩⟩ : Reversed forward) := by
  exact Eq.trans rfl rfl

variable {forward}

/-- Read the same actual original opposite interval source. -/
def source (actual : Reversed forward) :
    IntervalSource (Basic.power count) 1 (Basic.power_pos count) (of_decide_eq_true rfl) := actual.1.val

/-- Read the same completed original reversed output head. -/
def output (actual : Reversed forward) : CoherentNamed := actual.2.1.val

/-- Read the same retained original reversed geometric stream. -/
def geometric (actual : Reversed forward) : GeometricApproximation := actual.2.2.1.val

/-- Read the same completed original reversed output-to-geometric controller. -/
def comparison (actual : Reversed forward) :
    NamedEquivalent (output actual).name (geometric actual).toApproximation.toNamed := actual.2.2.2.1.val

/-- Read the same genuinely derived cancellation against the retained original forward head. -/
def cancellation (actual : Reversed forward) :
    NamedEquivalent (CoherentNamed.add (Observed.output forward) (output actual)).name
      (CoherentNamed.Coherence.exact 0).name := actual.2.2.2.2.val

/-- The reversed head belongs to its same actual original programme. -/
theorem output_original (actual : Reversed forward) :
    output actual = (source actual).program.output := actual.2.1.property

/-- The reversed geometric stream belongs to that same original programme. -/
theorem geometric_original (actual : Reversed forward) :
    geometric actual = (source actual).program.geometric := actual.2.2.1.property

/-- The reversed controller retains the exact original saved-observation factory. -/
theorem comparison_original (actual : Reversed forward) :
    comparison actual = Comparison.output_equivalent_geometric_ofObservations
      (source actual).program (output actual) (geometric actual) (output_original actual) (geometric_original actual) :=
  actual.2.2.2.1.property

/-- The actual reversed source retains its original opposite positive-interval factory. -/
theorem source_original (actual : Reversed forward) :
    source actual = intervalSource (Basic.power count) 1 (Basic.power_pos count) (of_decide_eq_true rfl) :=
  actual.1.property

/-- Cancellation retains the genuine original coefficient-reversal factory on both saved observations. -/
theorem cancellation_original (actual : Reversed forward) :
    cancellation actual = RefinementProgram.Admits.reverse_output_zero_ofHeadComparisons
      (Observed.source forward).admitted (source actual).admitted
      (fun time lower upper => interval_reversed 1 (Basic.power count)
        (of_decide_eq_true rfl) (Basic.power_pos count) time lower upper)
      (Observed.output forward) (output actual) (Observed.geometric forward) (geometric actual)
      (Observed.output_original forward) (output_original actual)
      (Observed.geometric_original forward) (geometric_original actual)
      (Observed.comparison forward) (comparison actual)
      (Observed.comparison_original forward) (comparison_original actual) := actual.2.2.2.2.property

section

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {reference : RefinementProgram}
variable {localProgram : RefinementProgram}
variable {first : Rational → Canonical}
variable {second : Rational → Canonical}
variable {third : Rational → Canonical}
variable {referenceAdmitted : reference.Admits first}
variable {unitAdmitted : unit.program.Admits second}
variable {reduced : Canonical}
variable {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
variable {bound : normSq reduced ≤ 1 / 9}
variable {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
variable {localStages : ∀ depth, Primitive.Stage sourceCoordinate depth}
variable {localProgramOriginal : localProgram = Primitive.program localStages (of_decide_eq_true rfl) bound}
variable {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Affine.line 0 (reduced - 0) time) ^ 2)) = third time}
variable {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
variable {map : Rational → Rational}
variable {tangent : Rational → Rational}
variable {initial : Rational}
variable {terminal : Rational}
variable {initial_eq : map 0 = initial}
variable {terminal_eq : map 1 = terminal}
variable {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
variable {tangentBound : Rational}
variable {displacementBound : Rational}
variable {remainderBound : Rational}
variable {tangentNonnegative : 0 ≤ tangentBound}
variable {remainderNonnegative : 0 ≤ remainderBound}
variable {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
variable {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
variable {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
variable {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
variable {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
variable {payment : Rational}
variable {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
variable {localHead : CoherentNamed}
variable {localGeometric : GeometricApproximation}
variable {localHeadOriginal : localHead = localProgram.output}
variable {localGeometricOriginal : localGeometric = localProgram.geometric}
variable {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
variable {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
variable {localSource : GeometricApproximation}
variable {localSourceOriginal : localSource = Primitive.source reduced bound}
variable {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
variable {primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
variable {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
variable {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
variable {unitMeaning : NamedEquivalent unitHead.name localHead.name}
variable {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning}
variable {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
variable {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal)

/-- The retained reversed source has the negative reading of its genuinely calibrated original forward bank.

The complete original cancellation controller supplies reversal. The same
forward source, ordered count fold, unit row and calibration derive its
reading internally; no desired output or count relation is an input.
-/
def reading (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal
    unitCompared unitComparedOriginal count) (actual : Reversed forward) :
    NamedEquivalent (output actual).name
      (CoherentNamed.neg (CoherentNamed.mul (CoherentNamed.Coherence.exact ((count : Int) : Canonical))
        periodName)).name :=
  let forwardMeaning := Observed.reading
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      forward calibration periodName periodOriginal row rowOriginal
  (equivalent_neg_of_add_zero (Observed.output forward) (output actual) (cancellation actual)).trans
    (coherentNeg_respects (Observed.output forward)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((count : Int) : Canonical)) periodName) forwardMeaning)

/-- The reversed reading preserves the complete original cancellation and negative-congruence branch. -/
theorem reading_original (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal
    unitCompared unitComparedOriginal count) (actual : Reversed forward) :
    reading
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      calibration periodName periodOriginal row rowOriginal forward actual =
    (equivalent_neg_of_add_zero (Observed.output forward) (output actual) (cancellation actual)).trans
    (coherentNeg_respects (Observed.output forward)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((count : Int) : Canonical)) periodName) (
      Observed.reading
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      forward calibration periodName periodOriginal row rowOriginal)) := by
  exact Eq.trans rfl rfl

/-- The same reversed output has the genuinely derived negative finite scalar coefficient.

Original exact negation and product congruence identify the scalar while
retaining the same reversal, forward fold and original logarithm stream.
-/
def coefficientReading (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal
    unitCompared unitComparedOriginal count) (actual : Reversed forward) :
    NamedEquivalent (output actual).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (-((count : Int) : Canonical))) periodName).name := by
  let scalar := CoherentNamed.Coherence.exact ((count : Int) : Canonical)
  have negative := Neg.exactNeg ((count : Int) : Canonical)
  have factors := Congruence.coherentMul_respects (CoherentNamed.neg scalar)
    (CoherentNamed.Coherence.exact (-((count : Int) : Canonical)))
    periodName periodName negative (NamedEquivalent.refl _)
  exact (reading
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      calibration periodName periodOriginal row rowOriginal forward actual).trans
    ((Mul.coherentNeg_mul scalar periodName).symm.trans factors)

/-- The scalar reading preserves the complete original exact-negation and product-congruence composition. -/
theorem coefficientReading_original (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal
    unitCompared unitComparedOriginal count) (actual : Reversed forward) :
    coefficientReading
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      calibration periodName periodOriginal row rowOriginal forward actual =
    (show NamedEquivalent (output actual).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (-((count : Int) : Canonical))) periodName).name from by
      let scalar := CoherentNamed.Coherence.exact ((count : Int) : Canonical)
      have negative := Neg.exactNeg ((count : Int) : Canonical)
      have factors := Congruence.coherentMul_respects (CoherentNamed.neg scalar)
        (CoherentNamed.Coherence.exact (-((count : Int) : Canonical)))
        periodName periodName negative (NamedEquivalent.refl _)
      exact (reading
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      calibration periodName periodOriginal row rowOriginal forward actual).trans
        ((Mul.coherentNeg_mul scalar periodName).symm.trans factors)) := by
  exact Eq.trans rfl rfl

end

end Reversed

namespace Signed

/-- The actual dyadic direction selects the original positive interval endpoints. -/
@[expose] def interval (direction : Basic.Direction) (count : Nat) : Interval :=
  match direction with
  | .down => ⟨1, Basic.power count⟩
  | .up => ⟨Basic.power count, 1⟩

/-- Both actual signed dyadic endpoints are positive, including the stationary exponent. -/
theorem interval_positive (direction : Basic.Direction) (count : Nat) :
    0 < (interval direction count).start ∧ 0 < (interval direction count).finish := by
  cases direction with
  | down => exact ⟨of_decide_eq_true rfl, Basic.power_pos count⟩
  | up => exact ⟨Basic.power_pos count, of_decide_eq_true rfl⟩

/-- The original signed source keeps its exact rational expression and quantitative bounds. -/
abbrev Source (direction : Basic.Direction) (count : Nat) :=
  RefinementProgram.RationalSource
    (intervalCoefficient (interval direction count).start (interval direction count).finish)
    (min (interval direction count).start (interval direction count).finish)
    (max (interval direction count).start (interval direction count).finish)
    (((interval direction count).finish - (interval direction count).start) ^ 2)
    (interval_bounds _ _ (interval_positive direction count).1 (interval_positive direction count).2)

end Signed

section

variable {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
variable {unitOriginal : unitHead = unit.program.output} {unitViewOriginal : unitView = unit.program.geometric}
variable {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
variable {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitHead unitView unitOriginal unitViewOriginal} {count : Nat}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {reference : RefinementProgram}
variable {localProgram : RefinementProgram}
variable {first : Rational → Canonical}
variable {second : Rational → Canonical}
variable {third : Rational → Canonical}
variable {referenceAdmitted : reference.Admits first}
variable {unitAdmitted : unit.program.Admits second}
variable {reduced : Canonical}
variable {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
variable {bound : normSq reduced ≤ 1 / 9}
variable {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
variable {localStages : ∀ depth, Primitive.Stage sourceCoordinate depth}
variable {localProgramOriginal : localProgram = Primitive.program localStages (of_decide_eq_true rfl) bound}
variable {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Affine.line 0 (reduced - 0) time) ^ 2)) = third time}
variable {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
variable {map : Rational → Rational}
variable {tangent : Rational → Rational}
variable {initial : Rational}
variable {terminal : Rational}
variable {initial_eq : map 0 = initial}
variable {terminal_eq : map 1 = terminal}
variable {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
variable {tangentBound : Rational}
variable {displacementBound : Rational}
variable {remainderBound : Rational}
variable {tangentNonnegative : 0 ≤ tangentBound}
variable {remainderNonnegative : 0 ≤ remainderBound}
variable {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
variable {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
variable {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
variable {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
variable {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
variable {payment : Rational}
variable {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
variable {localHead : CoherentNamed}
variable {localGeometric : GeometricApproximation}
variable {localHeadOriginal : localHead = localProgram.output}
variable {localGeometricOriginal : localGeometric = localProgram.geometric}
variable {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
variable {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
variable {localSource : GeometricApproximation}
variable {localSourceOriginal : localSource = Primitive.source reduced bound}
variable {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
variable {primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
variable {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
variable {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
variable {unitMeaning : NamedEquivalent unitHead.name localHead.name}
variable {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning}
variable {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
variable {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal)

/-- A signed dyadic observation retains its genuine original source banks and completed derived reading.

Downward observations keep the same forward bank and its original
calibrated count controller. Upward observations additionally retain the
same reversed bank and its actual negative-scalar controller. Exact
factory equations index both branches; no desired source relation is a
field and no path, programme or count is reconstructed by this view.
-/
@[expose] def Signed (direction : Basic.Direction) (count : Nat) :=
  match direction with
  | .down =>
      (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal
        unitCompared unitComparedOriginal count) ×
      { reading : NamedEquivalent (Observed.output actual).name
          (CoherentNamed.mul (CoherentNamed.Coherence.exact ((count : Int) : Canonical)) periodName).name //
        reading = Observed.reading
      (unit := unit) (unitHead := unitHead) (unitView := unitView)
      (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      actual calibration periodName periodOriginal row rowOriginal }
  | .up =>
      (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal
        unitCompared unitComparedOriginal count) × (actual : Reversed forward) ×
      { reading : NamedEquivalent (Reversed.output actual).name
          (CoherentNamed.mul (CoherentNamed.Coherence.exact (-((count : Int) : Canonical))) periodName).name //
        reading = Reversed.coefficientReading
      (unit := unit) (unitHead := unitHead) (unitView := unitView)
      (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      calibration periodName periodOriginal row rowOriginal forward actual }

namespace Signed

/-- Adopt the same completed forward bank and its exact genuine derived count controller. -/
def ofForward {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count)
    (reading : NamedEquivalent (Observed.output actual).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((count : Int) : Canonical)) periodName).name)
    (original : reading = Observed.reading
      (unit := unit) (unitHead := unitHead) (unitView := unitView)
      (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      actual calibration periodName periodOriginal row rowOriginal) : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) .down count :=
  ⟨actual, ⟨reading, original⟩⟩

/-- Adopt both original backward parents and their exact genuine derived negative-scalar controller. -/
def ofBackward {count : Nat}
    (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count)
    (actual : Reversed forward)
    (reading : NamedEquivalent (Reversed.output actual).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (-((count : Int) : Canonical))) periodName).name)
    (original : reading = Reversed.coefficientReading
      (unit := unit) (unitHead := unitHead) (unitView := unitView)
      (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
     calibration periodName periodOriginal row rowOriginal forward actual) : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) .up count :=
  ⟨forward, actual, ⟨reading, original⟩⟩

/-- Complete only the missing genuine signed programme bank and count controller through original constructors. -/
def prepare : (direction : Basic.Direction) → (count : Nat) → (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count
  | .down, count =>
      let actual := Observed.prepare
          (unit := unit) (unitHead := unitHead) (unitView := unitView)
          (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
          (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
          count
      ofForward calibration periodName periodOriginal row rowOriginal actual
          (Observed.reading
          (unit := unit) (unitHead := unitHead) (unitView := unitView)
          (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
          (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
          (reference := reference) (localProgram := localProgram) (first := first) (second := second)
          (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
          (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
          (sourceCoordinate := sourceCoordinate) (localStages := localStages)
          (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
          (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
          (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
          (tangentBound := tangentBound) (displacementBound := displacementBound)
          (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
          (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
          (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
          (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
          (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
          (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
          (localComparedOriginal := localComparedOriginal) (localSource := localSource)
          (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
          (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
          (sourceMeaningOriginal := sourceMeaningOriginal)
          (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
          (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
          actual calibration periodName periodOriginal row rowOriginal) rfl
  | .up, count =>
      let forward := Observed.prepare
          (unit := unit) (unitHead := unitHead) (unitView := unitView)
          (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
          (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
          count
      let actual := Reversed.prepare forward
      ofBackward calibration periodName periodOriginal row rowOriginal forward actual
          (Reversed.coefficientReading
          (unit := unit) (unitHead := unitHead) (unitView := unitView)
          (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
          (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
          (reference := reference) (localProgram := localProgram) (first := first) (second := second)
          (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
          (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
          (sourceCoordinate := sourceCoordinate) (localStages := localStages)
          (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
          (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
          (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
          (tangentBound := tangentBound) (displacementBound := displacementBound)
          (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
          (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
          (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
          (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
          (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
          (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
          (localComparedOriginal := localComparedOriginal) (localSource := localSource)
          (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
          (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
          (sourceMeaningOriginal := sourceMeaningOriginal)
          (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
          (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
         calibration periodName periodOriginal row rowOriginal forward actual) rfl

variable {direction : Basic.Direction} {count : Nat}

/-- Read the same original forward parent, including beside a retained reversed bank. -/
def forward (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) :
    Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count := by
  cases direction with
  | down => exact actual.1
  | up => exact actual.1

/-- Read the same original reversed parent from an upward bank. -/
def backward (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) .up count) :
    Reversed (forward calibration periodName periodOriginal row rowOriginal actual) := actual.2.1

/-- Read the same signed rational source without reconstructing its programme or caches. -/
def source (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) : Source direction count := by
  cases direction with
  | down => exact Observed.source actual.1
  | up => exact Reversed.source actual.2.1

/-- Read the same completed original signed output head. -/
@[expose] def output (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) : CoherentNamed := by
  cases direction with
  | down => exact Observed.output actual.1
  | up => exact Reversed.output actual.2.1

/-- Read the same completed original signed whole geometric stream. -/
def geometric (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) : GeometricApproximation := by
  cases direction with
  | down => exact Observed.geometric actual.1
  | up => exact Reversed.geometric actual.2.1

/-- The signed output belongs to the same retained source programme. -/
theorem output_original (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) :
    output calibration periodName periodOriginal row rowOriginal actual =
      (source calibration periodName periodOriginal row rowOriginal actual).program.output := by
  cases direction with
  | down => exact Observed.output_original actual.1
  | up => exact Reversed.output_original actual.2.1

/-- The signed geometric stream belongs to that same retained programme. -/
theorem geometric_original (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) :
    geometric calibration periodName periodOriginal row rowOriginal actual =
      (source calibration periodName periodOriginal row rowOriginal actual).program.geometric := by
  cases direction with
  | down => exact Observed.geometric_original actual.1
  | up => exact Reversed.geometric_original actual.2.1

/-- Read the same completed original signed output-to-geometric comparison. -/
def comparison (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) :
    NamedEquivalent (output calibration periodName periodOriginal row rowOriginal actual).name
      (geometric calibration periodName periodOriginal row rowOriginal actual).toApproximation.toNamed := by
  cases direction with
  | down => exact Observed.comparison actual.1
  | up => exact Reversed.comparison actual.2.1

/-- The signed comparison retains its exact original supplied-observation factory. -/
theorem comparison_original (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) :
    comparison calibration periodName periodOriginal row rowOriginal actual =
      Comparison.output_equivalent_geometric_ofObservations
      (source calibration periodName periodOriginal row rowOriginal actual).program
      (output calibration periodName periodOriginal row rowOriginal actual)
      (geometric calibration periodName periodOriginal row rowOriginal actual)
      (output_original calibration periodName periodOriginal row rowOriginal actual)
      (geometric_original calibration periodName periodOriginal row rowOriginal actual) := by
  cases direction with
  | down => exact Observed.comparison_original actual.1
  | up => exact Reversed.comparison_original actual.2.1

/-- Actual retained finite dyadic geometry supplies the original signed logarithm correction.

The two branches consume their completed genuine reading controllers.
Original scalar cast laws and the retained logarithm-of-two name identify
the automatic correction, without inferring any angular winding integer.
-/
def reading (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) :
    NamedEquivalent (output calibration periodName periodOriginal row rowOriginal actual).name
      (Dyadic.Name.correction direction count) := by
  cases direction with
  | down =>
      change NamedEquivalent (Observed.output actual.1).name
        (Named.mul (Named.exact (Dyadic.Name.correctionCoefficient .down count)) Dyadic.Name.logTwo)
      rewrite [Dyadic.Name.correctionCoefficient_down, ← periodOriginal]
      exact actual.2.val
  | up =>
      change NamedEquivalent (Reversed.output actual.2.1).name
        (Named.mul (Named.exact (Dyadic.Name.correctionCoefficient .up count)) Dyadic.Name.logTwo)
      rewrite [Dyadic.Name.correctionCoefficient_up, ← periodOriginal]
      exact actual.2.2.val

/-- Forward adoption preserves the complete original retained bank and its supplied controller. -/
theorem ofForward_original {count : Nat}
    (actual : Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count)
    (reading : NamedEquivalent (Observed.output actual).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((count : Int) : Canonical)) periodName).name)
    (original : reading = Observed.reading
      (unit := unit) (unitHead := unitHead) (unitView := unitView)
      (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
      actual calibration periodName periodOriginal row rowOriginal) :
    ofForward calibration periodName periodOriginal row rowOriginal actual reading original =
      (⟨actual, ⟨reading, original⟩⟩ : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) .down count) := by
  exact Eq.trans rfl rfl

/-- Backward adoption preserves both complete original parents and their supplied signed controller. -/
theorem ofBackward_original {count : Nat}
    (forward : Observed unit unitHead unitView unitOriginal unitViewOriginal unitCompared unitComparedOriginal count)
    (actual : Reversed forward)
    (reading : NamedEquivalent (Reversed.output actual).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (-((count : Int) : Canonical))) periodName).name)
    (original : reading = Reversed.coefficientReading
      (unit := unit) (unitHead := unitHead) (unitView := unitView)
      (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
      (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
      (reference := reference) (localProgram := localProgram) (first := first) (second := second)
      (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
      (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
      (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
      (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
     calibration periodName periodOriginal row rowOriginal forward actual) :
    ofBackward calibration periodName periodOriginal row rowOriginal forward actual reading original =
      (⟨forward, actual, ⟨reading, original⟩⟩ : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) .up count) := by
  exact Eq.trans rfl rfl

/-- Preparation agrees with the complete original once-bound construction in both actual dyadic directions.

The forward source, optional opposite source and each genuinely derived
count controller are completed once and stored in their original order.
The equation holds for every finite count, including the stationary case.
-/
theorem prepare_original (direction : Basic.Direction) (count : Nat) :
    prepare calibration periodName periodOriginal row rowOriginal direction count =
    (match direction with
  | .down =>
      let actual := Observed.prepare
          (unit := unit) (unitHead := unitHead) (unitView := unitView)
          (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
          (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
          count
      (⟨actual, ⟨(Observed.reading
          (unit := unit) (unitHead := unitHead) (unitView := unitView)
          (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
          (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
          (reference := reference) (localProgram := localProgram) (first := first) (second := second)
          (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
          (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
          (sourceCoordinate := sourceCoordinate) (localStages := localStages)
          (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
          (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
          (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
          (tangentBound := tangentBound) (displacementBound := displacementBound)
          (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
          (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
          (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
          (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
          (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
          (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
          (localComparedOriginal := localComparedOriginal) (localSource := localSource)
          (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
          (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
          (sourceMeaningOriginal := sourceMeaningOriginal)
          (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
          (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
          actual calibration periodName periodOriginal row rowOriginal), rfl⟩⟩ : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) .down count)
  | .up =>
      let forward := Observed.prepare
          (unit := unit) (unitHead := unitHead) (unitView := unitView)
          (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
          (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
          count
      let actual := Reversed.prepare forward
      (⟨forward, actual, ⟨(Reversed.coefficientReading
          (unit := unit) (unitHead := unitHead) (unitView := unitView)
          (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
          (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
          (reference := reference) (localProgram := localProgram) (first := first) (second := second)
          (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
          (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
          (sourceCoordinate := sourceCoordinate) (localStages := localStages)
          (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
          (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
          (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
          (tangentBound := tangentBound) (displacementBound := displacementBound)
          (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
          (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
          (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
          (payment := payment) (paymentOriginal := paymentOriginal) (localHead := localHead)
          (localGeometric := localGeometric) (localHeadOriginal := localHeadOriginal)
          (localGeometricOriginal := localGeometricOriginal) (localCompared := localCompared)
          (localComparedOriginal := localComparedOriginal) (localSource := localSource)
          (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
          (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
          (sourceMeaningOriginal := sourceMeaningOriginal)
          (unitMeaning := unitMeaning) (unitMeaningOriginal := unitMeaningOriginal)
          (localMeaning := localMeaning) (localMeaningOriginal := localMeaningOriginal)
         calibration periodName periodOriginal row rowOriginal forward actual), rfl⟩⟩ : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) .up count)) := by
  cases direction with
  | down => exact Eq.trans rfl rfl
  | up => exact Eq.trans rfl rfl

/-- The correction reading preserves the complete original coefficient transports on the same saved controllers. -/
theorem reading_original (actual : (Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) direction count) :
    reading calibration periodName periodOriginal row rowOriginal actual =
    (show NamedEquivalent (output calibration periodName periodOriginal row rowOriginal actual).name
      (Dyadic.Name.correction direction count) from by
    cases direction with
    | down =>
        change NamedEquivalent (Observed.output actual.1).name
          (Named.mul (Named.exact (Dyadic.Name.correctionCoefficient .down count)) Dyadic.Name.logTwo)
        rewrite [Dyadic.Name.correctionCoefficient_down, ← periodOriginal]
        exact actual.2.val
    | up =>
        change NamedEquivalent (Reversed.output actual.2.1).name
          (Named.mul (Named.exact (Dyadic.Name.correctionCoefficient .up count)) Dyadic.Name.logTwo)
        rewrite [Dyadic.Name.correctionCoefficient_up, ← periodOriginal]
        exact actual.2.2.val
    ) := by
  exact Eq.trans rfl rfl

end Signed

end

end DyadicSource

namespace IntervalSource.Observed

open Purelib.Approximation
open Purelib.Polynomial.Ascending.Rational.Dense (toDense)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.RationalSource (PrimitiveStage)

section

variable {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
variable {unitOriginal : unitHead = unit.program.output} {unitViewOriginal : unitView = unit.program.geometric}
variable {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
variable {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitHead unitView unitOriginal unitViewOriginal} {count : Nat}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {reference : RefinementProgram}
variable {localProgram : RefinementProgram}
variable {first : Rational → Canonical}
variable {second : Rational → Canonical}
variable {third : Rational → Canonical}
variable {referenceAdmitted : reference.Admits first}
variable {unitAdmitted : unit.program.Admits second}
variable {reduced : Canonical}
variable {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
variable {bound : normSq reduced ≤ 1 / 9}
variable {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
variable {localStages : ∀ depth, Primitive.Stage sourceCoordinate depth}
variable {localProgramOriginal : localProgram = Primitive.program localStages (of_decide_eq_true rfl) bound}
variable {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Affine.line 0 (reduced - 0) time) ^ 2)) = third time}
variable {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
variable {map : Rational → Rational}
variable {tangent : Rational → Rational}
variable {initial : Rational}
variable {terminal : Rational}
variable {initial_eq : map 0 = initial}
variable {terminal_eq : map 1 = terminal}
variable {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
variable {tangentBound : Rational}
variable {displacementBound : Rational}
variable {remainderBound : Rational}
variable {tangentNonnegative : 0 ≤ tangentBound}
variable {remainderNonnegative : 0 ≤ remainderBound}
variable {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
variable {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
variable {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
variable {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
variable {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
variable {payment : Rational}
variable {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
variable {localHead : CoherentNamed}
variable {localGeometric : GeometricApproximation}
variable {localHeadOriginal : localHead = localProgram.output}
variable {localGeometricOriginal : localGeometric = localProgram.geometric}
variable {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
variable {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
variable {localSource : GeometricApproximation}
variable {localSourceOriginal : localSource = Primitive.source reduced bound}
variable {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
variable {primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
variable {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
variable {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
variable {unitMeaning : NamedEquivalent unitHead.name localHead.name}
variable {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning}
variable {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
variable {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal)

/-- Original positive interval observations name the same total automatic positive logarithm.

The actual automatic chart and retained normalized scalar select the
original reduced and signed dyadic source banks. Genuine local primitive
and common-reference stages derive both row readings and their finite
telescope. All supplied observations/controllers remain retained; no
source reading, coefficient relation or target admission is a premise.
-/
def positive_output_equivalent_ofObservations (value : Rational) (positive : 0 < value)
    (chart : Progressive.Dyadic.Domain.DyadicChart
      (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive)))
    (chartOriginal : chart = Progressive.Positive.Name.automaticChart (PositiveReal.exact value positive))
    (normalized : Rational)
    (normalizedOriginal : normalized = Basic.normalized value chart.direction chart.exponent)
    (normalizedPositive : 0 < normalized)
    (signed : (DyadicSource.Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) chart.direction chart.exponent)
    (left : Observed 1 normalized (of_decide_eq_true rfl)
      normalizedPositive)
    (right : Observed normalized value normalizedPositive positive)
    (whole : Observed 1 value (of_decide_eq_true rfl) positive)
    (reducedReference : IntervalSource (1 / 2) 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (normalizedInside : outerFirst ≤ normalized ∧ normalized ≤ outerLast)
    (valueInside : outerFirst ≤ value ∧ value ≤ outerLast)
    (outerStages : ∀ depth, PrimitiveStage outer depth)
    (stop : Rational) (stopOriginal : stop = Approximation.Rat.Logarithm.Reduction.reducedArgument normalized)
    (reducedBound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    {reducedCoordinate : Spatial.Coordinate 0 (coordinate stop)}
    (reducedStages : ∀ depth, Local.Primitive.Stage reducedCoordinate depth)
    (reducedProgram : RefinementProgram)
    (reducedProgramOriginal :
      reducedProgram = Local.Primitive.program reducedStages (of_decide_eq_true rfl) reducedBound)
    (reducedObservation : RefinementProgram.Observation reducedProgram)
    (reducedSource : GeometricApproximation)
    (reducedSourceOriginal : reducedSource = Local.Primitive.source (coordinate stop) reducedBound)
    (expression : RationalPolynomial) (expressionOriginal : expression = Line.Logarithm.parameterMap 1 stop)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = toDense expression.numerator)
    (denominatorOriginal : denominator = toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative Primitive.unitInterval)
    (scaled : Named)
    (scaledOriginal : scaled = DyadicScaling.scaledInput
      (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive))
      chart.direction chart.exponent)
    (factor : Rational) (factorOriginal : factor = Basic.factor chart.direction chart.exponent)
    (correction : CoherentNamed)
    (correctionOriginal : correction.name = Progressive.Dyadic.Name.correction chart.direction chart.exponent) :
    NamedEquivalent (IntervalSource.Observed.output whole).name
      (Progressive.Positive.Coherent.positiveLog (Named.exact (coordinate value))
        (PositiveReal.exact value positive)).name := by
  have normalizedBounds :=
    Progressive.Positive.Name.normalized_bounds_ofExact value positive chart normalized normalizedOriginal
  have leftReading := Line.Logarithm.reduced_output_equivalent_ofObservations reducedReference normalized stop
    normalizedBounds.1 stopOriginal reducedBound (IntervalSource.Observed.source left) reducedStages reducedProgram
      reducedProgramOriginal expression
    expressionOriginal numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal
    denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal values
    (IntervalSource.Observed.output left) reducedObservation.output (IntervalSource.Observed.geometric left)
      reducedObservation.geometric
    (IntervalSource.Observed.output_original left) reducedObservation.output_original
      (IntervalSource.Observed.geometric_original left) reducedObservation.geometric_original
    (IntervalSource.Observed.comparison left) (IntervalSource.Observed.comparison_original left)
      reducedObservation.comparison reducedObservation.comparison_original
  have localReading := Local.Primitive.output_equivalent_source_ofObservations reducedStages reducedBound
    reducedProgram reducedProgramOriginal reducedSource reducedSourceOriginal reducedObservation.output
    reducedObservation.geometric reducedObservation.output_original reducedObservation.geometric_original
    reducedObservation.comparison reducedObservation.comparison_original
  have firstOriginal : (DyadicSource.Signed.interval chart.direction chart.exponent).start =
      Basic.Direction.rec (motive := fun _ => Rational) 1 (Basic.power chart.exponent)
        chart.direction := by
    cases chart.direction <;> rfl
  have lastOriginal : (DyadicSource.Signed.interval chart.direction chart.exponent).finish =
      Basic.Direction.rec (motive := fun _ => Rational) (Basic.power chart.exponent) 1
        chart.direction := by
    cases chart.direction <;> rfl
  have radial := Line.Logarithm.normalization_output_equivalent_ofObservations value positive
    chart.direction chart.exponent normalized normalizedOriginal
    (DyadicSource.Signed.interval chart.direction chart.exponent) firstOriginal lastOriginal
    (DyadicSource.Signed.source calibration periodName periodOriginal row rowOriginal signed)
    (IntervalSource.Observed.source right)
    (DyadicSource.Signed.output calibration periodName periodOriginal row rowOriginal signed)
    (IntervalSource.Observed.output right)
    (DyadicSource.Signed.geometric calibration periodName periodOriginal row rowOriginal signed)
    (IntervalSource.Observed.geometric right)
    (DyadicSource.Signed.output_original calibration periodName periodOriginal row rowOriginal signed)
    (IntervalSource.Observed.output_original right)
    (DyadicSource.Signed.geometric_original calibration periodName periodOriginal row rowOriginal signed)
    (IntervalSource.Observed.geometric_original right)
    (DyadicSource.Signed.comparison calibration periodName periodOriginal row rowOriginal signed)
    (IntervalSource.Observed.comparison right)
    (DyadicSource.Signed.comparison_original calibration periodName periodOriginal row rowOriginal signed)
    (IntervalSource.Observed.comparison_original right)
  have secondReading : NamedEquivalent (IntervalSource.Observed.output right).name correction.name := by
    rewrite [correctionOriginal]
    exact radial.trans (DyadicSource.Signed.reading calibration periodName periodOriginal row rowOriginal signed)
  have sewn := IntervalSource.Observed.joined_output_equivalent_ofObservations normalized value normalizedPositive
    positive left right whole outerFirst outerLast outerPositive outerOrdered outer
    oneInside normalizedInside valueInside outerStages
  have normalizedScalar : normalized = factor * value := by
    rewrite [factorOriginal]
    exact normalizedOriginal.trans (Basic.normalized_eq_factor_mul value chart.direction chart.exponent)
  have reducedOriginal : coordinate stop =
      coordinate (Approximation.Rat.Logarithm.Reduction.reducedArgument (factor * value)) := by
    rewrite [stopOriginal, normalizedScalar]
    rfl
  have named := Progressive.Positive.Coherent.source_equivalent_ofExact
    (Named.exact (coordinate value)) (PositiveReal.exact value positive) chart chartOriginal
    scaled scaledOriginal value (fun _candidate possible => possible) factor factorOriginal
    (coordinate stop) reducedOriginal reducedBound reducedSource reducedSourceOriginal correction correctionOriginal
  exact sewn.trans ((Congruence.coherentAdd_respects (IntervalSource.Observed.output left)
    (PeriodMatrix.geometricNamed reducedSource) (IntervalSource.Observed.output right) correction
    (leftReading.trans localReading) secondReading).trans named)

/-- The automatic reading retains the complete original reduced, signed, telescope and naming comparison.

Both original interval observations and the local primitive/controller
remain identical throughout the derived comparison. This equation binds
the whole operational value on every genuine input, including either
signed direction and stationary counts.
-/
theorem positive_output_equivalent_ofObservations_original (value : Rational) (positive : 0 < value)
    (chart : Progressive.Dyadic.Domain.DyadicChart
      (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive)))
    (chartOriginal : chart = Progressive.Positive.Name.automaticChart (PositiveReal.exact value positive))
    (normalized : Rational)
    (normalizedOriginal : normalized = Basic.normalized value chart.direction chart.exponent)
    (normalizedPositive : 0 < normalized)
    (signed : (DyadicSource.Signed
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)) chart.direction chart.exponent)
    (left : Observed 1 normalized (of_decide_eq_true rfl)
      normalizedPositive)
    (right : Observed normalized value normalizedPositive positive)
    (whole : Observed 1 value (of_decide_eq_true rfl) positive)
    (reducedReference : IntervalSource (1 / 2) 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (normalizedInside : outerFirst ≤ normalized ∧ normalized ≤ outerLast)
    (valueInside : outerFirst ≤ value ∧ value ≤ outerLast)
    (outerStages : ∀ depth, PrimitiveStage outer depth)
    (stop : Rational) (stopOriginal : stop = Approximation.Rat.Logarithm.Reduction.reducedArgument normalized)
    (reducedBound : Gaussian.Norm.Basic.normSq (coordinate stop) ≤ 1 / 9)
    {reducedCoordinate : Spatial.Coordinate 0 (coordinate stop)}
    (reducedStages : ∀ depth, Local.Primitive.Stage reducedCoordinate depth)
    (reducedProgram : RefinementProgram)
    (reducedProgramOriginal :
      reducedProgram = Local.Primitive.program reducedStages (of_decide_eq_true rfl) reducedBound)
    (reducedObservation : RefinementProgram.Observation reducedProgram)
    (reducedSource : GeometricApproximation)
    (reducedSourceOriginal : reducedSource = Local.Primitive.source (coordinate stop) reducedBound)
    (expression : RationalPolynomial) (expressionOriginal : expression = Line.Logarithm.parameterMap 1 stop)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = toDense expression.numerator)
    (denominatorOriginal : denominator = toDense expression.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (values : Quotient.Values numerator denominator numeratorDerivative denominatorDerivative Primitive.unitInterval)
    (scaled : Named)
    (scaledOriginal : scaled = DyadicScaling.scaledInput
      (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive))
      chart.direction chart.exponent)
    (factor : Rational) (factorOriginal : factor = Basic.factor chart.direction chart.exponent)
    (correction : CoherentNamed)
    (correctionOriginal : correction.name = Progressive.Dyadic.Name.correction chart.direction chart.exponent) :
    positive_output_equivalent_ofObservations
      (calibration := calibration) (periodName := periodName) (periodOriginal := periodOriginal)
      (row := row) (rowOriginal := rowOriginal)
      value positive chart chartOriginal normalized normalizedOriginal normalizedPositive
      signed left right whole reducedReference outerFirst outerLast outerPositive outerOrdered outer
      oneInside normalizedInside valueInside outerStages stop stopOriginal reducedBound reducedStages
      reducedProgram reducedProgramOriginal reducedObservation reducedSource reducedSourceOriginal
      expression expressionOriginal numerator denominator numeratorDerivative denominatorDerivative
      numeratorOriginal denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal values
      scaled scaledOriginal factor factorOriginal correction correctionOriginal =
    (show NamedEquivalent (IntervalSource.Observed.output whole).name
      (Progressive.Positive.Coherent.positiveLog (Named.exact (coordinate value))
        (PositiveReal.exact value positive)).name from by
    have normalizedBounds :=
      Progressive.Positive.Name.normalized_bounds_ofExact value positive chart normalized normalizedOriginal
    have leftReading := Line.Logarithm.reduced_output_equivalent_ofObservations reducedReference normalized stop
      normalizedBounds.1 stopOriginal reducedBound (IntervalSource.Observed.source left) reducedStages reducedProgram
        reducedProgramOriginal expression
      expressionOriginal numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal
      denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal values
      (IntervalSource.Observed.output left) reducedObservation.output (IntervalSource.Observed.geometric left)
        reducedObservation.geometric
      (IntervalSource.Observed.output_original left) reducedObservation.output_original
        (IntervalSource.Observed.geometric_original left) reducedObservation.geometric_original
      (IntervalSource.Observed.comparison left) (IntervalSource.Observed.comparison_original left)
        reducedObservation.comparison reducedObservation.comparison_original
    have localReading := Local.Primitive.output_equivalent_source_ofObservations reducedStages reducedBound
      reducedProgram reducedProgramOriginal reducedSource reducedSourceOriginal reducedObservation.output
      reducedObservation.geometric reducedObservation.output_original reducedObservation.geometric_original
      reducedObservation.comparison reducedObservation.comparison_original
    have firstOriginal : (DyadicSource.Signed.interval chart.direction chart.exponent).start =
        Basic.Direction.rec (motive := fun _ => Rational) 1 (Basic.power chart.exponent)
          chart.direction := by
      cases chart.direction <;> rfl
    have lastOriginal : (DyadicSource.Signed.interval chart.direction chart.exponent).finish =
        Basic.Direction.rec (motive := fun _ => Rational) (Basic.power chart.exponent) 1
          chart.direction := by
      cases chart.direction <;> rfl
    have radial := Line.Logarithm.normalization_output_equivalent_ofObservations value positive
      chart.direction chart.exponent normalized normalizedOriginal
      (DyadicSource.Signed.interval chart.direction chart.exponent) firstOriginal lastOriginal
      (DyadicSource.Signed.source calibration periodName periodOriginal row rowOriginal signed)
      (IntervalSource.Observed.source right)
      (DyadicSource.Signed.output calibration periodName periodOriginal row rowOriginal signed)
      (IntervalSource.Observed.output right)
      (DyadicSource.Signed.geometric calibration periodName periodOriginal row rowOriginal signed)
      (IntervalSource.Observed.geometric right)
      (DyadicSource.Signed.output_original calibration periodName periodOriginal row rowOriginal signed)
      (IntervalSource.Observed.output_original right)
      (DyadicSource.Signed.geometric_original calibration periodName periodOriginal row rowOriginal signed)
      (IntervalSource.Observed.geometric_original right)
      (DyadicSource.Signed.comparison calibration periodName periodOriginal row rowOriginal signed)
      (IntervalSource.Observed.comparison right)
      (DyadicSource.Signed.comparison_original calibration periodName periodOriginal row rowOriginal signed)
      (IntervalSource.Observed.comparison_original right)
    have secondReading : NamedEquivalent (IntervalSource.Observed.output right).name correction.name := by
      rewrite [correctionOriginal]
      exact radial.trans (DyadicSource.Signed.reading calibration periodName periodOriginal row rowOriginal signed)
    have sewn := IntervalSource.Observed.joined_output_equivalent_ofObservations normalized value normalizedPositive
      positive left right whole outerFirst outerLast outerPositive outerOrdered outer
      oneInside normalizedInside valueInside outerStages
    have normalizedScalar : normalized = factor * value := by
      rewrite [factorOriginal]
      exact normalizedOriginal.trans (Basic.normalized_eq_factor_mul value chart.direction chart.exponent)
    have reducedOriginal : coordinate stop =
        coordinate (Approximation.Rat.Logarithm.Reduction.reducedArgument (factor * value)) := by
      rewrite [stopOriginal, normalizedScalar]
      rfl
    have named := Progressive.Positive.Coherent.source_equivalent_ofExact
      (Named.exact (coordinate value)) (PositiveReal.exact value positive) chart chartOriginal
      scaled scaledOriginal value (fun _candidate possible => possible) factor factorOriginal
      (coordinate stop) reducedOriginal reducedBound reducedSource reducedSourceOriginal correction correctionOriginal
    exact sewn.trans ((Congruence.coherentAdd_respects (IntervalSource.Observed.output left)
      (PeriodMatrix.geometricNamed reducedSource) (IntervalSource.Observed.output right) correction
      (leftReading.trans localReading) secondReading).trans named)
    ) := by
  exact Eq.trans rfl rfl

open Purelib.Data.Rat

/-- Complete missing positive-logarithm source caches beside the same supplied whole observation.

The original automatic chart selects a finite signed normalization bank.
Only its missing normalized interval, local primitive and enclosing
positive reference are constructed. The shared unit calibration and
whole observation remain retained, and the original supplied-cache
comparison derives the total positive logarithm reading.
-/
def positive_output_equivalent (value : Rational) (positive : 0 < value)
    (whole : Observed 1 value (of_decide_eq_true rfl) positive) :
    NamedEquivalent (IntervalSource.Observed.output whole).name
      (Positive.Coherent.positiveLog (Named.exact (coordinate value))
        (PositiveReal.exact value positive)).name := by
  let chart := Positive.Name.automaticChart (PositiveReal.exact value positive)
  let normalized := Dyadic.Basic.normalized value chart.direction chart.exponent
  have normalizedBounds := Positive.Name.normalized_bounds_ofExact
    value positive chart normalized rfl
  have normalizedPositive : 0 < normalized :=
    (show (0 : Rational) < 1 / 2 from of_decide_eq_true rfl).trans_le normalizedBounds.1
  let signed := DyadicSource.Signed.prepare
    (unit := unit) (unitHead := unitHead) (unitView := unitView)
    (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
    (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
    calibration periodName periodOriginal row rowOriginal chart.direction chart.exponent
  let left := prepare 1 normalized (of_decide_eq_true rfl) normalizedPositive
  let right := prepare normalized value normalizedPositive positive
  let reducedReference := intervalSource (1 / 2) 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  let outerFirst := if value ≤ (1 / 2 : Rational) then value else 1 / 2
  have lowerBounds : 0 < outerFirst ∧ outerFirst ≤ 1 / 2 ∧ outerFirst ≤ value := by
    dsimp only [outerFirst]
    split
    · rename_i small
      exact ⟨positive, small, Fraction.Order.Basic.le_refl value⟩
    · rename_i notSmall
      exact ⟨of_decide_eq_true rfl, Fraction.Order.Basic.le_refl _,
        (Arithmetic.lt_of_not_ge_direct notSmall).le⟩
  have twoInside : (2 : Rational) ≤ 2 + value := by
    have paid := Arithmetic.add_le_add_direct positive.le (Fraction.Order.Basic.le_refl (2 : Rational))
    exact (show (2 : Rational) = 0 + 2 by ring1).trans_le (paid.trans_eq (by ring1))
  have outerOrdered : outerFirst < 2 + value :=
    lowerBounds.2.1.trans_lt ((show (1 / 2 : Rational) < 2 from of_decide_eq_true rfl).trans_le twoInside)
  let outer := intervalSource outerFirst (2 + value) lowerBounds.1 (lowerBounds.1.trans outerOrdered)
  have valueUpper : value ≤ 2 + value := by
    have paid := Arithmetic.add_le_add_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 2)
      (Fraction.Order.Basic.le_refl value)
    exact (show value = 0 + value by ring1).trans_le paid
  let stop := Reduction.reducedArgument normalized
  have reducedBound := Positive.Name.reduced_bound_ofExact
    value positive chart normalized rfl (coordinate stop) rfl
  let reducedCoordinate := Spatial.Coordinate.build 0 (coordinate stop)
  let reducedStages := fun depth => Local.Primitive.Stage.build reducedCoordinate depth
  let reducedProgram := Local.Primitive.program reducedStages (of_decide_eq_true rfl) reducedBound
  let reducedObservation := RefinementProgram.Observation.prepare reducedProgram
  let reducedSource := Local.Primitive.source (coordinate stop) reducedBound
  let expression := Line.Logarithm.parameterMap 1 stop
  let numerator := toDense expression.numerator
  let denominator := toDense expression.denominator
  let numeratorDerivative := Dense.Derivative.derivative numerator
  let denominatorDerivative := Dense.Derivative.derivative denominator
  let values := Quotient.Values.ofPolynomials numerator denominator numeratorDerivative denominatorDerivative
    Primitive.unitInterval
  let scaled := DyadicScaling.scaledInput (PositiveReal.Preparation.refinedInput (PositiveReal.exact value positive))
    chart.direction chart.exponent
  let correction : CoherentNamed :=
    ⟨Progressive.Dyadic.Name.correction chart.direction chart.exponent,
      Progressive.Dyadic.Coherent.logCorrectionCoherent chart.direction chart.exponent⟩
  exact positive_output_equivalent_ofObservations
    (unit := unit) (unitHead := unitHead) (unitView := unitView)
    (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
    (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
    calibration periodName periodOriginal row rowOriginal value positive chart rfl normalized rfl normalizedPositive
    signed left right whole reducedReference outerFirst (2 + value) lowerBounds.1 outerOrdered outer
    ⟨lowerBounds.2.1.trans (of_decide_eq_true rfl),
      (show (1 : Rational) ≤ 2 from of_decide_eq_true rfl).trans twoInside⟩
    ⟨lowerBounds.2.1.trans normalizedBounds.1, normalizedBounds.2.trans twoInside⟩
    ⟨lowerBounds.2.2, valueUpper⟩
    (fun depth => PrimitiveStage.prepare outer depth)
    stop rfl reducedBound reducedStages reducedProgram rfl reducedObservation reducedSource rfl expression rfl
    numerator denominator numeratorDerivative denominatorDerivative rfl rfl rfl rfl values scaled rfl
    (Dyadic.Basic.factor chart.direction chart.exponent) rfl correction rfl

/-- The automatic producer retains the entire original supplied-cache comparison branch.

The complete value equation records the single chart/normalization bank,
original local stages and observations, formal coefficient caches and
genuine enclosing reference. The supplied whole observation and shared
unit calibration are the same original owners on every positive input.
-/
theorem positive_output_equivalent_original (value : Rational) (positive : 0 < value)
    (whole : Observed 1 value (of_decide_eq_true rfl) positive) :
    positive_output_equivalent calibration periodName periodOriginal row rowOriginal value positive whole =
      (by
      let chart := Positive.Name.automaticChart (PositiveReal.exact value positive)
      let normalized := Dyadic.Basic.normalized value chart.direction chart.exponent
      have normalizedBounds := Positive.Name.normalized_bounds_ofExact
        value positive chart normalized rfl
      have normalizedPositive : 0 < normalized :=
        (show (0 : Rational) < 1 / 2 from of_decide_eq_true rfl).trans_le normalizedBounds.1
      let signed := DyadicSource.Signed.prepare
        (unit := unit) (unitHead := unitHead) (unitView := unitView)
        (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
        (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
        calibration periodName periodOriginal row rowOriginal chart.direction chart.exponent
      let left := prepare 1 normalized (of_decide_eq_true rfl) normalizedPositive
      let right := prepare normalized value normalizedPositive positive
      let reducedReference := intervalSource (1 / 2) 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
      let outerFirst := if value ≤ (1 / 2 : Rational) then value else 1 / 2
      have lowerBounds : 0 < outerFirst ∧ outerFirst ≤ 1 / 2 ∧ outerFirst ≤ value := by
        dsimp only [outerFirst]
        split
        · rename_i small
          exact ⟨positive, small, Fraction.Order.Basic.le_refl value⟩
        · rename_i notSmall
          exact ⟨of_decide_eq_true rfl, Fraction.Order.Basic.le_refl _,
            (Arithmetic.lt_of_not_ge_direct notSmall).le⟩
      have twoInside : (2 : Rational) ≤ 2 + value := by
        have paid := Arithmetic.add_le_add_direct positive.le (Fraction.Order.Basic.le_refl (2 : Rational))
        exact (show (2 : Rational) = 0 + 2 by ring1).trans_le (paid.trans_eq (by ring1))
      have outerOrdered : outerFirst < 2 + value :=
        lowerBounds.2.1.trans_lt ((show (1 / 2 : Rational) < 2 from of_decide_eq_true rfl).trans_le twoInside)
      let outer := intervalSource outerFirst (2 + value) lowerBounds.1 (lowerBounds.1.trans outerOrdered)
      have valueUpper : value ≤ 2 + value := by
        have paid := Arithmetic.add_le_add_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 2)
          (Fraction.Order.Basic.le_refl value)
        exact (show value = 0 + value by ring1).trans_le paid
      let stop := Reduction.reducedArgument normalized
      have reducedBound := Positive.Name.reduced_bound_ofExact
        value positive chart normalized rfl (coordinate stop) rfl
      let reducedCoordinate := Spatial.Coordinate.build 0 (coordinate stop)
      let reducedStages := fun depth => Local.Primitive.Stage.build reducedCoordinate depth
      let reducedProgram := Local.Primitive.program reducedStages (of_decide_eq_true rfl) reducedBound
      let reducedObservation := RefinementProgram.Observation.prepare reducedProgram
      let reducedSource := Local.Primitive.source (coordinate stop) reducedBound
      let expression := Line.Logarithm.parameterMap 1 stop
      let numerator := toDense expression.numerator
      let denominator := toDense expression.denominator
      let numeratorDerivative := Dense.Derivative.derivative numerator
      let denominatorDerivative := Dense.Derivative.derivative denominator
      let values := Quotient.Values.ofPolynomials numerator denominator numeratorDerivative denominatorDerivative
        Primitive.unitInterval
      let scaled := DyadicScaling.scaledInput (PositiveReal.Preparation.refinedInput (PositiveReal.exact value
          positive))
        chart.direction chart.exponent
      let correction : CoherentNamed :=
        ⟨Progressive.Dyadic.Name.correction chart.direction chart.exponent,
          Progressive.Dyadic.Coherent.logCorrectionCoherent chart.direction chart.exponent⟩
      exact positive_output_equivalent_ofObservations
        (unit := unit) (unitHead := unitHead) (unitView := unitView)
        (unitOriginal := unitOriginal) (unitViewOriginal := unitViewOriginal)
        (unitCompared := unitCompared) (unitComparedOriginal := unitComparedOriginal)
        calibration periodName periodOriginal row rowOriginal value positive chart rfl normalized rfl normalizedPositive
        signed left right whole reducedReference outerFirst (2 + value) lowerBounds.1 outerOrdered outer
        ⟨lowerBounds.2.1.trans (of_decide_eq_true rfl),
          (show (1 : Rational) ≤ 2 from of_decide_eq_true rfl).trans twoInside⟩
        ⟨lowerBounds.2.1.trans normalizedBounds.1, normalizedBounds.2.trans twoInside⟩
        ⟨lowerBounds.2.2, valueUpper⟩
        (fun depth => PrimitiveStage.prepare outer depth)
        stop rfl reducedBound reducedStages reducedProgram rfl reducedObservation reducedSource rfl expression rfl
        numerator denominator numeratorDerivative denominatorDerivative rfl rfl rfl rfl values scaled rfl
        (Dyadic.Basic.factor chart.direction chart.exponent) rfl correction rfl
      : NamedEquivalent (IntervalSource.Observed.output whole).name
      (Positive.Coherent.positiveLog (Named.exact (coordinate value))
        (PositiveReal.exact value positive)).name) := by
  exact Eq.trans rfl rfl

/-- A supplied positive interval output is the difference of its original total positive logarithms.

The same physical interval source and completed observation remain
retained. Genuine one-to-endpoint observations and their automatic
normalization banks derive both endpoint readings. A common positive
reference primitive joins the original intervals, and proved stateful
additive cancellation yields last minus first, including descending and
coincident endpoints.
-/
def positive_interval_output_equivalent (start finish : Rational)
    (startPositive : 0 < start) (finishPositive : 0 < finish)
    (whole : Observed start finish startPositive finishPositive) :
    NamedEquivalent (IntervalSource.Observed.output whole).name
      (CoherentNamed.add
        (Positive.Coherent.positiveLog (Named.exact (coordinate finish))
          (PositiveReal.exact finish finishPositive))
        (CoherentNamed.neg (Positive.Coherent.positiveLog (Named.exact (coordinate start))
          (PositiveReal.exact start startPositive)))).name := by
  let startWhole := prepare 1 start (of_decide_eq_true rfl) startPositive
  let finishWhole := prepare 1 finish (of_decide_eq_true rfl) finishPositive
  let startName := Positive.Coherent.positiveLog (Named.exact (coordinate start))
    (PositiveReal.exact start startPositive)
  let finishName := Positive.Coherent.positiveLog (Named.exact (coordinate finish))
    (PositiveReal.exact finish finishPositive)
  have startReading : NamedEquivalent (output startWhole).name startName.name :=
    positive_output_equivalent calibration periodName periodOriginal row rowOriginal start startPositive startWhole
  have finishReading : NamedEquivalent (output finishWhole).name finishName.name :=
    positive_output_equivalent calibration periodName periodOriginal row rowOriginal finish finishPositive finishWhole
  let lower := if start ≤ finish then (if start ≤ 1 then start else 1) else (if finish ≤ 1 then finish else 1)
  have lowerBounds : 0 < lower ∧ lower ≤ 1 ∧ lower ≤ start ∧ lower ≤ finish := by
    dsimp only [lower]
    split
    · rename_i ordered
      split
      · rename_i small
        exact ⟨startPositive, small, Fraction.Order.Basic.le_refl start, ordered⟩
      · rename_i notSmall
        have large := (Arithmetic.lt_of_not_ge_direct notSmall).le
        exact ⟨of_decide_eq_true rfl, Fraction.Order.Basic.le_refl _, large, large.trans ordered⟩
    · rename_i notOrdered
      have reverse := (Arithmetic.lt_of_not_ge_direct notOrdered).le
      split
      · rename_i small
        exact ⟨finishPositive, small, reverse, Fraction.Order.Basic.le_refl finish⟩
      · rename_i notSmall
        have large := (Arithmetic.lt_of_not_ge_direct notSmall).le
        exact ⟨of_decide_eq_true rfl, Fraction.Order.Basic.le_refl _, large.trans reverse, large⟩
  let upper := 1 + start + finish
  have upperStrict : (1 : Rational) < upper := by
    have sumPositive := Arithmetic.add_lt_add_direct startPositive finishPositive
    have paid := Arithmetic.add_lt_add_right_direct sumPositive 1
    exact ((show (1 : Rational) = (0 + 0) + 1 by ring1).trans_lt paid).trans_eq (by dsimp only [upper]; ring1)
  have startUpper : start ≤ upper := by
    have nonnegative := Arithmetic.add_le_add_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 1)
      finishPositive.le
    have paid := Arithmetic.add_le_add_right_direct nonnegative start
    exact ((show start = (0 + 0) + start by ring1).trans_le paid).trans_eq (by dsimp only [upper]; ring1)
  have finishUpper : finish ≤ upper := by
    have nonnegative := Arithmetic.add_le_add_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 1)
      startPositive.le
    have paid := Arithmetic.add_le_add_right_direct nonnegative finish
    exact ((show finish = (0 + 0) + finish by ring1).trans_le paid).trans_eq rfl
  have ordered := lowerBounds.2.1.trans_lt upperStrict
  let reference := intervalSource lower upper lowerBounds.1 (lowerBounds.1.trans ordered)
  have sewn := joined_output_equivalent_ofObservations start finish startPositive finishPositive
    startWhole whole finishWhole lower upper lowerBounds.1 ordered reference
    ⟨lowerBounds.2.1, upperStrict.le⟩ ⟨lowerBounds.2.2.1, startUpper⟩ ⟨lowerBounds.2.2.2, finishUpper⟩
    (fun depth => PrimitiveStage.prepare reference depth)
  let negative := CoherentNamed.neg (output startWhole)
  let zero := CoherentNamed.Coherence.exact 0
  have begin := (Add.coherentAdd_zero_left (output whole)).symm
  have insert := Congruence.coherentAdd_respects zero
    (CoherentNamed.add negative (output startWhole)) (output whole) (output whole)
    (Neg.coherentAdd_neg_left (output startWhole)).symm (NamedEquivalent.refl _)
  have associate := Add.coherentAdd_assoc negative (output startWhole) (output whole)
  have substitute := Congruence.coherentAdd_respects negative negative
    (CoherentNamed.add (output startWhole) (output whole)) (output finishWhole)
    (NamedEquivalent.refl _) sewn.symm
  have names := Congruence.coherentAdd_respects negative (CoherentNamed.neg startName)
    (output finishWhole) finishName (coherentNeg_respects (output startWhole) startName startReading) finishReading
  exact begin.trans (insert.trans (associate.trans (substitute.trans
    (names.trans (Add.coherentAdd_comm (CoherentNamed.neg startName) finishName)))))

/-- The positive-interval difference preserves the complete original endpoint and primitive composition.

Both derived endpoint readings, the genuine common-reference joining
controller and the supplied original physical interval observation retain
their exact original constructors on every signed or stationary span.
-/
theorem positive_interval_output_equivalent_original (start finish : Rational)
    (startPositive : 0 < start) (finishPositive : 0 < finish)
    (whole : Observed start finish startPositive finishPositive) :
    positive_interval_output_equivalent calibration periodName periodOriginal row rowOriginal
      start finish startPositive finishPositive whole =
      (by
      let startWhole := prepare 1 start (of_decide_eq_true rfl) startPositive
      let finishWhole := prepare 1 finish (of_decide_eq_true rfl) finishPositive
      let startName := Positive.Coherent.positiveLog (Named.exact (coordinate start))
        (PositiveReal.exact start startPositive)
      let finishName := Positive.Coherent.positiveLog (Named.exact (coordinate finish))
        (PositiveReal.exact finish finishPositive)
      have startReading : NamedEquivalent (output startWhole).name startName.name :=
        positive_output_equivalent calibration periodName periodOriginal row rowOriginal start startPositive startWhole
      have finishReading : NamedEquivalent (output finishWhole).name finishName.name :=
        positive_output_equivalent calibration periodName periodOriginal row rowOriginal finish finishPositive
          finishWhole
      let lower := if start ≤ finish then (if start ≤ 1 then start else 1) else (if finish ≤ 1 then finish else 1)
      have lowerBounds : 0 < lower ∧ lower ≤ 1 ∧ lower ≤ start ∧ lower ≤ finish := by
        dsimp only [lower]
        split
        · rename_i ordered
          split
          · rename_i small
            exact ⟨startPositive, small, Fraction.Order.Basic.le_refl start, ordered⟩
          · rename_i notSmall
            have large := (Arithmetic.lt_of_not_ge_direct notSmall).le
            exact ⟨of_decide_eq_true rfl, Fraction.Order.Basic.le_refl _, large, large.trans ordered⟩
        · rename_i notOrdered
          have reverse := (Arithmetic.lt_of_not_ge_direct notOrdered).le
          split
          · rename_i small
            exact ⟨finishPositive, small, reverse, Fraction.Order.Basic.le_refl finish⟩
          · rename_i notSmall
            have large := (Arithmetic.lt_of_not_ge_direct notSmall).le
            exact ⟨of_decide_eq_true rfl, Fraction.Order.Basic.le_refl _, large.trans reverse, large⟩
      let upper := 1 + start + finish
      have upperStrict : (1 : Rational) < upper := by
        have sumPositive := Arithmetic.add_lt_add_direct startPositive finishPositive
        have paid := Arithmetic.add_lt_add_right_direct sumPositive 1
        exact ((show (1 : Rational) = (0 + 0) + 1 by ring1).trans_lt paid).trans_eq (by dsimp only [upper]; ring1)
      have startUpper : start ≤ upper := by
        have nonnegative := Arithmetic.add_le_add_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 1)
          finishPositive.le
        have paid := Arithmetic.add_le_add_right_direct nonnegative start
        exact ((show start = (0 + 0) + start by ring1).trans_le paid).trans_eq (by dsimp only [upper]; ring1)
      have finishUpper : finish ≤ upper := by
        have nonnegative := Arithmetic.add_le_add_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 1)
          startPositive.le
        have paid := Arithmetic.add_le_add_right_direct nonnegative finish
        exact ((show finish = (0 + 0) + finish by ring1).trans_le paid).trans_eq rfl
      have ordered := lowerBounds.2.1.trans_lt upperStrict
      let reference := intervalSource lower upper lowerBounds.1 (lowerBounds.1.trans ordered)
      have sewn := joined_output_equivalent_ofObservations start finish startPositive finishPositive
        startWhole whole finishWhole lower upper lowerBounds.1 ordered reference
        ⟨lowerBounds.2.1, upperStrict.le⟩ ⟨lowerBounds.2.2.1, startUpper⟩ ⟨lowerBounds.2.2.2, finishUpper⟩
        (fun depth => PrimitiveStage.prepare reference depth)
      let negative := CoherentNamed.neg (output startWhole)
      let zero := CoherentNamed.Coherence.exact 0
      have begin := (Add.coherentAdd_zero_left (output whole)).symm
      have insert := Congruence.coherentAdd_respects zero
        (CoherentNamed.add negative (output startWhole)) (output whole) (output whole)
        (Neg.coherentAdd_neg_left (output startWhole)).symm (NamedEquivalent.refl _)
      have associate := Add.coherentAdd_assoc negative (output startWhole) (output whole)
      have substitute := Congruence.coherentAdd_respects negative negative
        (CoherentNamed.add (output startWhole) (output whole)) (output finishWhole)
        (NamedEquivalent.refl _) sewn.symm
      have names := Congruence.coherentAdd_respects negative (CoherentNamed.neg startName)
        (output finishWhole) finishName (coherentNeg_respects (output startWhole) startName startReading) finishReading
      exact begin.trans (insert.trans (associate.trans (substitute.trans
        (names.trans (Add.coherentAdd_comm (CoherentNamed.neg startName) finishName)))))
      : NamedEquivalent (IntervalSource.Observed.output whole).name
      (CoherentNamed.add
        (Positive.Coherent.positiveLog (Named.exact (coordinate finish))
          (PositiveReal.exact finish finishPositive))
        (CoherentNamed.neg (Positive.Coherent.positiveLog (Named.exact (coordinate start))
          (PositiveReal.exact start startPositive)))).name) := by
  exact Eq.trans rfl rfl

end

end IntervalSource.Observed

section

open Purelib.Integration.Partition

/-- Original affine endpoint coordinates retain their actual physical logarithmic coefficient and Jacobian. -/
private theorem interval_affine_chain (outerFirst outerLast first last time : Rational) (interval : Interval)
    (spanNonzero : outerLast - outerFirst ≠ 0)
    (firstOriginal : first = outerFirst + (outerLast - outerFirst) * interval.start)
    (lastOriginal : last = outerFirst + (outerLast - outerFirst) * interval.finish)
    (radiusNonzero : first + (last - first) * time ≠ 0) :
    coordinate (interval.finish - interval.start) * (intervalCoefficient outerFirst outerLast).eval
        (Gaussian.Cast.Path.ofCoordinate (Affine.sourceParameter interval time)) =
      (intervalCoefficient first last).eval (Gaussian.Cast.Path.ofCoordinate time) := by
  have parameter : Affine.sourceParameter interval time =
      (first - outerFirst + (last - first) * time) / (outerLast - outerFirst) := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (c := outerLast - outerFirst) spanNonzero
    rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ spanNonzero, firstOriginal, lastOriginal]
    dsimp only [Affine.sourceParameter]
    ring1
  have tangent : interval.finish - interval.start = (last - first) / (outerLast - outerFirst) := by
    apply Rat.Fraction.Field.mul_right_cancel_of_ne (c := outerLast - outerFirst) spanNonzero
    rewrite [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ spanNonzero, firstOriginal, lastOriginal]
    ring1
  exact (Gaussian.Basic.mul_comm _ _).trans (by
    rewrite [parameter, tangent]
    exact interval_normalized_chain outerFirst outerLast first last time spanNonzero radiusNonzero)

/-- The retained affine endpoint source compares with its genuine positive physical interval source.

Original outer bounds and actual contained parameter endpoints derive the
affine source admission. The physical endpoint equations retain the same
parameter map and formal constant Jacobian; the target's own rational
bounds derive its admission and zero exclusion. Both completed heads,
geometries and controllers remain supplied caches. Descending and
stationary physical intervals are included without a new programme or
an assumed source, admission or output relation.
-/
def interval_affine_output_equivalent_ofObservations (outerFirst outerLast : Rational)
    (ordered : outerFirst < outerLast) (interval : Interval)
    (referenceLower referenceUpper referenceNumeratorBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds (intervalCoefficient outerFirst outerLast)
      referenceLower referenceUpper referenceNumeratorBound)
    {sourceLower sourceUpper sourceNumeratorBound : Rational}
    (source : RefinementProgram.AffineSource (intervalCoefficient outerFirst outerLast) interval
      sourceLower sourceUpper sourceNumeratorBound)
    (firstInside : 0 ≤ interval.start ∧ interval.start ≤ 1)
    (lastInside : 0 ≤ interval.finish ∧ interval.finish ≤ 1)
    (first last : Rational)
    (firstOriginal : first = outerFirst + (outerLast - outerFirst) * interval.start)
    (lastOriginal : last = outerFirst + (outerLast - outerFirst) * interval.finish)
    {targetLower targetUpper targetNumeratorBound : Rational}
    {targetBounds : RefinementProgram.RationalBounds (intervalCoefficient first last)
      targetLower targetUpper targetNumeratorBound}
    (target : RefinementProgram.RationalSource (intervalCoefficient first last)
      targetLower targetUpper targetNumeratorBound targetBounds)
    (sourceOutput targetOutput : CoherentNamed)
    (sourceGeometric targetGeometric : GeometricApproximation)
    (sourceOutputOriginal : sourceOutput = source.program.output)
    (targetOutputOriginal : targetOutput = target.program.output)
    (sourceGeometricOriginal : sourceGeometric = source.program.geometric)
    (targetGeometricOriginal : targetGeometric = target.program.geometric)
    (sourceCompared : NamedEquivalent sourceOutput.name sourceGeometric.toApproximation.toNamed)
    (targetCompared : NamedEquivalent targetOutput.name targetGeometric.toApproximation.toNamed)
    (_sourceComparedOriginal : sourceCompared = Comparison.output_equivalent_geometric_ofObservations
      source.program sourceOutput sourceGeometric sourceOutputOriginal sourceGeometricOriginal)
    (_targetComparedOriginal : targetCompared = Comparison.output_equivalent_geometric_ofObservations
      target.program targetOutput targetGeometric targetOutputOriginal targetGeometricOriginal) :
    NamedEquivalent sourceOutput.name targetOutput.name := by
  have sourceAdmitted : source.program.Admits (fun time =>
      (intervalCoefficient first last).eval (Gaussian.Cast.Path.ofCoordinate time)) := by
    apply (source.admits_ofEndpoints referenceLower referenceUpper referenceNumeratorBound
      referenceBounds firstInside lastInside).congr
    intro time lower upper
    have radiusPositive := targetBounds.1.trans_le (targetBounds.2.2 time lower upper).1
    change 0 < first + time * ((last - first) + time * 0) at radiusPositive
    have restored : first + time * ((last - first) + time * 0) = first + (last - first) * time := by ring1
    exact interval_affine_chain outerFirst outerLast first last time interval
      (Arithmetic.sub_pos_direct ordered).ne' firstOriginal lastOriginal (radiusPositive.trans_eq restored).ne'
  let payment := 4 * (source.program.errorScale + target.program.errorScale)
  have nonnegative : 0 ≤ payment := Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.add_le_add_direct source.program.errorScale_nonneg target.program.errorScale_nonneg)
  have samples (stage : Nat) : Norm.Basic.normSq
      (sourceGeometric.sample stage - targetGeometric.sample stage) ≤ quarterRadius payment stage := by
    have firstSample := congrArg (fun actual : GeometricApproximation => actual.sample stage)
      sourceGeometricOriginal
    have lastSample := congrArg (fun actual : GeometricApproximation => actual.sample stage)
      targetGeometricOriginal
    change sourceGeometric.sample stage = (source.program.model stage).integralSample at firstSample
    change targetGeometric.sample stage = (target.program.model stage).integralSample at lastSample
    rewrite [firstSample, lastSample]
    exact sourceAdmitted.difference_sample_le target.admitted stage
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    sourceGeometric targetGeometric payment nonnegative samples
  exact sourceCompared.trans (compared.trans targetCompared.symm)

end

namespace IntervalSource.Observed

open Purelib.Data.Rat

/-- Genuine scaled and joined positive sources derive the product reading from the same saved observations.

The three original one-to-endpoint programmes and the supplied scaled
interval keep their complete sources, heads, geometries and controllers.
Their true positive endpoints derive the scale coefficient and common
primitive telescope. No source, admission or logarithm identity is input.
-/
def mul_output_equivalent_ofObservations (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (Arithmetic.mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (Arithmetic.mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (reference : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage reference depth) :
    NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name := by
  let scaledCompared := interval_scale_output_equivalent_ofObservations
    1 rightValue leftValue leftValue (leftValue * rightValue)
    (of_decide_eq_true rfl) rightPositive leftPositive (Fraction.Field.mul_one_direct leftValue).symm rfl
    (source right) (source scaled) (output right) (output scaled) (geometric right) (geometric scaled)
    (output_original right) (output_original scaled) (geometric_original right) (geometric_original scaled)
    (comparison right) (comparison scaled) (comparison_original right) (comparison_original scaled)
  let joined := joined_output_equivalent_ofObservations leftValue (leftValue * rightValue)
    leftPositive (Arithmetic.mul_pos_direct leftPositive rightPositive) left scaled whole
    outerFirst outerLast outerPositive outerOrdered reference oneInside leftInside productInside stages
  exact joined.trans (Congruence.coherentAdd_respects (output left) (output left) (output scaled) (output right)
    (NamedEquivalent.refl (output left).name) scaledCompared.symm)

/-- The original positive product law constructs only its missing scaled interval and enclosing reference.

The three supplied one-to-endpoint observations remain unchanged. One
strictly positive enclosing interval contains their actual joining path,
including stationary and descending occurrences. Its original primitive
stages and the missing scaled observation pay the same geometric law.
-/
def mul_output_equivalent (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (Arithmetic.mul_pos_direct leftPositive rightPositive)) :
    NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name := by
  let productValue := leftValue * rightValue
  have productPositive : 0 < productValue := Arithmetic.mul_pos_direct leftPositive rightPositive
  let scaled := prepare leftValue productValue leftPositive productPositive
  let lower := min 1 (min leftValue productValue)
  have lowerPositive : 0 < lower := Fraction.Order.Basic.lt_min (of_decide_eq_true rfl)
    (Fraction.Order.Basic.lt_min leftPositive productPositive)
  have lowerOne : lower ≤ 1 := Fraction.Order.Basic.min_le_left _ _
  have lowerLeft : lower ≤ leftValue := (Fraction.Order.Basic.min_le_right _ _).trans
    (Fraction.Order.Basic.min_le_left _ _)
  have lowerProduct : lower ≤ productValue := (Fraction.Order.Basic.min_le_right _ _).trans
    (Fraction.Order.Basic.min_le_right _ _)
  let upper := 1 + leftValue + productValue
  have upperOne : (1 : Rational) < upper := by
    have positive := Arithmetic.add_lt_add_direct leftPositive productPositive
    have paid := Arithmetic.add_lt_add_right_direct positive 1
    exact ((show (1 : Rational) = (0 + 0) + 1 by ring1).trans_lt paid).trans_eq (by
      dsimp only [upper]
      ring1)
  have upperLeft : leftValue ≤ upper := by
    have nonnegative := Arithmetic.add_le_add_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 1)
      productPositive.le
    have paid := Arithmetic.add_le_add_right_direct nonnegative leftValue
    exact ((show leftValue = (0 + 0) + leftValue by ring1).trans_le paid).trans_eq (by
      dsimp only [upper]
      ring1)
  have upperProduct : productValue ≤ upper := by
    have nonnegative := Arithmetic.add_le_add_direct (of_decide_eq_true rfl : (0 : Rational) ≤ 1)
      leftPositive.le
    have paid := Arithmetic.add_le_add_right_direct nonnegative productValue
    exact ((show productValue = (0 + 0) + productValue by ring1).trans_le paid).trans_eq rfl
  have ordered : lower < upper := lowerOne.trans_lt upperOne
  let reference := intervalSource lower upper lowerPositive (lowerPositive.trans ordered)
  exact mul_output_equivalent_ofObservations leftValue rightValue leftPositive rightPositive left right whole scaled
    lower upper lowerPositive ordered reference ⟨lowerOne, upperOne.le⟩ ⟨lowerLeft, upperLeft⟩
    ⟨lowerProduct, upperProduct⟩ (fun depth => PrimitiveStage.prepare reference depth)

open Purelib.Approximation
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic.RefinementProgram.RationalSource (PrimitiveStage)

section

variable {unit : DyadicSource 1} {unitHead : CoherentNamed} {unitView : GeometricApproximation}
variable {unitOriginal : unitHead = unit.program.output} {unitViewOriginal : unitView = unit.program.geometric}
variable {unitCompared : NamedEquivalent unitHead.name unitView.toApproximation.toNamed}
variable {unitComparedOriginal : unitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitHead unitView unitOriginal unitViewOriginal} {count : Nat}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {reference : RefinementProgram}
variable {localProgram : RefinementProgram}
variable {first : Rational → Canonical}
variable {second : Rational → Canonical}
variable {third : Rational → Canonical}
variable {referenceAdmitted : reference.Admits first}
variable {unitAdmitted : unit.program.Admits second}
variable {reduced : Canonical}
variable {reducedOriginal : reduced = coordinate (Reduction.reducedArgument 2)}
variable {bound : normSq reduced ≤ 1 / 9}
variable {sourceCoordinate : Cell.Spatial.Coordinate 0 reduced}
variable {localStages : ∀ depth, Primitive.Stage sourceCoordinate depth}
variable {localProgramOriginal : localProgram = Primitive.program localStages (of_decide_eq_true rfl) bound}
variable {thirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (reduced - 0) * (2 / (1 - (Affine.line 0 (reduced - 0) time) ^ 2)) = third time}
variable {referenceStages : ∀ depth, RefinementProgram.PrimitiveStage reference depth}
variable {map : Rational → Rational}
variable {tangent : Rational → Rational}
variable {initial : Rational}
variable {terminal : Rational}
variable {initial_eq : map 0 = initial}
variable {terminal_eq : map 1 = terminal}
variable {inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ map time ∧ map time ≤ 1}
variable {tangentBound : Rational}
variable {displacementBound : Rational}
variable {remainderBound : Rational}
variable {tangentNonnegative : 0 ≤ tangentBound}
variable {remainderNonnegative : 0 ≤ remainderBound}
variable {tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound}
variable {displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y) ^ 2 ≤ displacementBound * (x - y) ^ 2}
variable {remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (map x - map y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4}
variable {intervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    second time = first (initial + (terminal - initial) * time) * (⟨terminal - initial, 0⟩ : Canonical)}
variable {mappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    third time = first (map time) * (⟨tangent time, 0⟩ : Canonical)}
variable {payment : Rational}
variable {paymentOriginal : payment = 8 * ((tangentBound + (terminal - initial) ^ 2) *
    reference.errorScale + unit.program.errorScale + localProgram.errorScale)}
variable {localHead : CoherentNamed}
variable {localGeometric : GeometricApproximation}
variable {localHeadOriginal : localHead = localProgram.output}
variable {localGeometricOriginal : localGeometric = localProgram.geometric}
variable {localCompared : NamedEquivalent localHead.name localGeometric.toApproximation.toNamed}
variable {localComparedOriginal : localCompared = Comparison.output_equivalent_geometric_ofObservations
    localProgram localHead localGeometric localHeadOriginal localGeometricOriginal}
variable {localSource : GeometricApproximation}
variable {localSourceOriginal : localSource = Primitive.source reduced bound}
variable {primitiveMeaning : NamedEquivalent localHead.name (PeriodMatrix.geometricNamed localSource).name}
variable {primitiveMeaningOriginal : primitiveMeaning = Primitive.output_equivalent_source_ofObservations
    localStages bound localProgram localProgramOriginal localSource localSourceOriginal localHead localGeometric
    localHeadOriginal localGeometricOriginal localCompared localComparedOriginal}
variable {sourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed localSource).name Dyadic.Name.logTwo}
variable {sourceMeaningOriginal : sourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) reduced reducedOriginal bound localSource localSourceOriginal}
variable {unitMeaning : NamedEquivalent unitHead.name localHead.name}
variable {unitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (bound := bound) (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal)
    unitMeaning}
variable {localMeaning : NamedEquivalent localHead.name Dyadic.Name.logTwo}
variable {localMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := localProgram) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (localHead := localHead) (localGeometric := localGeometric)
    (localHeadOriginal := localHeadOriginal) (localGeometricOriginal := localGeometricOriginal)
    (localCompared := localCompared) (localComparedOriginal := localComparedOriginal)
    (localSource := localSource) (localSourceOriginal := localSourceOriginal)
    (primitiveMeaning := primitiveMeaning) (primitiveMeaningOriginal := primitiveMeaningOriginal)
    (sourceMeaning := sourceMeaning) (sourceMeaningOriginal := sourceMeaningOriginal)
    localMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (calibration : Dyadic.Name.Calibration
    (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
    (second := second) (third := third) (referenceAdmitted := referenceAdmitted) (unitAdmitted := unitAdmitted)
    (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
    (sourceCoordinate := sourceCoordinate) (localStages := localStages)
    (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
    (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
    (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
    (tangentBound := tangentBound) (displacementBound := displacementBound) (remainderBound := remainderBound)
    (tangentNonnegative := tangentNonnegative) (remainderNonnegative := remainderNonnegative)
    (tangent_le := tangent_le) (displacement := displacement) (remainder := remainder)
    (intervalChain := intervalChain) (mappedChain := mappedChain) (payment := payment)
    (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
    (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
    (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
    (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
    (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
    (localComparedOriginal := localComparedOriginal) (localSource := localSource)
    (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
    (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
    (sourceMeaningOriginal := sourceMeaningOriginal)
    unitMeaning unitMeaningOriginal localMeaning localMeaningOriginal)
    (periodName : CoherentNamed) (periodOriginal : periodName.name = Dyadic.Name.logTwo)
    (row : NamedEquivalent unitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) periodName).name)
    (rowOriginal : row = Dyadic.Name.Calibration.unitReading
      (reference := reference) (unit := unit.program) (localProgram := localProgram) (first := first)
      (second := second) (third := third) (referenceAdmitted := referenceAdmitted)
      (unitAdmitted := unitAdmitted) (reduced := reduced) (reducedOriginal := reducedOriginal) (bound := bound)
      (sourceCoordinate := sourceCoordinate) (localStages := localStages)
      (localProgramOriginal := localProgramOriginal) (thirdOriginal := thirdOriginal)
      (referenceStages := referenceStages) (map := map) (tangent := tangent) (initial := initial)
      (terminal := terminal) (initial_eq := initial_eq) (terminal_eq := terminal_eq) (inside := inside)
      (tangentBound := tangentBound) (displacementBound := displacementBound)
      (remainderBound := remainderBound) (tangentNonnegative := tangentNonnegative)
      (remainderNonnegative := remainderNonnegative) (tangent_le := tangent_le) (displacement := displacement)
      (remainder := remainder) (intervalChain := intervalChain) (mappedChain := mappedChain)
      (payment := payment) (paymentOriginal := paymentOriginal) (unitHead := unitHead) (localHead := localHead)
      (unitGeometric := unitView) (localGeometric := localGeometric) (unitHeadOriginal := unitOriginal)
      (localHeadOriginal := localHeadOriginal) (unitGeometricOriginal := unitViewOriginal)
      (localGeometricOriginal := localGeometricOriginal) (unitCompared := unitCompared)
      (unitComparedOriginal := unitComparedOriginal) (localCompared := localCompared)
      (localComparedOriginal := localComparedOriginal) (localSource := localSource)
      (localSourceOriginal := localSourceOriginal) (primitiveMeaning := primitiveMeaning)
      (primitiveMeaningOriginal := primitiveMeaningOriginal) (sourceMeaning := sourceMeaning)
      (sourceMeaningOriginal := sourceMeaningOriginal)
      (unitMeaning := unitMeaning) (unitOriginal := unitMeaningOriginal)
      (localMeaning := localMeaning) (localOriginal := localMeaningOriginal) calibration periodName periodOriginal)

/-- Three retained source names preserve their supplied product controller. -/
private def productNames (leftHead rightHead wholeHead leftName rightName productName : CoherentNamed)
    (sourceCompared : NamedEquivalent wholeHead.name (CoherentNamed.add leftHead rightHead).name)
    (leftNamed : NamedEquivalent leftHead.name leftName.name)
    (rightNamed : NamedEquivalent rightHead.name rightName.name)
    (productNamed : NamedEquivalent wholeHead.name productName.name) :
    NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name := by
  let named := Congruence.coherentAdd_respects leftHead leftName rightHead rightName leftNamed rightNamed
  exact (NamedEquivalent.refl productName.name).trans (productNamed.symm.trans (sourceCompared.trans named))

/-- The same saved positive-source banks name the product through the original total-positive-log programmes.

The completed source-product comparison and all three automatic naming
controllers are supplied with their exact original factory equations.
Their original heads, geometries, calibration and log-two row stay
retained. The actual cached endpoint names remain runtime operands; no
logarithm balance, dyadic-count equation or source reading is a premise.
-/
def positive_mul_output_equivalent_ofObservations (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (Arithmetic.mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (Arithmetic.mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    (sourceComparedOriginal : sourceCompared = mul_output_equivalent_ofObservations
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages)
    (leftName rightName productName : CoherentNamed)
    (leftNameOriginal : leftName = Positive.Coherent.positiveLog (Named.exact (coordinate leftValue))
      (PositiveReal.exact leftValue leftPositive))
    (rightNameOriginal : rightName = Positive.Coherent.positiveLog (Named.exact (coordinate rightValue))
      (PositiveReal.exact rightValue rightPositive))
    (productNameOriginal : productName = Positive.Coherent.positiveLog
      (Named.exact (coordinate (leftValue * rightValue)))
      (PositiveReal.exact (leftValue * rightValue) (Arithmetic.mul_pos_direct leftPositive rightPositive)))
    (leftNamed : NamedEquivalent (output left).name leftName.name)
    (rightNamed : NamedEquivalent (output right).name rightName.name)
    (productNamed : NamedEquivalent (output whole).name productName.name)
    (_leftNamedOriginal : leftNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output left).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal leftValue leftPositive left)
      (congrArg CoherentNamed.name leftNameOriginal.symm))
    (_rightNamedOriginal : rightNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output right).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal rightValue rightPositive right)
      (congrArg CoherentNamed.name rightNameOriginal.symm))
    (_productNamedOriginal : productNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output whole).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal
        (leftValue * rightValue) (Arithmetic.mul_pos_direct leftPositive rightPositive) whole)
      (congrArg CoherentNamed.name productNameOriginal.symm)) :
    NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name := by
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    sourceCompared sourceComparedOriginal
  exact productNames (output left) (output right) (output whole) leftName rightName productName
    retained leftNamed rightNamed productNamed

/-- The original positive-product factory retains its complete previous value.

The shared naming branch uses the same source controller and all three
supplied naming controllers, with their original transport expressions.
-/
theorem positive_mul_output_equivalent_ofObservations_original (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (Arithmetic.mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (Arithmetic.mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    (sourceComparedOriginal : sourceCompared = mul_output_equivalent_ofObservations
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages)
    (leftName rightName productName : CoherentNamed)
    (leftNameOriginal : leftName = Positive.Coherent.positiveLog (Named.exact (coordinate leftValue))
      (PositiveReal.exact leftValue leftPositive))
    (rightNameOriginal : rightName = Positive.Coherent.positiveLog (Named.exact (coordinate rightValue))
      (PositiveReal.exact rightValue rightPositive))
    (productNameOriginal : productName = Positive.Coherent.positiveLog
      (Named.exact (coordinate (leftValue * rightValue)))
      (PositiveReal.exact (leftValue * rightValue) (Arithmetic.mul_pos_direct leftPositive rightPositive)))
    (leftNamed : NamedEquivalent (output left).name leftName.name)
    (rightNamed : NamedEquivalent (output right).name rightName.name)
    (productNamed : NamedEquivalent (output whole).name productName.name)
    (_leftNamedOriginal : leftNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output left).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal leftValue leftPositive left)
      (congrArg CoherentNamed.name leftNameOriginal.symm))
    (_rightNamedOriginal : rightNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output right).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal rightValue rightPositive right)
      (congrArg CoherentNamed.name rightNameOriginal.symm))
    (_productNamedOriginal : productNamed = Eq.ndrec
      (motive := fun name => NamedEquivalent (output whole).name name)
      (positive_output_equivalent calibration periodName periodOriginal row rowOriginal
        (leftValue * rightValue) (Arithmetic.mul_pos_direct leftPositive rightPositive) whole)
      (congrArg CoherentNamed.name productNameOriginal.symm)) :
    positive_mul_output_equivalent_ofObservations calibration periodName periodOriginal row rowOriginal
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages
      sourceCompared sourceComparedOriginal leftName rightName productName
      leftNameOriginal rightNameOriginal productNameOriginal leftNamed rightNamed productNamed
      _leftNamedOriginal _rightNamedOriginal _productNamedOriginal =
      (let retained := Eq.ndrec (motive := fun _ =>
          NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
          sourceCompared sourceComparedOriginal
       let named := Congruence.coherentAdd_respects
          (output left) leftName (output right) rightName leftNamed rightNamed
       (NamedEquivalent.refl productName.name).trans (productNamed.symm.trans (retained.trans named))) := by
  rfl

/-- The exact original positive-interval naming factory on the same retained source and names.

This named proposition keeps the completed controller and its complete
factory equation without expanding the cached construction at adopters.
-/
def IntervalOriginal (value : Rational) (positive : 0 < value)
    (bank : Observed 1 value (of_decide_eq_true rfl) positive) (target oneName : CoherentNamed)
    (targetOriginal : target = Positive.Coherent.positiveLog (Named.exact (coordinate value))
      (PositiveReal.exact value positive))
    (oneOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (actual : NamedEquivalent (output bank).name (CoherentNamed.add target (CoherentNamed.neg oneName)).name) : Prop :=
  actual = Eq.ndrec
      (motive := fun target => NamedEquivalent (output bank).name
        (CoherentNamed.add target (CoherentNamed.neg oneName)).name)
      (Eq.ndrec (motive := fun initial => NamedEquivalent (output bank).name
          (CoherentNamed.add (Positive.Coherent.positiveLog (Named.exact (coordinate value))
            (PositiveReal.exact value positive))
            (CoherentNamed.neg initial)).name)
        (positive_interval_output_equivalent calibration periodName periodOriginal row rowOriginal
          1 value (of_decide_eq_true rfl)
          positive bank) oneOriginal.symm)
      targetOriginal.symm

/-- An original completed interval-factory equation constructs its same erased provenance. -/
theorem IntervalOriginal.ofEquation (value : Rational) (positive : 0 < value)
    (bank : Observed 1 value (of_decide_eq_true rfl) positive) (target oneName : CoherentNamed)
    (targetOriginal : target = Positive.Coherent.positiveLog (Named.exact (coordinate value))
      (PositiveReal.exact value positive))
    (oneOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (actual : NamedEquivalent (output bank).name (CoherentNamed.add target (CoherentNamed.neg oneName)).name)
    (same : actual = Eq.ndrec
      (motive := fun target => NamedEquivalent (output bank).name
        (CoherentNamed.add target (CoherentNamed.neg oneName)).name)
      (Eq.ndrec (motive := fun initial => NamedEquivalent (output bank).name
          (CoherentNamed.add (Positive.Coherent.positiveLog (Named.exact (coordinate value))
            (PositiveReal.exact value positive))
            (CoherentNamed.neg initial)).name)
        (positive_interval_output_equivalent calibration periodName periodOriginal row rowOriginal
          1 value (of_decide_eq_true rfl)
          positive bank) oneOriginal.symm)
      targetOriginal.symm) :
    IntervalOriginal calibration periodName periodOriginal row rowOriginal value positive bank target oneName
      targetOriginal oneOriginal actual := by
  exact same

/-- Read the complete original factory equation of the retained interval controller. -/
theorem IntervalOriginal.equation (value : Rational) (positive : 0 < value)
    (bank : Observed 1 value (of_decide_eq_true rfl) positive) (target oneName : CoherentNamed)
    (targetOriginal : target = Positive.Coherent.positiveLog (Named.exact (coordinate value))
      (PositiveReal.exact value positive))
    (oneOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (actual : NamedEquivalent (output bank).name (CoherentNamed.add target (CoherentNamed.neg oneName)).name)
        (original : IntervalOriginal calibration periodName periodOriginal row rowOriginal value positive bank
      target oneName
      targetOriginal oneOriginal actual) :
    actual = Eq.ndrec
      (motive := fun target => NamedEquivalent (output bank).name
        (CoherentNamed.add target (CoherentNamed.neg oneName)).name)
      (Eq.ndrec (motive := fun initial => NamedEquivalent (output bank).name
          (CoherentNamed.add (Positive.Coherent.positiveLog (Named.exact (coordinate value))
            (PositiveReal.exact value positive))
            (CoherentNamed.neg initial)).name)
        (positive_interval_output_equivalent calibration periodName periodOriginal row rowOriginal
          1 value (of_decide_eq_true rfl)
          positive bank) oneOriginal.symm)
      targetOriginal.symm := by
  exact original

/-- Saved positive-interval controllers name a product without rebuilding their endpoint banks.

Each supplied controller is the original interval factory at one and its
endpoint, transported only through the retained endpoint-name equations.
The original positive-log-one comparison removes the same initial name.
-/
def positive_mul_interval_output_equivalent_ofObservations (leftValue rightValue : Rational)
    (leftPositive : 0 < leftValue) (rightPositive : 0 < rightValue)
    (left : Observed 1 leftValue (of_decide_eq_true rfl) leftPositive)
    (right : Observed 1 rightValue (of_decide_eq_true rfl) rightPositive)
    (whole : Observed 1 (leftValue * rightValue) (of_decide_eq_true rfl)
      (Arithmetic.mul_pos_direct leftPositive rightPositive))
    (scaled : Observed leftValue (leftValue * rightValue) leftPositive
      (Arithmetic.mul_pos_direct leftPositive rightPositive))
    (outerFirst outerLast : Rational) (outerPositive : 0 < outerFirst) (outerOrdered : outerFirst < outerLast)
    (outer : IntervalSource outerFirst outerLast outerPositive (outerPositive.trans outerOrdered))
    (oneInside : outerFirst ≤ 1 ∧ 1 ≤ outerLast)
    (leftInside : outerFirst ≤ leftValue ∧ leftValue ≤ outerLast)
    (productInside : outerFirst ≤ leftValue * rightValue ∧ leftValue * rightValue ≤ outerLast)
    (stages : ∀ depth, PrimitiveStage outer depth)
    (sourceCompared : NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    (sourceComparedOriginal : sourceCompared = mul_output_equivalent_ofObservations
      leftValue rightValue leftPositive rightPositive left right whole scaled
      outerFirst outerLast outerPositive outerOrdered outer oneInside leftInside productInside stages)
    (leftName rightName productName : CoherentNamed)
    (leftNameOriginal : leftName = Positive.Coherent.positiveLog (Named.exact (coordinate leftValue))
      (PositiveReal.exact leftValue leftPositive))
    (rightNameOriginal : rightName = Positive.Coherent.positiveLog (Named.exact (coordinate rightValue))
      (PositiveReal.exact rightValue rightPositive))
    (productNameOriginal : productName = Positive.Coherent.positiveLog
      (Named.exact (coordinate (leftValue * rightValue)))
      (PositiveReal.exact (leftValue * rightValue) (Arithmetic.mul_pos_direct leftPositive rightPositive)))

    (oneName : CoherentNamed)
    (oneOriginal : oneName = Positive.Coherent.positiveLog (Named.exact (coordinate 1))
      (PositiveReal.exact 1 (of_decide_eq_true rfl)))
    (oneZero : NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name)
    (oneZeroOriginal : oneZero = Positive.Coherent.one_ofOutput (of_decide_eq_true rfl) oneName oneOriginal)
    (leftInterval : NamedEquivalent (output left).name
      (CoherentNamed.add leftName (CoherentNamed.neg oneName)).name)
    (rightInterval : NamedEquivalent (output right).name
      (CoherentNamed.add rightName (CoherentNamed.neg oneName)).name)
    (productInterval : NamedEquivalent (output whole).name
      (CoherentNamed.add productName (CoherentNamed.neg oneName)).name)
    (leftIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      leftValue leftPositive left leftName oneName
      leftNameOriginal oneOriginal leftInterval)
    (rightIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      rightValue rightPositive right rightName oneName
      rightNameOriginal oneOriginal rightInterval)
    (productIntervalOriginal : IntervalOriginal calibration periodName periodOriginal row rowOriginal
      (leftValue * rightValue) (Arithmetic.mul_pos_direct leftPositive rightPositive) whole productName oneName
      productNameOriginal oneOriginal productInterval) :
    NamedEquivalent productName.name (CoherentNamed.add leftName rightName).name := by
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent (output whole).name (CoherentNamed.add (output left) (output right)).name)
    sourceCompared sourceComparedOriginal
  let retainedOne := Eq.ndrec (motive := fun _ =>
    NamedEquivalent oneName.name (CoherentNamed.Coherence.exact 0).name) oneZero oneZeroOriginal
  let negativeOne := (coherentNeg_respects oneName (CoherentNamed.Coherence.exact 0) retainedOne).trans
    Purelib.Approximation.Gaussian.Coherent.Additive.zero_equivalent_neg_zero.symm
  let drop (target : CoherentNamed) :=
    (Congruence.coherentAdd_respects target target (CoherentNamed.neg oneName)
      (CoherentNamed.Coherence.exact 0) (NamedEquivalent.refl _) negativeOne).trans
      (Add.coherentAdd_zero_right target)
  let retainedLeft := Eq.ndrec (motive := fun _ => NamedEquivalent (output left).name
    (CoherentNamed.add leftName (CoherentNamed.neg oneName)).name) leftInterval
      (IntervalOriginal.equation calibration periodName periodOriginal row rowOriginal
        leftValue leftPositive left leftName oneName
        leftNameOriginal oneOriginal leftInterval leftIntervalOriginal)
  let retainedRight := Eq.ndrec (motive := fun _ => NamedEquivalent (output right).name
    (CoherentNamed.add rightName (CoherentNamed.neg oneName)).name) rightInterval
      (IntervalOriginal.equation calibration periodName periodOriginal row rowOriginal
        rightValue rightPositive right rightName oneName
        rightNameOriginal oneOriginal rightInterval rightIntervalOriginal)
  let retainedProduct := Eq.ndrec (motive := fun _ => NamedEquivalent (output whole).name
    (CoherentNamed.add productName (CoherentNamed.neg oneName)).name) productInterval
      (IntervalOriginal.equation calibration periodName periodOriginal row rowOriginal
        (leftValue * rightValue) (Arithmetic.mul_pos_direct leftPositive rightPositive) whole productName oneName
        productNameOriginal oneOriginal productInterval productIntervalOriginal)
  exact productNames (output left) (output right) (output whole) leftName rightName productName
    retained (retainedLeft.trans (drop leftName)) (retainedRight.trans (drop rightName))
    (retainedProduct.trans (drop productName))

end

end IntervalSource.Observed

end Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm

end
