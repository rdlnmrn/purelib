module

public import Purelib.Geometry.Plane.Metric.Connection.Expressions
public import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Denominator
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
import Purelib.Geometry.Plane.Metric.Field.Denominator
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Tagged.Period
import Purelib.RationalFunctions.Multivariate.Composition.Denominator
import Purelib.RationalFunctions.Multivariate.Reciprocal.Bounds
import Purelib.Tactic.Ring

/-! # Determinant and curvature bounds at the original rational-period chart tags -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Connection Curvature Field)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}

/-- Uniform positive squared floor for a retained rational expression on the actual native chart. -/
private abbrev NativeFloor (strip : GraphStrip) (input : RationalFunction 2) :=
  {lower : Rational // 0 < lower ∧ ∀ tag : Canonical, strip.box.Contains tag →
    lower ≤ input.denominator.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2}

/-- A physical coefficient's denominator is uniformly separated from zero after the original chart substitution. -/
private def composedFloor (checked : Prepared strip cuts depth) (input : RationalFunction 2)
    (floor : Field.DenominatorFloor strip.Contains input) :
    NativeFloor strip (input.compose (environment strip.forward)) := by
  let chart := checked.chartDenominatorFloors
  let coordinateFloor (index : Fin 2) := chart.val.get index
  have positive (index : Fin 2) : 0 < coordinateFloor index := (chart.property index).1
  let lower := input.compositionDenominatorFloor coordinateFloor floor.val
  refine ⟨lower, input.compositionDenominatorFloor_pos _ _ positive floor.property.1, ?_⟩
  intro tag inside
  let point : Point Rational := ⟨tag.re, tag.im⟩
  have domain := GraphStrip.forward_defined checked.regular point ⟨inside.1, inside.2.1⟩
  have atImage := (GraphStrip.chart checked.regular).image_mem point inside
  have coordinateBound (index : Fin 2) :
      coordinateFloor index ≤ (environment strip.forward index).denominator.eval (environment point) ^ 2 := by
    have original := (chart.property index).2 tag inside
    rw [chartCoordinates_eq] at original
    exact original
  exact input.compositionDenominatorFloor_le (environment strip.forward) (environment point)
    coordinateFloor floor.val (strip.forward.coordinate_defined point domain) positive coordinateBound floor.property.1
    ((floor.property.2 _ atImage).trans_eq
      (congrArg (fun v : Rational => v ^ 2) (Sparse.eval_congr _ _ _ (strip.forward.coordinate_eval point))))

/-- The retained Jacobian consumes two copies of the squared denominator of each original coordinate. -/
private def jacobianFloor (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward) : NativeFloor strip expressions.determinant := by
  let chart := checked.chartDenominatorFloors
  let xFloor := chart.val.get 0
  let yFloor := chart.val.get 1
  let product := xFloor ^ 2 * yFloor ^ 2
  have xPositive : 0 < xFloor := (chart.property 0).1
  have yPositive : 0 < yFloor := (chart.property 1).1
  have productPositive : 0 < product :=
    Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct xPositive 2) (Arithmetic.pow_pos_direct yPositive 2)
  refine ⟨product * product, Arithmetic.mul_pos_direct productPositive productPositive, ?_⟩
  intro tag inside
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let x := strip.forward.x.denominator
  let y := strip.forward.y.denominator
  have first : xFloor ≤ x.eval (environment point) ^ 2 := by
    have original := (chart.property 0).2 tag inside
    rw [chartCoordinates_eq] at original
    exact original
  have last : yFloor ≤ y.eval (environment point) ^ 2 := by
    have original := (chart.property 1).2 tag inside
    rw [chartCoordinates_eq] at original
    exact original
  have cross : product ≤ (Sparse.mul (Sparse.mul x x) (Sparse.mul y y)).eval (environment point) ^ 2 := by
    rw [Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
    exact (Arithmetic.mul_le_mul_direct (Arithmetic.pow_le_pow_direct xPositive.le first 2)
      (Arithmetic.pow_le_pow_direct yPositive.le last 2) (Arithmetic.sq_nonneg_direct _)
      (Arithmetic.sq_nonneg_direct _)).trans_eq (by ring1)
  have squared := Arithmetic.mul_le_mul_direct cross cross productPositive.le (Arithmetic.sq_nonneg_direct _)
  rw [expressions.determinant_eq, expressions.jacobian_eq]
  dsimp only [Matrix.determinant]
  rw [expressions.first_eq 0 0, expressions.first_eq 1 1,
    expressions.first_eq 1 0, expressions.first_eq 0 1]
  change _ ≤ (Sparse.mul (Sparse.mul (Sparse.mul x x) (Sparse.mul y y))
    (Sparse.mul (Sparse.mul x x) (Sparse.mul y y))).eval (environment point) ^ 2
  rw [Sparse.eval_mul, Fraction.Field.mul_pow_direct]
  exact squared

/-- Absolute magnitude and variation of the original chart Jacobian on its native box. -/
public def Prepared.periodJacobianBounds (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward) :
    Box.AbsoluteBounds strip.box
      (fun tag => expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) :=
  let divisor := jacobianFloor checked expressions
  Box.AbsoluteBounds.ofQuotient _ strip.box divisor.val divisor.property.1 divisor.property.2

/-- Read the original physical quotient at the native chart image, with its original denominator evidence. -/
private theorem compose_read (checked : Prepared strip cuts depth) (input : RationalFunction 2)
    (floor : Field.DenominatorFloor strip.Contains input) (tag : Canonical) (inside : strip.box.Contains tag) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    (input.compose (environment strip.forward)).eval (environment point) =
      input.eval (environment (strip.forward.eval point)) := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  have domain := GraphStrip.forward_defined checked.regular point ⟨inside.1, inside.2.1⟩
  have atImage := (GraphStrip.chart checked.regular).image_mem point inside
  have defined := input.defined_of_square_lower _ floor.val floor.property.1 (floor.property.2 _ atImage)
  dsimp only
  rw [RationalFunction.eval_compose input _ _ (strip.forward.coordinate_defined point domain)
    (RationalFunction.defined_congr input _ _ (strip.forward.coordinate_eval point) defined)]
  exact RationalFunction.eval_congr input _ _ (fun index => (strip.forward.coordinate_eval point index).symm)

/-- Absolute bounds on the chosen metric determinant at the same rational chart images. -/
public def Prepared.periodDeterminantBounds (checked : Prepared strip cuts depth) (metric : Field)
    (admission : MetricAdmission strip metric) :
    Box.AbsoluteBounds strip.box (periodParameterPullback strip
      (fun tag => metric.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))) :=
  let floor := composedFloor checked metric.determinant admission.determinantDenominator
  (Box.AbsoluteBounds.ofQuotient _ strip.box floor.val floor.property.1 floor.property.2).congr
    (compose_read checked metric.determinant admission.determinantDenominator)

/-- Absolute bounds on the selected metric's original signed curvature coefficient at chart tags. -/
public def Prepared.periodCurvatureBounds (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward) {metric : Field}
    (admission : MetricAdmission strip metric) {partials : Field.Expressions metric}
    {connection : Connection.Expressions metric partials} (curvature : Curvature.Expressions connection) :
    Box.AbsoluteBounds strip.box (densityPullback strip expressions
      (fun tag => curvature.gaussian.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))) := by
  let domain := admission.gaussianDenominator curvature
  let floor := composedFloor checked curvature.gaussian domain
  let intrinsic := Box.AbsoluteBounds.ofQuotient _ strip.box floor.val floor.property.1 floor.property.2
  apply (intrinsic.mul (checked.periodJacobianBounds expressions)).congr
  intro tag inside
  have read := compose_read checked curvature.gaussian domain tag inside
  exact congrArg (fun value : Rational => value *
    expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) read

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
