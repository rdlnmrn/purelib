module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation.Cell
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Denominator
import Purelib.Geometry.Rational.Box.Polynomial.Variation
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Sparse.Coefficients

/-! # Uniform velocity and acceleration bounds on the original directed strip sides -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (DenominatorFloors chartCoordinates chartCoordinates_eq)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → TurnPrepared
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate

variable {strip : GraphStrip} {side : Index}

set_option genInjectivity false in
/-- Absolute coordinate bounds on the actual velocity and acceleration of a directed side.

The bounds concern the same original saved tangent curve and any retained
preparation of that curve on its original unit clock.
-/
public structure JetBounds (native : Side strip side) where
  /-- The common bound for both original velocity coordinates. -/
  velocity : Rational
  /-- The common bound for both original acceleration coordinates. -/
  acceleration : Rational
  /-- The velocity bound is nonnegative. -/
  velocityNonnegative : 0 ≤ velocity
  /-- The acceleration bound is nonnegative. -/
  accelerationNonnegative : 0 ≤ acceleration
  /-- The original side's velocity and acceleration obey their respective coordinate bounds. -/
  bound : ∀ prepared : TurnPrepared native.differential.tangentCurve 0 1, ∀ time, 0 ≤ time → time ≤ 1 →
    Fraction.abs (prepared.chartPoint time).x ≤ velocity ∧
      Fraction.abs (prepared.chartPoint time).y ≤ velocity ∧
      Fraction.abs (prepared.chartTangent time).x ≤ acceleration ∧
      Fraction.abs (prepared.chartTangent time).y ≤ acceleration

/-- The original directed unit clock as a degenerate box in its actual coordinate axis. -/
private def unitAxis : Box := ⟨0, 1, 0, 0, by decide +kernel, by decide +kernel⟩

/-- A positive squared denominator floor on the original unit clock axis. -/
private abbrev AxisFloor (input : RationalFunction 2) :=
  {floor : Rational // 0 < floor ∧
    ∀ tag : Canonical, unitAxis.Contains tag → floor ≤ input.denominator.eval (environment ⟨tag.re, tag.im⟩) ^ 2}

/-- The original signed affine clock transfers the actual graph coordinate's denominator floor. -/
private def imageFloor {floors : Purelib.Data.Vector Rational 2}
    (bounds : DenominatorFloors strip (chartCoordinates strip) floors) (component : Fin 2) :
    AxisFloor (environment (image strip side) component) := by
  let input := environment (image strip side) component
  if unit : input.denominator.terms = (Sparse.constant (1 : Rational)).terms then
    have literal : input.denominator = Sparse.constant 1 :=
      Sparse.ext (fun index => congrArg (Terms.coefficient index) unit)
    refine ⟨1, by decide +kernel, fun tag _ => ?_⟩
    change (1 : Rational) ≤ input.denominator.eval (environment ⟨tag.re, tag.im⟩) ^ 2
    rewrite [literal, Sparse.eval_constant]
    decide +kernel
  else
    refine ⟨floors.get component, (bounds component).1, ?_⟩
    intro tag inside
    have ordinate : tag.im = 0 := Basic.le_antisymm _ _ inside.2.2.2 inside.2.2.1
    have atParameter := parameter_mem strip side tag.re inside.1 inside.2.1
    have bound := (bounds component).2 ⟨(parameter strip side tag.re).x, (parameter strip side tag.re).y⟩ atParameter
    rewrite [chartCoordinates_eq] at bound
    change floors.get component ≤
      (environment (image strip side) component).denominator.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)) ^ 2
    rewrite [ordinate, image_denominator]
    exact bound

/-- The original quotient rule squares the same denominator and its certified floor. -/
private def derivativeFloor {input : RationalFunction 2} (floor : AxisFloor input) :
    AxisFloor (input.derivative 0) := by
  refine ⟨floor.val ^ 2, Arithmetic.pow_pos_direct floor.property.1 2, ?_⟩
  intro tag inside
  let point : Point Rational := ⟨tag.re, tag.im⟩
  change floor.val ^ 2 ≤ (Sparse.mul input.denominator input.denominator).eval (environment point) ^ 2
  rewrite [Sparse.eval_mul, Fraction.Field.mul_pow_direct]
  exact Arithmetic.pow_le_pow_direct (floor.property.1.le) (floor.property.2 tag inside) 2 |>.trans_eq (pow_two _)

/-- Bound both original directed jets from the original chart domain and coordinate floors. -/
private def jetBounds (native : Side strip side) (regular : strip.Regular)
    {floors : Purelib.Data.Vector Rational 2}
    (bounds : DenominatorFloors strip (chartCoordinates strip) floors) : JetBounds native := by
  let expressions := RationalMap.Expressions.ofMap (image strip side)
  let firstFloor (index : Fin 2) : AxisFloor ((expressions.first.get 0).get index) := by
    rewrite [expressions.first_eq]
    exact derivativeFloor (imageFloor (side := side) bounds index)
  let secondFloor (index : Fin 2) : AxisFloor (((expressions.second.get 0).get 0).get index) := by
    rewrite [expressions.second_eq]
    exact derivativeFloor (firstFloor index)
  let first (index : Fin 2) := Box.AbsoluteBounds.ofQuotient ((expressions.first.get 0).get index)
    unitAxis (firstFloor index).val (firstFloor index).property.1 (firstFloor index).property.2
  let second (index : Fin 2) := Box.AbsoluteBounds.ofQuotient (((expressions.second.get 0).get 0).get index)
    unitAxis (secondFloor index).val (secondFloor index).property.1 (secondFloor index).property.2
  let velocity := max (first 0).val.value (first 1).val.value
  let acceleration := max (second 0).val.value (second 1).val.value
  refine ⟨velocity, acceleration,
    (first 0).property.1.trans (Basic.le_max_left _ _),
    (second 0).property.1.trans (Basic.le_max_left _ _), ?_⟩
  intro prepared time lower upper
  let tag : Canonical := ⟨time, 0⟩
  have within : unitAxis.Contains tag := ⟨lower, upper, Basic.le_refl _, Basic.le_refl _⟩
  have domain := image_defined (side := side) regular time lower upper
  have tangent := native.line.tangent native.differential expressions time domain
  have jet := native.line.acceleration_of_partials native.differential prepared.differential rfl
    expressions.first expressions.first_eq expressions.second expressions.second_eq
    0 1 (by decide +kernel) (fun parameter => image_defined (side := side) regular parameter) time domain
  have velocityX := congrArg Canonical.re ((native.differential.tangentCurve_point time).trans tangent)
  have velocityY := congrArg Canonical.im ((native.differential.tangentCurve_point time).trans tangent)
  have accelerationX := congrArg Point.x jet
  have accelerationY := congrArg Point.y jet
  change (((expressions.second.get 0).get 0).get 0).eval (environment (⟨time, 0⟩ : Point Rational)) =
    (prepared.differential.tangent time).re at accelerationX
  change (((expressions.second.get 0).get 0).get 1).eval (environment (⟨time, 0⟩ : Point Rational)) =
    (prepared.differential.tangent time).im at accelerationY
  change Fraction.abs (native.differential.tangentCurve.point time).re ≤ velocity ∧
    Fraction.abs (native.differential.tangentCurve.point time).im ≤ velocity ∧
    Fraction.abs (prepared.differential.tangent time).re ≤ acceleration ∧
    Fraction.abs (prepared.differential.tangent time).im ≤ acceleration
  rw [velocityX, velocityY, ← accelerationX, ← accelerationY]
  exact ⟨((first 0).magnitude tag within).trans (Basic.le_max_left _ _),
    ((first 1).magnitude tag within).trans (Basic.le_max_right _ _),
    ((second 0).magnitude tag within).trans (Basic.le_max_left _ _),
    ((second 1).magnitude tag within).trans (Basic.le_max_right _ _)⟩

/-- Carry the same original chart floors to its retained uncut cell. -/
private def uncutChartDenominatorFloors {cuts : List Rational} {depth : Nat}
    (checked : Slabs.Prepared strip cuts depth) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    {floors : Purelib.Data.Vector Rational 2 // DenominatorFloors chart (chartCoordinates chart) floors} := by
  let floors := checked.chartDenominatorFloors
  refine ⟨floors.val, ?_⟩
  rw [checked.uncut_strip]
  exact floors.property

/-- Bound an actual coordinate denominator of a checked strip's original exterior side.

The signed affine clock transports the saved chart floor to the coordinate
used by the actual quotient side.
-/
public def uncutImageDenominatorFloor {cuts : List Rational} {depth : Nat}
    (checked : Slabs.Prepared strip cuts depth) (side : Index) (component : Fin 2) :
    let chart := checked.uncut.slabs.stripAt checked.uncutCell
    {floor : Rational // 0 < floor ∧ ∀ time : Rational, 0 ≤ time → time ≤ 1 →
      floor ≤ (environment (image chart side) component).denominator.eval
        (environment (⟨time, 0⟩ : Point Rational)) ^ 2} := by
  let original := uncutChartDenominatorFloors checked
  let floor := imageFloor (side := side) original.property component
  exact ⟨floor.val, floor.property.1, fun time lower upper =>
    floor.property.2 ⟨time, 0⟩ ⟨lower, upper, Basic.le_refl _, Basic.le_refl _⟩⟩

/-- Bound the actual original exterior side of a checked strip before any period refinement. -/
public def uncutJetBounds {cuts : List Rational} {depth : Nat} (checked : Slabs.Prepared strip cuts depth)
    (side : Index) : JetBounds ((ofSlab checked.uncut checked.uncutCell).get side) :=
  jetBounds _ (checked.uncut.regularAt checked.uncutCell) (uncutChartDenominatorFloors checked).property

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Side
