module
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Edge

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams
import Purelib.Geometry.Plane.Point.RationalMap.Affine.Ray
import Purelib.Data.Rat.Interval.UniformLocalEquality
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Signed Jacobian preparation on the original chart seam -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Cast.Path (ofCoordinate)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Topology.Polygon

universe u

variable {rootVertices rootFaces vertices faces : Nat} {Ambient : Type u}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient (fun _ => Field)}
  (mesh : Mesh original charts vertices faces)
  (edge : Fin mesh.owner.internalEdges.length) (reverse : Bool) (change : mesh.SeamChange edge reverse)

omit change in
/-- The original paired time belongs to the unit clock of the other original edge. -/
private theorem seamMateTime_inside (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let first := mesh.surface.incidence.corner (.interior edge reverse)
    0 ≤ mesh.clock first time ∧ mesh.clock first time ≤ 1 :=
  mesh.clock_bounds _ _ (mesh.surface.incidence.mate_internal_corner edge reverse) time inside.1 inside.2

/-- Read the signed determinant of the original overlap map at the original seam point. -/
@[expose] public def seamJacobianAt (time : Rational) : Rational :=
  (RationalMap.Expressions.ofMap change.val).determinant.eval (environment (mesh.seamPoint edge reverse time))

/-- Certified original metric coefficients identify the actual determinant transport on the seam.

Admission at the two original edge points supplies the coefficient domains. The mapped point
is the actual paired point at the original mate time. The determinant
identity holds before any regularity or sign certificate for the map.
-/
public theorem seamJacobian_determinants
    (nativeMetric : ∀ time, 0 ≤ time → time ≤ 1 →
      (charts.observed (mesh.seamChart edge reverse)).Admitted (mesh.seamPoint edge reverse time))
    (otherMetric : ∀ time, 0 ≤ time → time ≤ 1 →
      (charts.observed (mesh.seamChart edge (!reverse))).Admitted (mesh.seamPoint edge (!reverse) time))
    (pullback : Field.Pullback (charts.observed (mesh.seamChart edge (!reverse)))
      (RationalMap.Expressions.ofMap change.val))
    (identities : Field.CoefficientIdentities (charts.observed (mesh.seamChart edge reverse)) pullback.source)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let first := mesh.surface.incidence.corner (.interior edge reverse)
    let native := mesh.seamPoint edge reverse time
    let other := mesh.seamPoint edge (!reverse) (mesh.clock first time)
    ((charts.observed (mesh.seamChart edge reverse)).formAt native).determinant =
      (mesh.seamJacobianAt edge reverse change time) ^ 2 *
        ((charts.observed (mesh.seamChart edge (!reverse))).formAt other).determinant := by
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let native := mesh.seamPoint edge reverse time
  let paired := mesh.clock first time
  let other := mesh.seamPoint edge (!reverse) paired
  let source := charts.observed (mesh.seamChart edge reverse)
  let target := charts.observed (mesh.seamChart edge (!reverse))
  have read : change.val.Defined native ∧ change.val.eval native = other :=
    mesh.seamChange_point edge reverse change time inside.1 inside.2
  have pairedInside := seamMateTime_inside mesh edge reverse time inside
  have sourceDefined := (nativeMetric time inside.1 inside.2).1
  have otherDefined := (otherMetric paired pairedInside.1 pairedInside.2).1
  have targetDefined : target.Defined (change.val.eval native) := read.2.symm ▸ otherDefined
  have pulledDefined := pullback.source_defined native read.1 targetDefined
  have firstValue := identities.1.eval (environment native) sourceDefined.1 pulledDefined.1
  have mixedValue := identities.2.1.eval (environment native) sourceDefined.2.1 pulledDefined.2.1
  have lastValue := identities.2.2.eval (environment native) sourceDefined.2.2 pulledDefined.2.2
  have forms : source.formAt native = pullback.source.formAt native := by
    change Gram.ofCoefficients _ _ _ = Gram.ofCoefficients _ _ _
    rw [firstValue, mixedValue, lastValue]
  have determinant := (congrArg Gram.determinant forms).trans
    (pullback.source_determinant native read.1 targetDefined)
  rw [read.2] at determinant
  change _ = (mesh.seamJacobianAt edge reverse change time) ^ 2 * _
  rw [pow_two]
  exact determinant

/-- Bound the original seam Jacobian square using one positive band for both original metric determinants.

The lower ratio divides the source floor by the target upper bound. The
upper ratio divides the source upper bound by the target floor.
-/
public theorem seamJacobian_square_bounds
    (nativeMetric : ∀ time, 0 ≤ time → time ≤ 1 →
      (charts.observed (mesh.seamChart edge reverse)).Admitted (mesh.seamPoint edge reverse time))
    (otherMetric : ∀ time, 0 ≤ time → time ≤ 1 →
      (charts.observed (mesh.seamChart edge (!reverse))).Admitted (mesh.seamPoint edge (!reverse) time))
    (pullback : Field.Pullback (charts.observed (mesh.seamChart edge (!reverse)))
      (RationalMap.Expressions.ofMap change.val))
    (identities : Field.CoefficientIdentities (charts.observed (mesh.seamChart edge reverse)) pullback.source)
    (band : Interval.Bounds) (positive : 0 < band.lower)
    (sourceBand : ∀ time, 0 ≤ time → time ≤ 1 →
      band.Contains ((charts.observed (mesh.seamChart edge reverse)).formAt
        (mesh.seamPoint edge reverse time)).determinant)
    (targetBand : ∀ time, 0 ≤ time → time ≤ 1 →
      band.Contains ((charts.observed (mesh.seamChart edge (!reverse))).formAt
        (mesh.seamPoint edge (!reverse) time)).determinant)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    band.lower / band.upper ≤ (mesh.seamJacobianAt edge reverse change time) ^ 2 ∧
      (mesh.seamJacobianAt edge reverse change time) ^ 2 ≤ band.upper / band.lower := by
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let paired := mesh.clock first time
  have pairedInside := seamMateTime_inside mesh edge reverse time inside
  have source := sourceBand time inside.1 inside.2
  have target := targetBand paired pairedInside.1 pairedInside.2
  have determinant := mesh.seamJacobian_determinants edge reverse change nativeMetric otherMetric
    pullback identities time inside
  have squareNonnegative := Arithmetic.sq_nonneg_direct (mesh.seamJacobianAt edge reverse change time)
  have upperPositive := positive.trans_le band.valid
  exact ⟨(Field.div_le_iff_pos upperPositive).mpr
      (source.1.trans (determinant.trans_le (Arithmetic.mul_le_mul_of_nonneg_left_direct
        target.2 squareNonnegative))),
    (Field.le_div_iff_pos positive).mpr
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct target.1 squareNonnegative).trans
        (determinant.symm.trans_le source.2))⟩

/-- Restrict the same signed Jacobian determinant to the original affine source ray. -/
public def seamJacobianProgram : RationalPolynomial :=
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let native := mesh.triangles first.face
  let expressions := RationalMap.Expressions.ofMap change.val
  RationalMap.Affine.onRay expressions.determinant
    (native.vertex first.position) (native.edgeDirection first.position)

/-- The restricted program is defined and reads the same signed Jacobian at every original unit time. -/
public theorem seamJacobianProgram_original (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (mesh.seamJacobianProgram edge reverse change).Defined (ofCoordinate time) ∧
      (mesh.seamJacobianProgram edge reverse change).eval (ofCoordinate time) =
        ⟨mesh.seamJacobianAt edge reverse change time, 0⟩ := by
  let first := mesh.surface.incidence.corner (.interior edge reverse)
  let native := mesh.triangles first.face
  let base := native.vertex first.position
  let direction := native.edgeDirection first.position
  let expressions := RationalMap.Expressions.ofMap change.val
  have mapped := (mesh.seamChange_point edge reverse change time inside.1 inside.2).1
  have samePoint : mesh.seamPoint edge reverse time = RationalMap.Affine.rayPoint base direction time :=
    native.edge_ray first.position time
  have defined := expressions.determinant_defined _ mapped
  rw [samePoint] at defined
  refine ⟨(RationalMap.Affine.onRay_defined expressions.determinant base direction time).mpr defined, ?_⟩
  exact (RationalMap.Affine.onRay_eval expressions.determinant base direction time defined).trans
    (congrArg (fun point : Point Rational =>
      (⟨expressions.determinant.eval (environment point), 0⟩ : Canonical)) samePoint.symm)

/-- The actual restricted determinant's positive denominator floor and original secant bounds. -/
public abbrev SeamJacobianRates (band : Interval.Bounds) :=
  (floor : (mesh.seamJacobianProgram edge reverse change).ReducedFloor
    ⟨0, 1, by decide +kernel⟩ (band.upper / band.lower)) × RationalPolynomial.FirstOrderBounds floor

/-- Squaring the retained secant bound pays the original seam determinant at the two original parameters. -/
private theorem seamJacobian_variation {band : Interval.Bounds}
    (rates : mesh.SeamJacobianRates edge reverse change band)
    {x y : Rational} (xInside : 0 ≤ x ∧ x ≤ 1) (yInside : 0 ≤ y ∧ y ≤ 1) :
    (mesh.seamJacobianAt edge reverse change x - mesh.seamJacobianAt edge reverse change y) ^ 2 ≤
      rates.2.slope ^ 2 * (x - y) ^ 2 := by
  have bound := rates.2.difference x y xInside yInside
  rw [(mesh.seamJacobianProgram_original edge reverse change x xInside).2,
    (mesh.seamJacobianProgram_original edge reverse change y yInside).2] at bound
  have square := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) bound 2
  rw [Bounds.Abs.abs_sq_direct,
    show (rates.2.slope * Fraction.abs (x - y)) ^ 2 =
      rates.2.slope ^ 2 * Fraction.abs (x - y) ^ 2 by ring1, Bounds.Abs.abs_sq_direct] at square
  exact square

set_option genInjectivity false in
/-- The original start determines the orientation of the original seam Jacobian.

Success retains the same determinant's floor and first-order bounds with
strict positivity on the whole seam. An obstruction retains the exact
nonpositive determinant evaluated at the original start.
-/
public inductive SeamJacobianPreparation (band : Interval.Bounds) where
  /-- The retained original start and square clearance prove positivity at all original times. -/
  | oriented (sample : Rational) (readback : sample = mesh.seamJacobianAt edge reverse change 0)
      (rates : mesh.SeamJacobianRates edge reverse change band)
      (positive : ∀ time, 0 ≤ time → time ≤ 1 → 0 < mesh.seamJacobianAt edge reverse change time)
  /-- The nonpositive determinant at the original start violates positive orientation. -/
  | nonpositive (sample : Rational) (readback : sample = mesh.seamJacobianAt edge reverse change 0)
      (obstruction : sample ≤ 0)

/-- Check positive orientation at the original seam start and certify the whole original Jacobian.

The metric band at the original unit times gives both a positive square
floor and a range for reducing the affine quotient. A single sign test at
the original start resolves orientation.
-/
@[noinline] public def prepareSeamJacobian
    (nativeMetric : ∀ time, 0 ≤ time → time ≤ 1 →
      (charts.observed (mesh.seamChart edge reverse)).Admitted (mesh.seamPoint edge reverse time))
    (otherMetric : ∀ time, 0 ≤ time → time ≤ 1 →
      (charts.observed (mesh.seamChart edge (!reverse))).Admitted (mesh.seamPoint edge (!reverse) time))
    (pullback : Field.Pullback (charts.observed (mesh.seamChart edge (!reverse)))
      (RationalMap.Expressions.ofMap change.val))
    (identities : Field.CoefficientIdentities (charts.observed (mesh.seamChart edge reverse)) pullback.source)
    (band : Interval.Bounds) (positive : 0 < band.lower)
    (sourceBand : ∀ time, 0 ≤ time → time ≤ 1 →
      band.Contains ((charts.observed (mesh.seamChart edge reverse)).formAt
        (mesh.seamPoint edge reverse time)).determinant)
    (targetBand : ∀ time, 0 ≤ time → time ≤ 1 →
      band.Contains ((charts.observed (mesh.seamChart edge (!reverse))).formAt
        (mesh.seamPoint edge (!reverse) time)).determinant) :
    mesh.SeamJacobianPreparation edge reverse change band := by
  let sample := mesh.seamJacobianAt edge reverse change 0
  if sign : 0 < sample then
    let span : Interval.Bounds := ⟨0, 1, by decide +kernel⟩
    let program := mesh.seamJacobianProgram edge reverse change
    let squareBounds := mesh.seamJacobian_square_bounds edge reverse change nativeMetric otherMetric
      pullback identities band positive sourceBand targetBand
    have defined (time : Rational) (inside : span.Contains time) : program.Defined (ofCoordinate time) :=
      (mesh.seamJacobianProgram_original edge reverse change time inside).1
    have bounded (time : Rational) (inside : span.Contains time) :
        (program.eval (ofCoordinate time)).re ^ 2 ≤ band.upper / band.lower := by
      rw [show program.eval (ofCoordinate time) = (⟨mesh.seamJacobianAt edge reverse change time, 0⟩ : Canonical) from
        (mesh.seamJacobianProgram_original edge reverse change time inside).2]
      exact (squareBounds time inside).2
    let floor := program.reducedFloor span (band.upper / band.lower) defined bounded
    let rates : mesh.SeamJacobianRates edge reverse change band := ⟨floor, floor.firstOrderBounds defined⟩
    have floorPositive : 0 < band.lower / band.upper := Field.div_pos_direct positive (positive.trans_le band.valid)
    refine .oriented sample rfl rates ?_
    intro time lower upper
    exact span.pos_of_squared_lower (mesh.seamJacobianAt edge reverse change)
      floorPositive (Arithmetic.sq_nonneg_direct rates.2.slope) (fun t h => (squareBounds t h).1)
      (fun h₁ h₂ => seamJacobian_variation mesh edge reverse change rates h₁ h₂)
      ⟨Basic.le_refl _, by decide +kernel⟩ ⟨lower, upper⟩ sign
  else
    exact .nonpositive sample rfl (Arithmetic.le_of_not_gt_direct sign)

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Mesh
