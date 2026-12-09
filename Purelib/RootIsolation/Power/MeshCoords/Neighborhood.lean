module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.RootIsolation.Power.MeshCoords
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Neighborhood
import Purelib.Data.Gaussian.Norm.Stability
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Open domains of retained ordinary inverse queries

The strict original leaf-depth payment leaves a positive inverse-target
margin at every closed-leaf point, including its sides and corners. A
finite polynomial bound on a unit square pays one smaller open square.
The same original inverse bank accepts every point of that square, and
an original RegionClearance retains a positive radicand floor there.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- The retained query has strict quadrance slack in its original inverse bank's target square.

The query may lie on a side or corner. Only its same saved leaf and the
original strict depth payment are used; strict triangle containment and
nonvanishing of any mixed numerator are unnecessary.
-/
public theorem target_slack_positive
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    0 < (coordinates.get mesh position.1).radius ^ 2 -
      normSq (polynomial.eval (query.input.sample 0) -
        polynomial.eval (Box.Gaussian.Corners.lowerLeft (coordinates.leaf mesh position.1).1.val)) := by
  have strict := budget.leaf_coordinate_movement_small
    (coordinates.leaf mesh position.1).1.property (query.input_inside 0)
    (Box.Gaussian.Corners.lowerLeft_inside (coordinates.leaf mesh position.1).1.val)
  have radius := (coordinates.get mesh position.1).radius_eq
  exact Arithmetic.sub_pos_direct
    (strict.trans_eq (congrArg (fun value : Fraction.Rational => value ^ 2) radius).symm)

/-- The centre of a positive rational square is strictly between its four sides. -/
private theorem centered_strict (center : Canonical) (radius : Fraction.Rational) (positive : 0 < radius) :
    (Box.Square.Centered.Affine.centeredSquare center radius positive.le).StrictContains center := by
  have lower (coordinate : Fraction.Rational) : coordinate - radius < coordinate := by
    exact (Arithmetic.sub_lt_sub_left_direct positive coordinate).trans_eq (by ring1)
  have upper (coordinate : Fraction.Rational) : coordinate < coordinate + radius := by
    exact (show coordinate = coordinate + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct positive coordinate)
  exact ⟨lower center.re, upper center.re, lower center.im, upper center.im⟩

/-- Prepare an open square at the same query with its original inverse payment and original region-clearance owner.

The ambient square, its polynomial slope and the smaller square are actual
retained values. The result contains an original RegionClearance and the
same bank's target-payment law. It contains no new root, inverse bank,
coordinate, query, model, mixed-numerator or primitive certificate family.
-/
public def prepareOpenDomain
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) :
    (ambient : {box : Box // box.StrictContains (query.input.sample 0)}) ×
    (_slope : {value : Fraction.Rational //
      value = Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial ambient.val ∧ 0 < value}) ×
    (radius : {value : Fraction.Rational // 0 < value}) ×
    (box : {value : Box // value = Box.Square.Centered.Affine.centeredSquare
      (query.input.sample 0) radius.val radius.property.le ∧ value.Proper ∧
        value.StrictContains (query.input.sample 0) ∧ value.Refines ambient.val}) ×
    {region : Clearance.Box.Region.RegionClearance polynomial box.val //
      region.bound = clearance.bound / 2 ∧
      ∀ point, box.val.Contains point →
        normSq (polynomial.eval point -
          polynomial.eval (Box.Gaussian.Corners.lowerLeft (coordinates.leaf mesh position.1).1.val)) ≤
            (coordinates.get mesh position.1).radius ^ 2} := by
  let center := query.input.sample 0
  let origin := Box.Gaussian.Corners.lowerLeft (coordinates.leaf mesh position.1).1.val
  let radius := (coordinates.get mesh position.1).radius
  let centerValue := polynomial.eval center
  let delta := centerValue - polynomial.eval origin
  let slack := radius ^ 2 - normSq delta
  have slackPositive : 0 < slack := query.target_slack_positive
  let half := clearance.bound / 2
  have halfPositive : 0 < half := Field.div_pos_direct clearance.positive (by decide)
  have halfDouble : half + half = clearance.bound := by
    exact (show half + half = half * 2 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  let targetAllowance := Gaussian.Norm.Stability.perturbationDistanceSq delta slack
  let clearanceAllowance := Gaussian.Norm.Stability.perturbationDistanceSq centerValue half
  let allowance := min targetAllowance clearanceAllowance
  have allowancePositive : 0 < allowance := Basic.lt_min
    (Gaussian.Norm.Stability.perturbationDistanceSq_pos delta slackPositive)
    (Gaussian.Norm.Stability.perturbationDistanceSq_pos centerValue halfPositive)
  let ambient := Box.Square.Centered.Affine.centeredSquare center 1 (by decide)
  have centerAmbient : ambient.StrictContains center := centered_strict center 1 (by decide)
  let slope := Dense.Gaussian.Bounds.Box.denseLipschitzBound polynomial ambient
  have slopePositive : 0 < slope := Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos polynomial ambient
  let distance := allowance / slope
  have distancePositive : 0 < distance := Field.div_pos_direct allowancePositive slopePositive
  let physicalRadius := Box.Neighborhood.radius ambient center distance
  have physicalRadiusPositive : 0 < physicalRadius := Box.Neighborhood.radius_pos centerAmbient distancePositive
  let box := Box.Neighborhood.innerBox ambient center centerAmbient distance distancePositive
  have refines : box.Refines ambient :=
    Box.Refinement.StrictInterior.refines
      (Box.Neighborhood.innerBox_strictInterior centerAmbient distancePositive)
  have near (point : Canonical) (inside : box.Contains point) :
      normSq (polynomial.eval point - centerValue) < allowance := by
    have movement := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
      (refines.contains inside) centerAmbient.contains
    have small := Box.Neighborhood.innerBox_distance_lt centerAmbient distancePositive inside
    have multiplied := Arithmetic.mul_lt_mul_of_pos_left_direct slopePositive small
    have cancelled : slope * distance = allowance := by
      exact (Fraction.Field.mul_comm _ _).trans
        (Fraction.Field.div_mul_cancel_of_ne _ _ slopePositive.ne')
    exact movement.trans_lt (multiplied.trans_eq cancelled)
  have targetPaid (point : Canonical) (inside : box.Contains point) :
      normSq (polynomial.eval point - polynomial.eval origin) ≤ radius ^ 2 := by
    have small := (near point inside).trans_le (Basic.min_le_left _ _)
    have original := Gaussian.Norm.Stability.normSq_add_lt_of_distance slackPositive small
    have sum : delta + (polynomial.eval point - centerValue) =
        polynomial.eval point - polynomial.eval origin := by ring1
    have ceiling : normSq delta + slack = radius ^ 2 := by ring1
    exact (((congrArg normSq sum).symm.trans_lt original).trans_eq ceiling).le
  have centerCell : cell.box.Contains center :=
    (PreparedBoxPartitions.cells_refine budget.depth cell.box
      (coordinates.leaf mesh position.1).1.property).contains (query.input_inside 0)
  have centerLower : clearance.bound ≤ normSq centerValue := clearance.lower center centerCell
  have lower (point : Canonical) (inside : box.Contains point) : half ≤ normSq (polynomial.eval point) := by
    have small := (near point inside).trans_le (Basic.min_le_right _ _)
    have original := Gaussian.Norm.Stability.normSq_lt_add_of_distance halfPositive small
    have sum : centerValue + (polynomial.eval point - centerValue) = polynomial.eval point := by ring1
    have strict : clearance.bound < normSq (polynomial.eval point) + half :=
      centerLower.trans_lt (original.trans_eq
        (congrArg (fun value : Canonical => normSq value + half) sum))
    have cancel : half + half < normSq (polynomial.eval point) + half := halfDouble.trans_lt strict
    exact (Arithmetic.lt_of_add_lt_add_right_direct cancel).le
  let region : Clearance.Box.Region.RegionClearance polynomial box := ⟨half, halfPositive, lower⟩
  exact ⟨⟨ambient, centerAmbient⟩, ⟨slope, rfl, slopePositive⟩,
    ⟨physicalRadius, physicalRadiusPositive⟩,
    ⟨box, rfl, Box.Neighborhood.innerBox_proper centerAmbient distancePositive,
      Box.Neighborhood.innerBox_strictContains_center centerAmbient distancePositive, refines⟩,
    ⟨region, rfl, targetPaid⟩⟩

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
