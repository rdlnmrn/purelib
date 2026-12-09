module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Region
public import Purelib.Riemann.Normalization.InverseRootPolynomial.Seed
public import Purelib.Riemann.Normalization.InverseRootComparison.Power
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Data.Gaussian.Norm.Stability
public import Purelib.Geometry.Rational.Box.Neighborhood
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Polynomial.Dense.Gaussian

/-!
# Uniform inverse-source payments before ordinary leaf construction

The original cell budget supplies a uniform inverse-target slack. One
padded cell slope and two actual quadrance ceilings then pay a common
source radius. Its same numerical values can be retained before any later
mesh refinement, coordinate bank or leaf Model is prepared.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Riemann.Normalization
open Purelib.Approximation.Rational.Geometric

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}

set_option genInjectivity false in
/-- One retained padded slope, uniform movement slack and positive common source radius.

This structure stores numerical values and their original readbacks;
no nominal model, query or inverse owner is added. The displayed source
polynomial, cell box and radicand bounds are actual supplied cache values.
-/
structure InverseSource (budget : Budget cell clearance degree)
    (savedPolynomial : Geometry.ClearPath.GaussianPolynomial) (box : Box)
    (lower upper : Fraction.Rational) : Type where
  /-- The padded source ambient and its retained polynomial, cell and bound identities. -/
  ambientData : {value : Box // savedPolynomial = polynomial ∧ box = cell.box ∧
    lower = clearance.bound ∧ upper = budget.data.upper ∧
      value = Box.Neighborhood.padded box 1 (by decide)}
  /-- The retained common positive polynomial slope on the padded source ambient. -/
  slopeData : {value : Fraction.Rational //
    value = Bounds.Box.denseLipschitzBound savedPolynomial ambientData.val ∧ 0 < value}
  /-- The original nonnegative leaf movement ceiling. -/
  movementData : {value : Fraction.Rational // value = quarterRadius budget.movement budget.depth ∧ 0 ≤ value}
  /-- The original positive inverse-target slack. -/
  slackData : {value : Fraction.Rational // value = budget.data.coordinateRadius ^ 2 - movementData.val ∧ 0 < value}
  /-- The retained positive common radicand half-floor. -/
  halfData : {value : Fraction.Rational // value = lower / 2 ∧ 0 < value}
  /-- The retained positive common perturbation allowance. -/
  allowanceData : {value : Fraction.Rational // value = min
    (Gaussian.Norm.Stability.boundedDistanceSq movementData.val slackData.val)
    (Gaussian.Norm.Stability.boundedDistanceSq upper halfData.val) ∧ 0 < value}
  /-- The positive common source radius and its slope-payment bounds. -/
  radiusData : {radius : Fraction.Rational // radius = InverseRootPolynomial.Power.seedRadius (1 / 2)
    (allowanceData.val / 4) slopeData.val ∧ 0 < radius ∧ radius ≤ 1 / 2 ∧
      slopeData.val * (2 * radius ^ 2) ≤ allowanceData.val / 4}

/-- Compute one source radius from the same original budget and actual saved polynomial/box/bound values. -/
def prepareInverseSource (budget : Budget cell clearance degree)
    (savedPolynomial : Geometry.ClearPath.GaussianPolynomial) (polynomial_eq : savedPolynomial = polynomial)
    (box : Box) (box_eq : box = cell.box) (lower upper : Fraction.Rational)
    (lower_eq : lower = clearance.bound) (upper_eq : upper = budget.data.upper) :
    InverseSource budget savedPolynomial box lower upper := by
  let ambient := Box.Neighborhood.padded box 1 (by decide)
  let slope := Bounds.Box.denseLipschitzBound savedPolynomial ambient
  have slopePositive : 0 < slope := Bounds.Box.denseLipschitzBound_pos _ _
  let movement := quarterRadius (budget.baseLipschitz * box.diagonalSq) budget.depth
  have movementEq : movement = quarterRadius budget.movement budget.depth :=
    congrArg (fun value : Box => quarterRadius (budget.baseLipschitz * value.diagonalSq) budget.depth) box_eq
  have movementNonnegative : 0 ≤ movement := movementEq.symm ▸
    quarterRadius_nonneg budget.movement_nonnegative budget.depth
  let slack := budget.data.coordinateRadius ^ 2 - movement
  have slackPositive : 0 < slack :=
    (congrArg (fun value : Fraction.Rational => 0 < budget.data.coordinateRadius ^ 2 - value) movementEq).mpr
      budget.coordinate_slack_positive
  let half := lower / 2
  have lowerPositive : 0 < lower := lower_eq.symm ▸ clearance.positive
  have upperPositive : 0 < upper := upper_eq.symm ▸ budget.data.upper_positive
  have halfPositive : 0 < half := Field.div_pos_direct lowerPositive (by decide)
  let allowance := min (Gaussian.Norm.Stability.boundedDistanceSq movement slack)
    (Gaussian.Norm.Stability.boundedDistanceSq upper half)
  have allowancePositive : 0 < allowance := Basic.lt_min
    (Gaussian.Norm.Stability.boundedDistanceSq_pos movementNonnegative slackPositive)
    (Gaussian.Norm.Stability.boundedDistanceSq_pos upperPositive.le halfPositive)
  let radius := InverseRootPolynomial.Power.seedRadius (1 / 2) (allowance / 4) slope
  have quarterPositive : 0 < allowance / 4 := Field.div_pos_direct allowancePositive (by decide)
  have radiusPositive : 0 < radius := InverseRootPolynomial.Power.seedRadius_positive
    (by decide) quarterPositive slopePositive.le
  have radiusBound : radius ≤ 1 / 2 := (InverseRootPolynomial.Power.seedRadius_bounds _ _ _).1
  have paid : slope * (2 * radius ^ 2) ≤ allowance / 4 :=
    InverseRootPolynomial.Power.seedRadius_payment (by decide) quarterPositive slopePositive.le
  exact ⟨⟨ambient, polynomial_eq, box_eq, lower_eq, upper_eq, rfl⟩, ⟨slope, rfl, slopePositive⟩,
    ⟨movement, movementEq, movementNonnegative⟩,
    ⟨slack, rfl, slackPositive⟩, ⟨half, rfl, halfPositive⟩, ⟨allowance, rfl, allowancePositive⟩,
    ⟨radius, rfl, radiusPositive, radiusBound, paid⟩⟩

namespace InverseSource

variable {budget : Budget cell clearance degree}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial} {box : Box} {lower upper : Fraction.Rational}

/-- Read the same padded source ambient. -/
@[expose] def ambient (source : InverseSource budget savedPolynomial box lower upper) : Box := source.ambientData.val
/-- Read the retained common polynomial slope. -/
@[expose] def slope (source : InverseSource budget savedPolynomial box lower upper) : Fraction.Rational :=
  source.slopeData.val
/-- Read the original leaf movement ceiling. -/
@[expose] def movement (source : InverseSource budget savedPolynomial box lower upper) : Fraction.Rational :=
  source.movementData.val
/-- Read the original positive inverse-target slack. -/
@[expose] def slack (source : InverseSource budget savedPolynomial box lower upper) : Fraction.Rational :=
  source.slackData.val
/-- Read the retained common radicand half-floor. -/
@[expose] def half (source : InverseSource budget savedPolynomial box lower upper) : Fraction.Rational :=
  source.halfData.val
/-- Read the retained common perturbation allowance. -/
@[expose] def allowance (source : InverseSource budget savedPolynomial box lower upper) : Fraction.Rational :=
  source.allowanceData.val
/-- Read the positive common source radius without repeating its calculation. -/
@[expose] def radius (source : InverseSource budget savedPolynomial box lower upper) : Fraction.Rational :=
  source.radiusData.val

/-- The common source radius is positive and bounded by one half. -/
theorem radius_bounds (source : InverseSource budget savedPolynomial box lower upper) :
    0 < source.radius ∧ source.radius ≤ 1 / 2 :=
  ⟨source.radiusData.property.2.1, source.radiusData.property.2.2.1⟩

/-- Every later retained leaf has the same uniform original movement ceiling. -/
theorem leaf_movement_le (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box)
    {first last : Canonical} (firstInside : leaf.Contains first) (lastInside : leaf.Contains last) :
    normSq (polynomial.eval first - polynomial.eval last) ≤ source.movement := by
  have depthEq := budget.withDepthFloor_depth_of_le depth ordered
  have actualMember : leaf ∈ PreparedBoxPartitions.cells (budget.withDepthFloor depth).depth cell.box :=
    (congrArg (fun value : Nat => leaf ∈ PreparedBoxPartitions.cells value cell.box) depthEq).mpr member
  have actual := (budget.withDepthFloor depth).leaf_movement_le actualMember firstInside lastInside
  have moved : quarterRadius (budget.withDepthFloor depth).movement (budget.withDepthFloor depth).depth =
      quarterRadius budget.movement depth :=
    congrArg₂ quarterRadius (budget.withDepthFloor_movement depth) depthEq
  have paid := quarterRadius_antitone budget.movement_nonnegative ordered
  exact actual.trans ((moved.trans_le paid).trans_eq source.movementData.property.1.symm)

/-- The saved source polynomial is the same original defining polynomial. -/
theorem polynomial_eq (source : InverseSource budget savedPolynomial box lower upper) :
    savedPolynomial = polynomial := source.ambientData.property.1

/-- The saved cell box is the original cell box. -/
theorem box_eq (source : InverseSource budget savedPolynomial box lower upper) : box = cell.box :=
  source.ambientData.property.2.1

/-- The saved source ambient is the same one-unit padding of the original cell. -/
theorem ambient_eq (source : InverseSource budget savedPolynomial box lower upper) :
    source.ambient = Box.Neighborhood.padded cell.box 1 (by decide) :=
  source.ambientData.property.2.2.2.2.trans
    (congrArg (fun value : Box => Box.Neighborhood.padded value 1 (by decide)) source.box_eq)

/-- The saved slope is the original polynomial's slope on the same retained ambient. -/
theorem slope_eq (source : InverseSource budget savedPolynomial box lower upper) :
    source.slope = Bounds.Box.denseLipschitzBound polynomial source.ambient :=
  source.slopeData.property.1.trans
    (congrArg (fun value => Bounds.Box.denseLipschitzBound value source.ambient) source.polynomial_eq)

/-- Materialize a common-radius source square at any point of any later original leaf.

The same saved ambient, slope, radius and half-floor are consumed as
values. Leaf containment derives both the original cell lower bound and
the uniform inverse-target payment, including every closed side point.
No inverse Coordinate, query, root bank or Model is prepared here.
-/
def atLeaf (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (ambient : {value : Box // value.StrictContains center}) ×
    (_slope : {value : Fraction.Rational //
      value = Bounds.Box.denseLipschitzBound polynomial ambient.val ∧ 0 < value}) ×
    (radius : {value : Fraction.Rational // 0 < value}) ×
    (inner : {value : Box // value = Box.Square.Centered.Affine.centeredSquare center
      radius.val radius.property.le ∧ value.Proper ∧ value.StrictContains center ∧ value.Refines ambient.val}) ×
      {region : Clearance.Box.Region.RegionClearance polynomial inner.val //
        region.bound = clearance.bound / 2 ∧ ∀ point, inner.val.Contains point →
          normSq (polynomial.eval point - polynomial.eval (Box.Gaussian.Corners.lowerLeft leaf)) ≤
            budget.data.coordinateRadius ^ 2} := by
  let ambient := source.ambient
  let slope := source.slope
  let radius := source.radius
  let inner := Box.Square.Centered.Affine.centeredSquare center radius source.radius_bounds.1.le
  have inCell : cell.box.Contains center :=
    (PreparedBoxPartitions.cells_refine depth cell.box member).contains centerInside
  have strict : ambient.StrictContains center :=
    (congrArg (fun value : Box => value.StrictContains center) source.ambient_eq).mpr
      (Box.Neighborhood.padded_strictContains (by decide : (0 : Fraction.Rational) < 1) inCell)
  have radiusUnit : radius ≤ 1 := source.radius_bounds.2.trans (by decide)
  have refines : inner.Refines ambient :=
    (congrArg (fun value : Box => inner.Refines value) source.ambient_eq).mpr
      (Box.Neighborhood.centeredSquare_refines_padded (by decide) source.radius_bounds.1.le radiusUnit inCell)
  have innerStrict : inner.StrictContains center := by
    have low (a : Fraction.Rational) : a - radius < a :=
      (Arithmetic.sub_lt_sub_left_direct source.radius_bounds.1 a).trans_eq (by ring1)
    have high (a : Fraction.Rational) : a < a + radius :=
      (show a = a + 0 by ring1).trans_lt (Arithmetic.add_lt_add_left_direct source.radius_bounds.1 a)
    exact ⟨low _, high _, low _, high _⟩
  have slopePositive : 0 < slope := source.slopeData.property.2
  have allowancePositive : 0 < source.allowance := source.allowanceData.property.2
  have allowanceQuarter : source.allowance / 4 < source.allowance := by
    apply (Field.div_lt_iff_pos (by decide : (0 : Fraction.Rational) < 4)).mpr
    exact (show source.allowance = source.allowance * 1 by ring1).trans_lt
      (Arithmetic.mul_lt_mul_of_pos_left_direct allowancePositive (by decide : (1 : Fraction.Rational) < 4))
  have near (point : Canonical) (inside : inner.Contains point) :
      normSq (polynomial.eval point - polynomial.eval center) < source.allowance := by
    have original := Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
      (refines.contains inside) strict.contains
    have numerical := original.trans_eq
      (congrArg (fun value => value * normSq (point - center)) source.slope_eq.symm)
    have distance := Box.Square.Centered.centeredSquare_normSq_sub_center_le center source.radius_bounds.1.le inside
    exact numerical.trans_lt (((Arithmetic.mul_le_mul_of_nonneg_left_direct distance slopePositive.le).trans
      source.radiusData.property.2.2.2).trans_lt allowanceQuarter)
  let origin := Box.Gaussian.Corners.lowerLeft leaf
  let delta := polynomial.eval center - polynomial.eval origin
  have deltaBound : normSq delta ≤ source.movement :=
    source.leaf_movement_le depth ordered member centerInside (Box.Gaussian.Corners.lowerLeft_inside leaf)
  have slackPositive : 0 < source.slack := source.slackData.property.2
  have halfPositive : 0 < source.half := source.halfData.property.2
  have halfEq : source.half = clearance.bound / 2 :=
    source.halfData.property.1.trans
      (congrArg (fun value : Fraction.Rational => value / 2) source.ambientData.property.2.2.1)
  have halfDouble : source.half + source.half = clearance.bound := by
    rw [halfEq]
    exact (show clearance.bound / 2 + clearance.bound / 2 = (clearance.bound / 2) * 2 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  have target (point : Canonical) (inside : inner.Contains point) :
      normSq (polynomial.eval point - polynomial.eval origin) ≤ budget.data.coordinateRadius ^ 2 := by
    have allowance := source.allowanceData.property.1.trans_le (Basic.min_le_left _ _)
    have stable := Gaussian.Norm.Stability.normSq_add_lt_of_bounded_distance slackPositive deltaBound
      ((near point inside).trans_le allowance)
    have value : delta + (polynomial.eval point - polynomial.eval center) =
        polynomial.eval point - polynomial.eval origin := by ring1
    have ceiling : source.movement + source.slack = budget.data.coordinateRadius ^ 2 := by
      have read : source.slack = budget.data.coordinateRadius ^ 2 - source.movement :=
        source.slackData.property.1
      exact (congrArg (fun value : Fraction.Rational => source.movement + value) read).trans (by ring1)
    exact (((congrArg normSq value).symm.trans_lt stable).trans_le
      ((Arithmetic.add_le_add_right_direct deltaBound source.slack).trans_eq ceiling)).le
  have centerUpper : normSq (polynomial.eval center) ≤ upper :=
    (budget.parameterUpper center inCell).trans_eq source.ambientData.property.2.2.2.1.symm
  have centerLower : clearance.bound ≤ normSq (polynomial.eval center) := clearance.lower center inCell
  have lowerBound (point : Canonical) (inside : inner.Contains point) :
      source.half ≤ normSq (polynomial.eval point) := by
    have allowance := source.allowanceData.property.1.trans_le (Basic.min_le_right _ _)
    have stable := Gaussian.Norm.Stability.normSq_lt_add_of_bounded_distance halfPositive centerUpper
      ((near point inside).trans_le allowance)
    have value : polynomial.eval center + (polynomial.eval point - polynomial.eval center) =
        polynomial.eval point := by ring1
    have paid := centerLower.trans_lt (stable.trans_eq
      (congrArg (fun value : Canonical => normSq value + source.half) value))
    exact (Arithmetic.lt_of_add_lt_add_right_direct (halfDouble.trans_lt paid)).le
  let region : Clearance.Box.Region.RegionClearance polynomial inner := ⟨source.half, halfPositive, lowerBound⟩
  exact ⟨⟨ambient, strict⟩, ⟨slope, source.slope_eq, slopePositive⟩, ⟨radius, source.radius_bounds.1⟩,
    ⟨inner, rfl, Box.Square.Centered.centeredSquare_proper center source.radius_bounds.1, innerStrict, refines⟩,
    ⟨region, halfEq, target⟩⟩

private theorem atLeafRadiusRead (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (source.atLeaf depth ordered leaf member center centerInside).2.2.1.val = source.radius := rfl

/-- The point-source constructor reads the same saved radius rather than recalculating it. -/
theorem atLeaf_radius (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (source.atLeaf depth ordered leaf member center centerInside).2.2.1.val = source.radius :=
  atLeafRadiusRead source depth ordered leaf member center centerInside

private theorem atLeafAmbientRead (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (source.atLeaf depth ordered leaf member center centerInside).1.val = source.ambient := rfl

/-- The point-source constructor retains the same actual saved ambient value. -/
theorem atLeaf_ambient (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (source.atLeaf depth ordered leaf member center centerInside).1.val = source.ambient :=
  atLeafAmbientRead source depth ordered leaf member center centerInside

private theorem atLeafSlopeRead (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (source.atLeaf depth ordered leaf member center centerInside).2.1.val = source.slope := rfl

/-- The point-source constructor retains the same actual saved slope value. -/
theorem atLeaf_slope (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (source.atLeaf depth ordered leaf member center centerInside).2.1.val = source.slope :=
  atLeafSlopeRead source depth ordered leaf member center centerInside

/-- The same source-square builder keeps its original four scalar endpoints. -/
private theorem atLeafBoxRead (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (source.atLeaf depth ordered leaf member center centerInside).2.2.2.1.val =
      Box.Square.Centered.Affine.centeredSquare center source.radius source.radius_bounds.1.le := rfl

/-- The point-source box has the same saved center and source radius without client-side builder reduction. -/
theorem atLeaf_box (source : InverseSource budget savedPolynomial box lower upper)
    (depth : Nat) (ordered : budget.depth ≤ depth) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) (center : Canonical)
    (centerInside : leaf.Contains center) :
    (source.atLeaf depth ordered leaf member center centerInside).2.2.2.1.val =
      Box.Square.Centered.Affine.centeredSquare center source.radius source.radius_bounds.1.le :=
  atLeafBoxRead source depth ordered leaf member center centerInside

set_option genInjectivity false in
/-- The original positive root floor, common derivative margin and one finite full-leaf depth payment.

The seed and variation radii use the supplied actual degree constants and
source caches. The final original Search.Selection is prepared before a
new leaf, inverse bank, Model or face is constructed.
-/
structure InverseRadius (source : InverseSource budget savedPolynomial box lower upper)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}) : Type where
  /-- The clipped positive Y lower bound. -/
  floorData : {value : Fraction.Rational // value = min 1 (lower / 4) ∧ 0 < value}
  /-- The common positive inverse margin. -/
  marginData : {value : Fraction.Rational // value = Segment.margin budget.source ∧ 0 < value}
  /-- The positive uniform seed target. -/
  targetData : {value : Fraction.Rational // value = ceiling.val * floorData.val ^ degree.value / 4 ∧ 0 < value}
  /-- The retained positive uniform seed radius. -/
  seedData : {value : Fraction.Rational // value = InverseRootPolynomial.Power.seedRadius
    source.radius targetData.val source.slope ∧ 0 < value}
  /-- The retained positive uniform variation radius. -/
  variationData : {value : Fraction.Rational // value = min 1 (min source.radius
    (floorData.val * constants.allowance * marginData.val / (256 * source.slope))) ∧ 0 < value}
  /-- The retained positive aligned-radius lower bound. -/
  radiusData : {value : Fraction.Rational // value = min seedData.val variationData.val ∧
    0 < value ∧ value ≤ source.radius}
  /-- The positive depth target derived from the aligned radius. -/
  depthTargetData : {value : Fraction.Rational // value = radiusData.val ^ 2 / 4 ∧ 0 < value}
  /-- The same original finite depth search receipt. -/
  selection : Search.Selection box.diagonalSq budget.depth depthTargetData.val

/-- Pay a positive aligned radius and one original finite depth selection from the retained source and degree values. -/
def prepareRadius (degree : Nat.Positive.RootDegree) (budget : Budget cell clearance degree)
    (box : Box) (source : InverseSource budget savedPolynomial box lower upper)
    (constants : InverseRootComparison.Power.MismatchConstants degree)
    (ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}) :
    InverseRadius source constants ceiling := by
  have lowerPositive : 0 < lower := source.ambientData.property.2.2.1.symm ▸ clearance.positive
  let floor := min 1 (lower / 4)
  have floorPositive : 0 < floor := Basic.lt_min (by decide) (Field.div_pos_direct lowerPositive (by decide))
  let margin := Segment.margin budget.source
  have marginPositive : 0 < margin := Segment.margin_positive budget.source
  let target := ceiling.val * floor ^ degree.value / 4
  have targetPositive : 0 < target := Field.div_pos_direct
    (Arithmetic.mul_pos_direct ceiling.property.2 (Arithmetic.pow_pos_direct floorPositive degree.value)) (by decide)
  let seed := InverseRootPolynomial.Power.seedRadius source.radius target source.slope
  have slopePositive : 0 < source.slope := source.slopeData.property.2
  have seedPositive : 0 < seed := InverseRootPolynomial.Power.seedRadius_positive source.radius_bounds.1
    targetPositive slopePositive.le
  let variation := min 1 (min source.radius (floor * constants.allowance * margin / (256 * source.slope)))
  have largePositive : (0 : Fraction.Rational) < 256 :=
    Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)
  have variationPositive : 0 < variation := Basic.lt_min (by decide) (Basic.lt_min source.radius_bounds.1
    (Field.div_pos_direct (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct floorPositive constants.allowance_positive) marginPositive)
      (Arithmetic.mul_pos_direct largePositive slopePositive)))
  let radius := min seed variation
  have radiusPositive : 0 < radius := Basic.lt_min seedPositive variationPositive
  have radiusBound : radius ≤ source.radius :=
    (Basic.min_le_left _ _).trans (InverseRootPolynomial.Power.seedRadius_bounds _ _ _).1
  let depthTarget := radius ^ 2 / 4
  have depthTargetPositive : 0 < depthTarget := Field.div_pos_direct (Arithmetic.pow_pos_direct radiusPositive 2)
    (by decide)
  let selection := Search.Selection.build box.diagonalSq box.diagonalSq_nonneg budget.depth depthTarget
    depthTargetPositive
  exact ⟨⟨floor, rfl, floorPositive⟩, ⟨margin, rfl, marginPositive⟩, ⟨target, rfl, targetPositive⟩,
    ⟨seed, rfl, seedPositive⟩, ⟨variation, rfl, variationPositive⟩, ⟨radius, rfl, radiusPositive, radiusBound⟩,
    ⟨depthTarget, rfl, depthTargetPositive⟩, selection⟩

namespace InverseRadius

variable {source : InverseSource budget savedPolynomial box lower upper}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}

/-- Read the same original clipped positive Y lower bound. -/
@[expose] def floor (paid : InverseRadius source constants ceiling) : Fraction.Rational := paid.floorData.val
/-- Read the same original common inverse margin. -/
@[expose] def margin (paid : InverseRadius source constants ceiling) : Fraction.Rational := paid.marginData.val
/-- Read the same original uniform seed target. -/
@[expose] def target (paid : InverseRadius source constants ceiling) : Fraction.Rational := paid.targetData.val
/-- Read the retained positive uniform seed radius. -/
@[expose] def seed (paid : InverseRadius source constants ceiling) : Fraction.Rational := paid.seedData.val
/-- Read the retained positive uniform variation radius. -/
@[expose] def variation (paid : InverseRadius source constants ceiling) : Fraction.Rational := paid.variationData.val
/-- Read the retained positive aligned-radius lower bound. -/
@[expose] def radius (paid : InverseRadius source constants ceiling) : Fraction.Rational := paid.radiusData.val

/-- The common aligned radius is positive and no larger than the saved source radius. -/
theorem radius_bounds (paid : InverseRadius source constants ceiling) :
    0 < paid.radius ∧ paid.radius ≤ source.radius :=
  ⟨paid.radiusData.property.2.1, paid.radiusData.property.2.2⟩

/-- The retained lower bound for every later leaf is the same original clipped cell floor. -/
theorem floor_eq (paid : InverseRadius source constants ceiling) :
    paid.floor = min 1 (lower / 4) := paid.floorData.property.1

/-- The uniform seed radius is below the same seed operation at every larger actual Y floor. -/
theorem radius_le_seedRadius (paid : InverseRadius source constants ceiling)
    (actualLower : Fraction.Rational) (bounded : paid.floor ≤ actualLower) :
    paid.radius ≤ InverseRootPolynomial.Power.seedRadius source.radius
      (ceiling.val * actualLower ^ degree.value / 4) source.slope := by
  have powers := Arithmetic.pow_le_pow_direct paid.floorData.property.2.le bounded degree.value
  have targets := Field.divide_mono
    (Arithmetic.mul_le_mul_of_nonneg_left_direct powers ceiling.property.2.le)
    (by decide : (0 : Fraction.Rational) < 4)
  have targetRead : paid.target = ceiling.val * paid.floor ^ degree.value / 4 := paid.targetData.property.1
  have monotone := InverseRootPolynomial.Power.seedRadius_mono (Basic.le_refl source.radius)
    (targetRead.trans_le targets) source.slopeData.property.2.le
  have seedRead : paid.seed = InverseRootPolynomial.Power.seedRadius source.radius paid.target source.slope :=
    paid.seedData.property.1
  have radiusRead : paid.radius = min paid.seed paid.variation := paid.radiusData.property.1
  exact (radiusRead.trans_le (Basic.min_le_left _ _)).trans (seedRead.trans_le monotone)

/-- The uniform variation radius is below the same spatial payment at every larger actual Y floor. -/
theorem radius_le_variationRadius (paid : InverseRadius source constants ceiling)
    (actualLower : Fraction.Rational) (bounded : paid.floor ≤ actualLower) :
    paid.radius ≤ min 1 (min source.radius
      (actualLower * constants.allowance * paid.margin / (256 * source.slope))) := by
  have marginPositive : 0 < paid.margin := paid.marginData.property.2
  have denominatorPositive : 0 < 256 * source.slope := Arithmetic.mul_pos_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide)) source.slopeData.property.2
  have products := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct bounded constants.allowance_positive.le) marginPositive.le
  have ratios := Field.divide_mono products denominatorPositive
  have monotone := Basic.min_le_min (Basic.le_refl (1 : Fraction.Rational))
    (Basic.min_le_min (Basic.le_refl source.radius) ratios)
  have variationRead : paid.variation = min 1 (min source.radius
      (paid.floor * constants.allowance * paid.margin / (256 * source.slope))) := paid.variationData.property.1
  have radiusRead : paid.radius = min paid.seed paid.variation := paid.radiusData.property.1
  exact (radiusRead.trans_le (Basic.min_le_right _ _)).trans (variationRead.trans_le monotone)

/-- Every actual later leaf fits strictly below one quarter of the same retained aligned-radius square. -/
theorem leaf_diagonal_small (paid : InverseRadius source constants ceiling) (depth : Nat)
    (later : paid.selection.stage ≤ depth) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells depth cell.box) : leaf.diagonalSq < paid.radius ^ 2 / 4 := by
  have actual := PreparedBoxPartitions.cells_diagonalSq depth cell.box member
  have boxRead := congrArg (fun value : Box => quarterRadius value.diagonalSq depth) source.box_eq
  have selected := paid.selection.later_accurate later
  have targetRead : paid.depthTargetData.val = paid.radius ^ 2 / 4 := paid.depthTargetData.property.1
  exact (actual.trans boxRead.symm).trans_lt (selected.trans_eq targetRead)

end InverseRadius

end InverseSource

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
