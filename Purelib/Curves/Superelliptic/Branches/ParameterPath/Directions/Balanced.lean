module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Directions
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Joint finite depth payments for the original direction preparation

One retained maximum bounds the original row coefficients. A single finite
request pays both the direction allowance and the linear half-step allowance
before the original preparation is refined or any path is materialized.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow)
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start capSquare}

public section

namespace ParameterSampling.DirectionPreparation

/-- The scalar target pays the direction allowance and the squared linear half-step allowance. -/
private def scalarTarget (alpha coefficient : Fraction.Rational) : Fraction.Rational :=
  let lower := min 1 (alpha / 4)
  let first := 16 * coefficient + 1
  let last := 36 * coefficient + 9
  let denominator := 4 * (2 * first * last + first ^ 2)
  min (alpha / (64 * coefficient)) ((lower ^ 2 / denominator) ^ 2)

/-- The displayed denominator is positive for every positive common coefficient. -/
private theorem denominator_positive {coefficient : Fraction.Rational} (positive : 0 < coefficient) :
    0 < 4 * (2 * (16 * coefficient + 1) * (36 * coefficient + 9) + (16 * coefficient + 1) ^ 2) := by
  have firstPositive : 0 < 16 * coefficient + 1 :=
    (Fraction.Field.zero_add 0).symm.trans_lt
      (Arithmetic.add_lt_add_direct
        (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 16) (by decide)) positive)
        (by decide : (0 : Fraction.Rational) < 1))
  have lastPositive : 0 < 36 * coefficient + 9 :=
    (Fraction.Field.zero_add 0).symm.trans_lt
      (Arithmetic.add_lt_add_direct
        (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 36) (by decide)) positive)
        (by decide : (0 : Fraction.Rational) < 9))
  exact Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 4)
    ((Fraction.Field.zero_add 0).symm.trans_lt
      (Arithmetic.add_lt_add_direct
        (Arithmetic.mul_pos_direct
          (Arithmetic.mul_pos_direct (by decide : (0 : Fraction.Rational) < 2) firstPositive) lastPositive)
        (Arithmetic.pow_pos_direct firstPositive 2)))

/-- Both terms in the scalar target are positive when the margin and common coefficient are positive. -/
private theorem scalarTarget_positive {alpha coefficient : Fraction.Rational}
    (alphaPositive : 0 < alpha) (coefficientPositive : 0 < coefficient) :
    0 < scalarTarget alpha coefficient := by
  have lowerPositive : 0 < min 1 (alpha / 4) :=
    Basic.lt_min (by decide : (0 : Fraction.Rational) < 1)
      (Field.div_pos_direct alphaPositive (by decide : (0 : Fraction.Rational) < 4))
  exact Basic.lt_min
    (Field.div_pos_direct alphaPositive
      (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)) coefficientPositive))
    (Arithmetic.pow_pos_direct
      (Field.div_pos_direct (Arithmetic.pow_pos_direct lowerPositive 2)
        (denominator_positive coefficientPositive)) 2)

/-- The square of the finite half-power is exactly the original quarter-radius. -/
private theorem halfPower_sq (depth : Nat) :
    ((1 / 2 : Fraction.Rational) ^ depth) ^ 2 = quarterRadius 1 depth :=
  (Dyadic.half_pow_sq depth).trans
    ((Fraction.Field.one_mul _).symm.trans (quarterRadius_eq_mul_pow 1 depth).symm)

/-- One paid quarter-radius gives both the weighted direction and linear half-step comparisons. -/
private theorem scalarTarget_paid {alpha coefficient : Fraction.Rational}
    (alphaPositive : 0 < alpha) (coefficientPositive : 0 < coefficient) (depth : Nat)
    (paid : quarterRadius 1 depth < scalarTarget alpha coefficient) :
    64 * coefficient * quarterRadius 1 depth ≤ alpha ∧
      4 * (2 * (16 * coefficient + 1) * (36 * coefficient + 9) + (16 * coefficient + 1) ^ 2) *
        (1 / 2 : Fraction.Rational) ^ depth ≤ (min 1 (alpha / 4)) ^ 2 := by
  let lower := min 1 (alpha / 4)
  let first := 16 * coefficient + 1
  let last := 36 * coefficient + 9
  let denominator := 4 * (2 * first * last + first ^ 2)
  have denominatorPositive : 0 < denominator := denominator_positive coefficientPositive
  have lowerPositive : 0 < lower := Basic.lt_min (by decide : (0 : Fraction.Rational) < 1)
    (Field.div_pos_direct alphaPositive (by decide : (0 : Fraction.Rational) < 4))
  have firstPaid : quarterRadius 1 depth ≤ alpha / (64 * coefficient) :=
    paid.le.trans (Basic.min_le_left _ _)
  have secondPaid : quarterRadius 1 depth ≤ (lower ^ 2 / denominator) ^ 2 :=
    paid.le.trans (Basic.min_le_right _ _)
  constructor
  · have multiplied := (Field.le_div_iff_pos
      (Arithmetic.mul_pos_direct
        (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)) coefficientPositive)).mp firstPaid
    exact (show 64 * coefficient * quarterRadius 1 depth = quarterRadius 1 depth * (64 * coefficient) by
      ring1).trans_le multiplied
  · have halfBound : (1 / 2 : Fraction.Rational) ^ depth ≤ lower ^ 2 / denominator :=
      Arithmetic.le_of_sq_le_sq_direct
        (Field.div_pos_direct (Arithmetic.pow_pos_direct lowerPositive 2) denominatorPositive).le
        ((halfPower_sq depth).trans_le secondPaid)
    have multiplied := (Field.le_div_iff_pos denominatorPositive).mp halfBound
    exact (show denominator * (1 / 2 : Fraction.Rational) ^ depth =
      (1 / 2 : Fraction.Rational) ^ depth * denominator by ring1).trans_le multiplied

/-- Compute the joint target from the same cached affine-step floor, multiplier and common coefficient.

The first term pays the original direction allowance. The second pays the
square of the displayed linear half-step allowance, using the same margin
and coefficient without constructing a path or any endpoint observations.
-/
def balancedTarget (sampling : ParameterSampling overlaps requested) (prepared : sampling.DirectionPreparation)
    (coefficient : Fraction.Rational) : Fraction.Rational :=
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  scalarTarget (margin * prepared.stepBound / sampling.lipschitz) coefficient

/-- The displayed target is positive for any positive common coefficient. -/
theorem balancedTarget_positive (sampling : ParameterSampling overlaps requested)
    (prepared : sampling.DirectionPreparation) {coefficient : Fraction.Rational} (positive : 0 < coefficient) :
    0 < balancedTarget sampling prepared coefficient :=
  scalarTarget_positive
    (Field.div_pos_direct
      (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos
        prepared.stepBound_positive) sampling.lipschitz_positive) positive

/-- A positive coefficient selects a positive finite target no larger than the original balanced allowance.

The function consumes the actual retained common coefficient. Its target
pays both original direction conditions while permitting additional
geometric conditions before any path is materialized.
-/
@[expose] def Target (sampling : ParameterSampling overlaps requested)
    (prepared : sampling.DirectionPreparation) : Type :=
  (coefficient : Fraction.Rational) → 0 < coefficient →
    {target : Fraction.Rational // 0 < target ∧ target ≤ balancedTarget sampling prepared coefficient}

/-- Select exactly the original balanced allowance for the supplied positive common coefficient. -/
@[expose] def defaultTarget (sampling : ParameterSampling overlaps requested)
    (prepared : sampling.DirectionPreparation) : Target sampling prepared :=
  fun coefficient positive =>
    ⟨balancedTarget sampling prepared coefficient, balancedTarget_positive sampling prepared positive,
      Basic.le_refl _⟩

/-- The exact retained coefficient, single request and refined original preparation with its two payments.

The coefficient bounds every original row. The supplied preparation is
refined only after its actual request has selected a common depth floor;
the returned value retains the original row, endpoint and step caches.
-/
@[expose] def BalancedPreparation (overlaps : BranchOverlaps cycle start capSquare)
    (sampling : ParameterSampling overlaps requested) (prepared : sampling.DirectionPreparation)
    (selectTarget : Target sampling prepared :=
      fun coefficient positive => ⟨balancedTarget sampling prepared coefficient,
        (defaultTarget sampling prepared coefficient positive).property⟩) : Type 2 :=
  (coefficient : {value : Fraction.Rational // 0 < value ∧ 1 ≤ value ∧
    ∀ index, prepared.coefficient index ≤ value}) ×
  (request : Search.Selection 1 prepared.depth (selectTarget coefficient.val coefficient.property.1).val) ×
  {value : sampling.DirectionPreparation // value = withDepthFloor prepared request.stage ∧
    64 * coefficient.val * quarterRadius 1 value.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * value.stepBound / value.sampling.lipschitz ∧
    let alpha := (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / sampling.lipschitz
    let lower := min 1 (alpha / 4)
    let first := 16 * coefficient.val + 1
    let last := 36 * coefficient.val + 9
    let denominator := 4 * (2 * first * last + first ^ 2)
    denominator * (1 / 2 : Fraction.Rational) ^ value.depth ≤ lower ^ 2}

/-- Prepare both finite depth payments from the actual original sampling and direction caches.

The common coefficient is folded once. One bounded search selects the
additional depth floor, and the same direction preparation pays its new
fourth-order residual before any path or program bank is produced.
-/
def prepareBalanced (overlaps : BranchOverlaps cycle start capSquare) (sampling : ParameterSampling overlaps requested)
    (prepared : sampling.DirectionPreparation)
    (selectTarget : Target sampling prepared :=
      fun coefficient positive => ⟨balancedTarget sampling prepared coefficient,
        (defaultTarget sampling prepared coefficient positive).property⟩) :
    BalancedPreparation overlaps sampling prepared selectTarget := by
  let coefficient := commonCoefficient overlaps prepared
  let target := selectTarget coefficient.val coefficient.property.1
  let request := Search.Selection.build 1 (by decide) prepared.depth target.val target.property.1
  let actual := withDepthFloor prepared request.stage
  have later : request.stage ≤ actual.depth := withDepthFloor_ge prepared request.stage
  have paid := (request.later_accurate later).trans_le target.property.2
  let alpha := (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / sampling.lipschitz
  have alphaPositive : 0 < alpha := Field.div_pos_direct
    (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos
      prepared.stepBound_positive) sampling.lipschitz_positive
  have payments := scalarTarget_paid alphaPositive coefficient.property.1 actual.depth paid
  have stepSame : actual.stepBound = prepared.stepBound := withDepthFloor_stepBound prepared request.stage
  have multiplierSame : actual.sampling.lipschitz = sampling.lipschitz := actual.sampling_lipschitz
  have allowanceSame :
      (overlaps.cap.neighborhoods.separation higher).margin * actual.stepBound / actual.sampling.lipschitz = alpha := by
    rewrite [stepSame, multiplierSame]
    rfl
  exact ⟨coefficient, request, ⟨actual, rfl, payments.1.trans_eq allowanceSame.symm, payments.2⟩⟩

namespace BalancedPreparation

/-- Every refined row keeps its original coefficient and is bounded by the same retained common coefficient. -/
theorem coefficient_le {sampling : ParameterSampling overlaps requested} {prepared : sampling.DirectionPreparation}
    {selectTarget : Target sampling prepared}
    (balanced : BalancedPreparation overlaps sampling prepared selectTarget) (index : Fin cycle.edges.length) :
    balanced.2.2.val.coefficient index ≤ balanced.1.val := by
  have same := congrArg (fun value : sampling.DirectionPreparation => value.coefficient index) balanced.2.2.property.1
  exact (same.trans (withDepthFloor_coefficient prepared balanced.2.1.stage index)).le.trans
    (balanced.1.property.2.2 index)

/-- The original selected stage pays the callback's exact retained target at the refined depth. -/
theorem target_paid {sampling : ParameterSampling overlaps requested} {prepared : sampling.DirectionPreparation}
    {selectTarget : Target sampling prepared} (balanced : BalancedPreparation overlaps sampling prepared selectTarget) :
    quarterRadius 1 balanced.2.2.val.depth < (selectTarget balanced.1.val balanced.1.property.1).val := by
  have depthSame := congrArg (fun value : sampling.DirectionPreparation => value.depth) balanced.2.2.property.1
  exact balanced.2.1.later_accurate
    ((withDepthFloor_ge prepared balanced.2.1.stage).trans_eq depthSame.symm)

end BalancedPreparation

end ParameterSampling.DirectionPreparation

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
