module

public import Purelib.RootIsolation.Power.MeshCoords.InverseModel.Boundary
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Uniform finite reciprocal-refinement payments on an actual saved boundary Model -/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt.BoundaryPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {lastHalf : Fin 2} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit} {current start : Nat}

/-- Original finite requests paying a fixed reciprocal error uniformly over one saved Model domain.

The positive root floor and noise multiplier are actual retained scalars.
Both original searches complete before a point-query comparison is made.
The final stage may depend on that comparison, but every later stage pays
these same scalar bounds.
-/
@[expose] def RefinementBudget (retained : BoundaryPreparation query current start)
    (tolerance : Fraction.Rational) : Type :=
  (lowerData : {value : Fraction.Rational // value = min 1 (retained.region.bound / 4) ∧ 0 < value}) ×
  (noiseData : {value : Fraction.Rational // value =
    64 * normSq retained.aligned.scalars.inverse / retained.region.bound ∧ 0 ≤ value}) ×
  ((floor : AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned) ×
    Search.Selection (retained.aligned.scalars.allowance / 4) 0 (tolerance * lowerData.val / 2) ×
    Search.Selection 1 floor.2.stage (tolerance * lowerData.val / (2 * (noiseData.val + 1))))

/-- Pay one Model refinement and one uniform observation floor from the same retained boundary preparation.

The two finite searches retain their complete original receipts. No
Coordinate, inverse bank, point query, seed, Model or root observation is
constructed here. The original branch-alignment floor remains a prefix
of the new clock payment.
-/
def prepareRefinementBudget (retained : BoundaryPreparation query current start)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance) : RefinementBudget retained tolerance := by
  let lower := min 1 (retained.region.bound / 4)
  have lowerPositive : 0 < lower := Basic.lt_min (by decide)
    (Field.div_pos_direct retained.region.positive (by decide))
  let noise := 64 * normSq retained.aligned.scalars.inverse / retained.region.bound
  have noiseNonnegative : 0 ≤ noise := Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).le
      (Gaussian.Norm.Basic.normSq_nonneg _)) retained.region.positive.le
  let floor := retained.preparePayment
  have productPositive : 0 < tolerance * lower := Arithmetic.mul_pos_direct positive lowerPositive
  let refinement := Search.Selection.build (retained.aligned.scalars.allowance / 4)
    (Field.div_nonneg_direct retained.aligned.scalars.allowance_positive.le (by decide))
    0 (tolerance * lower / 2) (Field.div_pos_direct productPositive (by decide))
  let clock := Search.Selection.build 1 (by decide) floor.2.stage
    (tolerance * lower / (2 * (noise + 1)))
    (Field.div_pos_direct productPositive (Arithmetic.mul_pos_direct (by decide)
      (Arithmetic.add_pos_of_nonneg_of_pos_direct noiseNonnegative (by decide))))
  exact ⟨⟨lower, rfl, lowerPositive⟩, ⟨noise, rfl, noiseNonnegative⟩, floor, refinement, clock⟩

namespace RefinementBudget

variable {retained : BoundaryPreparation query current start} {tolerance : Fraction.Rational}

/-- Read the saved positive Y quadrance floor and its defining identity. -/
@[expose] def lowerData (paid : RefinementBudget retained tolerance) :
    {value : Fraction.Rational // value = min 1 (retained.region.bound / 4) ∧ 0 < value} :=
  paid.1

/-- Read the saved nonnegative observation-noise multiplier and its defining identity. -/
@[expose] def noiseData (paid : RefinementBudget retained tolerance) :
    {value : Fraction.Rational // value =
      64 * normSq retained.aligned.scalars.inverse / retained.region.bound ∧ 0 ≤ value} :=
  paid.2.1

/-- Read the same saved positive Y quadrance floor. -/
@[expose] def lower (paid : RefinementBudget retained tolerance) : Fraction.Rational := paid.1.val

/-- Read the same saved observation-noise multiplier. -/
@[expose] def noise (paid : RefinementBudget retained tolerance) : Fraction.Rational := paid.2.1.val

/-- Read the original same-branch refinement payment. -/
@[expose] def floor (paid : RefinementBudget retained tolerance) :
    AlignedInversePreparation.RefinementPayment retained.region.bound retained.aligned :=
  paid.2.2.1

/-- Read the actual saved original finite Model-index selection. -/
@[expose] def refinement (paid : RefinementBudget retained tolerance) :
    Search.Selection (retained.aligned.scalars.allowance / 4) 0 (tolerance * paid.lower / 2) :=
  paid.2.2.2.1

/-- Read the actual saved original finite observation-floor selection. -/
@[expose] def clock (paid : RefinementBudget retained tolerance) :
    Search.Selection 1 paid.floor.2.stage (tolerance * paid.lower / (2 * (paid.noise + 1))) :=
  paid.2.2.2.2

/-- Every independent nearby query above the saved floor has the same positive Y lower bound. -/
theorem reading_lower (paid : RefinementBudget retained tolerance)
    {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (stage : Nat) (later : paid.clock.stage ≤ stage) : paid.lower ≤ normSq (nearby.geometric.sample stage) :=
  paid.1.property.1.trans_le
    (retained.reading_lower_at paid.2.2.1 nearby inside stage (paid.clock.lower.trans later))

/-- A later original finite Model refinement retains the paid uniform inverse-error bound. -/
private theorem inverseErrorAtIndex (paid : RefinementBudget retained tolerance)
    {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (stage : Nat) (later : paid.clock.stage ≤ stage)
    (index : Nat) (indexLater : paid.refinement.stage ≤ index) :
    normSq ((retained.aligned.model.refinePower retained.aligned.scalars.inverse
      retained.aligned.scalars.inverseData.property index).value.eval (nearby.input.sample 0) -
        (nearby.geometric.sample stage)⁻¹) ≤ tolerance := by
  have noiseNonnegative := paid.2.1.property.2
  have factorPositive : 0 < paid.noise + 1 :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct noiseNonnegative (by decide)
  have observation : paid.noise * quarterRadius 1 stage ≤ tolerance * paid.lower / 2 := by
    have scaled := (Field.lt_div_iff_pos (Arithmetic.mul_pos_direct (by decide) factorPositive)).mp
      (paid.clock.later_accurate later)
    have rearranged : 2 * ((paid.noise + 1) * quarterRadius 1 stage) < tolerance * paid.lower :=
      (show 2 * ((paid.noise + 1) * quarterRadius 1 stage) =
        quarterRadius 1 stage * (2 * (paid.noise + 1)) by ring1).trans_lt scaled
    have half : (paid.noise + 1) * quarterRadius 1 stage < tolerance * paid.lower / 2 :=
      (Field.lt_div_iff_pos (by decide : (0 : Fraction.Rational) < 2)).mpr
        ((Fraction.Field.mul_comm _ _).trans_lt rearranged)
    have increase : paid.noise ≤ paid.noise + 1 :=
      (show paid.noise = paid.noise + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Basic.le_refl _) (by decide))
    exact (Arithmetic.mul_le_mul_of_nonneg_right_direct increase
      (quarterRadius_nonneg (by decide) stage)).trans half.le
  have halves (value : Fraction.Rational) : value / 2 + value / 2 = value := by
    apply Fraction.Field.mul_right_cancel_of_ne (by decide : (2 : Fraction.Rational) ≠ 0)
    exact (show (value / 2 + value / 2) * 2 = value / 2 * 2 + value / 2 * 2 by ring1).trans
      ((congrArg₂ (fun first last : Fraction.Rational => first + last)
        (Fraction.Field.div_mul_cancel_of_ne value 2 (by decide))
        (Fraction.Field.div_mul_cancel_of_ne value 2 (by decide))).trans (by ring1))
  have numerator : quarterRadius (retained.aligned.scalars.allowance / 4) index +
      paid.noise * quarterRadius 1 stage ≤ tolerance * paid.lower :=
    (Arithmetic.add_le_add_direct (paid.refinement.later_accurate indexLater).le observation).trans_eq
      (halves (tolerance * paid.lower))
  have lower := paid.reading_lower nearby inside stage later
  have positive : 0 < normSq (nearby.geometric.sample stage) := paid.1.property.2.trans_le lower
  have multiplied : tolerance * paid.lower ≤ tolerance * normSq (nearby.geometric.sample stage) := by
    have targetPositive := paid.refinement.targetPositive
    have tolerancePositive : 0 < tolerance := by
      have multiplied : 0 < tolerance * paid.lower :=
        (show (0 : Fraction.Rational) = 0 * 2 by ring1).trans_lt
          ((Field.lt_div_iff_pos (by decide : (0 : Fraction.Rational) < 2)).mp targetPositive)
      exact Arithmetic.pos_of_mul_pos_right_direct
        (multiplied.trans_eq (Fraction.Field.mul_comm tolerance paid.lower)) paid.1.property.2.le
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct lower tolerancePositive.le
  have numerical := (Field.div_le_iff_pos positive).mpr (numerator.trans multiplied)
  have original := retained.refine_reading_error_at paid.2.2.1 nearby inside stage
    (paid.clock.lower.trans later) index
  have rearrange (factor value denominator : Fraction.Rational) :
      factor * (value / denominator) = (factor / denominator) * value := by
    change factor * (value * denominator⁻¹) = (factor * denominator⁻¹) * value
    ring1
  have savedNoise := congrArg (fun noise : Fraction.Rational => noise * quarterRadius 1 stage)
    paid.2.1.property.1
  have noiseRead : 64 * normSq retained.aligned.scalars.inverse *
      (quarterRadius 1 stage / retained.region.bound) = paid.noise * quarterRadius 1 stage :=
    (rearrange _ _ _).trans savedNoise.symm
  exact original.trans ((congrArg (fun noise : Fraction.Rational =>
    (quarterRadius (retained.aligned.scalars.allowance / 4) index + noise) /
      normSq (nearby.geometric.sample stage)) noiseRead).trans_le numerical)

/-- Any original later refinement meets the same paid tolerance at the same actual nearby query. -/
theorem inverse_error_le_of_ge (paid : RefinementBudget retained tolerance)
    {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (stage : Nat) (later : paid.clock.stage ≤ stage)
    (index : Nat) (indexLater : paid.refinement.stage ≤ index) :
    normSq ((retained.aligned.model.refinePower retained.aligned.scalars.inverse
      retained.aligned.scalars.inverseData.property index).value.eval (nearby.input.sample 0) -
        (nearby.geometric.sample stage)⁻¹) ≤ tolerance :=
  inverseErrorAtIndex paid nearby inside stage later index indexLater

/-- Fixed paid indices give a uniform reciprocal error at every actual contained nearby query.

The two original streams retain their actual stages. Only antitonicity of
the quarter schedule and the fixed positive root floor remove the stage
from the final bound; no common comparison index or sheet equality is used.
-/
theorem inverse_error_le (paid : RefinementBudget retained tolerance)
    {nearOuter nearInner : Fraction.Rational}
    {nearOuterUnit : 0 ≤ nearOuter ∧ nearOuter ≤ 1} {nearInnerUnit : 0 ≤ nearInner ∧ nearInner ≤ 1}
    (nearby : QueryAt budget mesh coordinates (position.1, position.2.1, lastHalf)
      nearOuter nearInner nearOuterUnit nearInnerUnit)
    (inside : retained.aligned.domain.2.val.Contains (nearby.input.sample 0))
    (stage : Nat) (later : paid.clock.stage ≤ stage) :
    normSq ((retained.aligned.model.refinePower retained.aligned.scalars.inverse
      retained.aligned.scalars.inverseData.property paid.refinement.stage).value.eval (nearby.input.sample 0) -
        (nearby.geometric.sample stage)⁻¹) ≤ tolerance :=
  inverseErrorAtIndex paid nearby inside stage later paid.refinement.stage (Nat.le_refl _)

end RefinementBudget

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt.BoundaryPreparation
