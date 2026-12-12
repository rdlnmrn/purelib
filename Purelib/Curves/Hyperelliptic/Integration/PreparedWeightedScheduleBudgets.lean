module
public import Purelib.Data.Vector.Dependent
import Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement
import Purelib.Curves.Hyperelliptic.Periods.PreparedRootSafePeriodPrograms
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic

public import Purelib.Curves.Hyperelliptic.Readings.PreparedWeightedRefinementArea
public import Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveDecay
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates
import Purelib.Curves.Hyperelliptic.Integration.PreparedSwitchedRefinements
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_antitone)

@[expose] public section

/-! Cached row budgets control the weighted model comparison throughout the
original schedule. Spatial refinement pays the decaying term, while the
polynomial coefficient floor remains explicit. -/
namespace Purelib.Curves.Hyperelliptic.Integration.PreparedWeightedScheduleBudgets

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix (standardDifferential)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting (recastCenteredEdge)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRootSafeCycleStates.PreparedRefinementRootEndpoints (RootClosedState)
open Purelib.Curves.Hyperelliptic.Topology.PreparedRefinementRootChains (Named)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (RequestedParents)
open Purelib.Curves.Hyperelliptic.Readings.PreparedWeightedRefinementArea.WeightedRefinement (errorBudget)
open Purelib.Curves.Hyperelliptic.Periods.PreparedPeriodPrimitiveDecay (DecayBudget)
open Purelib.Curves.Hyperelliptic.Integration.PreparedRefinementMovement (movementMass movementMass_recast)
open Purelib.Approximation.InverseRootPolynomial (Coordinate)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_mul_right)
open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg quarterRadius_le_scale
  quarterRadius_eq_mul_pow)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {source :
  Differential genus}
  {root : Named} {target : Coordinate}

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
/-- Dependent cached decay budgets for the original standard-differential request rows.

Every row uses the same retained initial root-closed schedule base, while keeping its exact request family and decay
coefficients. -/
def ScheduleBudgets (initial : RootClosedState curve source root) (targets : List (Differential
  genus))
    (requests : (row : Fin genus) → RequestedParents count target
      (initial.state.parents.map (recastCenteredEdge (standardDifferential row)))) :=
  Vector.DependentVector (fun row => DecayBudget (requests row) (initial.state.scheduleBase targets))

namespace ScheduleBudgets

variable {initial : RootClosedState curve source root} {targets : List
  (Differential genus)}
  {requests : (row : Fin genus) → RequestedParents count target
    (initial.state.parents.map (recastCenteredEdge (standardDifferential row)))}

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
/-- Build the original row budgets using one shared cached initial movement mass. -/
def build (initial : RootClosedState curve source root) (targets : List (Differential genus))
    (requests : (row : Fin genus) → RequestedParents count target
      (initial.state.parents.map (recastCenteredEdge (standardDifferential row)))) :
    ScheduleBudgets initial targets requests :=
  let mass := movementMass initial.state.parents
  Vector.DependentVector.ofFn (fun row => DecayBudget.ofMass (requests row) (initial.state.scheduleBase targets) mass
    (movementMass_recast (standardDifferential row) initial.state.parents).symm)

open Purelib.Curves.Hyperelliptic.Integration in
/-- Each scheduled recast row's movement mass is bounded by its retained original budget mass. -/
private theorem mass_le (budgets : ScheduleBudgets initial targets requests) (row : Fin genus) (stage : Nat) :
    movementMass ((initial.states targets stage).state.parents.map (recastCenteredEdge (standardDifferential row))) ≤
      (budgets.get row).mass := by
  rw [(budgets.get row).mass_eq, movementMass_recast, movementMass_recast]
  exact PreparedRefinementMovement.RootClosedState.states_movementMass_le initial targets stage

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Periods in
/-- A retained scheduled row error is bounded by its original polynomial floor plus spatial decay. -/
theorem error_le (budgets : ScheduleBudgets initial targets requests) (row : Fin genus)
    (member : standardDifferential row ∈ targets) (stage : Nat) :
    errorBudget requests (initial.states targets stage).state.parents
      (quarterRadius (initial.state.scheduleBase targets) stage) row ≤
        (budgets.get row).polynomialFloor + quarterRadius (budgets.get row).spatialScale stage := by
  unfold errorBudget
  rw [← (budgets.get row).remainder_eq, ← (budgets.get row).coefficient_eq]
  have rateNonnegative := add_nonneg
    (Arithmetic.mul_nonneg_direct (budgets.get row).remainder_nonnegative
      (quarterRadius_nonneg (initial.state.scheduleBase_positive targets).le stage)) (budgets.get
        row).coefficient_nonnegative
  have paid := Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (budgets.mass_le row stage) rateNonnegative)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (PreparedRootSafePeriodPrograms.RootClosedState.flatAllowance_le initial targets (standardDifferential row) member
      stage)
      (by decide : (0 : Coordinate) ≤ 5 / 2))
  exact paid.trans_eq (by
    rw [(budgets.get row).polynomialFloor_eq, (budgets.get row).spatialScale_eq]
    rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    ring1)

open Purelib.Algebra in
open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- The genus-weighted row errors are bounded by retained floor sum plus summed spatial decay. -/
theorem weighted_error_le (budgets : ScheduleBudgets initial targets requests)
    (members : ∀ row : Fin genus, standardDifferential row ∈ targets) (stage : Nat) :
    (genus : Coordinate) * sumFin (errorBudget requests (initial.states targets stage).state.parents
      (quarterRadius (initial.state.scheduleBase targets) stage)) ≤
      (genus : Coordinate) * sumFin (fun row => (budgets.get row).polynomialFloor) +
        quarterRadius ((genus : Coordinate) * sumFin (fun row => (budgets.get
          row).spatialScale)) stage := by
  have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ (fun row => budgets.error_le row (members row) stage))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus))
  have split : sumFin (fun row => (budgets.get row).polynomialFloor + quarterRadius
    (budgets.get row).spatialScale stage) =
      sumFin (fun row => (budgets.get row).polynomialFloor) +
        sumFin (fun row => (budgets.get row).spatialScale) * (1 / 4 : Coordinate) ^ stage := by
    calc
      _ = sumFin (fun row => (budgets.get row).polynomialFloor +
          (budgets.get row).spatialScale * (1 / 4 : Coordinate) ^ stage) :=
        sumFin_congr (fun row => by rw [quarterRadius_eq_mul_pow])
      _ = _ := by rw [sumFin_add, sumFin_mul_right]
  rw [split] at bounded
  exact bounded.trans_eq (by rw [quarterRadius_eq_mul_pow]; ring1)

open Purelib.Algebra in
open Purelib.Data.Rat in
/-- The original genus-weighted sum of retained spatial scales is nonnegative. -/
private theorem scale_nonnegative (budgets : ScheduleBudgets initial targets requests) :
    0 ≤ (genus : Coordinate) * sumFin (fun row => (budgets.get row).spatialScale) :=
  Arithmetic.mul_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus))
    (FiniteSum.Fin.sumFin_zero.symm.trans_le
      (FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ (fun row =>
        (budgets.get row).spatialScale_nonnegative (initial.state.scheduleBase_positive targets).le)))

open Purelib.Algebra in
open Purelib.Approximation.Rational in
/-- Select the shared decay stage for the original genus-weighted spatial-scale sum. -/
def spatialStage (budgets : ScheduleBudgets initial targets requests) (tolerance : Coordinate) : Nat :=
  Geometric.Search.firstQuarterBelow
    ((genus : Coordinate) * sumFin (fun row => (budgets.get row).spatialScale)) 0 tolerance + 1

open Purelib.Algebra in
open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- After the selected stage, the original weighted errors lie below the retained floor sum plus tolerance.

Every standard differential must belong to the original target list; the common stage and exact row-budget family
determine the same scheduled models. -/
theorem weighted_error_lt (budgets : ScheduleBudgets initial targets requests)
    (members : ∀ row : Fin genus, standardDifferential row ∈ targets)
    {tolerance : Coordinate} (positive : 0 < tolerance) (stage : Nat)
    (later : budgets.spatialStage tolerance ≤ stage) :
    (genus : Coordinate) * sumFin (errorBudget requests (initial.states targets stage).state.parents
      (quarterRadius (initial.state.scheduleBase targets) stage)) <
      (genus : Coordinate) * sumFin (fun row => (budgets.get row).polynomialFloor) + tolerance := by
  have indexLe := (Nat.le_succ _).trans later
  have small := (quarterRadius_antitone budgets.scale_nonnegative indexLe).trans_lt
    (Geometric.Search.firstQuarterBelow_accurate _ budgets.scale_nonnegative 0 tolerance positive)
  exact (budgets.weighted_error_le members stage).trans_lt
    (Arithmetic.add_lt_add_left_direct small _)

end ScheduleBudgets
end Purelib.Curves.Hyperelliptic.Integration.PreparedWeightedScheduleBudgets
