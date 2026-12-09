module
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Riemann.Readings.PreparedPrimitiveRequests
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic

open Purelib

open Purelib.Approximation.Rational.Budget

open Purelib.Data.Rat

open Purelib.Riemann.Readings

public section

/-!
# One finite allocation for whole-path primitive comparison

The per-piece request pays the actual piece count, the full parent count,
and the full period movement mass simultaneously. The positive count-plus-one
and mass-plus-one denominators include empty and stationary paths.
-/

namespace Purelib.Approximation.Budget.PreparedPrimitiveBatchBudget

open Purelib.Approximation.Rational.Budget.Aggregate (perTerm perTerm_positive)
open Purelib.Riemann.Readings.PreparedPrimitiveRequests (Coordinate)

set_option genInjectivity false in
/-- Defining allocation equations linking the five retained batch tolerances to the original inputs. -/
structure BatchAllocationEquations (target : PreparedPrimitiveRequests.Coordinate) (parentCount pieceCount : Nat)
    (mass periodTarget localTarget coefficientTarget errorBound pieceTarget : PreparedPrimitiveRequests.Coordinate) :
    Prop where
  /-- The period tolerance is exactly one quarter of the original target. -/
  periodTarget_eq : periodTarget = target / 4
  /-- The parent tolerance is exactly the finite per-term allocation of the period tolerance. -/
  localTarget_eq : localTarget = Aggregate.perTerm periodTarget parentCount
  /-- The coefficient tolerance is exactly half the period tolerance divided by mass plus one. -/
  coefficientTarget_eq : coefficientTarget = (periodTarget / 2) / (mass + 1)
  /-- The error allowance is exactly the finite per-term allocation of the period tolerance. -/
  errorBound_eq : errorBound = Aggregate.perTerm periodTarget pieceCount
  /-- The piece target is the minimum of the error, parent and coefficient allowances. -/
  pieceTarget_eq : pieceTarget = min errorBound (min localTarget coefficientTarget)

set_option genInjectivity false in
/-- Positivity and comparison certificates for the five retained batch tolerances. -/
structure BatchAllocationBounds
    (periodTarget localTarget coefficientTarget errorBound pieceTarget : PreparedPrimitiveRequests.Coordinate) :
    Prop where
  /-- The period tolerance is strictly positive. -/
  periodTarget_positive : 0 < periodTarget
  /-- The parent tolerance is strictly positive. -/
  localTarget_positive : 0 < localTarget
  /-- The coefficient tolerance is strictly positive. -/
  coefficientTarget_positive : 0 < coefficientTarget
  /-- The error allowance is strictly positive. -/
  errorBound_positive : 0 < errorBound
  /-- The common piece target is strictly positive. -/
  pieceTarget_positive : 0 < pieceTarget
  /-- One quarter of the piece target is bounded by the retained parent tolerance. -/
  piece_local_le : pieceTarget / 4 ≤ localTarget
  /-- One quarter of the piece target is bounded by the retained coefficient tolerance. -/
  piece_coefficient_le : pieceTarget / 4 ≤ coefficientTarget
  /-- The piece target is bounded by the retained error allowance. -/
  piece_error_le : pieceTarget ≤ errorBound

set_option genInjectivity false in
/-- A positive finite error allocation for a prepared primitive batch.

Its period, parent, coefficient and piece budgets retain the original target, both finite counts and the full
nonnegative movement mass. -/
structure BatchAllocation (target : PreparedPrimitiveRequests.Coordinate) (parentCount pieceCount : Nat)
    (mass : PreparedPrimitiveRequests.Coordinate) where
  /-- The retained total period-movement tolerance. -/
  periodTarget : PreparedPrimitiveRequests.Coordinate
  /-- The retained tolerance allocated against the original parent count. -/
  localTarget : PreparedPrimitiveRequests.Coordinate
  /-- The retained coefficient tolerance accounting for the full movement mass. -/
  coefficientTarget : PreparedPrimitiveRequests.Coordinate
  /-- The retained error allowance allocated against the original piece count. -/
  errorBound : PreparedPrimitiveRequests.Coordinate
  /-- The common target supplied to every displayed piece request. -/
  pieceTarget : PreparedPrimitiveRequests.Coordinate
  /-- Exact defining equations linking the five retained tolerances to the original inputs. -/
  equations : BatchAllocationEquations target parentCount pieceCount mass periodTarget localTarget
    coefficientTarget errorBound pieceTarget
  /-- Positivity and comparison bounds for the five retained tolerances. -/
  bounds : BatchAllocationBounds periodTarget localTarget coefficientTarget errorBound pieceTarget

constructive_injectivity BatchAllocation

namespace BatchAllocation

/-- The period tolerance is exactly one quarter of the original target. -/
theorem periodTarget_eq {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    allocation.periodTarget = target / 4 :=
  allocation.equations.periodTarget_eq

/-- The period tolerance is strictly positive. -/
theorem periodTarget_positive {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    0 < allocation.periodTarget :=
  allocation.bounds.periodTarget_positive

/-- The parent tolerance is exactly the finite per-term allocation of the period tolerance. -/
theorem localTarget_eq {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    allocation.localTarget = Aggregate.perTerm allocation.periodTarget parentCount :=
  allocation.equations.localTarget_eq

/-- The parent tolerance is strictly positive. -/
theorem localTarget_positive {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    0 < allocation.localTarget :=
  allocation.bounds.localTarget_positive

/-- The coefficient tolerance is exactly half the period tolerance divided by mass plus one. -/
theorem coefficientTarget_eq {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    allocation.coefficientTarget = (allocation.periodTarget / 2) / (mass + 1) :=
  allocation.equations.coefficientTarget_eq

/-- The coefficient tolerance is strictly positive. -/
theorem coefficientTarget_positive {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    0 < allocation.coefficientTarget :=
  allocation.bounds.coefficientTarget_positive

/-- The error allowance is exactly the finite per-term allocation of the period tolerance. -/
theorem errorBound_eq {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    allocation.errorBound = Aggregate.perTerm allocation.periodTarget pieceCount :=
  allocation.equations.errorBound_eq

/-- The error allowance is strictly positive. -/
theorem errorBound_positive {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    0 < allocation.errorBound :=
  allocation.bounds.errorBound_positive

/-- The piece target is the minimum of the error, parent and coefficient allowances. -/
theorem pieceTarget_eq {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    allocation.pieceTarget =
      min allocation.errorBound (min allocation.localTarget allocation.coefficientTarget) :=
  allocation.equations.pieceTarget_eq

/-- The common piece target is strictly positive. -/
theorem pieceTarget_positive {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    0 < allocation.pieceTarget :=
  allocation.bounds.pieceTarget_positive

/-- One quarter of the piece target is bounded by the retained parent tolerance. -/
theorem piece_local_le {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    allocation.pieceTarget / 4 ≤ allocation.localTarget :=
  allocation.bounds.piece_local_le

/-- One quarter of the piece target is bounded by the retained coefficient tolerance. -/
theorem piece_coefficient_le {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    allocation.pieceTarget / 4 ≤ allocation.coefficientTarget :=
  allocation.bounds.piece_coefficient_le

/-- The piece target is bounded by the retained error allowance. -/
theorem piece_error_le {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : BatchAllocation target parentCount pieceCount mass) :
    allocation.pieceTarget ≤ allocation.errorBound :=
  allocation.bounds.piece_error_le

/-- Construct positive batch tolerances from the original positive target, finite counts and nonnegative movement mass.

The shared piece request pays all retained parent, coefficient and aggregate error bounds, including empty or stationary
data. -/
@[expose] def build (target : PreparedPrimitiveRequests.Coordinate) (positive : 0 < target)
    (parentCount pieceCount : Nat) (mass : PreparedPrimitiveRequests.Coordinate)
    (massNonnegative : 0 ≤ mass) :
    Approximation.Budget.PreparedPrimitiveBatchBudget.BatchAllocation target parentCount pieceCount mass :=
  let periodTarget := target / 4
  have periodPositive : 0 < periodTarget := Fraction.Order.Field.div_pos_direct positive (by decide)
  let localTarget := Aggregate.perTerm periodTarget parentCount
  have localPositive := Aggregate.perTerm_positive periodPositive parentCount
  let coefficientTarget := (periodTarget / 2) / (mass + 1)
  have coefficientPositive : 0 < coefficientTarget := Fraction.Order.Field.div_pos_direct
    (Fraction.Order.Field.div_pos_direct periodPositive (by decide))
    (Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct massNonnegative (by decide))
  let errorBound := Aggregate.perTerm periodTarget pieceCount
  have errorPositive := Aggregate.perTerm_positive periodPositive pieceCount
  let pieceTarget := min errorBound (min localTarget coefficientTarget)
  have piecePositive : 0 < pieceTarget := Fraction.Order.Basic.lt_min errorPositive (Fraction.Order.Basic.lt_min
    localPositive coefficientPositive)
  have quarterLe : pieceTarget / 4 ≤ pieceTarget := Fraction.Order.Field.divide_le_self piecePositive.le (by decide)
  { periodTarget := periodTarget
    localTarget := localTarget
    coefficientTarget := coefficientTarget
    errorBound := errorBound
    pieceTarget := pieceTarget
    equations :=
      { periodTarget_eq := rfl
        localTarget_eq := rfl
        coefficientTarget_eq := rfl
        errorBound_eq := rfl
        pieceTarget_eq := rfl }
    bounds :=
      { periodTarget_positive := periodPositive
        localTarget_positive := localPositive
        coefficientTarget_positive := coefficientPositive
        errorBound_positive := errorPositive
        pieceTarget_positive := piecePositive
        piece_local_le := quarterLe.trans
          ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_left _ _))
        piece_coefficient_le := quarterLe.trans
          ((Fraction.Order.Basic.min_le_right _ _).trans (Fraction.Order.Basic.min_le_right _ _))
        piece_error_le := Fraction.Order.Basic.min_le_left _ _ } }

/-- The piece-count-squared aggregate error payment is strictly below the retained period tolerance. -/
theorem error_lt {target mass : PreparedPrimitiveRequests.Coordinate} {parentCount pieceCount : Nat}
    (allocation : Approximation.Budget.PreparedPrimitiveBatchBudget.BatchAllocation target parentCount pieceCount mass)
      :
    (pieceCount : PreparedPrimitiveRequests.Coordinate) * ((pieceCount : PreparedPrimitiveRequests.Coordinate) *
      allocation.errorBound) < allocation.periodTarget := by
  rw [allocation.errorBound_eq]
  exact Aggregate.count_mul_perTerm_lt allocation.periodTarget_positive pieceCount

end BatchAllocation
end Purelib.Approximation.Budget.PreparedPrimitiveBatchBudget
