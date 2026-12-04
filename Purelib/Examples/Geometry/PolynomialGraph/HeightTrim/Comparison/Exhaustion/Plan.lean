module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison.Exhaustion
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Field
-- The closed reference stage first reaches a proper original cap.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
import Purelib.Tactic.Ring

/-! # Compute independently sufficient depths for the original cap exhaustion -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat.Geometric.Depth (rateDepth rateDepth_sufficient rateDepth_tail)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

set_option genInjectivity false in
/-- The original finite cap, vertical cover and corner schedules pay one endpoint request.

The selected extra area margin is retained. The cap schedule makes the
original right bank proper. The stored proof pays the same original
endpoint and cap bounds independently of any period grid.
-/
public structure ExhaustionPlan (tolerance : Rational) where
  /-- The original abscissa bisection depth selecting the inside cap marker. -/
  capDepth : Nat
  /-- The retained bisection depth of the original ordinate coverage. -/
  verticalDepth : Nat
  /-- The common depth of the old original corner clocks. -/
  cornerDepth : Nat
  /-- The extra original mesh coverage allowance. -/
  extra : Rational
  /-- The original cap is proper starting at depth two. -/
  capDepth_le : 2 ≤ capDepth
  /-- The original cover preparation requires a positive margin. -/
  extra_positive : 0 < extra
  /-- The original cap and future endpoint transfers fit the selected tolerance. -/
  paid : capExhaustionAllowance capDepth verticalDepth cornerDepth extra ≤ tolerance

namespace ExhaustionPlan

variable {tolerance : Rational}

/-- The original inside marker at this exact selected cap depth. -/
@[expose] public def stage (plan : ExhaustionPlan tolerance) : Slab unit plan.capDepth :=
  Slab.atDepth unit ⟨le_rfl, le_rfl⟩ plan.capDepth

/-- The selected depth retains the strict original nonstationary right bank. -/
public theorem proper (plan : ExhaustionPlan tolerance) :
    (1 / 2 : Rational) < plan.stage.lower.interval.lower :=
  linkReference_proper.trans_le (linkReference.bottomBracket_refines plan.stage plan.capDepth_le).1

/-- Compute separate sufficient depths using the exact original contraction budgets.

Each of the four contributions keeps its own quarter of the request.
The cap starts at the first proper depth even when a coarser numerical
resolution would already suffice.
-/
public def ofPositive (tolerance : Rational) (positive : 0 < tolerance) : ExhaustionPlan tolerance := by
  let share := tolerance / 4
  let cap := Nat.max 2 (rateDepth (1 / 2) capDepthRate share)
  let vertical := rateDepth (1 / 2) 2 share
  let corners := rateDepth (1 / 2) cornerDepthRate share
  let extra := share / 2
  have sharePositive : 0 < share := Field.div_pos_direct positive (by decide +kernel)
  have halfNonnegative : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  have halfSmall : (1 / 2 : Rational) < 1 := by decide +kernel
  have capBudget := rateDepth_tail halfNonnegative halfSmall capDepthRate_nonnegative sharePositive cap
    (Purelib.Data.Nat.Order.le_max_right _ _)
  have verticalBudget := rateDepth_sufficient halfNonnegative halfSmall
    (by decide +kernel : (0 : Rational) ≤ 2) sharePositive
  have cornerBudget := rateDepth_sufficient halfNonnegative halfSmall cornerDepthRate_nonnegative sharePositive
  have areaMargin : 2 * extra = share := by
    unfold extra
    exact (Fraction.Field.mul_comm 2 (share / 2)).trans
      (Fraction.Field.div_mul_cancel_of_ne share 2 (by decide +kernel))
  have payment : share + share + share + share = tolerance := by
    calc
      _ = share * 4 := by ring1
      _ = _ := Fraction.Field.div_mul_cancel_of_ne tolerance 4 (by decide +kernel)
  refine ⟨cap, vertical, corners, extra, Purelib.Data.Nat.Order.le_max_left _ _,
    Field.div_pos_direct sharePositive (by decide +kernel), ?_⟩
  unfold capExhaustionAllowance
  rw [Fraction.Field.mul_comm capDepthRate, Fraction.Field.mul_comm 2, areaMargin,
    Fraction.Field.mul_comm cornerDepthRate]
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct capBudget verticalBudget) le_rfl) cornerBudget).trans_eq payment

end ExhaustionPlan

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
