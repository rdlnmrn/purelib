module

public import Purelib.Curves.Legendre.Paths.AxisSegment.Connection.Refinement.Multiple
import Purelib.Calculus.Linear.Euler.Schedule
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Gaussian.Norm.Successive
import Purelib.Tactic.Ring

/-! # Independent safe-axis grids with an incoming charged difference -/

public section

namespace Purelib.Curves.Legendre.Paths.AxisSegment.Safe.ConnectionPreparation

open Purelib.Calculus.Linear
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra.Gaussian

variable {start finish : Canonical} {axis : AxisSegment start finish} {safe : AxisSegment.Safe axis}

/-- Read the same refinement factor against a supplied bound on the original input. -/
private theorem factor_le_of_initialBound {refinement : Nat} {initial : Vec Canonical 2}
    (first : safe.ConnectionPreparation refinement initial) {bound : Rational} (bounded : Norm.vector initial ≤ bound) :
    first.refinementFactor ≤ safe.connectionRefinementDefectFactor * (first.amplification * bound) :=
  mul_le_mul_of_nonneg_left_direct (mul_le_mul_of_nonneg_left_direct bounded first.amplification_nonnegative)
    safe.connectionRefinementDefectFactor_nonnegative

/-- Propagate an entering charge through one whole original independent axis comparison. -/
private theorem apply_grid_charge {firstRefinement lastRefinement : Nat}
    {initial otherInitial : Vec Canonical 2}
    (first : safe.ConnectionPreparation firstRefinement initial)
    (last : safe.ConnectionPreparation lastRefinement otherInitial)
    (comparison : safe.ConnectionPreparation lastRefinement initial) (lastPositive : 0 < lastRefinement)
    {gridCharge inputCharge : Rational}
    (gridPaid : Norm.vector (zipWith (· - ·) first.value comparison.value) ≤ gridCharge)
    (inputPaid : Norm.vector (zipWith (· - ·) initial otherInitial) ≤ inputCharge) :
    Norm.vector (zipWith (· - ·) first.value last.value) ≤ 2 * (first.amplification * inputCharge + gridCharge) := by
  have sameGrowth : comparison.amplification = first.amplification := by
    unfold amplification
    rw [comparison.coarse_eq, first.coarse_eq]
  have stable := comparison.difference_le_amplification lastPositive last
  rw [sameGrowth] at stable
  have paid := stable.trans (mul_le_mul_of_nonneg_left_direct inputPaid first.amplification_nonnegative)
  exact (Norm.vector_sub_le_via first.value comparison.value last.value).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct gridPaid paid) (by decide +kernel)).trans_eq (by ring1))

/-- Two original axis preparations above a shared positive floor propagate an incoming quadrance charge.

Each cache retains its own grid and initial vector. Reuse the product-grid
comparison at the first initial value, then propagate the incoming
difference through the actual second grid.
-/
theorem value_difference_le_atFloor {firstRefinement lastRefinement floor : Nat}
    {initial otherInitial : Vec Canonical 2}
    (first : safe.ConnectionPreparation firstRefinement initial)
    (last : safe.ConnectionPreparation lastRefinement otherInitial)
    (floorPositive : 0 < floor) (firstFloor : floor ≤ firstRefinement) (lastFloor : floor ≤ lastRefinement)
    (bound charge : Rational) (bounded : Norm.vector initial ≤ bound)
    (incoming : Norm.vector (zipWith (· - ·) initial otherInitial) ≤ 4 * charge / (floor : Rational)) :
    let nextBound := first.amplification * bound
    let localScale := Euler.endpointScale first.coarse (safe.connectionRefinementDefectFactor * nextBound)
    Norm.vector (zipWith (· - ·) first.value last.value) ≤
      4 * (2 * (first.amplification * charge + localScale)) / (floor : Rational) := by
  let nextBound := first.amplification * bound
  let factor := safe.connectionRefinementDefectFactor * nextBound
  let scale := Euler.endpointScale first.coarse factor
  let lastPositive := floorPositive.trans_le lastFloor
  let comparison := safe.prepareConnectionFromCoarse ⟨last.coarse, last.coarse_eq⟩ lastRefinement lastPositive initial
  have factorLE : first.refinementFactor ≤ factor := factor_le_of_initialBound first bounded
  have scaleLE : Euler.endpointScale first.coarse first.refinementFactor ≤ scale :=
    mul_le_mul_of_nonneg_left_direct factorLE
      (mul_nonneg_direct (by decide +kernel) (Euler.doublingResponse_nonnegative _))
  have nonnegative := Euler.endpointScale_nonnegative first.coarse _ first.refinementFactor_nonnegative
  have chargeFor {count : Nat} (order : floor ≤ count) :
      Euler.endpointScale first.coarse first.refinementFactor / (count : Rational) ≤ scale / (floor : Rational) := by
    have positive := Cast.Order.natCast_pos_direct floorPositive
    exact (Order.Field.div_le_div_of_nonneg_left_direct nonnegative positive
      (Cast.Order.natCast_le_direct order)).trans
      (mul_le_mul_of_nonneg_right_direct scaleLE (Order.Field.inv_pos_direct positive).le)
  have gridPaid : Norm.vector (zipWith (· - ·) first.value comparison.value) ≤ 4 * scale / (floor : Rational) :=
    (first.value_difference_le (floorPositive.trans_le firstFloor) comparison lastPositive).trans
      ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct (chargeFor firstFloor) (chargeFor lastFloor))
        (by decide +kernel)).trans_eq (by simp only [Field.div_eq_mul_inv_direct]; ring1))
  exact (apply_grid_charge first last comparison lastPositive gridPaid incoming).trans_eq
    (by simp only [Field.div_eq_mul_inv_direct]; ring1)

/-- Retain the quadratic refinement decay at a shared floor without rescaling the original path charges.

The denominator retains the cube of sixteen, a lower bound for every
original coarse count, and the square of the actual positive floor.
Both original grid caches and the two input vectors remain independent.
-/
theorem value_difference_le_atFloor_squared {firstRefinement lastRefinement floor : Nat}
    {initial otherInitial : Vec Canonical 2}
    (first : safe.ConnectionPreparation firstRefinement initial)
    (last : safe.ConnectionPreparation lastRefinement otherInitial)
    (floorPositive : 0 < floor) (firstFloor : floor ≤ firstRefinement) (lastFloor : floor ≤ lastRefinement)
    (bound charge : Rational) (bounded : Norm.vector initial ≤ bound)
    (incoming : Norm.vector (zipWith (· - ·) initial otherInitial) ≤
      4 * charge / ((16 : Rational) ^ 3 * (floor : Rational) ^ 2)) :
    let nextBound := first.amplification * bound
    let localScale := Euler.endpointScale first.coarse (safe.connectionRefinementDefectFactor * nextBound)
    Norm.vector (zipWith (· - ·) first.value last.value) ≤
      4 * (2 * (first.amplification * charge + localScale)) /
        ((16 : Rational) ^ 3 * (floor : Rational) ^ 2) := by
  let factor := safe.connectionRefinementDefectFactor * (first.amplification * bound)
  let scale := Euler.endpointScale first.coarse factor
  let denominator := (16 : Rational) ^ 3 * (floor : Rational) ^ 2
  let lastPositive := floorPositive.trans_le lastFloor
  let comparison := safe.prepareConnectionFromCoarse ⟨last.coarse, last.coarse_eq⟩ lastRefinement lastPositive initial
  have coarsePositive : 0 < first.coarse := first.coarse_eq.symm ▸ Euler.intervalCount_positive 2 _ _
  have coarseLarge : 16 ≤ first.coarse := first.coarse_eq.symm ▸
    Euler.intervalCount_ge_sixteen 2 _ safe.connectionCoefficientCeiling_nonnegative
  have cube : (16 : Rational) ^ 3 ≤ (first.coarse : Rational) ^ 3 :=
    pow_le_pow_direct (by decide +kernel) (Cast.Order.natCast_le_direct (m := 16) coarseLarge) 3
  have squarePositive := pow_pos_direct (Cast.Order.natCast_pos_direct floorPositive) 2
  have denomPositive := mul_pos_direct (by decide +kernel : (0 : Rational) < 16 ^ 3) squarePositive
  have originalNonnegative := Euler.endpointScale_nonnegative first.coarse _ first.refinementFactor_nonnegative
  have scaleBound : Euler.endpointScale first.coarse first.refinementFactor ≤ scale := by
    unfold scale Euler.endpointScale
    exact mul_le_mul_of_nonneg_left_direct (factor_le_of_initialBound first bounded)
      (mul_nonneg_direct (by decide +kernel) (Euler.doublingResponse_nonnegative _))
  have chargeFor {count : Nat} (order : floor ≤ count) :
      Euler.quadraticEndpointScale first.coarse first.refinementFactor / (count : Rational) ^ 2 ≤
        scale / denominator := by
    have square := pow_le_pow_direct (Cast.Order.natCast_pos_direct floorPositive).le
      (Cast.Order.natCast_le_direct order) 2
    have ordered := mul_le_mul_direct cube square squarePositive.le
      (pow_pos_direct (Cast.Order.natCast_pos_direct coarsePositive) 3).le
    have merged : Euler.quadraticEndpointScale first.coarse first.refinementFactor / (count : Rational) ^ 2 =
        Euler.endpointScale first.coarse first.refinementFactor /
          ((first.coarse : Rational) ^ 3 * (count : Rational) ^ 2) := by
      unfold Euler.quadraticEndpointScale
      simp only [Field.div_eq_mul_inv_direct, Field.inv_mul_direct]
      ring1
    exact merged.trans_le
      ((Order.Field.div_le_div_of_nonneg_left_direct originalNonnegative denomPositive ordered).trans
        (Order.Field.divide_mono scaleBound denomPositive))
  have gridPaid : Norm.vector (zipWith (· - ·) first.value comparison.value) ≤ 4 * scale / denominator :=
    (first.value_difference_le_quadratic (floorPositive.trans_le firstFloor) comparison lastPositive).trans
      ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct (chargeFor firstFloor) (chargeFor lastFloor))
        (by decide +kernel)).trans_eq (by simp only [Field.div_eq_mul_inv_direct]; ring1))
  exact (apply_grid_charge first last comparison lastPositive gridPaid incoming).trans_eq
    (by simp only [Field.div_eq_mul_inv_direct]; ring1)

end Purelib.Curves.Legendre.Paths.AxisSegment.Safe.ConnectionPreparation

end
