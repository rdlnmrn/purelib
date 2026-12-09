module
import Purelib.Algebra.FiniteSum.Prefix.Blocks

public import Purelib.Calculus.Linear.Euler.Blocks
import Purelib.Algebra.Recurrence.Affine.Constant
public import Purelib.Data.Rat.AccuracyRequest
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Computed fine counts for requested finite Euler endpoint quadrance

The original affine response on the fixed coarse count gives a rational
scale. The original bounded quarter-radius Selection computes a positive
fourth-power refinement before any fine node is acquired.
-/

public section

namespace Purelib.Calculus.Linear.Euler

open Purelib
open Purelib.Algebra.FiniteSum.Prefix
open Purelib.Algebra.Recurrence
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Order.Arithmetic

/-- The original zero-initial doubling recurrence responds nonnegatively to unit forcing. -/
theorem doublingResponse_nonnegative (count : Nat) :
    0 ≤ Affine.iterate (fun _ => (2 : Rational)) (fun _ => 1) 0 count :=
  Affine.iterate_nonnegative _ _ _ _ (by decide) (fun _ _ => by decide) (fun _ _ => by decide)

/-- The actual block forcing is bounded by four times the fixed factor divided by positive refinement.

The coarse count and refinement are both positive. Their original count
product gives the fine width. Its exact block-width readback, unit bound
and reciprocal order are the only estimates used.
-/
theorem blockForcing_le (blocks refinement : Nat) (positiveBlocks : 0 < blocks)
    (positiveRefinement : 0 < refinement) (factor : Rational) (factorNonnegative : 0 ≤ factor) :
    2 * ((refinement : Rational) *
      (factor * ((1 / ((blocks * refinement : Nat) : Rational)) + 1) *
        (1 / ((blocks * refinement : Nat) : Rational)) ^ 3)) ≤ 4 * factor / (refinement : Rational) := by
  let width : Rational := 1 / ((blocks * refinement : Nat) : Rational)
  have refinementPositive := Cast.Order.natCast_pos_direct positiveRefinement
  have countPositive := Cast.Order.natCast_pos_direct (Nat.mul_pos positiveBlocks positiveRefinement)
  have widthPositive : 0 < width := Order.Field.div_pos_direct (by decide) countPositive
  have widthUnit : width ≤ 1 := reciprocalWidth_le_one _ (Nat.mul_pos positiveBlocks positiveRefinement)
  have blockWidth : (refinement : Rational) * width = 1 / (blocks : Rational) :=
    (coordinateSum_constant width refinement).symm.trans (reciprocalWidth_sum blocks refinement positiveRefinement)
  have blockUnit : (refinement : Rational) * width ≤ 1 :=
    blockWidth.trans_le (reciprocalWidth_le_one blocks positiveBlocks)
  have denominatorOrder : (refinement : Rational) ≤ ((blocks * refinement : Nat) : Rational) :=
    (Fraction.Field.one_mul (refinement : Rational)).symm.trans_le
      ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Cast.Order.natCast_le_direct (m := 1) (n := blocks) positiveBlocks) refinementPositive.le).trans_eq
          (Algebra.NatCast.mul (R := Rational) blocks refinement).symm)
  have inverseOrder := Order.Field.inv_le_inv_of_pos_direct refinementPositive denominatorOrder
  have widthOrder : width ≤ 1 / (refinement : Rational) :=
    Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inverseOrder (by decide : (0 : Rational) ≤ 1)
  have squareUnit : width ^ 2 ≤ width :=
    (show width ^ 2 = width * width by ring1).trans_le
      ((Order.Arithmetic.mul_le_mul_of_nonneg_left_direct widthUnit widthPositive.le).trans_eq
        (Fraction.Field.mul_one_direct width))
  have weightedCube : (refinement : Rational) * width ^ 3 ≤ 1 / (refinement : Rational) :=
    (((show (refinement : Rational) * width ^ 3 =
        ((refinement : Rational) * width) * width ^ 2 by ring1).trans_le
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct blockUnit
        (Order.Arithmetic.sq_nonneg_direct width))).trans_eq
          (Fraction.Field.one_mul (width ^ 2))).trans (squareUnit.trans widthOrder)
  have doubledFactorNonnegative : (0 : Rational) ≤ 2 * factor :=
    Order.Arithmetic.mul_nonneg_direct (by decide) factorNonnegative
  have widthPlus : width + 1 ≤ (2 : Rational) :=
    (Order.Arithmetic.add_le_add_direct widthUnit (Order.Basic.le_refl (1 : Rational))).trans_eq (by decide)
  have coefficient : 2 * factor * (width + 1) ≤ 4 * factor :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct widthPlus doubledFactorNonnegative).trans_eq (by ring1)
  have cubeNonnegative : (0 : Rational) ≤ (refinement : Rational) * width ^ 3 :=
    Order.Arithmetic.mul_nonneg_direct refinementPositive.le
      (Order.Arithmetic.pow_nonneg_direct widthPositive.le 3)
  have actual := (show 2 * ((refinement : Rational) * (factor * (width + 1) * width ^ 3)) =
      (2 * factor * (width + 1)) * ((refinement : Rational) * width ^ 3) by ring1).trans_le
    ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct coefficient cubeNonnegative).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct weightedCube
        (Order.Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) factorNonnegative)))
  exact actual.trans_eq (by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Compute the fixed rational quarter-radius scale from the original coarse response and Taylor factor. -/
@[expose] def endpointScale (blocks : Nat) (factor : Rational) : Rational :=
  4 * Affine.iterate (fun _ => (2 : Rational)) (fun _ => 1) 0 blocks * factor

/-- The original coarse response gives a nonnegative endpoint scale, including zero factors. -/
theorem endpointScale_nonnegative (blocks : Nat) (factor : Rational) (nonnegative : 0 ≤ factor) :
    0 ≤ endpointScale blocks factor :=
  Order.Arithmetic.mul_nonneg_direct
    (Order.Arithmetic.mul_nonneg_direct (by decide) (doublingResponse_nonnegative blocks)) nonnegative

/-- The same original affine block bound is at most its fixed scale divided by the actual positive refinement. -/
theorem blockBound_le (blocks refinement : Nat) (positiveBlocks : 0 < blocks)
    (positiveRefinement : 0 < refinement) (factor : Rational) (factorNonnegative : 0 ≤ factor) :
    Affine.iterate (fun _ => (2 : Rational))
      (fun _ => 2 * ((refinement : Rational) *
        (factor * ((1 / ((blocks * refinement : Nat) : Rational)) + 1) *
          (1 / ((blocks * refinement : Nat) : Rational)) ^ 3))) 0 blocks ≤
      endpointScale blocks factor / (refinement : Rational) :=
  (Affine.iterate_constant_forcing 2 _ blocks).trans_le
    ((Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (blockForcing_le blocks refinement positiveBlocks positiveRefinement factor factorNonnegative)
      (doublingResponse_nonnegative blocks)).trans_eq
        (by
          change (4 * factor / (refinement : Rational)) *
            Affine.iterate (fun _ => (2 : Rational)) (fun _ => 1) 0 blocks =
              (4 * Affine.iterate (fun _ => (2 : Rational)) (fun _ => 1) 0 blocks * factor) /
                (refinement : Rational)
          rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          ring1))

/-- The original fourth-power coarse schedule has at least sixteen intervals.

The growth rate starts at three. Neither one nor four equal intervals
satisfy the original strict half-budget, so the selected quarter depth
is at least two even for a zero coefficient ceiling.
-/
theorem intervalCount_ge_sixteen (size : Nat) (ceiling : Rational) (nonnegative : 0 ≤ ceiling) :
    16 ≤ intervalCount size ceiling nonnegative := by
  have rate : (3 : Rational) ≤ intervalRate size ceiling := by
    unfold intervalRate
    exact (show (3 : Rational) = 3 + 0 by decide +kernel).trans_le
      (add_le_add_direct (Order.Basic.le_refl _) (mul_nonneg_direct (by decide +kernel)
        (mul_nonneg_direct (Cast.Order.natCast_le_direct (m := 0) (Nat.zero_le size)) nonnegative)))
  have tooSmall (small : intervalCount size ceiling nonnegative ≤ 4) : False := by
    have width : (1 / 4 : Rational) ≤ 1 / (intervalCount size ceiling nonnegative : Rational) :=
      Order.Field.div_le_div_of_nonneg_left_direct (by decide +kernel)
        (Cast.Order.natCast_pos_direct (intervalCount_positive size ceiling nonnegative))
        (Cast.Order.natCast_le_direct (n := 4) small)
    have lower := mul_le_mul_direct rate width (by decide +kernel)
      (intervalRate_nonnegative size ceiling nonnegative)
    have impossible := lower.trans_lt (intervalCount_growth_lt size ceiling nonnegative)
    exact (by decide +kernel : ¬ ((3 : Rational) * (1 / 4) < 1 / 2)) impossible
  let depth := Search.firstQuarterBelow 1 0 (intervalRequest size ceiling nonnegative).tolerance
  have countEq : intervalCount size ceiling nonnegative = 4 ^ depth := intervalCount_eq size ceiling nonnegative
  have depthLower : 2 ≤ depth := by
    cases actual : depth with
    | zero =>
      apply False.elim
      apply tooSmall
      rewrite [countEq, actual]
      decide +kernel
    | succ remaining =>
      cases remaining with
      | zero =>
        apply False.elim
        apply tooSmall
        rewrite [countEq, actual]
        decide +kernel
      | succ rest => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le rest))
  exact (Nat.pow_le_pow_right (by decide +kernel : 1 ≤ (4 : Nat)) depthLower).trans_eq countEq.symm

/-- The endpoint response retains the inverse cube of the positive coarse count. -/
@[expose] def quadraticEndpointScale (blocks : Nat) (factor : Rational) : Rational :=
  endpointScale blocks factor / (blocks : Rational) ^ 3

/-- The quadratic bound also pays the original inverse-refinement allowance. -/
theorem quadraticEndpointBound_le (blocks refinement : Nat) (positiveBlocks : 0 < blocks)
    (positiveRefinement : 0 < refinement) {factor : Rational} (nonnegative : 0 ≤ factor) :
    quadraticEndpointScale blocks factor / (refinement : Rational) ^ 2 ≤
      endpointScale blocks factor / (refinement : Rational) := by
  let coarse : Rational := blocks
  let fine : Rational := refinement
  have coarseOne : 1 ≤ coarse := Cast.Order.natCast_le_direct (m := 1) positiveBlocks
  have fineOne : 1 ≤ fine := Cast.Order.natCast_le_direct (m := 1) positiveRefinement
  have coarseCube : 1 ≤ coarse ^ 3 :=
    (show (1 : Rational) = 1 ^ 3 by decide +kernel).trans_le (pow_le_pow_direct (by decide +kernel) coarseOne 3)
  have finePositive : 0 < fine := Cast.Order.natCast_pos_direct positiveRefinement
  have denominator : fine ≤ fine ^ 2 :=
    (Fraction.Field.one_mul fine).symm.trans_le
      ((mul_le_mul_of_nonneg_right_direct fineOne finePositive.le).trans_eq (by ring1))
  have scale := endpointScale_nonnegative blocks factor nonnegative
  unfold quadraticEndpointScale
  exact (Order.Field.divide_mono (Order.Field.divide_le_self scale coarseCube)
    (pow_pos_direct finePositive 2)).trans
      (Order.Field.div_le_div_of_nonneg_left_direct scale finePositive denominator)

/-- Retain the exact inverse powers contributed by the original uniform Euler width. -/
private theorem weightedWidthCube (blocks refinement : Nat) (positiveRefinement : 0 < refinement) :
    (refinement : Rational) * (1 / ((blocks * refinement : Nat) : Rational)) ^ 3 =
      1 / ((blocks : Rational) ^ 3 * (refinement : Rational) ^ 2) := by
  let coarse : Rational := blocks
  let fine : Rational := refinement
  have nonzero : fine ≠ 0 := (Cast.Order.natCast_pos_direct positiveRefinement).ne'
  have width : 1 / ((blocks * refinement : Nat) : Rational) = coarse⁻¹ * fine⁻¹ := by
    rw [Algebra.NatCast.mul (R := Rational), Field.div_eq_mul_inv_direct, Field.one_mul, Field.inv_mul_direct]
  calc
    _ = (coarse⁻¹) ^ 3 * (fine * fine⁻¹) * (fine⁻¹) ^ 2 := by
      rw [width, Field.mul_pow_direct]
      ring1
    _ = (coarse⁻¹) ^ 3 * (fine⁻¹) ^ 2 := by rw [Fraction.Field.mul_inv_cancel fine nonzero, Field.mul_one_direct]
    _ = _ := by
      rw [Field.div_eq_mul_inv_direct, Field.one_mul, Field.inv_mul_direct,
        Field.inv_pow_direct coarse 3, Field.inv_pow_direct fine 2]

/-- The original affine Euler bound decays quadratically with positive refinement.

The estimate keeps the full inverse cube of the coarse count in the
forcing budget. It bounds the same finite doubling recurrence used by
`stability_blocks` without changing any of the retained Euler grids.
-/
theorem blockBound_le_quadratic (blocks refinement : Nat) (positiveBlocks : 0 < blocks)
    (positiveRefinement : 0 < refinement) (factor : Rational) (factorNonnegative : 0 ≤ factor) :
    Affine.iterate (fun _ => (2 : Rational))
      (fun _ => 2 * ((refinement : Rational) *
        (factor * ((1 / ((blocks * refinement : Nat) : Rational)) + 1) *
          (1 / ((blocks * refinement : Nat) : Rational)) ^ 3))) 0 blocks ≤
      quadraticEndpointScale blocks factor / (refinement : Rational) ^ 2 := by
  let width : Rational := 1 / ((blocks * refinement : Nat) : Rational)
  let fine : Rational := refinement
  let coarse : Rational := blocks
  let response := Affine.iterate (fun _ => (2 : Rational)) (fun _ => 1) 0 blocks
  have widthUnit : width ≤ 1 := reciprocalWidth_le_one _ (Nat.mul_pos positiveBlocks positiveRefinement)
  have widthNonnegative : 0 ≤ width :=
    (Order.Field.div_pos_direct (by decide +kernel)
      (Cast.Order.natCast_pos_direct (Nat.mul_pos positiveBlocks positiveRefinement))).le
  have widthPlus : width + 1 ≤ (2 : Rational) :=
    (add_le_add_direct widthUnit (Order.Basic.le_refl _)).trans_eq (by decide +kernel)
  have cubeNonnegative : 0 ≤ fine * width ^ 3 :=
    mul_nonneg_direct (Cast.Order.natCast_pos_direct positiveRefinement).le (pow_nonneg_direct widthNonnegative 3)
  have coefficient : 2 * factor * (width + 1) ≤ 4 * factor :=
    (mul_le_mul_of_nonneg_left_direct widthPlus
      (mul_nonneg_direct (by decide +kernel) factorNonnegative)).trans_eq (by ring1)
  have forcing : 2 * (fine * (factor * (width + 1) * width ^ 3)) ≤ 4 * factor / (coarse ^ 3 * fine ^ 2) := by
    calc
      _ = (2 * factor * (width + 1)) * (fine * width ^ 3) := by ring1
      _ ≤ 4 * factor * (fine * width ^ 3) := mul_le_mul_of_nonneg_right_direct coefficient cubeNonnegative
      _ = _ := by
        rw [weightedWidthCube blocks refinement positiveRefinement,
          Field.div_eq_mul_inv_direct (1 : Rational), Field.one_mul]
        exact (Field.div_eq_mul_inv_direct _ _).symm
  refine (Affine.iterate_constant_forcing 2 _ blocks).trans_le
    ((mul_le_mul_of_nonneg_right_direct forcing (doublingResponse_nonnegative blocks)).trans_eq ?_)
  change (4 * factor / (coarse ^ 3 * fine ^ 2)) * response = _
  unfold quadraticEndpointScale endpointScale
  simp only [Field.div_eq_mul_inv_direct, Field.inv_mul_direct]
  ring1

/-- Compute one original bounded Selection paying the requested endpoint quadrance from fixed coarse data. -/
@[expose] def endpointSelection (blocks : Nat) (factor : Rational) (nonnegative : 0 ≤ factor)
    (request : AccuracyRequest) : Search.Selection (endpointScale blocks factor) 0 request.tolerance :=
  Search.Selection.build _ (endpointScale_nonnegative blocks factor nonnegative) 0 request.tolerance request.positive

/-- The whole selection is the original finite search factory on the same fixed endpoint scale and tolerance. -/
theorem endpointSelection_eq (blocks : Nat) (factor : Rational) (nonnegative : 0 ≤ factor)
    (request : AccuracyRequest) : endpointSelection blocks factor nonnegative request =
      Search.Selection.build _ (endpointScale_nonnegative blocks factor nonnegative) 0
        request.tolerance request.positive := rfl

/-- Every actual successful original Selection supplies a computed positive refinement paying the affine endpoint bound.

The natural refinement is the literal power four of its retained stage.
Its cast identifies the original quarter-radius. No desired endpoint
comparison or existential choice of a good fine count is supplied.
-/
theorem blockBound_lt (blocks : Nat) (positiveBlocks : 0 < blocks) (factor : Rational)
    (nonnegative : 0 ≤ factor) (request : AccuracyRequest)
    (selection : Search.Selection (endpointScale blocks factor) 0 request.tolerance) :
    Affine.iterate (fun _ => (2 : Rational))
      (fun _ => 2 * (((4 ^ selection.stage : Nat) : Rational) *
        (factor * ((1 / ((blocks * 4 ^ selection.stage : Nat) : Rational)) + 1) *
          (1 / ((blocks * 4 ^ selection.stage : Nat) : Rational)) ^ 3))) 0 blocks < request.tolerance := by
  have actual := blockBound_le blocks (4 ^ selection.stage) positiveBlocks (Nat.pow_pos (by decide)) factor nonnegative
  have same : endpointScale blocks factor / ((4 ^ selection.stage : Nat) : Rational) =
      quarterRadius (endpointScale blocks factor) selection.stage :=
    congrArg (fun denominator : Rational => endpointScale blocks factor / denominator)
      (Algebra.NatCast.pow (R := Rational) 4 selection.stage)
  exact actual.trans_lt ((same.trans selection.allowance_eq.symm).trans_lt selection.accurate)

end Purelib.Calculus.Linear.Euler

end
