module

public import Purelib.Polynomial.ClearSheetContinuation
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Polynomial.ClearSheetContinuation.Subdivision.Dyadic

open Purelib.Polynomial.ClearSheetContinuation.Subdivision (dyadicEdges_width)

/-! # Relative widths of the original unit dyadic clocks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_le_scale quarterRadius_eq_mul_pow)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- The actual positive unit child clock has the squared width of the original common depth. -/
public theorem originalChild_clockWidth (depth : Nat)
    (edge : Subdivision.ParameterEdge) (member : edge ∈ Subdivision.dyadicEdges depth .first .last) :
    let width := edge.right.parameter - edge.left.parameter
    0 < width ∧ width ≤ 1 ∧ width ^ 2 = quarterRadius 1 depth := by
  intro width
  have positive : 0 < width :=
    Arithmetic.sub_pos_direct (Subdivision.dyadicEdges_strict depth .first .last (by decide) edge member)
  have squared : width ^ 2 = quarterRadius 1 depth :=
    (dyadicEdges_width depth .first .last edge member).trans
      (congrArg (fun scale => quarterRadius scale depth) (by decide))
  have widthLe : width ≤ 1 := Arithmetic.nonnegative_le_of_sq_le_sq (by decide)
    ((squared.trans_le (quarterRadius_le_scale (by decide) depth)).trans_eq (one_pow 2).symm)
  exact ⟨positive, widthLe, squared⟩

/-- The existing half-budget chord test accepts a common linear relative width bound.

The two half requests bound the exact squared spatial movement and the
two observation tails respectively. The width supplies the fixed rate
without changing the original dyadic depth.
-/
public theorem relativeChord_halfBudgets {width : Rational} {depth : Nat}
    (positive : 0 < width) (widthLe : width ≤ 1) (squared : width ^ 2 = quarterRadius 1 depth) :
    let maximum := (2 * ((1024 : Rational) + 1)) * width
    0 ≤ maximum ∧
      quarterRadius ((1024 : Rational) ^ 2) depth ≤ (maximum / 2) ^ 2 ∧
      quarterRadius 1 depth ≤ maximum / 2 := by
  intro maximum
  let rate : Rational := 1024
  have rateNonnegative : 0 ≤ rate := by decide +kernel
  have successorNonnegative : 0 ≤ rate + 1 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct rateNonnegative (by decide : (0 : Rational) ≤ 1))
  have half : maximum / 2 = (rate + 1) * width := by
    have identity : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide
    calc
      _ = (2 * (2 : Rational)⁻¹) * ((rate + 1) * width) := by
        change (2 * (rate + 1)) * width / 2 = _
        rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = (rate + 1) * width := by rw [identity, Purelib.Data.Rat.Fraction.Field.one_mul]
  have rateIncrease : rate ≤ rate + 1 := by
    exact (show rate = rate + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl rate) (by decide : (0 : Rational) ≤ 1))
  have motion : rate ^ 2 * width ^ 2 = quarterRadius (rate ^ 2) depth := by
    rw [squared, quarterRadius_eq_mul_pow 1, Purelib.Data.Rat.Fraction.Field.one_mul, quarterRadius_eq_mul_pow]
  have movement := Arithmetic.mul_le_mul_of_nonneg_right_direct rateIncrease positive.le
  have enough : quarterRadius (rate ^ 2) depth ≤ (maximum / 2) ^ 2 := by
    rw [← motion, half]
    exact (show rate ^ 2 * width ^ 2 = (rate * width) ^ 2 by ring1).trans_le
      (Arithmetic.pow_le_pow_direct (Arithmetic.mul_nonneg_direct rateNonnegative positive.le) movement 2)
  have tail : quarterRadius 1 depth ≤ maximum / 2 := by
    rw [← squared, half]
    have step : width ^ 2 ≤ 1 * width :=
      (show width ^ 2 = width * width by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_right_direct widthLe positive.le)
    have shifted : (1 : Rational) ≤ rate + 1 :=
      (show (1 : Rational) = 0 + 1 by ring1).trans_le (Arithmetic.add_le_add_right_direct rateNonnegative 1)
    exact step.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct shifted positive.le)
  exact ⟨Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) successorNonnegative) positive.le, enough, tail⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
