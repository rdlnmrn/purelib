module

public import Purelib.Geometry.Space.Box.Partition
public import Purelib.Geometry.Surfaces.Implicit.ValueRange
import Purelib.Data.Rat.Dyadic.Power
import Purelib.Data.Rat.Dyadic.PowerCeiling
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact polynomial enclosure widths under ordinary rational bisection -/

namespace Purelib.Geometry.Surfaces.Implicit.ValueRange

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The maximum of the three original coordinate budgets. -/
private def axisMaximum (budget : Fin 3 → Rational) : Rational :=
  max (budget 0) (max (budget 1) (budget 2))

/-- Each original coordinate budget is at most their maximum. -/
private theorem le_axisMaximum (budget : Fin 3 → Rational) (axis : Fin 3) : budget axis ≤ axisMaximum budget := by
  refine Fin.cases (Basic.le_max_left _ _) (fun remaining => ?_) axis
  refine Fin.cases ((Basic.le_max_left _ _).trans (Basic.le_max_right _ _)) (fun remaining => ?_) remaining
  refine Fin.cases ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _)) (fun impossible => ?_) remaining
  exact Fin.elim0 impossible

/-- A width coefficient times the maximum original coordinate width. -/
private def originalWidth (equation : Sparse Rational 3) (box : Box) : Rational :=
  equation.widthCoefficient (axisMaximum fun axis => (box.axis axis).magnitude) *
    (axisMaximum fun axis => (box.axis axis).width)

/-- The power required for the original width to pay half the supplied margin. -/
private def requiredPower (equation : Sparse Rational 3) (box : Box) (margin : Rational) : Rational :=
  max 1 (originalWidth equation box / (margin / 2))

/-- The required power is at least one. -/
private theorem requiredPower_pos (equation : Sparse Rational 3) (box : Box) (margin : Rational) :
    0 < requiredPower equation box margin :=
  (show (0 : Rational) < 1 by decide +kernel).trans_le (Basic.le_max_left _ _)

/-- Choose enough complete bisection rounds for a positive enclosure-width request.

The coefficient comes from the original polynomial's interval evaluation
over the enclosing box. The selected rounds make every refined leaf's
value range narrower than the supplied margin.
-/
public def sufficientDepth (equation : Sparse Rational 3) (box : Box) (margin : Rational) : Nat :=
  (Dyadic.PowerCeiling.powerCeiling (requiredPower equation box margin)
    (requiredPower_pos equation box margin)).exponent

/-- Any retained child with the stated coordinate widths pays the original polynomial enclosure-width request.

The child remains in the same original box. Its widths can be obtained by
ordinary bisection or another checked construction with the same bounds.
-/
public theorem enclose_width_lt_of_widths {equation : Sparse Rational 3} {box leaf : Box} {margin : Rational}
    (positive : 0 < margin) (refines : leaf.Refines box) {rounds : Nat}
    (enough : sufficientDepth equation box margin ≤ rounds)
    (axisWidths : ∀ axis, (leaf.axis axis).width ≤ (1 / 2 : Rational) ^ rounds * (box.axis axis).width) :
    (equation.enclose leaf.axis).width < margin := by
  let depth := sufficientDepth equation box margin
  let radius := axisMaximum fun axis => (box.axis axis).magnitude
  let diameter := axisMaximum fun axis => (box.axis axis).width
  let radiusBound := le_axisMaximum (fun axis => (box.axis axis).magnitude)
  let diameterBound := le_axisMaximum (fun axis => (box.axis axis).width)
  have halfNonneg : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  have magnitudes (axis : Fin 3) : (leaf.axis axis).magnitude ≤ radius := by
    apply (Basic.max_le ?_ ?_).trans (radiusBound axis)
    · exact (Arithmetic.neg_le_neg_direct (refines axis).1).trans (Basic.le_max_left _ _)
    · exact (refines axis).2.trans (Basic.le_max_right _ _)
  have widths (axis : Fin 3) : (leaf.axis axis).width ≤ (1 / 2 : Rational) ^ depth * diameter := by
    have cover : (1 / 2 : Rational) ^ rounds ≤ (1 / 2 : Rational) ^ depth :=
      Dyadic.Power.halfPow_antitone enough
    exact (axisWidths axis).trans (Arithmetic.mul_le_mul_direct cover (diameterBound axis)
      (box.axis axis).width_nonneg (Arithmetic.pow_nonneg_direct halfNonneg depth))
  have required := Dyadic.PowerCeiling.powerCeiling_upper (requiredPower equation box margin)
    (requiredPower_pos equation box margin)
  have halfPositive : 0 < margin / 2 := Field.div_pos_direct positive (by decide +kernel)
  have powerPositive : 0 < Dyadic.Basic.power depth := Arithmetic.pow_pos_direct (by decide +kernel) depth
  have paid : originalWidth equation box ≤ Dyadic.Basic.power depth * (margin / 2) :=
    (Field.div_le_iff_pos halfPositive).mp ((Basic.le_max_right _ _).trans required)
  have reciprocal : (1 / 2 : Rational) ^ depth = 1 / Dyadic.Basic.power depth := by
    have inverse (denominator : Rational) : 1 / denominator = denominator⁻¹ :=
      (Fraction.Field.div_eq_mul_inv_direct _ _).trans (Fraction.Field.one_mul _)
    calc
      _ = (2 : Rational)⁻¹ ^ depth := congrArg (fun base : Rational => base ^ depth) (inverse 2)
      _ = ((2 : Rational) ^ depth)⁻¹ := (Fraction.Field.inv_pow_direct 2 depth).symm
      _ = _ := (inverse (Dyadic.Basic.power depth)).symm
  calc
    _ ≤ equation.widthCoefficient radius * ((1 / 2 : Rational) ^ depth * diameter) :=
      equation.enclose_width_le leaf.axis magnitudes widths
    _ = originalWidth equation box / Dyadic.Basic.power depth := by
      rw [reciprocal, originalWidth]
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ ≤ margin / 2 := (Field.div_le_iff_pos powerPositive).mpr (paid.trans_eq (Fraction.Field.mul_comm _ _))
    _ < margin := Field.half_lt_self positive

/-- Every leaf of a bisected subbox pays the original polynomial enclosure-width request.

The original box pays the coefficient magnitude and coordinate widths.
The subbox can be a degenerate-width face of that box.
-/
public theorem enclose_width_lt_of_round {equation : Sparse Rational 3} {box subbox : Box} {margin : Rational}
    (positive : 0 < margin) (contained : subbox.Refines box) {rounds : Nat}
    (enough : sufficientDepth equation box margin ≤ rounds) {leaf : Box}
    (member : leaf ∈ (Box.Partition.bisect (Box.Partition.roundSchedule rounds) subbox).leaves) :
    (equation.enclose leaf.axis).width < margin := by
  let partition := Box.Partition.bisect (Box.Partition.roundSchedule rounds) subbox
  have refines := (partition.leaf_refines member).trans contained
  apply enclose_width_lt_of_widths positive refines enough
  intro axis
  rw [Box.Partition.round_leaf_width rounds subbox leaf axis member]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.sub_le_sub_direct (contained axis).2 (contained axis).1)
    (Arithmetic.pow_nonneg_direct (by decide +kernel) rounds)

end Purelib.Geometry.Surfaces.Implicit.ValueRange
