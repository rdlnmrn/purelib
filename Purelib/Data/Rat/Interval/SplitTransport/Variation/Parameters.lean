module

public import Purelib.Data.Rat.Interval.SplitTransport.Variation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Variation of the two original split parameters with the endpoint weights retained -/

namespace Purelib.Data.Rat.Interval.SplitTransport

open Fraction.Order

/-- Paying both source lengths gives a strict split on the original unit interval. -/
private theorem split_inside {floor split : Fraction.Rational} (positive : 0 < floor)
    (room : floor ≤ split ∧ floor ≤ 1 - split) : 0 < split ∧ split < 1 :=
  ⟨positive.trans_le room.1, Arithmetic.lt_of_sub_pos_direct (positive.trans_le room.2)⟩

/-- A normalized left weight times the common split floor fits within both original wall distances. -/
private theorem weight_room {floor split x : Fraction.Rational} (positive : 0 < floor)
    (room : floor ≤ split ∧ floor ≤ 1 - split) (nonnegative : 0 ≤ x) (before : x ≤ split) :
    0 ≤ x / split ∧ (x / split) * floor ≤ x ∧ (x / split) * floor ≤ 1 - x := by
  have splitPos := (split_inside positive room).1
  have weightNonnegative := Field.div_nonneg_direct nonnegative splitPos.le
  have weight_le_one : x / split ≤ 1 :=
    (Field.div_le_iff_pos splitPos).mpr (before.trans_eq (Fraction.Field.one_mul _).symm)
  refine ⟨weightNonnegative, ?_, ?_⟩
  · exact (Arithmetic.mul_le_mul_of_nonneg_left_direct room.1 weightNonnegative).trans_eq
      (Fraction.Field.div_mul_cancel_of_ne _ _ splitPos.ne')
  · exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct weight_le_one positive.le).trans_eq
      (Fraction.Field.one_mul _)).trans (room.2.trans (Arithmetic.sub_le_sub_left_direct before 1))

/-- Reflect the same source floor to the complementary interval. -/
private theorem reverse_room {floor split : Fraction.Rational}
    (room : floor ≤ split ∧ floor ≤ 1 - split) : floor ≤ 1 - split ∧ floor ≤ 1 - (1 - split) :=
  ⟨room.2, room.1.trans_eq (by ring1)⟩

/-- Split transport pays both original distances to the fixed endpoints, without inverse normalization.

This is a bound on each directed endpoint distance, uniform over all
interior target splits and all input clocks in the closed unit interval.
-/
public theorem wall_gap_mul_floor {floor a b x : Fraction.Rational} (positive : 0 < floor)
    (room : floor ≤ a ∧ floor ≤ 1 - a) (bPos : 0 < b) (bEnd : b < 1) (inUnit : 0 ≤ x ∧ x ≤ 1) :
    map a b x * floor ≤ x ∧ (1 - map a b x) * floor ≤ 1 - x := by
  have source := split_inside positive room
  have output := inside source.1 source.2 bPos bEnd inUnit.1 inUnit.2
  by_cases before : x ≤ a
  · have weight := weight_room positive room inUnit.1 before
    have image : map a b x = x / a * b := by unfold map; rw [ite_eq_left before]
    constructor
    · rw [image]
      have smaller := (Arithmetic.mul_le_mul_of_nonneg_left_direct bEnd.le weight.1).trans_eq
        (Fraction.Field.mul_one_direct _)
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct smaller positive.le).trans weight.2.1
    · have smaller : 1 - map a b x ≤ 1 :=
        (Arithmetic.sub_le_sub_left_direct output.1 1).trans_eq (by ring1)
      exact (((Arithmetic.mul_le_mul_of_nonneg_right_direct smaller positive.le).trans_eq
        (Fraction.Field.one_mul _)).trans room.2).trans (Arithmetic.sub_le_sub_left_direct before _)
  · have after := (Arithmetic.lt_of_not_ge_direct before).le
    let w := (1 - x) / (1 - a)
    have weight := weight_room positive (reverse_room room)
      (Arithmetic.sub_nonneg_direct inUnit.2) (Arithmetic.sub_le_sub_left_direct after 1)
    have image : map a b x = 1 - w * (1 - b) := by unfold map; rw [ite_eq_right before]
    constructor
    · exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct output.2 positive.le).trans_eq
        (Fraction.Field.one_mul _)).trans (room.1.trans after)
    · have complement : 1 - map a b x = w * (1 - b) := by rw [image]; ring1
      rw [complement]
      have smaller : 1 - b ≤ 1 :=
        (Arithmetic.sub_le_sub_left_direct bPos.le 1).trans_eq (by ring1)
      have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct smaller weight.1).trans_eq
        (Fraction.Field.mul_one_direct _)
      exact (Arithmetic.mul_le_mul_of_nonneg_right_direct paid positive.le).trans weight.2.1

/-- Variation of the target split retains the smaller of the two original endpoint distances. -/
public theorem target_gap_mul_floor {floor a b₁ b₂ x : Fraction.Rational} (positive : 0 < floor)
    (room : floor ≤ a ∧ floor ≤ 1 - a) (inUnit : 0 ≤ x ∧ x ≤ 1) :
    Fraction.abs (map a b₁ x - map a b₂ x) * floor ≤ min x (1 - x) * Fraction.abs (b₁ - b₂) := by
  have weighted {w : Fraction.Rational} (weight : 0 ≤ w) (paid : w * floor ≤ min x (1 - x))
      (read : map a b₁ x - map a b₂ x = w * (b₁ - b₂)) :
      Fraction.abs (map a b₁ x - map a b₂ x) * floor ≤ min x (1 - x) * Fraction.abs (b₁ - b₂) := by
    rw [read, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative weight,
      show w * Fraction.abs (b₁ - b₂) * floor = (w * floor) * Fraction.abs (b₁ - b₂) by ring1]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Arithmetic.abs_nonneg_direct _)
  by_cases before : x ≤ a
  · have room := weight_room positive room inUnit.1 before
    apply weighted room.1 (Basic.le_min room.2.1 room.2.2)
    unfold map
    rw [ite_eq_left before, ite_eq_left before]
    ring1
  · have after := (Arithmetic.lt_of_not_ge_direct before).le
    have room := weight_room positive (reverse_room room) (Arithmetic.sub_nonneg_direct inUnit.2)
      (Arithmetic.sub_le_sub_left_direct after 1)
    apply weighted room.1 (Basic.le_min (room.2.2.trans_eq (by ring1)) room.2.1)
    unfold map
    rw [ite_eq_right before, ite_eq_right before]
    ring1

/-- Variation of the source split also retains the smaller original endpoint distance.

The inverse transport first pays the image separation. Its target
variation preserves the image's smaller wall distance, which the
original transport bounds by the corresponding input wall distance.
-/
public theorem source_gap_mul_floor {floor a₁ a₂ b x : Fraction.Rational} (positive : 0 < floor)
    (firstRoom : floor ≤ a₁ ∧ floor ≤ 1 - a₁) (lastRoom : floor ≤ a₂ ∧ floor ≤ 1 - a₂)
    (targetRoom : floor ≤ b ∧ floor ≤ 1 - b) (inUnit : 0 ≤ x ∧ x ≤ 1) :
    Fraction.abs (map a₁ b x - map a₂ b x) * floor ^ 3 ≤ min x (1 - x) * Fraction.abs (a₁ - a₂) := by
  let first := map a₁ b x
  let last := map a₂ b x
  have f := split_inside positive firstRoom
  have l := split_inside positive lastRoom
  have b := split_inside positive targetRoom
  have firstRead : map _ a₁ first = x := reverse_map f.1 f.2 b.1 b.2
  have lastRead : map _ a₂ last = x := reverse_map l.1 l.2 b.1 b.2
  have lower := abs_gap_lower (x := first) (y := last) b.1 b.2 positive.le firstRoom.1 firstRoom.2
  rw [firstRead] at lower
  have lastInside := inside l.1 l.2 b.1 b.2 inUnit.1 inUnit.2
  have targetGap := target_gap_mul_floor (b₁ := a₁) (b₂ := a₂) positive targetRoom lastInside
  rw [lastRead] at targetGap
  have twice := (Arithmetic.mul_le_mul_of_nonneg_right_direct lower positive.le).trans
    ((congrArg (fun value => value * floor) (Bounds.Abs.abs_sub_comm_direct _ _)).trans_le targetGap)
  have image := wall_gap_mul_floor positive lastRoom b.1 b.2 inUnit
  have wall : min last (1 - last) * floor ≤ min x (1 - x) :=
    Basic.le_min
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_left _ _) positive.le).trans image.1)
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.min_le_right _ _) positive.le).trans image.2)
  calc
    _ = (Fraction.abs (first - last) * floor * floor) * floor := by ring1
    _ ≤ (min last (1 - last) * Fraction.abs (a₁ - a₂)) * floor :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct twice positive.le
    _ = (min last (1 - last) * floor) * Fraction.abs (a₁ - a₂) := by ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct wall (Arithmetic.abs_nonneg_direct _)

/-- A floor on both source lengths makes the same transport Lipschitz in its input clock. -/
public theorem input_gap_mul_floor {floor a b x y : Fraction.Rational} (positive : 0 < floor)
    (room : floor ≤ a ∧ floor ≤ 1 - a) (bPos : 0 < b) (bEnd : b < 1) :
    Fraction.abs (map a b x - map a b y) * floor ≤ Fraction.abs (x - y) := by
  have source := split_inside positive room
  have compare := abs_gap_lower (x := map a b x) (y := map a b y) bPos bEnd positive.le room.1 room.2
  rw [reverse_map source.1 source.2 bPos bEnd, reverse_map source.1 source.2 bPos bEnd] at compare
  exact compare

/-- Motion vanishes at least linearly with the smaller original distance to a fixed endpoint. -/
public theorem displacement_mul_floor {floor a b x : Fraction.Rational} (positive : 0 < floor)
    (room : floor ≤ a ∧ floor ≤ 1 - a) (bPos : 0 < b) (bEnd : b < 1) (inside : 0 ≤ x ∧ x ≤ 1) :
    Fraction.abs (map a b x - x) * floor ≤ min x (1 - x) := by
  have aInside := split_inside positive room
  have compare := target_gap_mul_floor (b₁ := b) (b₂ := a) positive room inside
  rw [map_self aInside.1 aInside.2] at compare
  have lower : b - a ≤ 1 :=
    (Arithmetic.sub_le_sub_direct bEnd.le aInside.1.le).trans_eq (by ring1)
  have upper : -(b - a) ≤ 1 :=
    (show -(b - a) = a - b by ring1).trans_le
      ((Arithmetic.sub_le_sub_direct aInside.2.le bPos.le).trans_eq (by ring1))
  have nonnegative := Basic.le_min inside.1 (Arithmetic.sub_nonneg_direct inside.2)
  exact compare.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.max_le lower upper) nonnegative).trans_eq
    (Fraction.Field.mul_one_direct _))

/-- Changes to both splits retain the original endpoint weights, and changes to the input are linear.

Each denominator is paid by the same strictly positive lower bound for
the two original lengths of every participating split.
-/
public theorem gap_le_of_parameters {floor a₁ a₂ b₁ b₂ x y : Fraction.Rational} (positive : 0 < floor)
    (firstRoom : floor ≤ a₁ ∧ floor ≤ 1 - a₁) (lastRoom : floor ≤ a₂ ∧ floor ≤ 1 - a₂)
    (firstTarget : floor ≤ b₁ ∧ floor ≤ 1 - b₁) (lastTarget : floor ≤ b₂ ∧ floor ≤ 1 - b₂)
    (inUnit : 0 ≤ x ∧ x ≤ 1) :
    Fraction.abs (map a₁ b₁ x - map a₂ b₂ y) ≤
      min x (1 - x) * Fraction.abs (a₁ - a₂) / floor ^ 3 +
        min x (1 - x) * Fraction.abs (b₁ - b₂) / floor + Fraction.abs (x - y) / floor := by
  let first := map a₁ b₁ x
  let movedSource := map a₂ b₁ x
  let movedTarget := map a₂ b₂ x
  let last := map a₂ b₂ y
  have source := (Field.le_div_iff_pos (Arithmetic.pow_pos_direct positive 3)).mpr
    (source_gap_mul_floor positive firstRoom lastRoom firstTarget inUnit)
  have target := (Field.le_div_iff_pos positive).mpr
    (target_gap_mul_floor (b₁ := b₁) (b₂ := b₂) positive lastRoom inUnit)
  have b := split_inside positive lastTarget
  have input := (Field.le_div_iff_pos positive).mpr (input_gap_mul_floor (x := x) (y := y)
    positive lastRoom b.1 b.2)
  have firstTwo := Bounds.Abs.abs_add_le_direct (first - movedSource) (movedSource - movedTarget)
  rw [show first - movedSource + (movedSource - movedTarget) = first - movedTarget by ring1] at firstTwo
  have lastTwo := Bounds.Abs.abs_add_le_direct (first - movedTarget) (movedTarget - last)
  rw [show first - movedTarget + (movedTarget - last) = first - last by ring1] at lastTwo
  exact lastTwo.trans (Arithmetic.add_le_add_direct
    (firstTwo.trans (Arithmetic.add_le_add_direct source target)) input)

end Purelib.Data.Rat.Interval.SplitTransport
