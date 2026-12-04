module

public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Increasing affine transport between two splits of the unit interval -/

namespace Purelib.Data.Rat.Interval.SplitTransport

open Purelib.Data.Rat
open Fraction.Order

/-- Transport the two affine unit-interval pieces using their original positive lengths. -/
@[expose] public def map (source target x : Fraction.Rational) : Fraction.Rational :=
  if x ≤ source then x / source * target else 1 - (1 - x) / (1 - source) * (1 - target)

/-- A point before the original split remains before the target split. -/
private theorem scaled_upper {a b x : Fraction.Rational} (aPos : 0 < a) (bPos : 0 < b)
    (high : x ≤ a) : x / a * b ≤ b := by
  have ratio : x / a ≤ 1 :=
    (Field.div_le_iff_pos aPos).mpr (high.trans_eq (Fraction.Field.one_mul a).symm)
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct ratio bPos.le).trans_eq (Fraction.Field.one_mul b)

/-- The left affine rescaling remains between zero and the target. -/
private theorem scaled_bounds {a b x : Fraction.Rational} (aPos : 0 < a) (bPos : 0 < b)
    (low : 0 ≤ x) (high : x ≤ a) : 0 ≤ x / a * b ∧ x / a * b ≤ b :=
  ⟨Arithmetic.mul_nonneg_direct (Field.div_nonneg_direct low aPos.le) bPos.le, scaled_upper aPos bPos high⟩

/-- The left affine rescaling is strictly increasing. -/
private theorem scaled_lt {a b x y : Fraction.Rational} (aPos : 0 < a) (bPos : 0 < b)
    (order : x < y) : x / a * b < y / a * b :=
  Arithmetic.mul_lt_mul_of_pos_right_direct
    ((Field.div_lt_iff_pos aPos).mpr
      (order.trans_eq (Fraction.Field.div_mul_cancel_of_ne y a aPos.ne').symm)) bPos

/-- Rescaling a contained point stays in the same unit interval. -/
public theorem inside {a b x : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1)
    (bPos : 0 < b) (bEnd : b < 1) (xPos : 0 ≤ x) (xEnd : x ≤ 1) :
    0 ≤ map a b x ∧ map a b x ≤ 1 := by
  unfold map
  split
  · rename_i onLeft
    have bound := scaled_bounds aPos bPos xPos onLeft
    exact ⟨bound.1, bound.2.trans bEnd.le⟩
  · rename_i notLeft
    have after := (Arithmetic.lt_of_not_ge_direct notLeft).le
    have left := Arithmetic.sub_pos_direct aEnd
    have right := Arithmetic.sub_pos_direct bEnd
    have bound := scaled_bounds left right (Arithmetic.sub_nonneg_direct xEnd)
      (Arithmetic.sub_le_sub_left_direct after 1)
    exact ⟨Arithmetic.sub_nonneg_direct (bound.2.trans ((Arithmetic.sub_le_sub_left_direct bPos.le 1).trans_eq
      (by ring1))), (Arithmetic.sub_le_sub_left_direct bound.1 1).trans_eq (by ring1)⟩

/-- The left and right original portions lie on the corresponding sides of the image split. -/
public theorem side {a b x : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1) (bPos : 0 < b) (bEnd : b < 1)
 :
    (x ≤ a → map a b x ≤ b) ∧ (a < x → b < map a b x) := by
  constructor
  · intro left
    unfold map
    rw [ite_eq_left left]
    exact scaled_upper aPos bPos left
  · intro right
    unfold map
    rw [ite_eq_right right.2]
    have leftWidth := Arithmetic.sub_pos_direct aEnd
    have rightWidth := Arithmetic.sub_pos_direct bEnd
    have trivial : (1 - a) / (1 - a) * (1 - b) = 1 - b := by
      have same : (1 - a) / (1 - a) = 1 :=
        Fraction.Field.mul_right_cancel_of_ne leftWidth.ne'
          ((Fraction.Field.div_mul_cancel_of_ne _ _ leftWidth.ne').trans (Fraction.Field.one_mul _).symm)
      rw [same, Fraction.Field.one_mul]
    have computed := scaled_lt leftWidth rightWidth (Arithmetic.sub_lt_sub_left_direct right 1)
    rw [trivial] at computed
    exact (show b = 1 - (1 - b) by ring1).trans_lt (Arithmetic.sub_lt_sub_left_direct computed 1)

/-- The map preserves strict order for contained unit-interval points. -/
public theorem increasing {a b x y : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1) (bPos : 0 < b) (bEnd : b < 1)
    (order : x < y) : map a b x < map a b y := by
  by_cases leftY : y ≤ a
  · have leftX := order.le.trans leftY
    unfold map
    rw [ite_eq_left leftX, ite_eq_left leftY]
    exact scaled_lt aPos bPos order
  · have rightY := Arithmetic.lt_of_not_ge_direct leftY
    by_cases leftX : x ≤ a
    · exact ((side aPos aEnd bPos bEnd).1 leftX).trans_lt
        ((side aPos aEnd bPos bEnd).2 rightY)
    · unfold map
      rw [ite_eq_right leftX, ite_eq_right leftY]
      exact Arithmetic.sub_lt_sub_left_direct
        (scaled_lt (Arithmetic.sub_pos_direct aEnd) (Arithmetic.sub_pos_direct bEnd)
          (Arithmetic.sub_lt_sub_left_direct order 1)) 1

/-- The composite of two opposite rescalings on one affine piece is the identity. -/
private theorem scaled_inverse (a b x : Fraction.Rational) (aNe : a ≠ 0) (bNe : b ≠ 0) :
    (x / a * b) / b * a = x := by
  have cancelled : (x / a * b) / b = x / a :=
    Fraction.Field.mul_right_cancel_of_ne bNe (Fraction.Field.div_mul_cancel_of_ne _ _ bNe)
  rw [cancelled, Fraction.Field.div_mul_cancel_of_ne _ _ aNe]

/-- Swapping the original splits inverts their affine transport. -/
public theorem reverse_map {a b x : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1) (bPos : 0 < b) (bEnd : b < 1)
 :
    map b a (map a b x) = x := by
  by_cases before : x ≤ a
  · have image := (side aPos aEnd bPos bEnd).1 before
    unfold map at image
    rw [ite_eq_left before] at image
    unfold map
    rw [ite_eq_left before, ite_eq_left image]
    exact scaled_inverse a b x aPos.ne' bPos.ne'
  · have image := (side aPos aEnd bPos bEnd).2 (Arithmetic.lt_of_not_ge_direct before)
    unfold map at image
    rw [ite_eq_right before] at image
    unfold map
    rw [ite_eq_right before, ite_eq_right image.2]
    rw [show (1 : Fraction.Rational) - (1 - (1 - x) / (1 - a) * (1 - b)) = (1 - x) / (1 - a) * (1 - b) by ring1]
    rw [scaled_inverse _ _ _ (Arithmetic.sub_pos_direct aEnd).ne' (Arithmetic.sub_pos_direct bEnd).ne']
    ring1

/-- Transport between identical strict splits fixes the original point. -/
public theorem map_self {a x : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1) :
    map a a x = x := by
  unfold map
  split
  · exact Fraction.Field.div_mul_cancel_of_ne _ _ aPos.ne'
  · rw [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct aEnd).ne']
    ring1

/-- The original split is carried to the target split. -/
public theorem split_point {a b : Fraction.Rational} (aPos : 0 < a) : map a b a = b := by
  unfold map
  rw [ite_eq_left (Basic.le_refl a)]
  have same : a / a = 1 := Fraction.Field.mul_right_cancel_of_ne aPos.ne'
    ((Fraction.Field.div_mul_cancel_of_ne _ _ aPos.ne').trans (Fraction.Field.one_mul _).symm)
  rw [same, Fraction.Field.one_mul]

/-- Both original endpoints remain fixed. -/
public theorem endpoints {a b : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1) :
    map a b 0 = 0 ∧ map a b 1 = 1 := by
  unfold map
  rw [ite_eq_left aPos.le, ite_eq_right aEnd.2]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  constructor <;> ring1

/-- The left affine parameter is unchanged when the split is transported. -/
public theorem left_affine {a b time : Fraction.Rational} (aPos : 0 < a) (atMostOne : time ≤ 1) :
    map a b (time * a) = time * b := by
  have before : time * a ≤ a :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct atMostOne aPos.le).trans_eq (Fraction.Field.one_mul _)
  unfold map
  rw [ite_eq_left before]
  have cancelled : (time * a) / a = time :=
    Fraction.Field.mul_right_cancel_of_ne aPos.ne' (Fraction.Field.div_mul_cancel_of_ne _ _ aPos.ne')
  rw [cancelled]

/-- The reverse affine parameter on the right portion is unchanged by transport. -/
public theorem right_affine {a b time : Fraction.Rational} (aPos : 0 < a) (aEnd : a < 1)
    (atMostOne : time ≤ 1) :
    map a b (1 - time * (1 - a)) = 1 - time * (1 - b) := by
  let x := (1 : Fraction.Rational) - time * (1 - a)
  have width := Arithmetic.sub_pos_direct aEnd
  have bound : time * (1 - a) ≤ 1 - a :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct atMostOne width.le).trans_eq (Fraction.Field.one_mul _)
  have after : a ≤ x := (show a = 1 - (1 - a) by ring1).trans_le (Arithmetic.sub_le_sub_left_direct bound 1)
  by_cases before : x ≤ a
  · have point : x = a := Basic.le_antisymm _ _ before after
    have times : time = 1 := Fraction.Field.mul_right_cancel_of_ne width.ne' (calc
      time * (1 - a) = 1 - x := by unfold x; ring1
      _ = 1 * (1 - a) := by rw [point]; ring1)
    change map a b x = _
    rw [point, split_point aPos, times]
    ring1
  · change map a b x = _
    unfold map
    rw [ite_eq_right before]
    have cancelled : (time * (1 - a)) / (1 - a) = time :=
      Fraction.Field.mul_right_cancel_of_ne width.ne'
        (Fraction.Field.div_mul_cancel_of_ne _ _ width.ne')
    rw [show 1 - x = time * (1 - a) by unfold x; ring1, cancelled]

/-- Map a rational interval to itself by transporting one interior split to another.

The two affine segments share the displayed split and fix the original
interval endpoints. Both segments use the same original coordinate scale.
-/
@[expose] public def onBounds (span : Bounds) (source target x : Fraction.Rational) : Fraction.Rational :=
  let coordinate := fun point => (point - span.lower) / (span.upper - span.lower)
  span.lower + map (coordinate source) (coordinate target) (coordinate x) * (span.upper - span.lower)

/-- The normalized coordinates of a strict split lie in the open unit interval. -/
private theorem coordinate_inside (span : Bounds) {x : Fraction.Rational} (p : span.lower < x ∧ x < span.upper) :
    0 < (x - span.lower) / (span.upper - span.lower) ∧
      (x - span.lower) / (span.upper - span.lower) < 1 := by
  have width := Arithmetic.sub_pos_direct (p.1.trans p.2)
  constructor
  · apply (Field.lt_div_iff_pos width).mpr
    rw [show (0 : Fraction.Rational) * (span.upper - span.lower) = 0 by ring1]
    exact Arithmetic.sub_pos_direct p.1
  · apply (Field.div_lt_iff_pos width).mpr
    rw [Fraction.Field.one_mul]
    exact Arithmetic.sub_lt_sub_right_direct p.2 _

/-- Transport on a physical interval fixes both physical endpoints and carries the named split. -/
public theorem onBounds_readback (span : Bounds) {source target : Fraction.Rational}
    (src : span.lower < source ∧ source < span.upper) :
    onBounds span source target span.lower = span.lower ∧
      onBounds span source target span.upper = span.upper ∧ onBounds span source target source = target := by
  have positive := Arithmetic.sub_pos_direct (src.1.trans src.2)
  have normalized := coordinate_inside span src
  have last : (span.upper - span.lower) / (span.upper - span.lower) = 1 :=
    Fraction.Field.mul_right_cancel_of_ne positive.ne'
      ((Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne').trans (Fraction.Field.one_mul _).symm)
  have ends := endpoints (b := (target - span.lower) / (span.upper - span.lower)) normalized.1 normalized.2
  unfold onBounds
  dsimp only
  constructor
  · rw [show span.lower - span.lower = 0 by ring1, Fraction.Field.zero_div_direct, ends.1]
    ring1
  constructor
  · rw [last, ends.2]
    ring1
  · rw [split_point normalized.1, Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    ring1

/-- Transport preserves strict order in the original physical pivot coordinate. -/
public theorem onBounds_increasing (span : Bounds) {source target x y : Fraction.Rational}
    (src : span.lower < source ∧ source < span.upper) (dst : span.lower < target ∧ target < span.upper)
    (ordered : x < y) : onBounds span source target x < onBounds span source target y := by
  have width := Arithmetic.sub_pos_direct (src.1.trans src.2)
  have before : (x - span.lower) / (span.upper - span.lower) < (y - span.lower) / (span.upper - span.lower) := by
    apply (Field.div_lt_iff_pos width).mpr
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ width.ne']
    exact Arithmetic.sub_lt_sub_right_direct ordered _
  have first := coordinate_inside span src
  have last := coordinate_inside span dst
  exact Arithmetic.add_lt_add_left_direct
    (Arithmetic.mul_lt_mul_of_pos_right_direct (increasing first.1 first.2 last.1 last.2 before) width) _

/-- Transport stays in the same physical interval. -/
public theorem onBounds_inside (span : Bounds) {source target x : Fraction.Rational}
    (src : span.lower < source ∧ source < span.upper) (dst : span.lower < target ∧ target < span.upper)
    (contained : span.Contains x) : span.Contains (onBounds span source target x) := by
  have ends := onBounds_readback (target := target) span src
  constructor
  · by_cases strict : span.lower < x
    · exact (ends.1.symm.trans_lt (onBounds_increasing span src dst strict)).le
    · rw [Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) contained.1, ends.1]
  · by_cases strict : x < span.upper
    · exact ((onBounds_increasing span src dst strict).trans_eq ends.2.1).le
    · rw [Basic.le_antisymm _ _ contained.2 (Arithmetic.le_of_not_gt_direct strict), ends.2.1]

/-- Interchanging the physical splits undoes the same increasing transport. -/
public theorem onBounds_reverse (span : Bounds) {source target x : Fraction.Rational}
    (src : span.lower < source ∧ source < span.upper) (dst : span.lower < target ∧ target < span.upper) :
    onBounds span target source (onBounds span source target x) = x := by
  have width := Arithmetic.sub_pos_direct (src.1.trans src.2)
  have first := coordinate_inside span src
  have last := coordinate_inside span dst
  unfold onBounds
  dsimp only
  rw [show ∀ amount : Fraction.Rational,
    span.lower + amount * (span.upper - span.lower) - span.lower = amount * (span.upper - span.lower) by
      intro amount
      ring1]
  have cancel (amount : Fraction.Rational) :
      amount * (span.upper - span.lower) / (span.upper - span.lower) = amount :=
    Fraction.Field.mul_right_cancel_of_ne width.ne' (Fraction.Field.div_mul_cancel_of_ne _ _ width.ne')
  rw [cancel, reverse_map first.1 first.2 last.1 last.2, Fraction.Field.div_mul_cancel_of_ne _ _ width.ne']
  ring1

/-- Both closed pieces separated by the original split map to their corresponding pieces. -/
public theorem onBounds_sides (span : Bounds) {source target x : Fraction.Rational}
    (src : span.lower < source ∧ source < span.upper) (dst : span.lower < target ∧ target < span.upper) :
    (x ≤ source ↔ onBounds span source target x ≤ target) ∧
      (source ≤ x ↔ target ≤ onBounds span source target x) := by
  have split := (onBounds_readback (target := target) span src).2.2
  have ordered : ∀ {x y : Fraction.Rational}, x < y →
      onBounds span source target x < onBounds span source target y :=
    onBounds_increasing span src dst
  constructor
  · constructor
    · intro before
      by_cases strict : x < source
      · exact ((ordered strict).trans_eq split).le
      · rw [Basic.le_antisymm _ _ before (Arithmetic.le_of_not_gt_direct strict), split]
    · intro image
      apply Arithmetic.le_of_not_gt_direct
      intro after
      exact (split.symm.trans_lt (ordered after)).2 image
  · constructor
    · intro after
      by_cases strict : source < x
      · exact (split.symm.trans_lt (ordered strict)).le
      · rw [Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct strict) after, split]
    · intro image
      apply Arithmetic.le_of_not_gt_direct
      intro before
      exact ((ordered before).trans_eq split).2 image

/-- Absolute multiplication by a contained affine weight never enlarges a displacement. -/
private theorem weight_difference_le {weight : Fraction.Rational} (lo : 0 ≤ weight) (hi : weight ≤ 1)
    (displacement : Fraction.Rational) : Fraction.abs (weight * displacement) ≤ Fraction.abs displacement := by
  rw [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative lo]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct hi (Arithmetic.abs_nonneg_direct displacement)).trans_eq
    (Fraction.Field.one_mul _)

/-- Changing the target split moves every contained point by at most the change of the split. -/
public theorem target_difference_le {source x first last : Fraction.Rational}
    (lo : 0 < source) (hi : source < 1) (inside : 0 ≤ x ∧ x ≤ 1) :
    Fraction.abs (map source first x - map source last x) ≤ Fraction.abs (first - last) := by
  unfold map
  by_cases before : x ≤ source
  · rw [ite_eq_left before, ite_eq_left before,
      show x / source * first - x / source * last = x / source * (first - last) by ring1]
    apply weight_difference_le (Field.div_nonneg_direct inside.1 lo.le) _ _
    apply (Field.div_le_iff_pos lo).mpr
    rw [Fraction.Field.one_mul]
    exact before
  · rw [ite_eq_right before, ite_eq_right before,
      show 1 - (1 - x) / (1 - source) * (1 - first) - (1 - (1 - x) / (1 - source) * (1 - last)) =
          (1 - x) / (1 - source) * (first - last) by ring1]
    have positive := Arithmetic.sub_pos_direct hi
    apply weight_difference_le (Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct inside.2) positive.le) _ _
    apply (Field.div_le_iff_pos positive).mpr
    rw [Fraction.Field.one_mul]
    exact Arithmetic.sub_le_sub_left_direct (Arithmetic.lt_of_not_ge_direct before).le _

/-- Moving the physical target split changes each contained image by at most the split's displacement.

The same original pivot and source split are used in both transports.
The bound is uniform over the entire displayed physical interval.
-/
public theorem onBounds_target_difference_le (span : Bounds) {source first last x : Fraction.Rational}
    (src : span.lower < source ∧ source < span.upper) (contained : span.Contains x) :
    Fraction.abs (onBounds span source first x - onBounds span source last x) ≤ Fraction.abs (first - last) := by
  let width := span.upper - span.lower
  let coordinate := fun point => (point - span.lower) / width
  have positive : 0 < width := Arithmetic.sub_pos_direct (src.1.trans src.2)
  have sourceInside : 0 < coordinate source ∧ coordinate source < 1 := coordinate_inside span src
  have inUnit : 0 ≤ coordinate x ∧ coordinate x ≤ 1 := by
    refine ⟨Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct contained.1) positive.le, ?_⟩
    apply (Field.div_le_iff_pos positive).mpr
    rw [Fraction.Field.one_mul]
    exact Arithmetic.sub_le_sub_right_direct contained.2 _
  have contracted := target_difference_le (first := coordinate first) (last := coordinate last)
    sourceInside.1 sourceInside.2 inUnit
  let initial := map (coordinate source) (coordinate first) (coordinate x)
  let final := map (coordinate source) (coordinate last) (coordinate x)
  change Fraction.abs (span.lower + initial * width - (span.lower + final * width)) ≤ _
  rw [show span.lower + initial * width - (span.lower + final * width) = (initial - final) * width by ring1,
    Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative positive.le]
  apply (Arithmetic.mul_le_mul_of_nonneg_right_direct contracted positive.le).trans_eq
  rw [← Bounds.Abs.abs_of_nonnegative positive.le, ← Bounds.Abs.abs_mul_direct]
  apply congrArg Fraction.abs
  unfold coordinate
  rw [show ((first - span.lower) / width - (last - span.lower) / width) * width =
      (first - span.lower) / width * width - (last - span.lower) / width * width by ring1,
    Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne', Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  ring1

end Purelib.Data.Rat.Interval.SplitTransport
