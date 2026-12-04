module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite lower slopes for sign-separated rational Bernstein coefficients -/

namespace Purelib.Approximation.Rational.Bernstein

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right sumFin_sub)
open Purelib.Algebra.FiniteSum.Fin.Rational (entry_le_sum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)

variable {degree : Nat}

set_option genInjectivity false in
/-- Strict endpoint signs and weak separated signs in the original coefficient order.

The group at the supplied pivot is unrestricted. The coefficients use
the homogeneous Bernstein basis with any binomial weight already absorbed.
-/
public structure SignSeparated (coefficient : Fin (degree + 1) → Rational) (pivot : Fin (degree + 1)) : Prop where
  /-- Every earlier group has a nonpositive coefficient. -/
  before : ∀ index, index.val < pivot.val → coefficient index ≤ 0
  /-- Every later group has a nonnegative coefficient. -/
  after : ∀ index, pivot.val < index.val → 0 ≤ coefficient index
  /-- The original constant coefficient is strictly negative. -/
  firstNegative : coefficient 0 < 0
  /-- The original highest coefficient is strictly positive. -/
  lastPositive : 0 < coefficient (Fin.last degree)

namespace SignSeparated

/-- Evaluate the same original grouped coefficients in the homogeneous Bernstein basis. -/
public def bernsteinValue (coefficient : Fin (degree + 1) → Rational) (time : Rational) : Rational :=
  sumFin fun index => coefficient index * time ^ index.val * (1 - time) ^ (degree - index.val)

/-- The homogeneous reading is the exact same original ordered grouped coefficient fold. -/
public theorem bernsteinValue_eq (coefficient : Fin (degree + 1) → Rational) (time : Rational) :
    bernsteinValue coefficient time =
      sumFin (fun index => coefficient index * time ^ index.val * (1 - time) ^ (degree - index.val)) :=
  (rfl)

/-- The unnormalized sum of the same original coefficients in the positive clock-ratio coordinate. -/
public def powerValue (coefficient : Fin (degree + 1) → Rational) (ratio : Rational) : Rational :=
  sumFin fun index => coefficient index * ratio ^ index.val

/-- Read the exact coefficient sum divided by the positive pivot power. -/
public def normalized (coefficient : Fin (degree + 1) → Rational) (pivot : Fin (degree + 1))
    (ratio : Rational) : Rational :=
  powerValue coefficient ratio / ratio ^ pivot.val

/-- The original affine clock ratio uses the same positive and negative Bernstein weights. -/
public def clockRatio (time : Rational) : Rational := time / (1 - time)

/-- The ratio reads the two original affine face weights. -/
public theorem clockRatio_eq (time : Rational) : clockRatio time = time / (1 - time) := (rfl)

/-- The clock ratio is positive on the open unit interval. -/
public theorem clockRatio_pos {time : Rational} (positive : 0 < time) (beforeOne : time < 1) :
    0 < clockRatio time :=
  Field.div_pos_direct positive (Arithmetic.sub_pos_direct beforeOne)

/-- The original homogeneous value is the same grouped polynomial in the ratio times its original factor. -/
public theorem bernsteinValue_eq_powerValue (coefficient : Fin (degree + 1) → Rational)
    (time : Rational) (beforeOne : time < 1) :
    bernsteinValue coefficient time = powerValue coefficient (clockRatio time) * (1 - time) ^ degree := by
  let base := 1 - time
  let ratio := clockRatio time
  have original : ratio * base = time :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct beforeOne).ne'
  rw [bernsteinValue, powerValue, ← sumFin_mul_right]
  apply sumFin_congr
  intro index
  have split : base ^ degree = base ^ index.val * base ^ (degree - index.val) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ index.isLt)]
  have converted : ratio ^ index.val * base ^ index.val = time ^ index.val :=
    (Fraction.Field.mul_pow_direct ratio base index.val).symm.trans (congrArg (fun value => value ^ index.val) original)
  let remaining := base ^ (degree - index.val)
  change coefficient index * time ^ index.val * remaining = coefficient index * ratio ^ index.val * base ^ degree
  calc
    _ = coefficient index * (ratio ^ index.val * base ^ index.val) * remaining :=
      congrArg (fun value => coefficient index * value * remaining) converted.symm
    _ = coefficient index * ratio ^ index.val * base ^ index.val * remaining :=
      congrArg (fun value => value * remaining) (mul_assoc _ _ _).symm
    _ = coefficient index * ratio ^ index.val * (base ^ index.val * remaining) := mul_assoc _ _ _
    _ = _ := congrArg (fun value => coefficient index * ratio ^ index.val * value) split.symm

/-- The original Bernstein value is the normalized ratio reading times a positive scalar.

The equality preserves the sign and zero of the original value at the
exact same parameter. No assumptions on the original derivative enter it.
-/
public theorem bernsteinValue_eq_normalized (coefficient : Fin (degree + 1) → Rational)
    (pivot : Fin (degree + 1)) (time : Rational) (positive : 0 < time) (beforeOne : time < 1) :
    bernsteinValue coefficient time =
      normalized coefficient pivot (clockRatio time) * (clockRatio time ^ pivot.val * (1 - time) ^ degree) := by
  have powerPositive := Arithmetic.pow_pos_direct (clockRatio_pos positive beforeOne) pivot.val
  have original : normalized coefficient pivot (clockRatio time) * clockRatio time ^ pivot.val =
      powerValue coefficient (clockRatio time) :=
    Fraction.Field.div_mul_cancel_of_ne _ _ powerPositive.ne'
  rw [bernsteinValue_eq_powerValue coefficient time beforeOne, ← original, mul_assoc]

/-- A normalized summand uses a reciprocal power before the pivot and a power after it. -/
private def term (coefficient : Rational) (pivot index : Nat) (ratio : Rational) : Rational :=
  if index < pivot then coefficient / ratio ^ (pivot - index)
  else coefficient * ratio ^ (index - pivot)

/-- Multiplying a normalized term by its nonzero pivot power restores the original monomial. -/
private theorem term_restore (coefficient : Rational) (pivot index : Nat) {ratio : Rational} (positive : 0 < ratio) :
    term coefficient pivot index ratio * ratio ^ pivot = coefficient * ratio ^ index := by
  by_cases earlier : index < pivot
  · unfold term
    rw [ite_eq_left earlier]
    have power : ratio ^ pivot = ratio ^ (pivot - index) * ratio ^ index := by
      rw [← pow_add, Nat.sub_add_cancel earlier.le]
    rw [power, ← mul_assoc, Fraction.Field.div_mul_cancel_of_ne _ _
      (Arithmetic.pow_pos_direct positive _).ne']
  · unfold term
    rw [ite_eq_right earlier, mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.le_of_not_gt earlier)]

/-- The normalized reading sums the exact normalized original terms in their original order. -/
private theorem normalized_terms (coefficient : Fin (degree + 1) → Rational) (pivot : Fin (degree + 1))
    {ratio : Rational} (positive : 0 < ratio) :
    normalized coefficient pivot ratio =
      sumFin fun index => term (coefficient index) pivot.val index.val ratio := by
  have powerPositive := Arithmetic.pow_pos_direct positive pivot.val
  apply Fraction.Field.mul_right_cancel_of_ne powerPositive.ne'
  rw [show normalized coefficient pivot ratio * ratio ^ pivot.val = powerValue coefficient ratio
       from Fraction.Field.div_mul_cancel_of_ne _ _ powerPositive.ne', ← sumFin_mul_right, powerValue]
  exact sumFin_congr fun index => (term_restore (coefficient index) pivot.val index.val positive).symm

/-- True separated coefficients make each original normalized summand nondecreasing. -/
private theorem term_nondecreasing {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}
    (signs : SignSeparated coefficient pivot) (index : Fin (degree + 1)) {left right : Rational}
    (positive : 0 < left) (ordered : left ≤ right) :
    term (coefficient index) pivot.val index.val left ≤ term (coefficient index) pivot.val index.val right := by
  by_cases earlier : index.val < pivot.val
  · unfold term
    rw [ite_eq_left earlier, ite_eq_left earlier, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct]
    have monotone := Arithmetic.pow_le_pow_direct positive.le ordered (pivot.val - index.val)
    have inverses := Field.inv_le_inv_of_pos_direct (Arithmetic.pow_pos_direct positive _) monotone
    exact Arithmetic.mul_le_mul_of_nonpositive_left inverses (signs.before index earlier)
  · unfold term
    rw [ite_eq_right earlier, ite_eq_right earlier]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt earlier) with equal | later
    · rw [← equal, Nat.sub_self, pow_zero, pow_zero]
    · exact Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.pow_le_pow_direct positive.le ordered (index.val - pivot.val)) (signs.after index later)

/-- One positive power factor supplies a rational lower bound for the secant of a successor power. -/
private theorem power_secant (left right : Rational) (nonnegative : 0 ≤ left) (ordered : left ≤ right)
    (index : Nat) :
    (right - left) * left ^ index ≤ right ^ (index + 1) - left ^ (index + 1) := by
  have remainder := Arithmetic.mul_nonneg_direct (nonnegative.trans ordered)
    (Arithmetic.sub_nonneg_direct (Arithmetic.pow_le_pow_direct nonnegative ordered index))
  calc
    _ = (right - left) * left ^ index + 0 := by ring1
    _ ≤ (right - left) * left ^ index + right * (right ^ index - left ^ index) :=
      Arithmetic.add_le_add_direct le_rfl remainder
    _ = _ := by rw [pow_succ, pow_succ]; ring1

/-- Compute a rational lower secant floor from an original strict coefficient and the retained ratio interval.

A positive last term pays the floor below the final pivot. At the final
pivot, the strictly negative first term pays it through its reciprocal power.
-/
public def secantFloor (coefficient : Fin (degree + 1) → Rational) (pivot : Fin (degree + 1))
    (window : Bounds) : Rational :=
  if pivot.val < degree then coefficient (Fin.last degree) * window.lower ^ (degree - pivot.val - 1)
  else (-coefficient 0) * window.lower ^ (pivot.val - 1) / (window.upper ^ pivot.val * window.upper ^ pivot.val)

/-- A common endpoint clearance gives a secant floor independent of the intermediate coefficients. -/
public def clearanceFloor (clearance : Rational) (pivot : Fin (degree + 1)) (window : Bounds) : Rational :=
  if pivot.val < degree then clearance * window.lower ^ (degree - pivot.val - 1)
  else clearance * window.lower ^ (pivot.val - 1) / (window.upper ^ pivot.val * window.upper ^ pivot.val)

/-- The endpoint clearance pays a strictly positive floor on a positive ratio window. -/
public theorem clearanceFloor_pos {clearance : Rational} (positive : 0 < clearance)
    (pivot : Fin (degree + 1)) (window : Bounds) (lower : 0 < window.lower) :
    0 < clearanceFloor clearance pivot window := by
  unfold clearanceFloor
  split
  · exact Arithmetic.mul_pos_direct positive (Arithmetic.pow_pos_direct lower _)
  · have upper := Arithmetic.pow_pos_direct (lower.trans_le window.valid) pivot.val
    exact Field.div_pos_direct (Arithmetic.mul_pos_direct positive (Arithmetic.pow_pos_direct lower _))
      (Arithmetic.mul_pos_direct upper upper)

/-- A common clearance of the extreme coefficients bounds the actual normalized secant floor. -/
public theorem clearanceFloor_le {clearance : Rational} {coefficient : Fin (degree + 1) → Rational}
    (pivot : Fin (degree + 1)) (window : Bounds) (lower : 0 < window.lower)
    (first : clearance ≤ -coefficient 0) (last : clearance ≤ coefficient (Fin.last degree)) :
    clearanceFloor clearance pivot window ≤ secantFloor coefficient pivot window := by
  unfold clearanceFloor secantFloor
  by_cases earlier : pivot.val < degree
  · rw [ite_eq_left earlier, ite_eq_left earlier]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct last (Arithmetic.pow_pos_direct lower _).le
  · rw [ite_eq_right earlier, ite_eq_right earlier]
    have upper := Arithmetic.pow_pos_direct (lower.trans_le window.valid) pivot.val
    exact Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_right_direct first (Arithmetic.pow_pos_direct lower _).le)
      (Arithmetic.mul_pos_direct upper upper)

/-- The actual finite secant floor is strictly positive on a positive ratio interval. -/
public theorem secantFloor_positive {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}
    (signs : SignSeparated coefficient pivot) (window : Bounds) (positive : 0 < window.lower) :
    0 < secantFloor coefficient pivot window := by
  unfold secantFloor
  split
  · exact Arithmetic.mul_pos_direct signs.lastPositive (Arithmetic.pow_pos_direct positive _)
  · have negative : 0 < -coefficient 0 := by
      have original := Arithmetic.neg_lt_neg_direct signs.firstNegative
      rw [neg_zero] at original
      exact original
    have upper := Arithmetic.pow_pos_direct (positive.trans_le window.valid) pivot.val
    exact Field.div_pos_direct (Arithmetic.mul_pos_direct negative (Arithmetic.pow_pos_direct positive _))
      (Arithmetic.mul_pos_direct upper upper)

/-- Strict endpoint coefficients force a nonzero degree. -/
private theorem degree_positive {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}
    (signs : SignSeparated coefficient pivot) : 0 < degree := by
  by_cases zero : degree = 0
  · have same : Fin.last degree = 0 := Fin.ext zero
    exact ((signs.lastPositive.trans_eq (congrArg coefficient same)).2 signs.firstNegative.le).elim
  · exact Nat.pos_of_ne_zero zero

/-- The positive last term pays its own normalized lower secant budget. -/
private theorem lastTerm_secant {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}
    (signs : SignSeparated coefficient pivot) (window : Bounds) (positive : 0 < window.lower)
    {left right : Rational} (leftInside : window.Contains left) (ordered : left ≤ right)
    (earlier : pivot.val < degree) :
    (right - left) * secantFloor coefficient pivot window ≤
      term (coefficient (Fin.last degree)) pivot.val degree right -
        term (coefficient (Fin.last degree)) pivot.val degree left := by
  let index := degree - pivot.val - 1
  have shift : index + 1 = degree - pivot.val :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.sub_pos_of_lt earlier))
  have lastEarlier : ¬degree < pivot.val := Nat.not_lt_of_le earlier.le
  rw [secantFloor, ite_eq_left earlier, term, term, ite_eq_right lastEarlier, ite_eq_right lastEarlier]
  let top := coefficient (Fin.last degree)
  have lowerPower := Arithmetic.pow_le_pow_direct positive.le leftInside.1 index
  have rise := (Arithmetic.mul_le_mul_of_nonneg_left_direct lowerPower
    (Arithmetic.sub_nonneg_direct ordered)).trans
      (power_secant left right (positive.le.trans leftInside.1) ordered index)
  rw [shift] at rise
  calc
    _ = top * ((right - left) * window.lower ^ index) := by ring1
    _ ≤ top * (right ^ (degree - pivot.val) - left ^ (degree - pivot.val)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct rise signs.lastPositive.le
    _ = _ := by ring1

/-- The negative first term pays a rational lower slope at the final transition index. -/
private theorem firstTerm_secant {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}
    (signs : SignSeparated coefficient pivot) (window : Bounds) (positive : 0 < window.lower)
    {left right : Rational} (leftInside : window.Contains left) (rightInside : window.Contains right)
    (ordered : left ≤ right) (atFinal : ¬pivot.val < degree) :
    (right - left) * secantFloor coefficient pivot window ≤
      term (coefficient 0) pivot.val 0 right - term (coefficient 0) pivot.val 0 left := by
  let degreeAt := pivot.val
  let index := degreeAt - 1
  have finalEq : degreeAt = degree :=
    Nat.le_antisymm (Nat.le_of_lt_succ pivot.isLt) (Nat.le_of_not_gt atFinal)
  have pivotPositive : 0 < degreeAt := signs.degree_positive.trans_eq finalEq.symm
  have shift : index + 1 = degreeAt := Nat.sub_add_cancel pivotPositive
  let first := coefficient 0
  let top := window.upper ^ degreeAt * window.upper ^ degreeAt
  let product := left ^ degreeAt * right ^ degreeAt
  have firstNonnegative : 0 ≤ -first := by
    have sign := Arithmetic.neg_le_neg_direct signs.firstNegative.le
    rw [neg_zero] at sign
    exact sign
  have leftPositive := positive.trans_le leftInside.1
  have rightPositive := leftPositive.trans_le ordered
  have leftPower := Arithmetic.pow_pos_direct leftPositive degreeAt
  have rightPower := Arithmetic.pow_pos_direct rightPositive degreeAt
  have productPositive : 0 < product := Arithmetic.mul_pos_direct leftPower rightPower
  have productLe : product ≤ top := Arithmetic.mul_le_mul_direct
    (Arithmetic.pow_le_pow_direct leftPositive.le leftInside.2 _)
    (Arithmetic.pow_le_pow_direct rightPositive.le rightInside.2 _) rightPower.le
    (Arithmetic.pow_pos_direct (positive.trans_le window.valid) _).le
  have rise := (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct positive.le leftInside.1 index) (Arithmetic.sub_nonneg_direct ordered)).trans
      (power_secant left right leftPositive.le ordered index)
  rw [shift] at rise
  have numeratorNonnegative : 0 ≤ (-first) * (right ^ degreeAt - left ^ degreeAt) :=
    Arithmetic.mul_nonneg_direct firstNonnegative
      (Arithmetic.sub_nonneg_direct (Arithmetic.pow_le_pow_direct leftPositive.le ordered _))
  rw [secantFloor, ite_eq_right atFinal, term, term, ite_eq_left pivotPositive, ite_eq_left pivotPositive]
  change (right - left) * ((-first) * window.lower ^ index / top) ≤
    first / right ^ degreeAt - first / left ^ degreeAt
  calc
    _ = ((-first) * ((right - left) * window.lower ^ index)) / top := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ ≤ ((-first) * (right ^ degreeAt - left ^ degreeAt)) / top :=
      Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct rise firstNonnegative)
        (productPositive.trans_le productLe)
    _ ≤ ((-first) * (right ^ degreeAt - left ^ degreeAt)) / product :=
      Field.div_le_div_of_nonneg_left_direct numeratorNonnegative productPositive productLe
    _ = _ := by
      rw [Fraction.Field.div_sub_div_direct _ _ _ _ rightPower.ne' leftPower.ne']
      have same : right ^ degreeAt * left ^ degreeAt = product := Fraction.Field.mul_comm _ _
      rw [same]
      apply congrArg (fun reading => reading / product)
      ring1

/-- The normalized original grouped sum has the computed positive secant floor on the retained ratio window. -/
public theorem secantFloor_le {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}
    (signs : SignSeparated coefficient pivot) (window : Bounds) (positive : 0 < window.lower)
    {left right : Rational} (leftInside : window.Contains left) (rightInside : window.Contains right)
    (ordered : left ≤ right) :
    (right - left) * secantFloor coefficient pivot window ≤
      normalized coefficient pivot right - normalized coefficient pivot left := by
  have leftPositive := positive.trans_le leftInside.1
  have rightPositive := leftPositive.trans_le ordered
  let difference := fun index : Fin (degree + 1) =>
    term (coefficient index) pivot.val index.val right - term (coefficient index) pivot.val index.val left
  have nonnegative (index : Fin (degree + 1)) : 0 ≤ difference index :=
    Arithmetic.sub_nonneg_direct (signs.term_nondecreasing index leftPositive ordered)
  rw [normalized_terms coefficient pivot rightPositive, normalized_terms coefficient pivot leftPositive,
    ← sumFin_sub]
  change _ ≤ sumFin difference
  by_cases earlier : pivot.val < degree
  · exact (signs.lastTerm_secant window positive leftInside ordered earlier).trans
      (entry_le_sum difference nonnegative (Fin.last degree))
  · exact (signs.firstTerm_secant window positive leftInside rightInside ordered earlier).trans
      (entry_le_sum difference nonnegative 0)

/-- The normalized polynomial is strictly increasing on positive rational ratios. -/
public theorem normalized_lt {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}
    (signs : SignSeparated coefficient pivot) {left right : Rational} (positive : 0 < left) (ordered : left < right) :
    normalized coefficient pivot left < normalized coefficient pivot right := by
  let window : Bounds := ⟨left, right, ordered.le⟩
  have lower := signs.secantFloor_le window positive ⟨le_rfl, ordered.le⟩ ⟨ordered.le, le_rfl⟩ ordered.le
  have strictly := Arithmetic.mul_pos_direct (Arithmetic.sub_pos_direct ordered)
    (signs.secantFloor_positive window positive)
  exact Arithmetic.lt_of_sub_pos_direct (strictly.trans_le lower)

end SignSeparated

end Purelib.Approximation.Rational.Bernstein
