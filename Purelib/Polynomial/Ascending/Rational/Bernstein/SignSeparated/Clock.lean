module

public import Purelib.Polynomial.Ascending.Rational.Bernstein.SignSeparated
public import Purelib.Data.Rat.Interval.Bisection.Bracket
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Original affine clocks and brackets for sign-separated Bernstein values -/

namespace Purelib.Polynomial.Ascending.Rational.Bernstein.SignSeparated

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_ite_eq)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Data.Rat.Bounds.Abs (abs_mul_direct abs_of_nonnegative)

variable {degree : Nat}
variable {coefficient : Fin (degree + 1) → Rational} {pivot : Fin (degree + 1)}

/-- The exact normalized evaluator indexed by the original affine fiber clock. -/
public def normalizedClock (coefficient : Fin (degree + 1) → Rational) (pivot : Fin (degree + 1))
    (time : Rational) : Rational :=
  normalized coefficient pivot (clockRatio time)

/-- The original homogeneous scale cleared by the normalized clock evaluation. -/
public def clockScale (pivot : Fin (degree + 1)) (time : Rational) : Rational :=
  clockRatio time ^ pivot.val * (1 - time) ^ degree

/-- The positive clock scale is a product of the two original affine clock factors. -/
public theorem clockScale_eq_power (pivot : Fin (degree + 1)) {time : Rational} (beforeOne : time < 1) :
    clockScale pivot time = time ^ pivot.val * (1 - time) ^ (degree - pivot.val) := by
  let remaining := 1 - time
  have total : remaining ^ degree = remaining ^ pivot.val * remaining ^ (degree - pivot.val) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ pivot.isLt)]
  have scaled : clockRatio time * remaining = time := by
    rw [clockRatio_eq]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.sub_pos_direct beforeOne).ne'
  unfold clockScale
  change clockRatio time ^ pivot.val * remaining ^ degree = _
  rw [total, ← mul_assoc, ← Fraction.Field.mul_pow_direct, scaled]

/-- The homogeneous scale does not change a sign in the open original clock interval. -/
public theorem clockScale_pos {time : Rational} (positive : 0 < time) (beforeOne : time < 1) :
    0 < clockScale pivot time :=
  Arithmetic.mul_pos_direct (Arithmetic.pow_pos_direct (clockRatio_pos positive beforeOne) _)
    (Arithmetic.pow_pos_direct (Arithmetic.sub_pos_direct beforeOne) _)

/-- Recover the exact original homogeneous value by multiplying the normalized clock reading by its positive scale. -/
public theorem bernsteinValue_eq_clock (coefficient : Fin (degree + 1) → Rational) (pivot : Fin (degree + 1))
    {time : Rational} (positive : 0 < time) (beforeOne : time < 1) :
    bernsteinValue coefficient time = normalizedClock coefficient pivot time * clockScale pivot time :=
  bernsteinValue_eq_normalized coefficient pivot time positive beforeOne

/-- The normalized clock value is the exact scaled reading of the same original homogeneous value. -/
public theorem normalizedClock_eq_div (coefficient : Fin (degree + 1) → Rational) (pivot : Fin (degree + 1))
    {time : Rational} (positive : 0 < time) (beforeOne : time < 1) :
    normalizedClock coefficient pivot time = bernsteinValue coefficient time / clockScale pivot time := by
  have scale := clockScale_pos (pivot := pivot) positive beforeOne
  apply Fraction.Field.mul_right_cancel_of_ne scale.ne'
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ scale.ne']
  exact (bernsteinValue_eq_clock coefficient pivot positive beforeOne).symm

/-- The difference of two original ratios has the exact affine clock displacement in its numerator. -/
private theorem clockRatio_sub {left right : Rational} (leftIn : left < 1) (rightIn : right < 1) :
    clockRatio right - clockRatio left = (right - left) / ((1 - right) * (1 - left)) := by
  have leftPositive := Arithmetic.sub_pos_direct leftIn
  have rightPositive := Arithmetic.sub_pos_direct rightIn
  rw [clockRatio_eq, clockRatio_eq]
  rw [Fraction.Field.div_sub_div_direct _ _ _ _ rightPositive.ne' leftPositive.ne']
  exact congrArg (fun numerator => numerator / ((1 - right) * (1 - left))) (by ring1)

/-- The ratio separation pays the original affine clock separation on the nonnegative interval. -/
public theorem clockGap_le_ratioGap {left right : Rational}
    (nonnegative : 0 ≤ left) (ordered : left ≤ right) (beforeOne : right < 1) :
    right - left ≤ clockRatio right - clockRatio left := by
  have leftPositive := Arithmetic.sub_pos_direct (ordered.trans_lt beforeOne)
  have rightPositive := Arithmetic.sub_pos_direct beforeOne
  have leftUnit : 1 - left ≤ 1 := by
    have paid := Arithmetic.sub_le_sub_left_direct nonnegative (1 : Rational)
    rw [show (1 : Rational) - 0 = 1 by ring1] at paid
    exact paid
  have rightUnit : 1 - right ≤ 1 := by
    have paid := Arithmetic.sub_le_sub_left_direct (nonnegative.trans ordered) (1 : Rational)
    rw [show (1 : Rational) - 0 = 1 by ring1] at paid
    exact paid
  have product := Arithmetic.mul_le_mul_direct rightUnit leftUnit leftPositive.le
    (zero_le_one : (0 : Rational) ≤ 1)
  rw [one_mul] at product
  rw [clockRatio_sub (ordered.trans_lt beforeOne) beforeOne]
  apply (Field.le_div_iff_pos (Arithmetic.mul_pos_direct rightPositive leftPositive)).mpr
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct product (Arithmetic.sub_nonneg_direct ordered)).trans_eq (by ring1)

/-- The ratio map preserves the order of nonnegative clocks below one. -/
private theorem clockRatio_le {left right : Rational}
    (nonnegative : 0 ≤ left) (ordered : left ≤ right) (beforeOne : right < 1) :
    clockRatio left ≤ clockRatio right :=
  Arithmetic.le_of_sub_nonneg_direct ((Arithmetic.sub_nonneg_direct ordered).trans
    (clockGap_le_ratioGap nonnegative ordered beforeOne))

/-- Transport the same original affine endpoints to a positive ratio window. -/
public def ratioWindow (window : Bounds) (positive : 0 < window.lower) (beforeOne : window.upper < 1) : Bounds :=
  ⟨clockRatio window.lower, clockRatio window.upper, clockRatio_le positive.le window.valid beforeOne⟩

/-- The retained ratio window has positive lower endpoint. -/
public theorem ratioWindow_lower_pos (window : Bounds) (positive : 0 < window.lower)
    (beforeOne : window.upper < 1) : 0 < (ratioWindow window positive beforeOne).lower :=
  clockRatio_pos positive (window.valid.trans_lt beforeOne)

/-- Each exact original affine clock reads into the transported ratio interval. -/
private theorem ratioWindow_contains {window : Bounds} (positive : 0 < window.lower) (beforeOne : window.upper < 1)
    {time : Rational} (inside : window.Contains time) :
    (ratioWindow window positive beforeOne).Contains (clockRatio time) :=
  ⟨clockRatio_le positive.le inside.1 (inside.2.trans_lt beforeOne),
    clockRatio_le (positive.le.trans inside.1) inside.2 beforeOne⟩

/-- The same retained positive ratio floor also pays separation in the original affine clock. -/
public theorem affineSecantFloor_le (signs : SignSeparated coefficient pivot) (window : Bounds)
    (positive : 0 < window.lower) (beforeOne : window.upper < 1) {left right : Rational}
    (leftIn : window.Contains left) (rightIn : window.Contains right) (ordered : left ≤ right) :
    (right - left) * secantFloor coefficient pivot (ratioWindow window positive beforeOne) ≤
      normalizedClock coefficient pivot right - normalizedClock coefficient pivot left := by
  let ratios := ratioWindow window positive beforeOne
  have ratioPositive : 0 < ratios.lower := clockRatio_pos positive (window.valid.trans_lt beforeOne)
  have bound := signs.secantFloor_le ratios ratioPositive
    (ratioWindow_contains positive beforeOne leftIn) (ratioWindow_contains positive beforeOne rightIn)
    (clockRatio_le (positive.le.trans leftIn.1) ordered (rightIn.2.trans_lt beforeOne))
  have gain := clockGap_le_ratioGap (positive.le.trans leftIn.1) ordered (rightIn.2.trans_lt beforeOne)
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct gain (signs.secantFloor_positive ratios ratioPositive).le)
    |>.trans bound

/-- The finite affine-clock secant allowance is strictly positive throughout the positive clipped window. -/
public theorem affineSecantFloor_positive (signs : SignSeparated coefficient pivot) (window : Bounds)
    (positive : 0 < window.lower) (beforeOne : window.upper < 1) :
    0 < secantFloor coefficient pivot (ratioWindow window positive beforeOne) :=
  signs.secantFloor_positive _ (clockRatio_pos positive (window.valid.trans_lt beforeOne))

/-- The normalized clock evaluator is strictly increasing in the original open unit interval. -/
public theorem normalizedClock_lt (signs : SignSeparated coefficient pivot) {left right : Rational}
    (positive : 0 < left) (ordered : left < right) (beforeOne : right < 1) :
    normalizedClock coefficient pivot left < normalizedClock coefficient pivot right := by
  have rise := (Arithmetic.sub_pos_direct ordered).trans_le (clockGap_le_ratioGap positive.le ordered.le beforeOne)
  exact signs.normalized_lt (clockRatio_pos positive (ordered.trans beforeOne))
    (Arithmetic.lt_of_sub_pos_direct rise)

/-- A nonpositive original value gives a nonpositive normalized clock reading. -/
private theorem normalizedClock_nonpositive {time : Rational} (positive : 0 < time) (beforeOne : time < 1)
    (nonpositive : bernsteinValue coefficient time ≤ 0) :
    normalizedClock coefficient pivot time ≤ 0 := by
  rw [normalizedClock_eq_div coefficient pivot positive beforeOne]
  exact (Field.divide_mono nonpositive (clockScale_pos (pivot := pivot) positive beforeOne)).trans_eq
    (Fraction.Field.zero_div_direct _)

/-- A nonnegative original value gives a nonnegative normalized clock reading. -/
private theorem normalizedClock_nonnegative {time : Rational} (positive : 0 < time) (beforeOne : time < 1)
    (nonnegative : 0 ≤ bernsteinValue coefficient time) :
    0 ≤ normalizedClock coefficient pivot time := by
  rw [normalizedClock_eq_div coefficient pivot positive beforeOne]
  exact Field.div_nonneg_direct nonnegative (clockScale_pos (pivot := pivot) positive beforeOne).le

/-- The normalized clock vanishes exactly at the original homogeneous zeros of the same fiber. -/
public theorem normalizedClock_eq_zero_iff {time : Rational} (positive : 0 < time) (beforeOne : time < 1) :
    normalizedClock coefficient pivot time = 0 ↔ bernsteinValue coefficient time = 0 := by
  constructor
  · intro zero
    rw [bernsteinValue_eq_clock coefficient pivot positive beforeOne, zero, zero_mul]
  · intro zero
    rw [normalizedClock_eq_div coefficient pivot positive beforeOne, zero, Fraction.Field.div_eq_mul_inv_direct,
      zero_mul]

/-- The raw Bernstein value at zero is the original first coefficient. -/
public theorem bernsteinValue_zero (coefficient : Fin (degree + 1) → Rational) :
    bernsteinValue coefficient 0 = coefficient 0 := by
  rw [bernsteinValue_eq]
  calc
    _ = _ := sumFin_congr (right := fun index => if index = 0 then coefficient index else 0) fun index => by
      by_cases first : index = 0
      · subst index
        rw [ite_eq_left rfl]
        change coefficient 0 * (0 : Rational) ^ 0 * (1 - 0) ^ (degree - 0) = coefficient 0
        rw [pow_zero, show (1 : Rational) - 0 = 1 by ring1, one_pow, mul_one, mul_one]
      · rw [ite_eq_right first, zero_pow (fun zero => first (Fin.ext zero)), mul_zero, zero_mul]
    _ = _ := sumFin_ite_eq 0 coefficient

/-- The raw Bernstein value at one is the original last coefficient. -/
public theorem bernsteinValue_one (coefficient : Fin (degree + 1) → Rational) :
    bernsteinValue coefficient 1 = coefficient (Fin.last degree) := by
  rw [bernsteinValue_eq]
  calc
    _ = _ := sumFin_congr (right := fun index => if index = Fin.last degree then coefficient index else 0)
      fun index => by
        by_cases last : index = Fin.last degree
        · subst index
          rw [ite_eq_left rfl]
          change coefficient (Fin.last degree) * (1 : Rational) ^ degree * (1 - 1) ^ (degree - degree) = _
          rw [one_pow, Nat.sub_self, pow_zero, mul_one, mul_one]
        · have earlier := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ index.isLt) (fun equal => last (Fin.ext equal))
          have exponent := Nat.ne_of_gt (Nat.sub_pos_of_lt earlier)
          rw [ite_eq_right last, sub_self, zero_pow exponent, mul_zero]
    _ = _ := sumFin_ite_eq (Fin.last degree) coefficient

/-- Two original homogeneous zeros on a closed fiber clock have the same exact clock. -/
public theorem bernsteinZero_unique (signs : SignSeparated coefficient pivot) {left right : Rational}
    (leftNonneg : 0 ≤ left) (leftLeOne : left ≤ 1) (rightNonneg : 0 ≤ right) (rightLeOne : right ≤ 1)
    (leftZero : bernsteinValue coefficient left = 0) (rightZero : bernsteinValue coefficient right = 0) :
    left = right := by
  have openInterval {time : Rational} (nonneg : 0 ≤ time) (leOne : time ≤ 1)
      (zero : bernsteinValue coefficient time = 0) : 0 < time ∧ time < 1 := by
    constructor
    · refine ⟨nonneg, fun reversed => ?_⟩
      have eq := Basic.le_antisymm _ _ reversed nonneg
      rw [eq, bernsteinValue_zero] at zero
      exact signs.firstNegative.2 (zero ▸ Basic.le_refl 0)
    · refine ⟨leOne, fun reversed => ?_⟩
      have eq := Basic.le_antisymm _ _ leOne reversed
      rw [eq, bernsteinValue_one] at zero
      exact signs.lastPositive.2 (zero ▸ Basic.le_refl 0)
  have ⟨leftPositive, leftBefore⟩ := openInterval leftNonneg leftLeOne leftZero
  have ⟨rightPositive, rightBefore⟩ := openInterval rightNonneg rightLeOne rightZero
  have leftRead := (normalizedClock_eq_zero_iff (pivot := pivot) leftPositive leftBefore).mpr leftZero
  have rightRead := (normalizedClock_eq_zero_iff (pivot := pivot) rightPositive rightBefore).mpr rightZero
  rcases lt_trichotomy left right with earlier | equal | later
  · have rise := signs.normalizedClock_lt leftPositive earlier rightBefore
    rw [leftRead, rightRead] at rise
    exact (rise.2 rise.1).elim
  · exact equal
  · have rise := signs.normalizedClock_lt rightPositive later leftBefore
    rw [leftRead, rightRead] at rise
    exact (rise.2 rise.1).elim

/-- Initialize the original full affine bracket with its two retained original endpoint coefficients. -/
public def originalBracket (signs : SignSeparated coefficient pivot) : Bracket (bernsteinValue coefficient) 0 :=
  Bracket.ofValues ⟨0, 1, zero_le_one⟩ (coefficient 0) (coefficient (Fin.last degree))
    (bernsteinValue_zero coefficient).symm (bernsteinValue_one coefficient).symm
    signs.firstNegative.le signs.lastPositive.le

/-- Any retained original bracket in the full unit interval covers each interior original zero.

The bracket keeps its original homogeneous endpoint values and bisection
tails even when an endpoint remains on a face. The normalized comparison
uses only times in the open interval once an endpoint could exclude the zero.
-/
public theorem originalBracket_contains_zero (signs : SignSeparated coefficient pivot)
    (saved : Bracket (bernsteinValue coefficient) 0)
    (lowerUnit : 0 ≤ saved.interval.lower) (upperUnit : saved.interval.upper ≤ 1)
    {time : Rational} (timeNonneg : 0 ≤ time) (timeLeOne : time ≤ 1)
    (zero : bernsteinValue coefficient time = 0) : saved.interval.Contains time := by
  have timePositive : 0 < time := by
    refine ⟨timeNonneg, fun reversed => ?_⟩
    have eq := Basic.le_antisymm _ _ reversed timeNonneg
    rw [eq, bernsteinValue_zero] at zero
    exact signs.firstNegative.2 (zero ▸ Basic.le_refl 0)
  have timeBefore : time < 1 := by
    refine ⟨timeLeOne, fun reversed => ?_⟩
    have eq := Basic.le_antisymm _ _ timeLeOne reversed
    rw [eq, bernsteinValue_one] at zero
    exact signs.lastPositive.2 (zero ▸ Basic.le_refl 0)
  have lowerBefore : saved.interval.lower < 1 := by
    refine ⟨saved.interval.valid.trans upperUnit, ?_⟩
    intro tooHigh
    have same := Basic.le_antisymm _ _ (saved.interval.valid.trans upperUnit) tooHigh
    have sign := saved.lower_eq ▸ saved.below
    rw [same, bernsteinValue_one] at sign
    exact signs.lastPositive.2 sign
  have upperPositive : 0 < saved.interval.upper := by
    refine ⟨lowerUnit.trans saved.interval.valid, ?_⟩
    intro tooLow
    have same := Basic.le_antisymm _ _ tooLow (lowerUnit.trans saved.interval.valid)
    have sign := saved.upper_eq ▸ saved.above
    rw [same, bernsteinValue_zero] at sign
    exact signs.firstNegative.2 sign
  have zeroRead := (normalizedClock_eq_zero_iff (pivot := pivot) timePositive timeBefore).mpr zero
  constructor
  · apply Arithmetic.le_of_not_gt_direct
    intro earlier
    have lower := normalizedClock_nonpositive (pivot := pivot) (timePositive.trans earlier) lowerBefore
      (saved.lower_eq ▸ saved.below)
    have rise := signs.normalizedClock_lt timePositive earlier lowerBefore
    rw [zeroRead] at rise
    exact rise.2 lower
  · apply Arithmetic.le_of_not_gt_direct
    intro later
    have upper := normalizedClock_nonnegative (pivot := pivot) upperPositive (later.trans timeBefore)
      (saved.upper_eq ▸ saved.above)
    have rise := signs.normalizedClock_lt upperPositive later timeBefore
    rw [zeroRead] at rise
    exact rise.2 upper

/-- The two original endpoint factors supply a uniform positive lower scale on the clipped interval. -/
public def clockScaleFloor (pivot : Fin (degree + 1)) (window : Bounds) : Rational :=
  clockRatio window.lower ^ pivot.val * (1 - window.upper) ^ degree

/-- The positive lower scale is obtained directly from the two original clipping endpoints. -/
public theorem clockScaleFloor_pos (pivot : Fin (degree + 1)) (window : Bounds)
    (positive : 0 < window.lower) (beforeOne : window.upper < 1) : 0 < clockScaleFloor pivot window :=
  Arithmetic.mul_pos_direct
    (Arithmetic.pow_pos_direct (clockRatio_pos positive (window.valid.trans_lt beforeOne)) _)
    (Arithmetic.pow_pos_direct (Arithmetic.sub_pos_direct beforeOne) _)

/-- The actual clock scale dominates the retained floor at every original input of the clipped window. -/
public theorem clockScaleFloor_le (pivot : Fin (degree + 1)) (window : Bounds)
    (positive : 0 < window.lower) (beforeOne : window.upper < 1) {time : Rational}
    (inside : window.Contains time) : clockScaleFloor pivot window ≤ clockScale pivot time := by
  have low := clockRatio_pos positive (window.valid.trans_lt beforeOne)
  have ratioBound := clockRatio_le positive.le inside.1 (inside.2.trans_lt beforeOne)
  have remaining := Arithmetic.sub_le_sub_left_direct inside.2 1
  exact Arithmetic.mul_le_mul_direct
    (Arithmetic.pow_le_pow_direct low.le ratioBound _) (Arithmetic.pow_le_pow_direct
      (Arithmetic.sub_pos_direct beforeOne).le remaining _) (Arithmetic.pow_pos_direct
      (Arithmetic.sub_pos_direct beforeOne) _).le (Arithmetic.pow_pos_direct (low.trans_le ratioBound) _).le

/-- An original residual gives a certified normalized residual on the same original clipped window. -/
public theorem normalizedClock_abs_le_of_residual (pivot : Fin (degree + 1)) (window : Bounds)
    (positive : 0 < window.lower) (beforeOne : window.upper < 1) {time residual : Rational}
    (inside : window.Contains time) (small : Fraction.abs (bernsteinValue coefficient time) ≤ residual) :
    Fraction.abs (normalizedClock coefficient pivot time) ≤ residual / clockScaleFloor pivot window := by
  have timePositive := positive.trans_le inside.1
  have timeBefore := inside.2.trans_lt beforeOne
  have scale := clockScale_pos (pivot := pivot) timePositive timeBefore
  have nonnegative := (Arithmetic.abs_nonneg_direct _).trans small
  rw [normalizedClock_eq_div coefficient pivot timePositive timeBefore, Fraction.Field.div_eq_mul_inv_direct,
    abs_mul_direct, abs_of_nonnegative (Field.inv_pos_direct scale).le, ← Fraction.Field.div_eq_mul_inv_direct]
  exact (Field.divide_mono small scale).trans
    (Field.div_le_div_of_nonneg_left_direct nonnegative (clockScaleFloor_pos pivot window positive beforeOne)
      (clockScaleFloor_le pivot window positive beforeOne inside))

/-- An actual small original residual lies close to the same retained original bracket.

The original bracket may be any retained child contained in the supplied
positive clipped window. The original residual is divided by the uniform
normalization scale and then by the proved normalized clock slope.
-/
public theorem originalBracket_contains_of_residual (signs : SignSeparated coefficient pivot)
    (window : Bounds) (positive : 0 < window.lower) (beforeOne : window.upper < 1)
    (saved : Bracket (bernsteinValue coefficient) 0) (nested : saved.interval.Refines window)
    {time residual : Rational} (inside : window.Contains time)
    (small : Fraction.abs (bernsteinValue coefficient time) ≤ residual) :
    let pad := (residual / clockScaleFloor pivot window) / secantFloor coefficient pivot
      (ratioWindow window positive beforeOne)
    saved.interval.lower - pad ≤ time ∧ time ≤ saved.interval.upper + pad := by
  let normalizedError := residual / clockScaleFloor pivot window
  let floor := secantFloor coefficient pivot (ratioWindow window positive beforeOne)
  let pad := normalizedError / floor
  have savedLower : window.Contains saved.interval.lower := ⟨nested.1, saved.interval.valid.trans nested.2⟩
  have savedUpper : window.Contains saved.interval.upper := ⟨nested.1.trans saved.interval.valid, nested.2⟩
  have lowerSign := normalizedClock_nonpositive (pivot := pivot)
    (positive.trans_le savedLower.1) (savedLower.2.trans_lt beforeOne) (saved.lower_eq ▸ saved.below)
  have upperSign := normalizedClock_nonnegative (pivot := pivot)
    (positive.trans_le savedUpper.1) (savedUpper.2.trans_lt beforeOne) (saved.upper_eq ▸ saved.above)
  have floorPositive := signs.affineSecantFloor_positive window positive beforeOne
  have errorPaid := normalizedClock_abs_le_of_residual pivot window positive beforeOne inside small
  have errorNonnegative := (Arithmetic.abs_nonneg_direct _).trans errorPaid
  have padNonnegative : 0 ≤ pad := Field.div_nonneg_direct errorNonnegative floorPositive.le
  have high := (Basic.le_max_left (normalizedClock coefficient pivot time) _).trans errorPaid
  have low := Arithmetic.neg_le_neg_direct
    ((Basic.le_max_right (normalizedClock coefficient pivot time) _).trans errorPaid)
  rw [show -(-normalizedClock coefficient pivot time) = normalizedClock coefficient pivot time by ring1] at low
  change saved.interval.lower - pad ≤ time ∧ time ≤ saved.interval.upper + pad
  constructor
  · by_cases after : saved.interval.lower ≤ time
    · exact ((Arithmetic.sub_le_sub_left_direct padNonnegative saved.interval.lower).trans_eq
        (by ring1)).trans after
    · have earlier := Arithmetic.lt_of_not_ge_direct after
      have paid := signs.affineSecantFloor_le window positive beforeOne inside savedLower earlier.le
      have upperError := (Arithmetic.sub_le_sub_direct lowerSign low).trans_eq
        (show 0 - -normalizedError = normalizedError by ring1)
      have distance : saved.interval.lower - time ≤ pad :=
        (Field.le_div_iff_pos floorPositive).mpr (paid.trans upperError)
      exact (Arithmetic.sub_le_sub_left_direct distance saved.interval.lower).trans_eq (by ring1)
  · by_cases before : time ≤ saved.interval.upper
    · exact before.trans ((show saved.interval.upper = saved.interval.upper + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct le_rfl padNonnegative))
    · have later := Arithmetic.lt_of_not_ge_direct before
      have paid := signs.affineSecantFloor_le window positive beforeOne savedUpper inside later.le
      have upperError := (Arithmetic.sub_le_sub_direct high upperSign).trans_eq
        (show normalizedError - 0 = normalizedError by ring1)
      have distance : time - saved.interval.upper ≤ pad :=
        (Field.le_div_iff_pos floorPositive).mpr (paid.trans upperError)
      exact (show time = saved.interval.upper + (time - saved.interval.upper) by ring1).trans_le
        (Arithmetic.add_le_add_direct le_rfl distance)

end Purelib.Polynomial.Ascending.Rational.Bernstein.SignSeparated
