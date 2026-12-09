module

public import Purelib.Data.Nat.Coprime.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Nat.Subtraction
import Purelib.Tactic.QuotientFreeOmega

/-! # Exact natural quotient thresholds at positive divisors -/

public section

namespace Purelib.Data.Nat.Division

/-- A strict quotient bound is exactly containment of the next divisor multiple.

The forward implication uses the quotient/remainder identity. The reverse
implication divides the displayed multiple by the same positive divisor. -/
theorem lt_div_iff_mul_succ_le (value divisor index : Nat) (positive : 0 < divisor) :
    index < value / divisor ↔ divisor * (index + 1) ≤ value := by
  constructor
  · intro below
    have nextBound : index + 1 ≤ value / divisor := by omega0
    have multiple := Nat.mul_le_mul_left divisor nextBound
    have reconstructed := mod_add_div value divisor
    have contained : divisor * (value / divisor) ≤ value := by omega0
    exact Nat.le_trans multiple contained
  · intro multiple
    have quotients := div_le_div_right multiple divisor
    rw [mul_div_cancel_left (index + 1) positive] at quotients
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self index) quotients

/-- A strict quotient bound after subtraction is the next multiple plus the subtrahend.

Positivity of the divisor rules out a next multiple of zero. Thus the forward
implication also proves that the natural subtraction did not truncate. -/
theorem lt_sub_div_iff_mul_succ_add_le (value subtrahend divisor index : Nat) (positive : 0 < divisor) :
    index < (value - subtrahend) / divisor ↔ divisor * (index + 1) + subtrahend ≤ value := by
  constructor
  · intro below
    have multiple := (lt_div_iff_mul_succ_le (value - subtrahend) divisor index positive).mp below
    have nextPositive : 0 < divisor * (index + 1) := Nat.mul_pos positive (Nat.zero_lt_succ index)
    rw [Nat.mul_succ] at multiple nextPositive ⊢
    omega0
  · intro multiple
    apply (lt_div_iff_mul_succ_le (value - subtrahend) divisor index positive).mpr
    rw [Nat.mul_succ] at multiple ⊢
    omega0

/-- Subtracting one from a dividend with nonzero remainder preserves its quotient.

The remainder supplies the one unit that is removed. The original
quotient and the strictly smaller remainder tail reconstruct the same
predecessor without another quotient selection.
-/
theorem sub_one_div_of_mod_ne_zero {value divisor : Nat}
    (positive : 0 < divisor) (remainderNonzero : value % divisor ≠ 0) :
    (value - 1) / divisor = value / divisor := by
  have remainderPositive := Nat.pos_of_ne_zero remainderNonzero
  have remainderBound := Nat.mod_lt value positive
  have original := mod_add_div value divisor
  have predecessor : value - 1 = divisor * (value / divisor) + (value % divisor - 1) := by omega0
  rewrite [predecessor, mul_add_div positive,
    div_eq_of_lt (show value % divisor - 1 < divisor by omega0)]
  exact Nat.add_zero _

/-- A displayed multiple's predecessor has its multiplier's predecessor quotient.

The positive divisor leaves its own predecessor as the final remainder.
The zero multiplier is included, so natural subtraction keeps its original
truncated behavior.
-/
theorem mul_sub_one_div (multiplier : Nat) {divisor : Nat} (positive : 0 < divisor) :
    (divisor * multiplier - 1) / divisor = multiplier - 1 := by
  cases multiplier with
  | zero =>
      change 0 / divisor = 0
      exact zero_div divisor
  | succ multiplier =>
      have predecessor : divisor * (multiplier + 1) - 1 =
          divisor * multiplier + (divisor - 1) := by
        rewrite [Nat.mul_succ]
        omega0
      rewrite [predecessor, mul_add_div positive,
        div_eq_of_lt (show divisor - 1 < divisor by omega0), Nat.add_zero]
      rfl

/-- Subtracting one from a zero-remainder dividend removes one quotient unit.

The original quotient is the same divisibility multiplier. The preceding
multiple law also covers a zero dividend.
-/
theorem sub_one_div_of_mod_eq_zero {value divisor : Nat}
    (positive : 0 < divisor) (remainderZero : value % divisor = 0) :
    (value - 1) / divisor = value / divisor - 1 := by
  have reconstructed := mod_add_div value divisor
  rewrite [remainderZero, Nat.zero_add] at reconstructed
  exact (congrArg (fun actual : Nat => (actual - 1) / divisor) reconstructed.symm).trans
    (mul_sub_one_div (value / divisor) positive)

/-- A quotient increases exactly at the next zero-remainder natural index.

The same original quotient and remainder decide whether its successor
crosses a positive divisor multiple. No alternative quotient is chosen.
-/
theorem succ_div_eq (value : Nat) {divisor : Nat} (positive : 0 < divisor) :
    (value + 1) / divisor = value / divisor +
      if (value + 1) % divisor = 0 then 1 else 0 := by
  by_cases remainderZero : (value + 1) % divisor = 0
  · rewrite [ite_eq_left remainderZero]
    have previous := sub_one_div_of_mod_eq_zero positive remainderZero
    have divides := Divisibility.of_mod_eq_zero remainderZero
    have nextPositive : 0 < (value + 1) / divisor :=
      div_pos (Divisibility.le_of_dvd (Nat.zero_lt_succ value) divides) positive
    have restored : value + 1 - 1 = value := Subtraction.add_sub_cancel_right value 1
    rewrite [restored] at previous
    clear divides
    omega0
  · rewrite [ite_eq_right remainderZero, Nat.add_zero]
    have previous := sub_one_div_of_mod_ne_zero positive remainderZero
    have restored : value + 1 - 1 = value := Subtraction.add_sub_cancel_right value 1
    exact ((congrArg (· / divisor) restored).symm.trans previous).symm

/-- Subtracting a common positive divisor gives the same quotient as subtracting one.

Both the dividend and modulus are multiples of that common divisor.
The original predecessor quotient leaves a positive tail divisible by
it, so that tail pays the whole common divisor without changing the quotient.
-/
theorem sub_common_divisor_div {value divisor common : Nat}
    (valuePositive : 0 < value) (divisorPositive : 0 < divisor) (commonPositive : 0 < common)
    (dividesValue : common ∣ value) (dividesDivisor : common ∣ divisor) :
    (value - common) / divisor = (value - 1) / divisor := by
  let quotient := (value - 1) / divisor
  let remainder := (value - 1) % divisor
  have reconstructed : remainder + divisor * quotient = value - 1 := mod_add_div (value - 1) divisor
  have tail : value - divisor * quotient = remainder + 1 := by
    clear dividesValue dividesDivisor
    omega0
  have tailDivides : common ∣ remainder + 1 := by
    have multiple := Divisibility.mul_right dividesDivisor quotient
    exact tail ▸ Divisibility.sub dividesValue multiple
  have tailBound := Divisibility.le_of_dvd (Nat.zero_lt_succ remainder) tailDivides
  clear dividesValue dividesDivisor tailDivides
  have firstBound : divisor * quotient ≤ value - common := by omega0
  have divided := div_le_div_right firstBound divisor
  rewrite [mul_div_cancel_left quotient divisorPositive] at divided
  have decreasing := div_le_div_right (show value - common ≤ value - 1 by omega0) divisor
  exact Nat.le_antisymm decreasing divided

/-- Complementary proper multiples have a one-unit deficit exactly at zero remainder.

Both positive products add to modulus times degree. With nonzero
remainders their predecessor quotients sum to degree minus one. With zero
remainders both predecessor quotients lose a unit, recorded by the indicator.
-/
theorem complementary_sub_one_quotients {modulus degree index : Nat}
    (degreePositive : 0 < degree) (indexPositive : 0 < index) (indexBelow : index < modulus) :
    (index * degree - 1) / modulus + ((modulus - index) * degree - 1) / modulus +
      (if index * degree % modulus = 0 then 1 else 0) = degree - 1 := by
  have modulusPositive : 0 < modulus := Nat.lt_trans indexPositive indexBelow
  let first := index * degree
  let last := (modulus - index) * degree
  have firstPositive : 0 < first := Nat.mul_pos indexPositive degreePositive
  have lastPositive : 0 < last := Nat.mul_pos (by omega0) degreePositive
  have productSum : first + last = modulus * degree :=
    (Multiplication.right_distrib index (modulus - index) degree).symm.trans
      (congrArg (· * degree) (Subtraction.add_sub_of_le (Nat.le_of_lt indexBelow)))
  have firstRead := mod_add_div first modulus
  have lastRead := mod_add_div last modulus
  by_cases firstZero : first % modulus = 0
  · have dividesFirst := Divisibility.of_mod_eq_zero firstZero
    have dividesLast : modulus ∣ last := by
      have remainder : modulus * degree - first = last := by
        clear dividesFirst
        omega0
      exact remainder ▸ Divisibility.sub (show modulus ∣ modulus * degree from ⟨degree, rfl⟩) dividesFirst
    have lastZero := Divisibility.mod_eq_zero_of_dvd dividesLast
    have firstQuotient : 0 < first / modulus :=
      div_pos (Divisibility.le_of_dvd firstPositive dividesFirst) modulusPositive
    have lastQuotient : 0 < last / modulus :=
      div_pos (Divisibility.le_of_dvd lastPositive dividesLast) modulusPositive
    have quotientProduct := Multiplication.left_distrib modulus (first / modulus) (last / modulus)
    clear dividesFirst dividesLast
    have pairProduct : modulus * (first / modulus + last / modulus) = modulus * degree := by
      rewrite [firstZero, Nat.zero_add] at firstRead
      rewrite [lastZero, Nat.zero_add] at lastRead
      omega0
    have pair := Nat.eq_of_mul_eq_mul_left modulusPositive pairProduct
    change (first - 1) / modulus + (last - 1) / modulus +
      (if first % modulus = 0 then 1 else 0) = degree - 1
    rewrite [ite_eq_left firstZero, sub_one_div_of_mod_eq_zero modulusPositive firstZero,
      sub_one_div_of_mod_eq_zero modulusPositive lastZero]
    omega0
  · have lastNonzero : last % modulus ≠ 0 := by
      intro lastZero
      have dividesLast := Divisibility.of_mod_eq_zero lastZero
      have remainder : modulus * degree - last = first := by
        clear dividesLast
        omega0
      have dividesFirst : modulus ∣ first :=
        remainder ▸ Divisibility.sub (show modulus ∣ modulus * degree from ⟨degree, rfl⟩) dividesLast
      exact firstZero (Divisibility.mod_eq_zero_of_dvd dividesFirst)
    have firstRemainderPositive := Nat.pos_of_ne_zero firstZero
    have lastRemainderPositive := Nat.pos_of_ne_zero lastNonzero
    have firstBound := Nat.mod_lt first modulusPositive
    have lastBound := Nat.mod_lt last modulusPositive
    have quotientProduct := Multiplication.left_distrib modulus (first / modulus) (last / modulus)
    have sumRead : modulus * (first / modulus + last / modulus) +
        (first % modulus + last % modulus) = modulus * degree := by omega0
    have quotientBelow : first / modulus + last / modulus < degree := by
      by_cases below : first / modulus + last / modulus < degree
      · exact below
      · have reversed : degree ≤ first / modulus + last / modulus := by omega0
        have multiplied := Nat.mul_le_mul_left modulus reversed
        omega0
    have degreeBelow : degree < first / modulus + last / modulus + 2 := by
      by_cases below : degree < first / modulus + last / modulus + 2
      · exact below
      · have reversed : first / modulus + last / modulus + 2 ≤ degree := by omega0
        have multiplied := Nat.mul_le_mul_left modulus reversed
        rewrite [Multiplication.left_distrib, Nat.mul_comm modulus 2] at multiplied
        omega0
    have paired : first / modulus + last / modulus = degree - 1 := by omega0
    change (first - 1) / modulus + (last - 1) / modulus +
      (if first % modulus = 0 then 1 else 0) = degree - 1
    rewrite [ite_eq_right firstZero, Nat.add_zero, sub_one_div_of_mod_ne_zero modulusPositive firstZero,
      sub_one_div_of_mod_ne_zero modulusPositive lastNonzero]
    exact paired

end Purelib.Data.Nat.Division

namespace Purelib.Data.Nat.Coprime.Basic

/-- Complementary proper multiples give the exact paired predecessor quotients.

The retained Bézout certificate excludes a zero remainder at either
proper index. Their positive remainders total one modulus, so their
quotients total degree minus one; subtracting one preserves both quotients.
-/
theorem CoprimeCertificate.complementary_quotients {modulus degree index : Nat}
    (certificate : CoprimeCertificate modulus degree)
    (indexPositive : 0 < index) (indexBelow : index < modulus) :
    (index * degree - 1) / modulus + ((modulus - index) * degree - 1) / modulus = degree - 1 := by
  have nonzero : index * degree % modulus ≠ 0 := by
    intro remainderZero
    have divides := certificate.dvd_of_dvd_mul_right (Divisibility.of_mod_eq_zero remainderZero)
    exact Nat.not_le_of_gt indexBelow (Divisibility.le_of_dvd indexPositive divides)
  have degreePositive : 0 < degree := by
    apply Nat.pos_of_ne_zero
    intro zero
    apply nonzero
    rewrite [zero, Nat.mul_zero]
    rfl
  have paired := Division.complementary_sub_one_quotients degreePositive indexPositive indexBelow
  rewrite [ite_eq_right nonzero, Nat.add_zero] at paired
  exact paired

end Purelib.Data.Nat.Coprime.Basic
