module

public import Purelib.Algebra.FiniteSum.Prefix
public import Purelib.Data.Nat.Choose
public import Purelib.Data.Rat.Fraction
public import Purelib.NumberTheory.Dirichlet.Character
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.NatCast
import Purelib.Calculus.Analytic.Majorant
import Purelib.Data.Nat.Multiplication
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Exact rational Bernoulli numbers, polynomials, and special values of `ζ(1 - n)` and `L(1 - n, χ)`

Tier 0 purely rational development (zero `ComplexVal`, zero calculus, zero Gamma functions,
zero quotients, zero axioms):

- `bernoulli n : Rational`: exact rational Bernoulli numbers (`B_0 = 1, B_1 = -1/2, B_2 = 1/6,
  B_3 = 0, B_4 = -1/30, ...`) via the O(n²) table `bernoulliList`.
- `bernoulli_recurrence`: `∑_{k=0}^m choose (m + 1) k * B_k = 0` for all `m ≥ 1`.
- `bernoulliPoly n x`: exact Bernoulli polynomials `B_n(x) = ∑_{k=0}^n choose n k * B_k * x^{n-k}`:
  - Difference law `bernoulliPoly_add_one`: `B_n(x + 1) - B_n(x) = n * x^{n-1}` (all `n`).
  - Faulhaber's exact power-sum formula `faulhaber_power_sum`.
  - Reflection law `bernoulliPoly_one_sub`: `B_n(1 - x) = (-1)^n B_n(x)` (proved purely
    algebraically via iterated forward differences and coefficient extraction).
  - Exact vanishing of all odd Bernoulli numbers `bernoulli_odd_eq_zero`: `B_{2k+3} = 0`.
- Generalized Bernoulli numbers `genBernoulli n χ` and exact non-positive integer special values
  `zetaNegInt n = -B_n(1) / n` (`ζ(1 - n)`) and `dirichletLNegInt n χ = -B_{n,χ} / n`
  (`L(1 - n, χ)`), together with exact parity trivial-zero theorems for both `ζ` and arbitrary
  `DirichletChar`.
-/

namespace Purelib.NumberTheory.Dirichlet

open Purelib.Algebra
open Purelib.Algebra.FiniteSum
open Purelib.Calculus.Analytic.Majorant
open Purelib.Data.Nat.Choose.Pascal
  (choose choose_zero_right choose_self choose_succ_succ choose_eq_zero_of_lt)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)
open Purelib.Data.Rat.Fraction.Field (div_mul_cancel_of_ne)

/-! ### Elementary binomial and rational helpers -/

private theorem choose_one_right_pascal : ∀ n : Nat, choose n 1 = n
  | 0 => rfl
  | n + 1 => by rw [choose_succ_succ, choose_zero_right, choose_one_right_pascal n]; omega0

private theorem choose_symm_pascal : ∀ (n k : Nat), k ≤ n → choose n (n - k) = choose n k
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega0
  | n + 1, 0, _ => by rw [Nat.sub_zero, choose_self, choose_zero_right]
  | n + 1, k + 1, h => by
      cases Nat.lt_or_eq_of_le h with
      | inr hEq => rw [hEq, Nat.sub_self, choose_zero_right, choose_self]
      | inl hLt =>
          have hSub : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega0
          have hSub2 : n - k = (n - (k + 1)) + 1 := by omega0
          rw [hSub, choose_succ_succ, choose_succ_succ, ← hSub2,
            choose_symm_pascal n (k + 1) (by omega0),
            choose_symm_pascal n k (by omega0), Nat.add_comm]

private theorem choose_mul_choose_pascal :
    ∀ (n k j : Nat), k ≤ n → j ≤ n - k →
      choose n k * choose (n - k) j = choose n j * choose (n - j) k
  | 0, k, j, hk, hj => by
      have hk0 : k = 0 := by omega0
      have hj0 : j = 0 := by omega0
      subst hk0; subst hj0; rfl
  | n + 1, 0, j, _, hj => by
      rw [choose_zero_right, Nat.sub_zero, Nat.one_mul, choose_zero_right, Nat.mul_one]
  | n + 1, k + 1, 0, _, _ => by
      rw [choose_zero_right, Nat.sub_zero, Nat.mul_one, choose_zero_right, Nat.one_mul]
  | n + 1, k + 1, j + 1, hk, hj => by
      have hSub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
      have hSub2 : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ n j
      rw [hSub1, hSub2, choose_succ_succ n k, choose_succ_succ n j,
        Purelib.Data.Nat.Multiplication.right_distrib,
        Purelib.Data.Nat.Multiplication.right_distrib]
      -- Expand `choose (n - k) (j + 1)` on the first term? Use the identity:
      -- `choose n k * choose (n - k) (j + 1)` + `choose n (k + 1) * choose (n - k) (j + 1)`
      -- = `choose n j * choose (n - j) (k + 1)` + `choose n (j + 1) * choose (n - j) (k + 1)`.
      have hL1 : choose n k * choose (n - k) (j + 1) = choose n (j + 1) * choose (n - (j + 1)) k :=
        choose_mul_choose_pascal n k (j + 1) (by omega0) (by omega0)
      have hR1 : choose n j * choose (n - j) (k + 1) = choose n (k + 1) * choose (n - (k + 1)) j :=
        choose_mul_choose_pascal n j (k + 1) (by omega0) (by omega0)
      cases Nat.lt_or_eq_of_le (by omega0 : k + 1 ≤ n + 1) with
      | inr hEq => omega0
      | inl hLtK =>
          have hSubK : n - k = (n - (k + 1)) + 1 := by omega0
          have hSubJ : n - j = (n - (j + 1)) + 1 := by omega0
          rw [hL1, hR1]
          conv_lhs => rw [hSubK, choose_succ_succ]
          conv_rhs => rw [hSubJ, choose_succ_succ]
          rw [Nat.mul_add, Nat.mul_add]
          have hMid : choose n (k + 1) * choose (n - (k + 1)) (j + 1) =
              choose n (j + 1) * choose (n - (j + 1)) (k + 1) := by
            by_cases hkj : k + 1 + (j + 1) ≤ n
            · exact choose_mul_choose_pascal n (k + 1) (j + 1) (by omega0) (by omega0)
            · rw [choose_eq_zero_of_lt (row := n - (k + 1)) (column := j + 1) (by omega0),
                choose_eq_zero_of_lt (row := n - (j + 1)) (column := k + 1) (by omega0),
                Nat.mul_zero, Nat.mul_zero]
          rw [hMid]
          omega0

private theorem natCast_rat_ne_zero {n : Nat} (hn : 1 ≤ n) : ((n : Nat) : Rational) ≠ 0 := by
  intro h
  have hPos : (0 : Rational) < ((n : Nat) : Rational) := natCast_pos_direct (by omega0)
  rw [h] at hPos
  exact hPos.2 (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)

private theorem rat_div_mul_cancel (a b : Rational) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [_root_.mul_comm, div_mul_cancel_of_ne a b hb]

private theorem rat_mul_div_cancel (a b : Rational) (hb : b ≠ 0) : (b * a) / b = a := by
  have h1 : (b * a) / b = a * (b / b) := by
    change (b * a) * b⁻¹ = a * (b * b⁻¹); ring1
  have hbb : b / b = 1 := by
    have h := div_mul_cancel_of_ne (1 : Rational) b hb
    change (1 * b⁻¹) * b = 1 at h
    change b * b⁻¹ = 1
    calc b * b⁻¹ = (1 * b⁻¹) * b := by ring1
      _ = 1 := h
  rw [h1, hbb]; ring1

private theorem one_pow_rat : ∀ k : Nat, (1 : Rational) ^ k = 1
  | 0 => rfl
  | k + 1 => by rw [pow_succ, one_pow_rat k, _root_.mul_one]

private theorem neg_one_pow_sq : ∀ n : Nat, (-1 : Rational) ^ n * (-1 : Rational) ^ n = 1
  | 0 => rfl
  | s + 1 => by
      rw [pow_succ]
      calc ((-1 : Rational) ^ s * -1) * ((-1 : Rational) ^ s * -1) =
            ((-1 : Rational) ^ s * (-1 : Rational) ^ s) * 1 := by ring1
        _ = 1 := by rw [neg_one_pow_sq s]; ring1

private theorem neg_one_pow_odd : ∀ k : Nat, (-1 : Rational) ^ (2 * k + 3) = -1
  | 0 => by decide +kernel
  | s + 1 => by
      have hStep : 2 * (s + 1) + 3 = (2 * s + 3) + 2 := by omega0
      rw [hStep, pow_succ, pow_succ, neg_one_pow_odd s]; ring1

private theorem neg_pow_rat (x : Rational) : ∀ k : Nat, (-x) ^ k = (-1 : Rational) ^ k * x ^ k
  | 0 => rfl
  | s + 1 => by rw [pow_succ, pow_succ, pow_succ, neg_pow_rat x s]; ring1

/-! ### Exact rational Bernoulli numbers -/

/-- Build `[B_0, B_1, ..., B_n]` in `O(n²)` exact rational operations. -/
@[expose] public def bernoulliList : Nat → List Rational
  | 0 => [1]
  | m + 1 =>
      bernoulliList m ++
        [-(Prefix.prefixSum (m + 1) (fun k =>
          ((choose (m + 2) k : Nat) : Rational) * (bernoulliList m).getD k 0) /
          ((m + 2 : Nat) : Rational))]

/-- The `n`-th exact rational Bernoulli number `B_n ∈ ℚ` (`B_1 = -1/2`). -/
@[expose] public def bernoulli (n : Nat) : Rational :=
  (bernoulliList n).getD n 0

private theorem bernoulliList_length : ∀ n : Nat, (bernoulliList n).length = n + 1
  | 0 => rfl
  | m + 1 => by
      unfold bernoulliList
      rw [List.length_append, bernoulliList_length m]; rfl

private theorem list_getD_append_left {α : Type*} (d : α) :
    ∀ (xs ys : List α) (k : Nat), k < xs.length → (xs ++ ys).getD k d = xs.getD k d
  | [], _, _, hk => by cases hk
  | _ :: xs, ys, 0, _ => rfl
  | _ :: xs, ys, k + 1, hk =>
      list_getD_append_left d xs ys k (Nat.lt_of_succ_lt_succ hk)

private theorem list_getD_append_right {α : Type*} (d : α) :
    ∀ (xs ys : List α) (k : Nat), xs.length ≤ k →
      (xs ++ ys).getD k d = ys.getD (k - xs.length) d
  | [], ys, k, _ => by
      change ys.getD k d = ys.getD (k - 0) d
      rw [Nat.sub_zero]
  | _ :: _, _, 0, hk => by cases hk
  | _ :: xs, ys, k + 1, hk => by
      have hk' : xs.length ≤ k := Nat.le_of_succ_le_succ hk
      have hSub : (k + 1) - (xs.length + 1) = k - xs.length := Nat.succ_sub_succ k xs.length
      change (xs ++ ys).getD k d = ys.getD ((k + 1) - (xs.length + 1)) d
      rw [hSub]
      exact list_getD_append_right d xs ys k hk'

private theorem bernoulliList_getD_eq {k n : Nat} (h : k ≤ n) :
    (bernoulliList n).getD k 0 = bernoulli k := by
  induction n with
  | zero =>
      have hk : k = 0 := by omega0
      subst hk; rfl
  | succ m ih =>
      cases Nat.lt_or_eq_of_le h with
      | inr hEq => subst hEq; rfl
      | inl hLt =>
          unfold bernoulliList
          rw [list_getD_append_left 0 _ _ k (by rw [bernoulliList_length]; omega0)]
          exact ih (by omega0)

/-- Small exact Bernoulli numbers `B_0 .. B_6`. -/
public theorem bernoulli_samples :
    bernoulli 0 = 1 ∧ bernoulli 1 = -(1 / 2) ∧ bernoulli 2 = 1 / 6 ∧
      bernoulli 3 = 0 ∧ bernoulli 4 = -(1 / 30) ∧ bernoulli 5 = 0 ∧ bernoulli 6 = 1 / 42 := by
  decide +kernel

/-- **Fundamental Bernoulli recurrence**: for every `m ≥ 1`,
`∑_{k=0}^{m} choose (m + 1) k * B_k = 0`. -/
public theorem bernoulli_recurrence {m : Nat} (hm : 1 ≤ m) :
    Prefix.prefixSum (m + 1) (fun k => ((choose (m + 1) k : Nat) : Rational) * bernoulli k) = 0 := by
  cases m with
  | zero => omega0
  | succ r =>
      rw [Prefix.prefixSum_succ_last]
      have hChoose : choose (r + 2) (r + 1) = r + 2 := by
        rw [← choose_symm_pascal (r + 2) (r + 1) (by omega0)]
        have hSub : r + 2 - (r + 1) = 1 := by omega0
        rw [hSub, choose_one_right_pascal]
      have hB : bernoulli (r + 1) =
          -(Prefix.prefixSum (r + 1) (fun k => ((choose (r + 2) k : Nat) : Rational) * bernoulli k) /
            ((r + 2 : Nat) : Rational)) := by
        change (bernoulliList (r + 1)).getD (r + 1) 0 = _
        unfold bernoulliList
        rw [list_getD_append_right 0 _ _ (r + 1) (by rw [bernoulliList_length]),
          bernoulliList_length, Nat.sub_self]
        change -(_ / _) = -(_ / _)
        congr 2
        apply Prefix.prefixSum_congr
        intro k hk
        rw [bernoulliList_getD_eq (by omega0)]
      have hNZ : ((r + 2 : Nat) : Rational) ≠ 0 := natCast_rat_ne_zero (by omega0)
      rw [hChoose, hB]
      set S := Prefix.prefixSum (r + 1) (fun k => ((choose (r + 2) k : Nat) : Rational) * bernoulli k)
      set d := ((r + 2 : Nat) : Rational)
      have hCancel : d * -(S / d) = -S := by
        calc d * -(S / d) = -(d * (S / d)) := by ring1
          _ = -S := by rw [rat_div_mul_cancel S d hNZ]
      rw [hCancel]; ring1

/-! ### Exact Bernoulli polynomials `B_n(x)` -/

/-- The `n`-th exact rational Bernoulli polynomial
`B_n(x) = ∑_{k=0}^n choose n k * B_k * x^{n - k}`. -/
@[expose] public def bernoulliPoly (n : Nat) (x : Rational) : Rational :=
  Prefix.prefixSum (n + 1) (fun k =>
    ((choose n k : Nat) : Rational) * bernoulli k * x ^ (n - k))

/-- `B_0(x) = 1`. -/
@[simp] public theorem bernoulliPoly_zero (x : Rational) : bernoulliPoly 0 x = 1 := by
  unfold bernoulliPoly
  rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero, choose_self, Nat.sub_self, pow_zero,
    Nat.cast_one]
  have h0 : bernoulli 0 = 1 := bernoulli_samples.1
  rw [h0]; ring1

/-- `B_n(0) = B_n`. -/
public theorem bernoulliPoly_eval_zero (n : Nat) : bernoulliPoly n 0 = bernoulli n := by
  unfold bernoulliPoly
  rw [Prefix.prefixSum_succ_last, choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
    _root_.one_mul, _root_.mul_one]
  have hZero :
      Prefix.prefixSum n (fun k =>
        ((choose n k : Nat) : Rational) * bernoulli k * (0 : Rational) ^ (n - k)) = 0 := by
    have go : ∀ m : Nat, m ≤ n →
        Prefix.prefixSum m (fun k =>
          ((choose n k : Nat) : Rational) * bernoulli k * (0 : Rational) ^ (n - k)) = 0 := by
      intro m hm; induction m with
      | zero => rfl
      | succ j ih =>
          rw [Prefix.prefixSum_succ_last, ih (by omega0)]
          have hPos : n - j = (n - j - 1) + 1 := by omega0
          rw [hPos, pow_succ, MulZeroClass.mul_zero, MulZeroClass.mul_zero, _root_.add_zero]
    exact go n (Nat.le_refl n)
  rw [hZero, _root_.zero_add]

private theorem prefixSum_eq_coordinateSum (f : Nat → Rational) :
    ∀ n : Nat, Prefix.prefixSum n f = Prefix.coordinateSum f n
  | 0 => rfl
  | n + 1 => by
      rw [Prefix.prefixSum_succ_last, Prefix.coordinateSum_succ, prefixSum_eq_coordinateSum f n]

private theorem prefixSum_eq_sumFin_rat :
    ∀ (n : Nat) (f : Nat → Rational),
      Prefix.prefixSum n f = Fin.sumFin (fun i : _root_.Fin n => f i.val)
  | 0, _ => rfl
  | n + 1, f => by
      rw [Prefix.prefixSum_succ, Fin.sumFin_succ, prefixSum_eq_sumFin_rat n (fun k => f (k + 1))]
      rfl

private theorem bernoulliPoly_rev (n : Nat) (x : Rational) :
    bernoulliPoly n x =
      Prefix.prefixSum (n + 1) (fun j =>
        ((choose n j : Nat) : Rational) * bernoulli (n - j) * x ^ j) := by
  unfold bernoulliPoly
  rw [prefixSum_eq_sumFin_rat, prefixSum_eq_sumFin_rat]
  let rev : Data.Fin.Bijection (n + 1) (n + 1) := {
    forward := fun i => ⟨n - i.val, by omega0⟩
    backward := fun j => ⟨n - j.val, by omega0⟩
    backward_forward := fun i => by apply _root_.Fin.ext; change n - (n - i.val) = i.val; omega0
    forward_backward := fun j => by apply _root_.Fin.ext; change n - (n - j.val) = j.val; omega0
  }
  rw [← Fin.sumFin_bijection rev]
  apply Fin.sumFin_congr; intro i
  have hFwd : (rev.forward i).val = n - i.val := rfl
  rw [hFwd]
  have hSub : n - (n - i.val) = i.val := by omega0
  have hSym : choose n (n - i.val) = choose n i.val := choose_symm_pascal n i.val (by omega0)
  rw [hSub, hSym]

private theorem prefixSum_triangle_swap (n : Nat) (f : Nat → Nat → Rational) :
    Prefix.prefixSum (n + 1) (fun k => Prefix.prefixSum (n + 1 - k) (fun j => f k j)) =
      Prefix.prefixSum (n + 1) (fun j => Prefix.prefixSum (n + 1 - j) (fun k => f k j)) := by
  have hToRect : ∀ (g : Nat → Nat → Rational),
      Prefix.prefixSum (n + 1) (fun a => Prefix.prefixSum (n + 1 - a) (fun b => g a b)) =
      Prefix.prefixSum (n + 1) (fun a => Prefix.prefixSum (n + 1) (fun b => if a + b ≤ n then g a b else 0)) := by
    intro g
    apply Prefix.prefixSum_congr; intro a ha
    have hPad : ∀ m : Nat, n + 1 - a ≤ m →
        Prefix.prefixSum (n + 1 - a) (fun b => g a b) =
          Prefix.prefixSum m (fun b => if a + b ≤ n then g a b else 0) := by
      intro m hm; induction m with
      | zero => omega0
      | succ r ih =>
          cases Nat.lt_or_eq_of_le hm with
          | inl hLt =>
              rw [Prefix.prefixSum_succ_last, ← ih (by omega0), ite_eq_right (by omega0), _root_.add_zero]
          | inr hEq =>
              rw [← hEq]
              apply Prefix.prefixSum_congr; intro b hb
              rw [ite_eq_left (by omega0)]
    exact hPad (n + 1) (by omega0)
  rw [hToRect f, Prefix.prefixSum_swap, hToRect (fun j k => f k j)]
  apply Prefix.prefixSum_congr; intro j _
  apply Prefix.prefixSum_congr; intro k _
  by_cases h : k + j ≤ n
  · rw [ite_eq_left h, ite_eq_left (by omega0)]
  · rw [ite_eq_right h, ite_eq_right (by omega0)]

/-- **Exact difference law for Bernoulli polynomials**:
for every `n : Nat` and `x ∈ ℚ`, `B_n(x + 1) - B_n(x) = n * x^{n - 1}`. -/
public theorem bernoulliPoly_add_one (n : Nat) (x : Rational) :
    bernoulliPoly n (x + 1) - bernoulliPoly n x = ((n : Nat) : Rational) * x ^ (n - 1) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hEval : ∀ y : Rational, bernoulliPoly 0 y = 1 := fun y => by
      unfold bernoulliPoly
      rw [Prefix.prefixSum_succ, Prefix.prefixSum_zero]
      change ((1 : Nat) : Rational) * 1 * y ^ 0 + 0 = 1
      rw [pow_zero]; ring1
    rw [hEval (x + 1), hEval x, Nat.cast_zero, MulZeroClass.zero_mul]; ring1
  have hn : 1 ≤ n := by omega0
  have hExpand :
      bernoulliPoly n (x + 1) =
      Prefix.prefixSum (n + 1) (fun k => Prefix.prefixSum (n + 1 - k) (fun j =>
        ((choose n k : Nat) : Rational) * bernoulli k * ((choose (n - k) j : Nat) : Rational) * x ^ j)) := by
    unfold bernoulliPoly
    apply Prefix.prefixSum_congr; intro k hk
    have hSub : n + 1 - k = (n - k) + 1 := Nat.succ_sub (Nat.le_of_lt_succ hk)
    rw [hSub, binom_expand_rat x 1 (n - k), ← prefixSum_eq_coordinateSum]
    have hDist : ∀ r : Nat,
        ((choose n k : Nat) : Rational) * bernoulli k *
          Prefix.prefixSum r (fun j =>
            ((choose (n - k) j : Nat) : Rational) * x ^ j * (1 : Rational) ^ ((n - k) - j)) =
        Prefix.prefixSum r (fun j =>
          ((choose n k : Nat) : Rational) * bernoulli k *
            ((choose (n - k) j : Nat) : Rational) * x ^ j) := by
      intro r; induction r with
      | zero => rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero]; ring1
      | succ j ihJ =>
          rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, _root_.mul_add, ihJ,
            one_pow_rat]; ring1
    exact hDist ((n - k) + 1)
  have hInner : ∀ j : Nat, j ≤ n →
      Prefix.prefixSum (n + 1 - j) (fun k =>
        ((choose n k : Nat) : Rational) * bernoulli k *
          ((choose (n - k) j : Nat) : Rational) * x ^ j) =
      ((choose n j : Nat) : Rational) * x ^ j *
        Prefix.prefixSum (n - j + 1) (fun k => ((choose (n - j) k : Nat) : Rational) * bernoulli k) := by
    intro j hj
    have hSub : n + 1 - j = n - j + 1 := Nat.succ_sub hj
    rw [hSub]
    have go : ∀ r : Nat, r ≤ n - j + 1 →
        Prefix.prefixSum r (fun k =>
          ((choose n k : Nat) : Rational) * bernoulli k *
            ((choose (n - k) j : Nat) : Rational) * x ^ j) =
        ((choose n j : Nat) : Rational) * x ^ j *
          Prefix.prefixSum r (fun k => ((choose (n - j) k : Nat) : Rational) * bernoulli k) := by
      intro r hr; induction r with
      | zero => rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero]; ring1
      | succ k ih =>
          rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, _root_.mul_add,
            ← ih (Nat.le_of_succ_le hr)]
          congr 1
          have hkj : k ≤ n - j := Nat.le_of_succ_le_succ hr
          have hkLe : k ≤ n := Nat.le_trans hkj (Nat.sub_le n j)
          have hjLe : j ≤ n - k := Nat.le_sub_of_add_le' (Nat.add_le_of_le_sub hj hkj)
          have hCh := choose_mul_choose_pascal n k j hkLe hjLe
          have hCast : ((choose n k : Nat) : Rational) * ((choose (n - k) j : Nat) : Rational) =
              ((choose n j : Nat) : Rational) * ((choose (n - j) k : Nat) : Rational) := by
            rw [← NatCast.mul, ← NatCast.mul, hCh]
          calc
            ((choose n k : Nat) : Rational) * bernoulli k *
                ((choose (n - k) j : Nat) : Rational) * x ^ j =
                (((choose n k : Nat) : Rational) * ((choose (n - k) j : Nat) : Rational)) *
                  bernoulli k * x ^ j := by ring1
            _ = (((choose n j : Nat) : Rational) * ((choose (n - j) k : Nat) : Rational)) *
                  bernoulli k * x ^ j := by rw [hCast]
            _ = ((choose n j : Nat) : Rational) * x ^ j *
                  (((choose (n - j) k : Nat) : Rational) * bernoulli k) := by ring1
    exact go (n - j + 1) (Nat.le_refl _)
  have hInnerVal : ∀ j : Nat, j ≤ n →
      Prefix.prefixSum (n - j + 1) (fun k => ((choose (n - j) k : Nat) : Rational) * bernoulli k) =
      bernoulli (n - j) + if j = n - 1 then 1 else 0 := by
    intro j hj
    cases hd : n - j with
    | zero =>
        have hNe : j ≠ n - 1 := by omega0
        rw [ite_eq_right hNe, Prefix.prefixSum_succ, Prefix.prefixSum_zero, choose_self,
          Nat.cast_one]; ring1
    | succ d' =>
        cases d' with
        | zero =>
            have hEq : j = n - 1 := by omega0
            rw [ite_eq_left hEq, Prefix.prefixSum_succ, Prefix.prefixSum_succ, Prefix.prefixSum_zero]
            have h0 : bernoulli 0 = 1 := bernoulli_samples.1
            have hc0 : choose 1 0 = 1 := rfl
            have hc1 : choose 1 1 = 1 := rfl
            rw [hc0, hc1, h0]; ring1
        | succ d'' =>
            have hNe : j ≠ n - 1 := by omega0
            rw [ite_eq_right hNe, Prefix.prefixSum_succ_last, choose_self, Nat.cast_one,
              _root_.one_mul]
            have hRec := bernoulli_recurrence (m := d'' + 1) (by omega0)
            rw [hRec]; ring1
  rw [hExpand, prefixSum_triangle_swap, bernoulliPoly_rev n x]
  have hDiff : ∀ m : Nat, m ≤ n + 1 →
      Prefix.prefixSum m (fun j => Prefix.prefixSum (n + 1 - j) (fun k =>
        ((choose n k : Nat) : Rational) * bernoulli k *
          ((choose (n - k) j : Nat) : Rational) * x ^ j)) -
      Prefix.prefixSum m (fun j => ((choose n j : Nat) : Rational) * bernoulli (n - j) * x ^ j) =
      if n ≤ m then ((n : Nat) : Rational) * x ^ (n - 1) else 0 := by
    intro m hm; induction m with
    | zero =>
        rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero, ite_eq_right (by omega0)]; ring1
    | succ j ih =>
        rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last]
        have hStep :
            (Prefix.prefixSum j (fun i => Prefix.prefixSum (n + 1 - i) (fun k =>
              ((choose n k : Nat) : Rational) * bernoulli k *
                ((choose (n - k) i : Nat) : Rational) * x ^ i)) +
              Prefix.prefixSum (n + 1 - j) (fun k => ((choose n k : Nat) : Rational) * bernoulli k *
                ((choose (n - k) j : Nat) : Rational) * x ^ j)) -
            (Prefix.prefixSum j (fun i => ((choose n i : Nat) : Rational) * bernoulli (n - i) * x ^ i) +
              ((choose n j : Nat) : Rational) * bernoulli (n - j) * x ^ j) =
            (Prefix.prefixSum j (fun i => Prefix.prefixSum (n + 1 - i) (fun k =>
              ((choose n k : Nat) : Rational) * bernoulli k *
                ((choose (n - k) i : Nat) : Rational) * x ^ i)) -
              Prefix.prefixSum j (fun i => ((choose n i : Nat) : Rational) * bernoulli (n - i) * x ^ i)) +
            (Prefix.prefixSum (n + 1 - j) (fun k => ((choose n k : Nat) : Rational) * bernoulli k *
              ((choose (n - k) j : Nat) : Rational) * x ^ j) -
              ((choose n j : Nat) : Rational) * bernoulli (n - j) * x ^ j) := by ring1
        rw [hStep, ih (by omega0), hInner j (by omega0), hInnerVal j (by omega0)]
        by_cases hjEq : j = n - 1
        · subst hjEq
          have hNotPrev : ¬ (n ≤ n - 1) := by omega0
          have hNow : n ≤ n - 1 + 1 := by rw [Nat.sub_add_cancel hn]
          have hCh : choose n (n - 1) = n := by
            rw [← choose_symm_pascal n (n - 1) (Nat.sub_le n 1)]
            have h1 : n - (n - 1) = 1 := by omega0
            rw [h1, choose_one_right_pascal]
          rw [ite_eq_right hNotPrev, ite_eq_left rfl, ite_eq_left hNow, hCh]
          generalize x ^ (n - 1) = p
          ring1
        · rw [ite_eq_right hjEq]
          by_cases hPrev : n ≤ j
          · rw [ite_eq_left hPrev, ite_eq_left (Nat.le_succ_of_le hPrev)]
            generalize x ^ (n - 1) = p
            ring1
          · rw [ite_eq_right hPrev, ite_eq_right (by omega0)]
            ring1
  rw [hDiff (n + 1) (Nat.le_refl _), ite_eq_left (by omega0)]

/-- **Faulhaber's exact rational power-sum formula**:
`∑_{j=0}^{N-1} j^m = (B_{m+1}(N) - B_{m+1}(0)) / (m + 1)`. -/
public theorem faulhaber_power_sum (m : Nat) :
    ∀ N : Nat,
      Prefix.prefixSum N (fun j => ((j : Nat) : Rational) ^ m) =
        (bernoulliPoly (m + 1) ((N : Nat) : Rational) - bernoulliPoly (m + 1) 0) /
          ((m + 1 : Nat) : Rational)
  | 0 => by
      rw [Prefix.prefixSum_zero, Nat.cast_zero]
      have hSub : bernoulliPoly (m + 1) 0 - bernoulliPoly (m + 1) 0 = 0 := by ring1
      rw [hSub]
      change (0 : Rational) = 0 * _
      ring1
  | N + 1 => by
      rw [Prefix.prefixSum_succ_last, faulhaber_power_sum m N]
      have hStep := bernoulliPoly_add_one (m + 1) ((N : Nat) : Rational)
      have hAdd : ((N + 1 : Nat) : Rational) = ((N : Nat) : Rational) + 1 := by
        rw [NatCast.add, Nat.cast_one]
      have hNZ : ((m + 1 : Nat) : Rational) ≠ 0 := natCast_rat_ne_zero (by omega0)
      rw [hAdd]
      have hEq : bernoulliPoly (m + 1) (((N : Nat) : Rational) + 1) - bernoulliPoly (m + 1) 0 =
          (bernoulliPoly (m + 1) ((N : Nat) : Rational) - bernoulliPoly (m + 1) 0) +
          ((m + 1 : Nat) : Rational) * ((N : Nat) : Rational) ^ m := by
        have hSub1 : m + 1 - 1 = m := by omega0
        rw [hSub1] at hStep
        calc
          bernoulliPoly (m + 1) (((N : Nat) : Rational) + 1) - bernoulliPoly (m + 1) 0 =
              (bernoulliPoly (m + 1) ((N : Nat) : Rational) - bernoulliPoly (m + 1) 0) +
              (bernoulliPoly (m + 1) (((N : Nat) : Rational) + 1) -
                bernoulliPoly (m + 1) ((N : Nat) : Rational)) := by ring1
          _ = _ := by rw [hStep]
      rw [hEq]
      set A := bernoulliPoly (m + 1) ((N : Nat) : Rational) - bernoulliPoly (m + 1) 0
      set d := ((m + 1 : Nat) : Rational)
      have hSplit : (A + d * ((N : Nat) : Rational) ^ m) / d = A / d + ((N : Nat) : Rational) ^ m := by
        have h1 : (A + d * ((N : Nat) : Rational) ^ m) / d =
            A / d + (d * ((N : Nat) : Rational) ^ m) / d := by
          change (A + d * ((N : Nat) : Rational) ^ m) * d⁻¹ =
            A * d⁻¹ + (d * ((N : Nat) : Rational) ^ m) * d⁻¹
          ring1
        rw [h1, rat_mul_div_cancel _ d hNZ]
      rw [hSplit]

/-! ### Reflection law `B_n(1 - x) = (-1)^n B_n(x)` and exact odd-Bernoulli vanishing -/

/-- Iterated forward difference operator `Δ^r f (x)`. -/
private def fwdDiff : Nat → (Rational → Rational) → Rational → Rational
  | 0, f, x => f x
  | r + 1, f, x => fwdDiff r f (x + 1) - fwdDiff r f x

private theorem fwdDiff_periodic_zero :
    ∀ (r : Nat) (f : Rational → Rational),
      (∀ x, f (x + 1) = f x) → 1 ≤ r → ∀ x, fwdDiff r f x = 0
  | 0, _, _, hr, _ => by omega0
  | 1, f, hF, _, x => by
      change f (x + 1) - f x = 0; rw [hF x]; ring1
  | r + 2, f, hF, _, x => by
      change fwdDiff (r + 1) f (x + 1) - fwdDiff (r + 1) f x = 0
      rw [fwdDiff_periodic_zero (r + 1) f hF (by omega0) (x + 1),
        fwdDiff_periodic_zero (r + 1) f hF (by omega0) x]; ring1

private theorem fwdDiff_prefixSum :
    ∀ (r n : Nat) (g : Nat → Rational → Rational) (x : Rational),
      fwdDiff r (fun t => Prefix.prefixSum n (fun j => g j t)) x =
        Prefix.prefixSum n (fun j => fwdDiff r (g j) x)
  | 0, _, _, _ => rfl
  | r + 1, n, g, x => by
      change fwdDiff r (fun t => Prefix.prefixSum n (fun j => g j t)) (x + 1) -
          fwdDiff r (fun t => Prefix.prefixSum n (fun j => g j t)) x =
        Prefix.prefixSum n (fun j => fwdDiff r (g j) (x + 1) - fwdDiff r (g j) x)
      rw [fwdDiff_prefixSum r n g (x + 1), fwdDiff_prefixSum r n g x]
      have hSub : ∀ m (a b : Nat → Rational),
          Prefix.prefixSum m a - Prefix.prefixSum m b = Prefix.prefixSum m (fun j => a j - b j) := by
        intro m; induction m with
        | zero => intro _ _; change (0 : Rational) - 0 = 0; ring1
        | succ k ih =>
            intro a b
            rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last,
              ← ih a b]; ring1
      exact hSub n _ _

private theorem fwdDiff_scale :
    ∀ (r : Nat) (a : Rational) (f : Rational → Rational) (x : Rational),
      fwdDiff r (fun t => a * f t) x = a * fwdDiff r f x
  | 0, _, _, _ => rfl
  | r + 1, a, f, x => by
      change fwdDiff r (fun t => a * f t) (x + 1) - fwdDiff r (fun t => a * f t) x =
        a * (fwdDiff r f (x + 1) - fwdDiff r f x)
      rw [fwdDiff_scale r a f (x + 1), fwdDiff_scale r a f x]; ring1

private theorem fwdDiff_congr :
    ∀ (r : Nat) (f g : Rational → Rational), (∀ t, f t = g t) →
      ∀ x, fwdDiff r f x = fwdDiff r g x
  | 0, _, _, hfg, x => hfg x
  | r + 1, f, g, hfg, x => by
      change fwdDiff r f (x + 1) - fwdDiff r f x = fwdDiff r g (x + 1) - fwdDiff r g x
      rw [fwdDiff_congr r f g hfg (x + 1), fwdDiff_congr r f g hfg x]

private theorem fwdDiff_succ_inner :
    ∀ (r : Nat) (f : Rational → Rational) (x : Rational),
      fwdDiff (r + 1) f x = fwdDiff r (fun t => f (t + 1) - f t) x
  | 0, _, _ => rfl
  | r + 1, f, x => by
      change fwdDiff (r + 1) f (x + 1) - fwdDiff (r + 1) f x =
        fwdDiff r (fun t => f (t + 1) - f t) (x + 1) - fwdDiff r (fun t => f (t + 1) - f t) x
      rw [fwdDiff_succ_inner r f (x + 1), fwdDiff_succ_inner r f x]

private theorem pow_add_one_sub (k : Nat) (t : Rational) :
    (t + 1) ^ k - t ^ k =
      Prefix.prefixSum k (fun j => ((choose k j : Nat) : Rational) * t ^ j) := by
  rw [binom_expand_rat t 1 k, ← prefixSum_eq_coordinateSum, Prefix.prefixSum_succ_last,
    choose_self, Nat.sub_self, pow_zero, Nat.cast_one]
  have hDrop : Prefix.prefixSum k (fun j => ((choose k j : Nat) : Rational) * t ^ j * (1 : Rational) ^ (k - j)) =
      Prefix.prefixSum k (fun j => ((choose k j : Nat) : Rational) * t ^ j) := by
    apply Prefix.prefixSum_congr; intro j _
    rw [one_pow_rat]; ring1
  rw [hDrop]; ring1

private theorem fwdDiff_pow_zero :
    ∀ (r k : Nat), k < r → ∀ x : Rational, fwdDiff r (fun t => t ^ k) x = 0
  | 0, _, h, _ => by omega0
  | r + 1, k, h, x => by
      rw [fwdDiff_succ_inner]
      rw [fwdDiff_congr r _ _ (pow_add_one_sub k) x, fwdDiff_prefixSum]
      have go : ∀ m : Nat, m ≤ k →
          Prefix.prefixSum m (fun j => fwdDiff r (fun t => ((choose k j : Nat) : Rational) * t ^ j) x) = 0 := by
        intro m hm; induction m with
        | zero => rfl
        | succ j ih =>
            rw [Prefix.prefixSum_succ_last, ih (by omega0), fwdDiff_scale,
              fwdDiff_pow_zero r j (by omega0) x]; ring1
      exact go k (Nat.le_refl k)

private theorem fwdDiff_pow_diag :
    ∀ (r : Nat) (x : Rational), fwdDiff r (fun t => t ^ r) x = ((Nat.factorial r : Nat) : Rational)
  | 0, _ => rfl
  | r + 1, x => by
      rw [fwdDiff_succ_inner, fwdDiff_congr r _ _ (pow_add_one_sub (r + 1)) x, fwdDiff_prefixSum,
        Prefix.prefixSum_succ_last]
      have hLow : Prefix.prefixSum r
          (fun j => fwdDiff r (fun t => ((choose (r + 1) j : Nat) : Rational) * t ^ j) x) = 0 := by
        have go : ∀ m : Nat, m ≤ r →
            Prefix.prefixSum m (fun j =>
              fwdDiff r (fun t => ((choose (r + 1) j : Nat) : Rational) * t ^ j) x) = 0 := by
          intro m hm; induction m with
          | zero => rfl
          | succ j ih =>
              rw [Prefix.prefixSum_succ_last, ih (by omega0), fwdDiff_scale,
                fwdDiff_pow_zero r j (by omega0) x]; ring1
        exact go r (Nat.le_refl r)
      have hCh : choose (r + 1) r = r + 1 := by
        rw [← choose_symm_pascal (r + 1) r (by omega0)]
        have : r + 1 - r = 1 := by omega0
        rw [this, choose_one_right_pascal]
      rw [hLow, _root_.zero_add, fwdDiff_scale, fwdDiff_pow_diag r x, hCh]
      change ((r + 1 : Nat) : Rational) * ((Nat.factorial r : Nat) : Rational) =
        (((r + 1) * Nat.factorial r : Nat) : Rational)
      rw [NatCast.mul]

/-- Any polynomial `∑_{k=0}^d c_k x^k` periodic under `x ↦ x + 1` has `c_k = 0` for `1 ≤ k ≤ d`. -/
private theorem poly_periodic_coeff_zero (c : Nat → Rational) :
    ∀ (d : Nat),
      (∀ x : Rational,
        Prefix.prefixSum (d + 1) (fun k => c k * (x + 1) ^ k) =
        Prefix.prefixSum (d + 1) (fun k => c k * x ^ k)) →
      ∀ k : Nat, 1 ≤ k → k ≤ d → c k = 0
  | 0, _, _, h1, h0 => by omega0
  | m + 1, hPer, k, h1, hk => by
      have hTop : c (m + 1) = 0 := by
        have hZ := fwdDiff_periodic_zero (m + 1)
          (fun t => Prefix.prefixSum (m + 2) (fun j => c j * t ^ j)) hPer (by omega0) 0
        rw [fwdDiff_prefixSum, Prefix.prefixSum_succ_last] at hZ
        have hLow : Prefix.prefixSum (m + 1)
            (fun j => fwdDiff (m + 1) (fun t => c j * t ^ j) 0) = 0 := by
          have go : ∀ r : Nat, r ≤ m + 1 →
              Prefix.prefixSum r (fun j => fwdDiff (m + 1) (fun t => c j * t ^ j) 0) = 0 := by
            intro r hr; induction r with
            | zero => rfl
            | succ j ih =>
                rw [Prefix.prefixSum_succ_last, ih (by omega0), fwdDiff_scale,
                  fwdDiff_pow_zero (m + 1) j (by omega0) 0]; ring1
          exact go (m + 1) (Nat.le_refl _)
        rw [hLow, _root_.zero_add, fwdDiff_scale, fwdDiff_pow_diag] at hZ
        have hFacPos : 1 ≤ Nat.factorial (m + 1) := Nat.factorial_pos (m + 1)
        have hFacNZ : ((Nat.factorial (m + 1) : Nat) : Rational) ≠ 0 := natCast_rat_ne_zero hFacPos
        have hMul : (c (m + 1) * ((Nat.factorial (m + 1) : Nat) : Rational)) /
            ((Nat.factorial (m + 1) : Nat) : Rational) = 0 := by
          rw [hZ]; change (0 : Rational) * _ = 0; ring1
        rw [_root_.mul_comm (c (m + 1)), rat_mul_div_cancel _ _ hFacNZ] at hMul
        exact hMul
      cases Nat.lt_or_eq_of_le hk with
      | inr hEq => subst hEq; exact hTop
      | inl hLt =>
          apply poly_periodic_coeff_zero c m _ k h1 (by omega0)
          intro x
          have hP := hPer x
          have hL := Prefix.prefixSum_succ_last (m + 1) (fun j => c j * (x + 1) ^ j)
          have hR := Prefix.prefixSum_succ_last (m + 1) (fun j => c j * x ^ j)
          rw [hL, hR, hTop, MulZeroClass.zero_mul, _root_.add_zero,
            MulZeroClass.zero_mul, _root_.add_zero] at hP
          exact hP

/-- Expand `B_n(1 - x)` explicitly as a polynomial in `x`:
`B_n(1 - x) = ∑_{j=0}^n (-1)^j * (choose n j) * B_{n - j}(1) * x^j`. -/
private theorem bernoulliPoly_one_sub_expand (n : Nat) (x : Rational) :
    bernoulliPoly n (1 - x) =
      Prefix.prefixSum (n + 1) (fun j =>
        (-1 : Rational) ^ j * ((choose n j : Nat) : Rational) *
          bernoulliPoly (n - j) 1 * x ^ j) := by
  have hExpand :
      bernoulliPoly n (1 - x) =
      Prefix.prefixSum (n + 1) (fun k => Prefix.prefixSum (n + 1 - k) (fun j =>
        ((choose n k : Nat) : Rational) * bernoulli k *
          ((choose (n - k) j : Nat) : Rational) * (-x) ^ j)) := by
    unfold bernoulliPoly
    apply Prefix.prefixSum_congr; intro k hk
    have hSub : n + 1 - k = (n - k) + 1 := Nat.succ_sub (Nat.le_of_lt_succ hk)
    have h1mx : (1 : Rational) - x = (-x) + 1 := by ring1
    rw [hSub, h1mx, binom_expand_rat (-x) 1 (n - k), ← prefixSum_eq_coordinateSum]
    have hDist : ∀ r : Nat,
        ((choose n k : Nat) : Rational) * bernoulli k *
          Prefix.prefixSum r (fun j =>
            ((choose (n - k) j : Nat) : Rational) * (-x) ^ j * (1 : Rational) ^ ((n - k) - j)) =
        Prefix.prefixSum r (fun j =>
          ((choose n k : Nat) : Rational) * bernoulli k *
            ((choose (n - k) j : Nat) : Rational) * (-x) ^ j) := by
      intro r; induction r with
      | zero => rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero]; ring1
      | succ j ihJ =>
          rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, _root_.mul_add, ihJ,
            one_pow_rat]; ring1
    exact hDist ((n - k) + 1)
  rw [hExpand, prefixSum_triangle_swap]
  apply Prefix.prefixSum_congr; intro j hj
  have hjLeN : j ≤ n := Nat.le_of_lt_succ hj
  have hSub : n + 1 - j = n - j + 1 := Nat.succ_sub hjLeN
  rw [hSub]
  unfold bernoulliPoly
  have hIn : ∀ r : Nat, r ≤ n - j + 1 →
      Prefix.prefixSum r (fun k => ((choose n k : Nat) : Rational) * bernoulli k *
        ((choose (n - k) j : Nat) : Rational) * (-x) ^ j) =
      (-1 : Rational) ^ j * ((choose n j : Nat) : Rational) *
        Prefix.prefixSum r (fun k => ((choose (n - j) k : Nat) : Rational) * bernoulli k *
          (1 : Rational) ^ ((n - j) - k)) * x ^ j := by
    intro r hr; induction r with
    | zero => rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero]; ring1
    | succ k ihK =>
        rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last]
        have hDistR : (-1 : Rational) ^ j * ((choose n j : Nat) : Rational) *
            (Prefix.prefixSum k (fun i => ((choose (n - j) i : Nat) : Rational) * bernoulli i *
              (1 : Rational) ^ ((n - j) - i)) +
              ((choose (n - j) k : Nat) : Rational) * bernoulli k *
                (1 : Rational) ^ ((n - j) - k)) * x ^ j =
          (-1 : Rational) ^ j * ((choose n j : Nat) : Rational) *
            Prefix.prefixSum k (fun i => ((choose (n - j) i : Nat) : Rational) * bernoulli i *
              (1 : Rational) ^ ((n - j) - i)) * x ^ j +
          (-1 : Rational) ^ j * ((choose n j : Nat) : Rational) *
            (((choose (n - j) k : Nat) : Rational) * bernoulli k *
              (1 : Rational) ^ ((n - j) - k)) * x ^ j := by ring1
        rw [hDistR, ← ihK (Nat.le_of_succ_le hr)]
        congr 1
        have hkj : k ≤ n - j := Nat.le_of_succ_le_succ hr
        have hkLe : k ≤ n := Nat.le_trans hkj (Nat.sub_le n j)
        have hjLe : j ≤ n - k := Nat.le_sub_of_add_le' (Nat.add_le_of_le_sub hjLeN hkj)
        have hCh := choose_mul_choose_pascal n k j hkLe hjLe
        have hCast : ((choose n k : Nat) : Rational) * ((choose (n - k) j : Nat) : Rational) =
            ((choose n j : Nat) : Rational) * ((choose (n - j) k : Nat) : Rational) := by
          rw [← NatCast.mul, ← NatCast.mul, hCh]
        rw [one_pow_rat, neg_pow_rat x j]
        calc
          ((choose n k : Nat) : Rational) * bernoulli k *
              ((choose (n - k) j : Nat) : Rational) * ((-1 : Rational) ^ j * x ^ j) =
            (((choose n k : Nat) : Rational) * ((choose (n - k) j : Nat) : Rational)) *
              bernoulli k * (-1 : Rational) ^ j * x ^ j := by ring1
          _ = (((choose n j : Nat) : Rational) * ((choose (n - j) k : Nat) : Rational)) *
              bernoulli k * (-1 : Rational) ^ j * x ^ j := by rw [hCast]
          _ = (-1 : Rational) ^ j * ((choose n j : Nat) : Rational) *
              (((choose (n - j) k : Nat) : Rational) * bernoulli k * 1) * x ^ j := by ring1
  exact hIn (n - j + 1) (Nat.le_refl _)

/-- **Exact reflection law for Bernoulli polynomials**:
for all `n : Nat` and `x ∈ ℚ`, `B_n(1 - x) = (-1)^n * B_n(x)`. -/
public theorem bernoulliPoly_one_sub (n : Nat) (x : Rational) :
    bernoulliPoly n (1 - x) = (-1 : Rational) ^ n * bernoulliPoly n x := by
  have hPeriodicCoeff : ∀ (m : Nat), 1 ≤ m →
      ∀ (k : Nat), 1 ≤ k → k ≤ m →
        (-1 : Rational) ^ m * ((-1 : Rational) ^ k * ((choose m k : Nat) : Rational) *
          bernoulliPoly (m - k) 1) -
        ((choose m k : Nat) : Rational) * bernoulli (m - k) = 0 := by
    intro m hm k hk1 hkm
    let c : Nat → Rational := fun j =>
      (-1 : Rational) ^ m * ((-1 : Rational) ^ j * ((choose m j : Nat) : Rational) *
        bernoulliPoly (m - j) 1) -
      ((choose m j : Nat) : Rational) * bernoulli (m - j)
    have hEval : ∀ t : Rational,
        Prefix.prefixSum (m + 1) (fun j => c j * t ^ j) =
          (-1 : Rational) ^ m * bernoulliPoly m (1 - t) - bernoulliPoly m t := by
      intro t
      rw [bernoulliPoly_one_sub_expand m t, bernoulliPoly_rev m t]
      have hLin : ∀ r : Nat,
          Prefix.prefixSum r (fun j => c j * t ^ j) =
            (-1 : Rational) ^ m * Prefix.prefixSum r (fun j =>
              (-1 : Rational) ^ j * ((choose m j : Nat) : Rational) * bernoulliPoly (m - j) 1 * t ^ j) -
            Prefix.prefixSum r (fun j => ((choose m j : Nat) : Rational) * bernoulli (m - j) * t ^ j) := by
        intro r; induction r with
        | zero => rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero, Prefix.prefixSum_zero]; ring1
        | succ j ih =>
            rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last, ih]
            change _ + (((-1 : Rational) ^ m * ((-1 : Rational) ^ j * ((choose m j : Nat) : Rational) *
              bernoulliPoly (m - j) 1) - ((choose m j : Nat) : Rational) * bernoulli (m - j)) * t ^ j) = _
            ring1
      exact hLin (m + 1)
    apply poly_periodic_coeff_zero c m _ k hk1 hkm
    intro t
    rw [hEval (t + 1), hEval t]
    have hStep1 := bernoulliPoly_add_one m t
    have hStep2 := bernoulliPoly_add_one m (-t)
    have h1mt : (1 : Rational) - (t + 1) = -t := by ring1
    have hNegAdd : (-t : Rational) + 1 = 1 - t := by ring1
    rw [hNegAdd] at hStep2
    rw [h1mt]
    have hSign : (-1 : Rational) ^ m * (-1 : Rational) ^ (m - 1) = -1 := by
      cases m with
      | zero => omega0
      | succ r =>
          have hSub : r + 1 - 1 = r := by omega0
          rw [hSub, pow_succ]
          calc ((-1 : Rational) ^ r * -1) * (-1 : Rational) ^ r =
                ((-1 : Rational) ^ r * (-1 : Rational) ^ r) * -1 := by ring1
            _ = 1 * -1 := by rw [neg_one_pow_sq r]
            _ = -1 := by ring1
    have hB1 : bernoulliPoly m (-t) = bernoulliPoly m (1 - t) - ((m : Nat) : Rational) * (-t) ^ (m - 1) := by
      calc bernoulliPoly m (-t) = bernoulliPoly m (1 - t) - (bernoulliPoly m (1 - t) - bernoulliPoly m (-t)) := by ring1
        _ = _ := by rw [hStep2]
    have hB2 : bernoulliPoly m (t + 1) = bernoulliPoly m t + ((m : Nat) : Rational) * t ^ (m - 1) := by
      calc bernoulliPoly m (t + 1) = bernoulliPoly m t + (bernoulliPoly m (t + 1) - bernoulliPoly m t) := by ring1
        _ = _ := by rw [hStep1]
    rw [hB1, hB2, neg_pow_rat t (m - 1)]
    calc
      (-1 : Rational) ^ m * (bernoulliPoly m (1 - t) -
          ((m : Nat) : Rational) * ((-1 : Rational) ^ (m - 1) * t ^ (m - 1))) -
          (bernoulliPoly m t + ((m : Nat) : Rational) * t ^ (m - 1)) =
        (-1 : Rational) ^ m * bernoulliPoly m (1 - t) - bernoulliPoly m t -
          (((-1 : Rational) ^ m * (-1 : Rational) ^ (m - 1)) + 1) *
            (((m : Nat) : Rational) * t ^ (m - 1)) := by ring1
      _ = (-1 : Rational) ^ m * bernoulliPoly m (1 - t) - bernoulliPoly m t := by rw [hSign]; ring1
  have hConst : (-1 : Rational) ^ n * bernoulliPoly n 1 - bernoulli n = 0 := by
    have hK1 := hPeriodicCoeff (n + 1) (by omega0) 1 (Nat.le_refl 1) (by omega0)
    have hSub : n + 1 - 1 = n := by omega0
    have hCh : choose (n + 1) 1 = n + 1 := choose_one_right_pascal (n + 1)
    rw [hSub, hCh, pow_succ, pow_one] at hK1
    have hFact : ((n + 1 : Nat) : Rational) * ((-1 : Rational) ^ n * bernoulliPoly n 1 - bernoulli n) = 0 := by
      calc
        ((n + 1 : Nat) : Rational) * ((-1 : Rational) ^ n * bernoulliPoly n 1 - bernoulli n) =
          (-1 : Rational) ^ n * -1 * (-1 * ((n + 1 : Nat) : Rational) * bernoulliPoly n 1) -
            ((n + 1 : Nat) : Rational) * bernoulli n := by ring1
        _ = 0 := hK1
    have hNZ := natCast_rat_ne_zero (n := n + 1) (by omega0)
    have hDiv : (((n + 1 : Nat) : Rational) * ((-1 : Rational) ^ n * bernoulliPoly n 1 - bernoulli n)) /
        ((n + 1 : Nat) : Rational) = 0 := by
      rw [hFact]; change (0 : Rational) * _ = 0; ring1
    rw [rat_mul_div_cancel _ _ hNZ] at hDiv
    exact hDiv
  have hAllZero : (-1 : Rational) ^ n * bernoulliPoly n (1 - x) - bernoulliPoly n x = 0 := by
    rw [bernoulliPoly_one_sub_expand n x, bernoulliPoly_rev n x]
    have go : ∀ r : Nat, r ≤ n + 1 →
        (-1 : Rational) ^ n * Prefix.prefixSum r (fun j =>
          (-1 : Rational) ^ j * ((choose n j : Nat) : Rational) * bernoulliPoly (n - j) 1 * x ^ j) -
        Prefix.prefixSum r (fun j => ((choose n j : Nat) : Rational) * bernoulli (n - j) * x ^ j) = 0 := by
      intro r hr; induction r with
      | zero => rw [Prefix.prefixSum_zero, Prefix.prefixSum_zero]; ring1
      | succ j ih =>
          rw [Prefix.prefixSum_succ_last, Prefix.prefixSum_succ_last]
          have hSplit :
              (-1 : Rational) ^ n * (Prefix.prefixSum j (fun i =>
                (-1 : Rational) ^ i * ((choose n i : Nat) : Rational) * bernoulliPoly (n - i) 1 * x ^ i) +
                (-1 : Rational) ^ j * ((choose n j : Nat) : Rational) * bernoulliPoly (n - j) 1 * x ^ j) -
              (Prefix.prefixSum j (fun i => ((choose n i : Nat) : Rational) * bernoulli (n - i) * x ^ i) +
                ((choose n j : Nat) : Rational) * bernoulli (n - j) * x ^ j) =
              ((-1 : Rational) ^ n * Prefix.prefixSum j (fun i =>
                (-1 : Rational) ^ i * ((choose n i : Nat) : Rational) * bernoulliPoly (n - i) 1 * x ^ i) -
                Prefix.prefixSum j (fun i => ((choose n i : Nat) : Rational) * bernoulli (n - i) * x ^ i)) +
              ((-1 : Rational) ^ n * ((-1 : Rational) ^ j * ((choose n j : Nat) : Rational) *
                bernoulliPoly (n - j) 1) - ((choose n j : Nat) : Rational) * bernoulli (n - j)) * x ^ j := by ring1
          rw [hSplit, ih (by omega0)]
          cases j with
          | zero =>
              rw [pow_zero, choose_zero_right, Nat.sub_zero, Nat.cast_one]
              have hTerm : (-1 : Rational) ^ n * (1 * 1 * bernoulliPoly n 1) - 1 * bernoulli n =
                  (-1 : Rational) ^ n * bernoulliPoly n 1 - bernoulli n := by ring1
              rw [hTerm, hConst]; ring1
          | succ j' =>
              have hCj := hPeriodicCoeff n (by omega0) (j' + 1) (by omega0) (by omega0)
              rw [hCj]; ring1
    exact go (n + 1) (Nat.le_refl _)
  calc
    bernoulliPoly n (1 - x) = 1 * bernoulliPoly n (1 - x) := by ring1
    _ = ((-1 : Rational) ^ n * (-1 : Rational) ^ n) * bernoulliPoly n (1 - x) := by rw [neg_one_pow_sq n]
    _ = (-1 : Rational) ^ n * ((-1 : Rational) ^ n * bernoulliPoly n (1 - x) - bernoulliPoly n x) +
          (-1 : Rational) ^ n * bernoulliPoly n x := by ring1
    _ = (-1 : Rational) ^ n * bernoulliPoly n x := by rw [hAllZero]; ring1

/-- For `n ≥ 2`, `B_n(1) = B_n(0) = B_n`. -/
public theorem bernoulliPoly_eval_one {n : Nat} (hn : 2 ≤ n) :
    bernoulliPoly n 1 = bernoulli n := by
  have hDiff := bernoulliPoly_add_one n 0
  have h0p1 : (0 : Rational) + 1 = 1 := by ring1
  have hPow0 : (0 : Rational) ^ (n - 1) = 0 := by
    have : n - 1 = (n - 2) + 1 := by omega0
    rw [this, pow_succ, MulZeroClass.mul_zero]
  rw [h0p1, hPow0, bernoulliPoly_eval_zero] at hDiff
  calc bernoulliPoly n 1 = bernoulli n + (bernoulliPoly n 1 - bernoulli n) := by ring1
    _ = bernoulli n := by rw [hDiff]; ring1

/-- **Exact vanishing of ALL odd Bernoulli numbers `B_{2k+3} = 0`** (purely algebraic, zero calculus). -/
public theorem bernoulli_odd_eq_zero (k : Nat) : bernoulli (2 * k + 3) = 0 := by
  have hRefl := bernoulliPoly_one_sub (2 * k + 3) 0
  have h1m0 : (1 : Rational) - 0 = 1 := by ring1
  rw [h1m0, bernoulliPoly_eval_one (by omega0), bernoulliPoly_eval_zero, neg_one_pow_odd k] at hRefl
  have h2 : (2 : Rational) * bernoulli (2 * k + 3) = 0 := by
    calc (2 : Rational) * bernoulli (2 * k + 3) =
          bernoulli (2 * k + 3) - (-1 : Rational) * bernoulli (2 * k + 3) := by ring1
      _ = bernoulli (2 * k + 3) - bernoulli (2 * k + 3) := by rw [← hRefl]
      _ = 0 := by ring1
  have h2NZ : (2 : Rational) ≠ 0 := by decide +kernel
  have hDiv : ((2 : Rational) * bernoulli (2 * k + 3)) / 2 = 0 := by
    rw [h2]; change (0 : Rational) * _ = 0; ring1
  rw [rat_mul_div_cancel _ 2 h2NZ] at hDiv
  exact hDiv

/-! ### Generalized Bernoulli numbers & exact non-positive integer special values of `ζ` and `L` -/

/-- Exact rational special value `ζ(1 - n) = -B_n(1) / n` for `n ≥ 1` (equals `-B_n / n` for
all `n ≥ 2` and `-1/2` at `n = 1`).
Gives `ζ(0) = -1/2`, `ζ(-1) = -1/12`, `ζ(-2) = 0`, `ζ(-3) = 1/120`, ... -/
@[expose] public def zetaNegInt (n : Nat) : Rational :=
  -(bernoulliPoly n 1) / ((n : Nat) : Rational)

/-- For all `n ≥ 2`, `zetaNegInt n = -bernoulli n / n`. -/
public theorem zetaNegInt_eq_neg_bernoulli {n : Nat} (hn : 2 ≤ n) :
    zetaNegInt n = -(bernoulli n) / ((n : Nat) : Rational) := by
  unfold zetaNegInt
  rw [bernoulliPoly_eval_one hn]

/-- Exact special values `ζ(0) = -1/2`, `ζ(-1) = -1/12`, `ζ(-2) = 0`, `ζ(-3) = 1/120`. -/
public theorem zetaNegInt_samples :
    zetaNegInt 1 = -(1 / 2) ∧ zetaNegInt 2 = -(1 / 12) ∧
      zetaNegInt 3 = 0 ∧ zetaNegInt 4 = 1 / 120 := by
  decide +kernel

/-- **Exact trivial zeros of the Riemann zeta function**: `ζ(-2k - 2) = 0` for all `k : Nat`. -/
public theorem zetaNegInt_trivial_zero (k : Nat) : zetaNegInt (2 * k + 3) = 0 := by
  rw [zetaNegInt_eq_neg_bernoulli (by omega0), bernoulli_odd_eq_zero k]
  change -(0 : Rational) * _ = 0
  ring1

/-- Generalized Bernoulli number `B_{n, χ} = q^{n - 1} ∑_{a=0}^{q-1} χ(a) B_n(a / q)`
for a rational-valued Dirichlet character `χ` modulo `q ≥ 1`. -/
@[expose] public def genBernoulli {q : Nat} (n : Nat) (χ : DirichletChar q Rational) : Rational :=
  ((q : Nat) : Rational) ^ (n - 1) *
    Prefix.prefixSum q (fun a => χ.val a * bernoulliPoly n (((a : Nat) : Rational) / ((q : Nat) : Rational)))

/-- Exact rational special value `L(1 - n, χ) = -B_{n, χ} / n` for `n ≥ 1`. -/
@[expose] public def dirichletLNegInt {q : Nat} (n : Nat) (χ : DirichletChar q Rational) : Rational :=
  -(genBernoulli n χ) / ((n : Nat) : Rational)

/-- Exact sample values `L(0, χ₃) = 1/3`, `L(0, χ₄) = 1/2`, `L(-1, χ₅) = -2/5`. -/
public theorem dirichletLNegInt_samples :
    dirichletLNegInt 1 (DirichletChar.mapInt (R := Rational) DirichletChar.chi3) = 1 / 3 ∧
      dirichletLNegInt 1 (DirichletChar.mapInt (R := Rational) DirichletChar.chi4) = 1 / 2 ∧
      dirichletLNegInt 2 (DirichletChar.mapInt (R := Rational) DirichletChar.chi5) = -(2 / 5) := by
  decide +kernel

/-- **Exact parity symmetry of generalized Bernoulli numbers**:
for any `q ≥ 2` and any `χ : DirichletChar q Rational`,
`B_{n, χ} = χ(q - 1) * (-1)^n * B_{n, χ}`. -/
public theorem genBernoulli_parity_symm {q : Nat} (hq : 2 ≤ q) (n : Nat)
    (χ : DirichletChar q Rational) :
    genBernoulli n χ = χ.val (q - 1) * (-1 : Rational) ^ n * genBernoulli n χ := by
  unfold genBernoulli
  have hSum :
      Prefix.prefixSum q (fun a => χ.val a * bernoulliPoly n (((a : Nat) : Rational) / ((q : Nat) : Rational))) =
      χ.val (q - 1) * (-1 : Rational) ^ n *
        Prefix.prefixSum q (fun a => χ.val a * bernoulliPoly n (((a : Nat) : Rational) / ((q : Nat) : Rational))) := by
    have h0 : χ.val 0 = 0 := χ.val_zero_of_two_le hq
    cases q with
    | zero => omega0
    | succ q' =>
        rw [Prefix.prefixSum_succ, h0, MulZeroClass.zero_mul, _root_.zero_add,
          prefixSum_eq_sumFin_rat]
        let rev : Data.Fin.Bijection q' q' := {
          forward := fun i => ⟨q' - 1 - i.val, by omega0⟩
          backward := fun j => ⟨q' - 1 - j.val, by omega0⟩
          backward_forward := fun i => by apply _root_.Fin.ext; change q' - 1 - (q' - 1 - i.val) = i.val; omega0
          forward_backward := fun j => by apply _root_.Fin.ext; change q' - 1 - (q' - 1 - j.val) = j.val; omega0
        }
        have hDist :
            χ.val (q' + 1 - 1) * (-1 : Rational) ^ n *
              Fin.sumFin (fun i : _root_.Fin q' =>
                χ.val (i.val + 1) * bernoulliPoly n (((i.val + 1 : Nat) : Rational) / ((q' + 1 : Nat) : Rational))) =
            Fin.sumFin (fun i : _root_.Fin q' =>
              χ.val (q' + 1 - 1) * (-1 : Rational) ^ n *
                (χ.val (i.val + 1) *
                  bernoulliPoly n (((i.val + 1 : Nat) : Rational) / ((q' + 1 : Nat) : Rational)))) := by
          have go : ∀ (m : Nat) (f : _root_.Fin m → Rational),
              χ.val (q' + 1 - 1) * (-1 : Rational) ^ n * Fin.sumFin f =
                Fin.sumFin (fun i => χ.val (q' + 1 - 1) * (-1 : Rational) ^ n * f i) := by
            intro m; induction m with
            | zero => intro _; change _ * (0 : Rational) = 0; ring1
            | succ k ih => intro f; rw [Fin.sumFin_succ, Fin.sumFin_succ, _root_.mul_add, ih]
          exact go q' _
        rw [hDist, ← Fin.sumFin_bijection rev]
        apply Fin.sumFin_congr; intro i
        have hIdx : (rev.forward i).val + 1 = (q' + 1) - (i.val + 1) := by
          change (q' - 1 - i.val) + 1 = q' + 1 - (i.val + 1); omega0
        rw [hIdx, χ.val_sub_eq_mul_parity (by omega0)]
        have hQNZ : ((q' + 1 : Nat) : Rational) ≠ 0 := natCast_rat_ne_zero (by omega0)
        have hFrac : (((q' + 1 - (i.val + 1) : Nat) : Rational) / ((q' + 1 : Nat) : Rational)) =
            1 - (((i.val + 1 : Nat) : Rational) / ((q' + 1 : Nat) : Rational)) := by
          have hAddNat : (q' + 1 - (i.val + 1)) + (i.val + 1) = q' + 1 := by omega0
          have hAddRat : ((q' + 1 - (i.val + 1) : Nat) : Rational) + ((i.val + 1 : Nat) : Rational) =
              ((q' + 1 : Nat) : Rational) := by rw [← NatCast.add, hAddNat]
          have hSubRat : ((q' + 1 - (i.val + 1) : Nat) : Rational) =
              ((q' + 1 : Nat) : Rational) - ((i.val + 1 : Nat) : Rational) := by
            calc ((q' + 1 - (i.val + 1) : Nat) : Rational) =
                  (((q' + 1 - (i.val + 1) : Nat) : Rational) + ((i.val + 1 : Nat) : Rational)) -
                    ((i.val + 1 : Nat) : Rational) := by ring1
              _ = ((q' + 1 : Nat) : Rational) - ((i.val + 1 : Nat) : Rational) := by rw [hAddRat]
          rw [hSubRat]
          set Q := ((q' + 1 : Nat) : Rational)
          set A := ((i.val + 1 : Nat) : Rational)
          change (Q - A) * Q⁻¹ = 1 - A * Q⁻¹
          have hInv : Q * Q⁻¹ = 1 := by
            have h := div_mul_cancel_of_ne (1 : Rational) Q hQNZ
            change (1 * Q⁻¹) * Q = 1 at h
            calc Q * Q⁻¹ = (1 * Q⁻¹) * Q := by ring1
              _ = 1 := h
          calc (Q - A) * Q⁻¹ = Q * Q⁻¹ - A * Q⁻¹ := by ring1
            _ = 1 - A * Q⁻¹ := by rw [hInv]
        rw [hFrac, bernoulliPoly_one_sub n]; ring1
  calc
    ((q : Nat) : Rational) ^ (n - 1) *
        Prefix.prefixSum q (fun a => χ.val a * bernoulliPoly n (((a : Nat) : Rational) / ((q : Nat) : Rational))) =
      ((q : Nat) : Rational) ^ (n - 1) * (χ.val (q - 1) * (-1 : Rational) ^ n *
        Prefix.prefixSum q (fun a => χ.val a * bernoulliPoly n (((a : Nat) : Rational) / ((q : Nat) : Rational)))) := by
        rw [← hSum]
    _ = _ := by ring1

/-- **Exact trivial zeros of Dirichlet `L`-functions at non-positive integers**:
whenever `q ≥ 2` and `χ(q - 1) * (-1)^n = -1` (i.e., `χ` even and `n` odd, or `χ` odd and `n`
even), `B_{n, χ} = 0` and `L(1 - n, χ) = 0`. -/
public theorem dirichletLNegInt_trivial_zero {q : Nat} (hq : 2 ≤ q) (n : Nat)
    (χ : DirichletChar q Rational) (hOpp : χ.val (q - 1) * (-1 : Rational) ^ n = -1) :
    dirichletLNegInt n χ = 0 := by
  have hSym := genBernoulli_parity_symm hq n χ
  rw [hOpp] at hSym
  have h2 : (2 : Rational) * genBernoulli n χ = 0 := by
    calc (2 : Rational) * genBernoulli n χ =
          genBernoulli n χ - (-1 : Rational) * genBernoulli n χ := by ring1
      _ = genBernoulli n χ - genBernoulli n χ := by rw [← hSym]
      _ = 0 := by ring1
  have h2NZ : (2 : Rational) ≠ 0 := by decide +kernel
  have hB0 : genBernoulli n χ = 0 := by
    have hDiv : ((2 : Rational) * genBernoulli n χ) / 2 = 0 := by
      rw [h2]; change (0 : Rational) * _ = 0; ring1
    rw [rat_mul_div_cancel _ 2 h2NZ] at hDiv
    exact hDiv
  unfold dirichletLNegInt
  rw [hB0]; change -(0 : Rational) * _ = 0; ring1

end Purelib.NumberTheory.Dirichlet
