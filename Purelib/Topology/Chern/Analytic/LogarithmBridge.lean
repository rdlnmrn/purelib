module

public import Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample
public import Purelib.Approximation.Rational.Pi.Endpoint
public import Purelib.Approximation.Rational.Pi.Source
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Bounds.Abs
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Topology.Chern.DiscreteChern
public import Purelib.Topology.Chern.RayCocycle
public import Purelib.Topology.Chern.TorusGrid
import Purelib.Approximation.Rat.Logarithm.Horner.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.Map
import Purelib.Data.List.Range.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Grid.Uniform

/-!
# Charted-logarithm bridge and FHS Berry-curvature agreement

Defines the exact rational Darboux integral `atanMid` of `1 / (1 + s²)` (matching
`Purelib.Approximation.Rational.Pi.Endpoint` at `s = 1` and agreeing operationally with
the imaginary part of Purelib's CCL local complex logarithm
`Purelib.Approximation.Gaussian.Logarithm.Local.Horner.Sample`), constructs the
principal argument `principalImLog z N ∈ (-π, π]` on `ℚ(i)ˣ`, proves the exact
cocycle-to-logarithm law
`Im log(u v) = Im log(u) + Im log(v) - 2π · w(u, v)` to every requested rational
accuracy `ε > 0`, and proves that the purely rational integer
`discreteChern cfg` equals the classical Fukui–Hatsugai–Suzuki (FHS) curvature sum
`(1 / 2π) ∑_□ Im log(h_□)` to arbitrary rational precision.
-/

namespace Purelib.Topology.Chern.Analytic.LogarithmBridge

open Purelib.Approximation.Gaussian.Logarithm.Local.Horner
open Purelib.Approximation.Rat.Logarithm.Horner.Basic
open Purelib.Approximation.Rational.Pi
open Purelib.Data.Gaussian.Basic (Canonical conj)
open Purelib.Data.Gaussian.Constants (imaginaryUnit)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint)
open Purelib.Data.List.Range.Basic (mem_range range_succ range_succ_eq_map)
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.Abs
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Grid.Uniform (point)
open Purelib.Topology.Chern.DiscreteChern
open Purelib.Topology.Chern.RayCocycle
open Purelib.Topology.Chern.TorusGrid
open Purelib.Data.Gaussian.Field renaming mul_inv → g_mul_inv,
  mul_right_cancel_of_ne → g_mul_right_cancel_of_ne, mul_ne_zero_direct → g_mul_ne_zero_direct,
  inv_ne_zero_direct → g_inv_ne_zero_direct

private theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rational) < (n : Rational) :=
  Fraction.Cast.Order.natCast_pos_direct hn

private theorem rat_natCast_le {a b : Nat} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  Fraction.Cast.Order.natCast_le_direct h

private theorem rat_natCast_lt {a b : Nat} (h : a < b) : (a : Rational) < (b : Rational) :=
  Fraction.Cast.Order.natCast_lt_direct h

private theorem rat_intCast_le {a b : Int} (h : a ≤ b) : (a : Rational) ≤ (b : Rational) :=
  (Fraction.Cast.Order.intCast_le_intCast_iff_direct a b).mpr h

private theorem rat_intCast_neg (a : Int) : ((-a : Int) : Rational) = -((a : Int) : Rational) := by
  have h := Fraction.Cast.intCast_add_direct a (-a)
  have h0 : a + (-a) = 0 := by omega0
  rw [h0] at h
  have hz : ((0 : Int) : Rational) = 0 := by decide +kernel
  rw [hz] at h
  have h1 := congrArg (· - ((a : Int) : Rational)) h
  have hL : (0 : Rational) - ((a : Int) : Rational) = -((a : Int) : Rational) := by ring1
  have hR : ((a : Int) : Rational) + ((-a : Int) : Rational) - ((a : Int) : Rational) =
      ((-a : Int) : Rational) := by ring1
  rw [hL, hR] at h1
  exact h1.symm

private theorem rat_intCast_sub (a b : Int) :
    ((a - b : Int) : Rational) = ((a : Int) : Rational) - ((b : Int) : Rational) := by
  have heq : a - b = a + (-b) := by omega0
  rw [heq, Fraction.Cast.intCast_add_direct, rat_intCast_neg]
  ring1

private theorem rat_div_self {a : Rational} (ha : a ≠ 0) : a / a = 1 := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  exact Fraction.Field.mul_inv_cancel a ha

private theorem rat_div_one (a : Rational) : a / 1 = a := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have h : (1 : Rational)⁻¹ = 1 := by decide +kernel
  rw [h]; ring1

private theorem rat_div_pow (a b : Rational) (k : Nat) : (a / b) ^ k = a ^ k / b ^ k := by
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_pow_direct,
    ← Fraction.Field.inv_pow_direct, ← Fraction.Field.div_eq_mul_inv_direct]

private theorem rat_mul_left_cancel {a b c : Rational} (hc : c ≠ 0) (h : c * a = c * b) : a = b := by
  apply Fraction.Field.mul_right_cancel_of_ne hc
  have hL : a * c = c * a := by ring1
  have hR : b * c = c * b := by ring1
  rw [hL, hR]; exact h

private theorem rat_add_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) : 0 < a + b :=
  Arithmetic.add_pos_of_pos_of_nonneg_direct ha hb.le

private theorem rat_add_mul (a b c : Rational) : (a + b) * c = a * c + b * c := by ring1

private theorem rat_sub_mul (a b c : Rational) : (a - b) * c = a * c - b * c := by ring1

private theorem rat_add_le_add_right {a b : Rational} (h : a ≤ b) (c : Rational) :
    a + c ≤ b + c :=
  Arithmetic.add_le_add_right_direct h c

private theorem rat_add_le_add_left {a b : Rational} (h : a ≤ b) (c : Rational) :
    c + a ≤ c + b := by
  have h1 := Arithmetic.add_le_add_right_direct h c
  have hL : a + c = c + a := by ring1
  have hR : b + c = c + b := by ring1
  rw [hL, hR] at h1
  exact h1

private theorem rat_add_lt_add_left {a b : Rational} (h : a < b) (c : Rational) :
    c + a < c + b := by
  have h1 := Arithmetic.add_lt_add_right_direct h c
  have hL : a + c = c + a := by ring1
  have hR : b + c = c + b := by ring1
  rw [hL, hR] at h1
  exact h1

private theorem rat_add_lt_add {a b c d : Rational} (h1 : a < b) (h2 : c < d) :
    a + c < b + d :=
  Arithmetic.add_lt_add_direct h1 h2

private theorem rat_half_mul_two (x : Rational) : (x + x) * (1 / 2 : Rational) = x := by
  have h : (1 / 2 : Rational) * 2 = 1 := by decide +kernel
  calc
    (x + x) * (1 / 2 : Rational) = ((1 / 2 : Rational) * 2) * x := by ring1
    _ = 1 * x := by rw [h]
    _ = x := by ring1

private theorem rat_div_two_eq_mul_half (x : Rational) : x * (1 / 2 : Rational) = x / 2 := by
  have h : (1 / 2 : Rational) = (2 : Rational)⁻¹ := by decide +kernel
  rw [h, ← Fraction.Field.div_eq_mul_inv_direct]

private theorem rat_quarter_mul_four (x : Rational) : (1 / 4 : Rational) * (4 * x) = x := by
  have h : (1 / 4 : Rational) * 4 = 1 := by decide +kernel
  calc
    (1 / 4 : Rational) * (4 * x) = ((1 / 4 : Rational) * 4) * x := by ring1
    _ = 1 * x := by rw [h]
    _ = x := by ring1

private theorem rat_four_mul_div_four (x : Rational) : (4 * x) / 4 = x := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have h : (4 : Rational) * (4 : Rational)⁻¹ = 1 := by decide +kernel
  calc
    4 * x * (4 : Rational)⁻¹ = (4 * (4 : Rational)⁻¹) * x := by ring1
    _ = 1 * x := by rw [h]
    _ = x := by ring1

private theorem rat_four_mul_div_two (x : Rational) : (4 * x) / 2 = 2 * x := by
  rw [Fraction.Field.div_eq_mul_inv_direct]
  have h : (4 : Rational) * (2 : Rational)⁻¹ = 2 := by decide +kernel
  calc
    4 * x * (2 : Rational)⁻¹ = (4 * (2 : Rational)⁻¹) * x := by ring1
    _ = 2 * x := by rw [h]

private theorem rat_lt_of_sub_pos {a b : Rational} (h : 0 < b - a) : a < b := by
  have h1 := Arithmetic.add_lt_add_right_direct h a
  have hL : (0 : Rational) + a = a := by ring1
  have hR : (b - a) + a = b := by ring1
  rw [hL, hR] at h1
  exact h1

private theorem rat_sub_pos_of_lt {a b : Rational} (h : a < b) : 0 < b - a := by
  have h1 := Arithmetic.add_lt_add_right_direct h (-a)
  have hL : a + (-a) = 0 := by ring1
  have hR : b + (-a) = b - a := by ring1
  rw [hL, hR] at h1
  exact h1

private theorem rat_sub_nonneg_of_le {a b : Rational} (h : a ≤ b) : 0 ≤ b - a :=
  Arithmetic.sub_nonneg_direct h

private theorem rat_le_of_sub_nonneg {a b : Rational} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := Arithmetic.add_le_add_right_direct h a
  have hL : (0 : Rational) + a = a := by ring1
  have hR : (b - a) + a = b := by ring1
  rw [hL, hR] at h1
  exact h1

private theorem rat_abs_le_iff {x b : Rational} :
    Fraction.abs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  constructor
  · intro h
    change max x (-x) ≤ b at h
    have hx : x ≤ b := (Basic.le_max_left x (-x)).trans h
    have hnx : -x ≤ b := (Basic.le_max_right x (-x)).trans h
    have hnb : -b ≤ x := by
      have h1 := Arithmetic.neg_le_neg_direct hnx
      have h2 : -(-x) = x := by ring1
      rw [h2] at h1
      exact h1
    exact ⟨hnb, hx⟩
  · rintro ⟨h1, h2⟩
    change max x (-x) ≤ b
    have hnx : -x ≤ b := by
      have h3 := Arithmetic.neg_le_neg_direct h1
      have h4 : -(-b) = b := by ring1
      rw [h4] at h3
      exact h3
    exact Basic.max_le h2 hnx

private theorem rat_abs_add_le (x y : Rational) :
    Fraction.abs (x + y) ≤ Fraction.abs x + Fraction.abs y :=
  abs_add_le_direct x y

private theorem rat_abs_sub_triangle (x y z : Rational) :
    Fraction.abs (x - z) ≤ Fraction.abs (x - y) + Fraction.abs (y - z) := by
  have heq : x - z = (x - y) + (y - z) := by ring1
  rw [heq]
  exact rat_abs_add_le (x - y) (y - z)

private theorem rat_abs_sub_le_of_bounds {x y lo hi : Rational}
    (hx1 : lo ≤ x) (hx2 : x ≤ hi) (hy1 : lo ≤ y) (hy2 : y ≤ hi) :
    Fraction.abs (x - y) ≤ hi - lo := by
  apply rat_abs_le_iff.mpr
  constructor
  · have h1 := Arithmetic.add_le_add_direct hx1 (Arithmetic.neg_le_neg_direct hy2)
    have hL : lo + (-hi) = -(hi - lo) := by ring1
    have hR : x + (-y) = x - y := by ring1
    rw [hL, hR] at h1
    exact h1
  · have h1 := Arithmetic.add_le_add_direct hx2 (Arithmetic.neg_le_neg_direct hy1)
    have hL : x + (-y) = x - y := by ring1
    have hR : hi + (-lo) = hi - lo := by ring1
    rw [hL, hR] at h1
    exact h1

private theorem rat_archimedean (C eps : Rational) (heps : 0 < eps) :
    ∃ N : Nat, 0 < N ∧ C / (N : Rational) < eps := by
  let q := Fraction.abs C / eps
  let r := Fraction.Basic.representative q
  let N : Nat := r.num.natAbs + 1
  have hNpos : 0 < N := Nat.succ_pos _
  refine ⟨N, hNpos, ?_⟩
  have hNratPos : (0 : Rational) < (N : Rational) := rat_natCast_pos hNpos
  have hq_le_natAbs : q ≤ (r.num.natAbs : Rational) := by
    have hnum_le : r.num ≤ (r.num.natAbs : Int) := by
      cases r.num with
      | ofNat m => exact Int.le_refl _
      | negSucc m =>
          have h : Int.negSucc m ≤ ((m + 1 : Nat) : Int) := by
            change Int.NonNeg (((m + 1 : Nat) : Int) - Int.negSucc m)
            have heq : ((m + 1 : Nat) : Int) - Int.negSucc m = ((2 * m + 2 : Nat) : Int) := by omega0
            rw [heq]
            exact Int.NonNeg.mk (2 * m + 2)
          exact h
    have hden_pos : (0 : Rational) < (r.den : Rational) := rat_natCast_pos r.den_pos
    have hden_ge1 : (1 : Rational) ≤ (r.den : Rational) := by
      have h2 := rat_natCast_le (show (1 : Nat) ≤ r.den from r.den_pos)
      have h3 : ((1 : Nat) : Rational) = 1 := by decide +kernel
      rw [h3] at h2
      exact h2
    have hq_eq : q = (r.num : Rational) / (r.den : Rational) :=
      Fraction.Cast.representative_eq_num_div_den q
    rw [hq_eq]
    have hnum_rat : (r.num : Rational) ≤ (((r.num.natAbs : Int) : Rational)) :=
      rat_intCast_le hnum_le
    have hcast_eq : (((r.num.natAbs : Int) : Rational)) = (r.num.natAbs : Rational) := by
      rw [Fraction.Cast.intCast_eq_fromInt, Fraction.Cast.natCast_eq_fromInt]
    rw [hcast_eq] at hnum_rat
    have hnn : (0 : Rational) ≤ (r.num.natAbs : Rational) :=
      rat_natCast_le (Nat.zero_le _)
    have hdiv_le : (r.num : Rational) / (r.den : Rational) ≤
        (r.num.natAbs : Rational) / (r.den : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      exact Arithmetic.mul_le_mul_of_nonneg_right_direct hnum_rat (Field.inv_pos_direct hden_pos).le
    exact hdiv_le.trans (Field.divide_le_self hnn hden_ge1)
  have hq_lt_N : q < (N : Rational) := by
    have hstep : (r.num.natAbs : Rational) < (N : Rational) :=
      rat_natCast_lt (Nat.lt_succ_self _)
    exact hq_le_natAbs.trans_lt hstep
  have hC_le_abs : C ≤ Fraction.abs C := Basic.le_max_left C (-C)
  have hmul : Fraction.abs C < (N : Rational) * eps := by
    have h1 := Arithmetic.mul_lt_mul_of_pos_right_direct hq_lt_N heps
    have hL : q * eps = Fraction.abs C := by
      dsimp only [q]
      exact Fraction.Field.div_mul_cancel_of_ne _ _ heps.ne'
    rw [hL] at h1
    exact h1
  have hC_lt : C < (N : Rational) * eps := hC_le_abs.trans_lt hmul
  have hdiv := Arithmetic.mul_lt_mul_of_pos_right_direct hC_lt (Field.inv_pos_direct hNratPos)
  have hL : C * (N : Rational)⁻¹ = C / (N : Rational) :=
    (Fraction.Field.div_eq_mul_inv_direct C (N : Rational)).symm
  have hR : (N : Rational) * eps * (N : Rational)⁻¹ = eps := by
    have hcancel := Fraction.Field.mul_inv_cancel (N : Rational) hNratPos.ne'
    calc
      (N : Rational) * eps * (N : Rational)⁻¹ = ((N : Rational) * (N : Rational)⁻¹) * eps := by ring1
      _ = 1 * eps := by rw [hcancel]
      _ = eps := by ring1
  rw [hL, hR] at hdiv
  exact hdiv

/-! ## Section 1: Exact rational Darboux integral for `1 / (1 + s²)` -/

public section

/-- The rational arctangent integrand `1 / (1 + s²)` (one quarter of `Pi.Source.value`). -/
@[expose] def atanIntegrand (s : Rational) : Rational :=
  1 / (1 + s ^ 2)

/-- Exact scaling relation to `Purelib.Approximation.Rational.Pi.Source.value`. -/
theorem four_mul_atanIntegrand (s : Rational) :
    4 * atanIntegrand s = Source.value s := by
  unfold atanIntegrand Source.value Source.denominator
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- `atanIntegrand` is strictly positive everywhere. -/
theorem atanIntegrand_pos (s : Rational) : 0 < atanIntegrand s :=
  Field.div_pos_direct (by decide +kernel) (Source.denominator_pos s)

/-- `atanIntegrand` is at most `1` everywhere. -/
theorem atanIntegrand_le_one (s : Rational) : atanIntegrand s ≤ 1 := by
  unfold atanIntegrand
  exact Field.divide_le_self (by decide +kernel) (Source.denominator_lower s)

/-- `atanIntegrand` is antitone on nonnegative rationals. -/
theorem atanIntegrand_antitone {a b : Rational} (ha : 0 ≤ a) (hab : a ≤ b) :
    atanIntegrand b ≤ atanIntegrand a := by
  have h := Source.value_antitone ha hab
  rw [← four_mul_atanIntegrand a, ← four_mul_atanIntegrand b] at h
  have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct h (by decide +kernel : (0 : Rational) ≤ 1 / 4)
  rw [rat_quarter_mul_four, rat_quarter_mul_four] at hmul
  exact hmul

/-- Lower Darboux sum of `atanIntegrand` on a list of sorted nonnegative nodes. -/
@[expose] def darbouxLower : List Rational → Rational
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * atanIntegrand b + darbouxLower (b :: rest)

/-- Upper Darboux sum of `atanIntegrand` on a list of sorted nonnegative nodes. -/
@[expose] def darbouxUpper : List Rational → Rational
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * atanIntegrand a + darbouxUpper (b :: rest)

/-- Strictly increasing nonnegative node list `a₀ < a₁ < ⋯ < a_k` with `0 ≤ a₀`. -/
@[expose] def StrictNonneg : List Rational → Prop
  | [] => True
  | [a] => 0 ≤ a
  | a :: b :: rest => 0 ≤ a ∧ a < b ∧ StrictNonneg (b :: rest)

end

private theorem strictNonneg_tail {a : Rational} {rest : List Rational}
    (h : StrictNonneg (a :: rest)) : StrictNonneg rest := by
  cases rest with
  | nil => trivial
  | cons b tl => exact h.2.2

private theorem strictNonneg_head_nonneg {a : Rational} {rest : List Rational}
    (h : StrictNonneg (a :: rest)) : 0 ≤ a := by
  cases rest with
  | nil => exact h
  | cons b tl => exact h.1

private theorem strictNonneg_mem_ge_head :
    ∀ {a : Rational} {rest : List Rational},
      StrictNonneg (a :: rest) → ∀ {x : Rational}, x ∈ a :: rest → a ≤ x
  | a, [], _, x, hx => by
      cases hx with
      | head => exact Basic.le_refl a
      | tail _ h => cases h
  | a, b :: tl, h, x, hx => by
      cases hx with
      | head => exact Basic.le_refl a
      | tail _ hx' =>
          have hbx : b ≤ x := strictNonneg_mem_ge_head h.2.2 hx'
          exact h.2.1.le.trans hbx

private theorem strictNonneg_head_not_mem_tail :
    ∀ {a : Rational} {rest : List Rational},
      StrictNonneg (a :: rest) → a ∉ rest
  | _, [], _, hmem => by cases hmem
  | a, b :: tl, h, hmem => by
      have hba : b ≤ a := strictNonneg_mem_ge_head h.2.2 hmem
      exact h.2.1.2 hba

private theorem strictNonneg_eq_of_mem_iff :
    ∀ {xs ys : List Rational},
      StrictNonneg xs → StrictNonneg ys → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hiff => by
      have hy : y ∈ ([] : List Rational) := (hiff y).mpr List.mem_cons_self
      cases hy
  | x :: xs, [], _, _, hiff => by
      have hx : x ∈ ([] : List Rational) := (hiff x).mp List.mem_cons_self
      cases hx
  | x :: xs, y :: ys, hxs, hys, hiff => by
      have hx_in_y : x ∈ y :: ys := (hiff x).mp List.mem_cons_self
      have hy_in_x : y ∈ x :: xs := (hiff y).mpr List.mem_cons_self
      have hxy : y ≤ x := strictNonneg_mem_ge_head hys hx_in_y
      have hyx : x ≤ y := strictNonneg_mem_ge_head hxs hy_in_x
      have hhead : x = y := Basic.le_antisymm x y hyx hxy
      subst hhead
      have htail : ∀ z, z ∈ xs ↔ z ∈ ys := by
        intro z
        constructor
        · intro hz
          have hz' : z ∈ x :: ys := (hiff z).mp (List.mem_cons_of_mem x hz)
          cases hz' with
          | head => exact False.elim (strictNonneg_head_not_mem_tail hxs hz)
          | tail _ h => exact h
        · intro hz
          have hz' : z ∈ x :: xs := (hiff z).mpr (List.mem_cons_of_mem x hz)
          cases hz' with
          | head => exact False.elim (strictNonneg_head_not_mem_tail hys hz)
          | tail _ h => exact h
      exact congrArg (List.cons x)
        (strictNonneg_eq_of_mem_iff (strictNonneg_tail hxs) (strictNonneg_tail hys) htail)

/-- Lower Darboux sum never exceeds the upper Darboux sum on a sorted nonnegative list. -/
public theorem darbouxLower_le_upper :
    ∀ {xs : List Rational}, StrictNonneg xs → darbouxLower xs ≤ darbouxUpper xs
  | [], _ => Basic.le_refl 0
  | [_], _ => Basic.le_refl 0
  | a :: b :: rest, h => by
      change (b - a) * atanIntegrand b + darbouxLower (b :: rest) ≤
        (b - a) * atanIntegrand a + darbouxUpper (b :: rest)
      have hba : 0 ≤ b - a := rat_sub_nonneg_of_le h.2.1.le
      have hf : atanIntegrand b ≤ atanIntegrand a := atanIntegrand_antitone h.1 h.2.1.le
      have hcell := Arithmetic.mul_le_mul_of_nonneg_left_direct hf hba
      exact Arithmetic.add_le_add_direct hcell (darbouxLower_le_upper h.2.2)

/-- Deduplicating sorted insertion into a strictly increasing list. -/
private def insertNode (x : Rational) : List Rational → List Rational
  | [] => [x]
  | a :: rest =>
      if x < a then x :: a :: rest
      else if x = a then a :: rest
      else a :: insertNode x rest

private theorem mem_insertNode (x : Rational) :
    ∀ (xs : List Rational) (z : Rational), z ∈ insertNode x xs ↔ z = x ∨ z ∈ xs
  | [], z => by
      constructor
      · intro hz
        cases hz with
        | head => exact Or.inl rfl
        | tail _ h => cases h
      · intro h
        cases h with
        | inl heq => subst heq; exact List.mem_cons_self
        | inr hmem => cases hmem
  | a :: rest, z => by
      unfold insertNode
      by_cases hlt : x < a
      · rw [ite_eq_left hlt]
        constructor
        · intro hz
          cases hz with
          | head => exact Or.inl rfl
          | tail _ h => exact Or.inr h
        · intro h
          cases h with
          | inl heq => subst heq; exact List.mem_cons_self
          | inr hmem => exact List.mem_cons_of_mem x hmem
      · rw [ite_eq_right hlt]
        by_cases heq : x = a
        · rw [ite_eq_left heq]
          subst heq
          constructor
          · intro hz; exact Or.inr hz
          · intro h
            cases h with
            | inl hzx => subst hzx; exact List.mem_cons_self
            | inr hmem => exact hmem
        · rw [ite_eq_right heq]
          constructor
          · intro hz
            cases hz with
            | head => exact Or.inr List.mem_cons_self
            | tail _ h =>
                cases (mem_insertNode x rest z).mp h with
                | inl hzx => exact Or.inl hzx
                | inr hmem => exact Or.inr (List.mem_cons_of_mem a hmem)
          · intro h
            cases h with
            | inl hzx =>
                exact List.mem_cons_of_mem a ((mem_insertNode x rest z).mpr (Or.inl hzx))
            | inr hmem =>
                cases hmem with
                | head => exact List.mem_cons_self
                | tail _ hr =>
                    exact List.mem_cons_of_mem a ((mem_insertNode x rest z).mpr (Or.inr hr))

private theorem strictNonneg_insertNode (x : Rational) (hx : 0 ≤ x) :
    ∀ {xs : List Rational}, StrictNonneg xs → StrictNonneg (insertNode x xs)
  | [], _ => hx
  | [a], ha => by
      unfold insertNode
      by_cases hlt : x < a
      · rw [ite_eq_left hlt]; exact ⟨hx, hlt, ha⟩
      · rw [ite_eq_right hlt]
        by_cases heq : x = a
        · rw [ite_eq_left heq]; exact ha
        · rw [ite_eq_right heq]
          have hax : a < x := by
            rcases lt_trichotomy x a with h1 | h2 | h3
            · exact False.elim (hlt h1)
            · exact False.elim (heq h2)
            · exact h3
          exact ⟨ha, hax, hx⟩
  | a :: b :: rest, h => by
      unfold insertNode
      by_cases hlt : x < a
      · rw [ite_eq_left hlt]; exact ⟨hx, hlt, h⟩
      · rw [ite_eq_right hlt]
        by_cases heq : x = a
        · rw [ite_eq_left heq]; exact h
        · rw [ite_eq_right heq]
          have hax : a < x := by
            rcases lt_trichotomy x a with h1 | h2 | h3
            · exact False.elim (hlt h1)
            · exact False.elim (heq h2)
            · exact h3
          have hsub : StrictNonneg (insertNode x (b :: rest)) :=
            strictNonneg_insertNode x hx h.2.2
          unfold insertNode at hsub ⊢
          by_cases hxb : x < b
          · rw [ite_eq_left hxb] at hsub ⊢
            exact ⟨h.1, hax, hsub⟩
          · rw [ite_eq_right hxb] at hsub ⊢
            by_cases hxbe : x = b
            · rw [ite_eq_left hxbe] at hsub ⊢
              exact ⟨h.1, h.2.1, hsub⟩
            · rw [ite_eq_right hxbe] at hsub ⊢
              exact ⟨h.1, h.2.1, hsub⟩

/-- Inserting an interior node (`a ≤ x ≤ last`) increases `darbouxLower` and decreases `darbouxUpper`. -/
private theorem insertNode_refines (x : Rational) :
    ∀ {xs : List Rational}, StrictNonneg xs →
      (∃ a, a ∈ xs ∧ a ≤ x) → (∃ b, b ∈ xs ∧ x ≤ b) →
      darbouxLower xs ≤ darbouxLower (insertNode x xs) ∧
      darbouxUpper (insertNode x xs) ≤ darbouxUpper xs
  | [], _, ⟨_, hmem, _⟩, _ => by cases hmem
  | [a], _, ⟨a', ha', hle⟩, ⟨b', hb', hge⟩ => by
      have hae : a' = a := by
        cases ha' with
        | head => rfl
        | tail _ h => cases h
      have hbe : b' = a := by
        cases hb' with
        | head => rfl
        | tail _ h => cases h
      rw [hae] at hle
      rw [hbe] at hge
      have hxa : x = a := Basic.le_antisymm x a hge hle
      unfold insertNode
      have hnotlt : ¬ x < a := by rw [hxa]; exact lt_irrefl a
      rw [ite_eq_right hnotlt, ite_eq_left hxa]
      exact ⟨Basic.le_refl 0, Basic.le_refl 0⟩
  | a :: b :: rest, h, ⟨a', ha', hle⟩, ⟨b', hb', hge⟩ => by
      have ha_le_x : a ≤ x := (strictNonneg_mem_ge_head h ha').trans hle
      have hnotlt : ¬ x < a := fun hlt => hlt.2 ha_le_x
      unfold insertNode
      rw [ite_eq_right hnotlt]
      by_cases hxa : x = a
      · rw [ite_eq_left hxa]
        exact ⟨Basic.le_refl _, Basic.le_refl _⟩
      · rw [ite_eq_right hxa]
        have hax : a < x := ⟨ha_le_x, fun hba => hxa (Basic.le_antisymm x a hba ha_le_x)⟩
        by_cases hxb : x < b
        · have hstep : insertNode x (b :: rest) = x :: b :: rest := by
            unfold insertNode; rw [ite_eq_left hxb]
          rw [hstep]
          have hxa_nn : 0 ≤ x - a := rat_sub_nonneg_of_le hax.le
          have hbx_nn : 0 ≤ b - x := rat_sub_nonneg_of_le hxb.le
          have hx_nn : 0 ≤ x := h.1.trans hax.le
          have hfb_le_fx : atanIntegrand b ≤ atanIntegrand x := atanIntegrand_antitone hx_nn hxb.le
          have hfx_le_fa : atanIntegrand x ≤ atanIntegrand a := atanIntegrand_antitone h.1 hax.le
          constructor
          · change (b - a) * atanIntegrand b + darbouxLower (b :: rest) ≤
              (x - a) * atanIntegrand x + ((b - x) * atanIntegrand b + darbouxLower (b :: rest))
            have hcell : (b - a) * atanIntegrand b ≤
                (x - a) * atanIntegrand x + (b - x) * atanIntegrand b := by
              have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hfb_le_fx hxa_nn
              have h2 := rat_add_le_add_right h1 ((b - x) * atanIntegrand b)
              have hL : (x - a) * atanIntegrand b + (b - x) * atanIntegrand b =
                  (b - a) * atanIntegrand b := by ring1
              rw [hL] at h2
              exact h2
            have h3 := rat_add_le_add_right hcell (darbouxLower (b :: rest))
            have hR : ((x - a) * atanIntegrand x + (b - x) * atanIntegrand b) +
                darbouxLower (b :: rest) =
                (x - a) * atanIntegrand x + ((b - x) * atanIntegrand b + darbouxLower (b :: rest)) := by
              ring1
            rw [hR] at h3
            exact h3
          · change (x - a) * atanIntegrand a + ((b - x) * atanIntegrand x + darbouxUpper (b :: rest)) ≤
              (b - a) * atanIntegrand a + darbouxUpper (b :: rest)
            have hcell : (x - a) * atanIntegrand a + (b - x) * atanIntegrand x ≤
                (b - a) * atanIntegrand a := by
              have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hfx_le_fa hbx_nn
              have h2 := rat_add_le_add_left h1 ((x - a) * atanIntegrand a)
              have hR : (x - a) * atanIntegrand a + (b - x) * atanIntegrand a =
                  (b - a) * atanIntegrand a := by ring1
              rw [hR] at h2
              exact h2
            have h3 := rat_add_le_add_right hcell (darbouxUpper (b :: rest))
            have hL : ((x - a) * atanIntegrand a + (b - x) * atanIntegrand x) +
                darbouxUpper (b :: rest) =
                (x - a) * atanIntegrand a + ((b - x) * atanIntegrand x + darbouxUpper (b :: rest)) := by
              ring1
            rw [hL] at h3
            exact h3
        · by_cases hxbe : x = b
          · have hstep : insertNode x (b :: rest) = b :: rest := by
              unfold insertNode; rw [ite_eq_right hxb, ite_eq_left hxbe]
            rw [hstep]
            exact ⟨Basic.le_refl _, Basic.le_refl _⟩
          · have hbx : b < x := by
              rcases lt_trichotomy x b with h1 | h2 | h3
              · exact False.elim (hxb h1)
              · exact False.elim (hxbe h2)
              · exact h3
            have hstep : insertNode x (b :: rest) = b :: insertNode x rest := by
              change (if x < b then x :: b :: rest else if x = b then b :: rest else b :: insertNode x rest) = _
              rw [ite_eq_right hxb, ite_eq_right hxbe]
            have hb_in : ∃ c, c ∈ b :: rest ∧ x ≤ c := by
              cases hb' with
              | head => exact False.elim (hax.2 hge)
              | tail _ hmem => exact ⟨b', hmem, hge⟩
            have ih := insertNode_refines x h.2.2 ⟨b, List.mem_cons_self, hbx.le⟩ hb_in
            rw [hstep] at ih ⊢
            constructor
            · change (b - a) * atanIntegrand b + darbouxLower (b :: rest) ≤
                (b - a) * atanIntegrand b + darbouxLower (b :: insertNode x rest)
              exact rat_add_le_add_left ih.1 _
            · change (b - a) * atanIntegrand a + darbouxUpper (b :: insertNode x rest) ≤
                (b - a) * atanIntegrand a + darbouxUpper (b :: rest)
              exact rat_add_le_add_left ih.2 _

private def insertAll : List Rational → List Rational → List Rational
  | [], ys => ys
  | x :: xs, ys => insertNode x (insertAll xs ys)

private theorem mem_insertAll :
    ∀ (xs ys : List Rational) (z : Rational), z ∈ insertAll xs ys ↔ z ∈ xs ∨ z ∈ ys
  | [], ys, z => by
      constructor
      · intro h; exact Or.inr h
      · intro h; cases h with | inl h0 => cases h0 | inr h1 => exact h1
  | x :: xs, ys, z => by
      constructor
      · intro h
        cases (mem_insertNode x (insertAll xs ys) z).mp h with
        | inl heq => subst heq; exact Or.inl List.mem_cons_self
        | inr h1 =>
            cases (mem_insertAll xs ys z).mp h1 with
            | inl h2 => exact Or.inl (List.mem_cons_of_mem x h2)
            | inr h3 => exact Or.inr h3
      · intro h
        apply (mem_insertNode x (insertAll xs ys) z).mpr
        cases h with
        | inl h1 =>
            cases h1 with
            | head => exact Or.inl rfl
            | tail _ h2 => exact Or.inr ((mem_insertAll xs ys z).mpr (Or.inl h2))
        | inr h3 => exact Or.inr ((mem_insertAll xs ys z).mpr (Or.inr h3))

private theorem strictNonneg_insertAll :
    ∀ {xs ys : List Rational},
      (∀ x ∈ xs, 0 ≤ x) → StrictNonneg ys → StrictNonneg (insertAll xs ys)
  | [], _, _, hys => hys
  | x :: _xs, _ys, hxs, hys =>
      strictNonneg_insertNode x (hxs x List.mem_cons_self)
        (strictNonneg_insertAll (fun z hz => hxs z (List.mem_cons_of_mem x hz)) hys)

private theorem insertAll_refines :
    ∀ {xs ys : List Rational},
      StrictNonneg ys →
      (∀ x ∈ xs, (∃ a, a ∈ ys ∧ a ≤ x) ∧ (∃ b, b ∈ ys ∧ x ≤ b)) →
      darbouxLower ys ≤ darbouxLower (insertAll xs ys) ∧
      darbouxUpper (insertAll xs ys) ≤ darbouxUpper ys
  | [], _ys, _, _ => ⟨Basic.le_refl _, Basic.le_refl _⟩
  | x :: xs, ys, hys, hbounds => by
      have hxs_nn : ∀ z ∈ xs, 0 ≤ z := by
        intro z hz
        obtain ⟨⟨a, ha, haz⟩, _⟩ := hbounds z (List.mem_cons_of_mem x hz)
        have ha_nn : 0 ≤ a := by
          cases ys with
          | nil => cases ha
          | cons y0 tl => exact (strictNonneg_head_nonneg hys).trans (strictNonneg_mem_ge_head hys ha)
        exact ha_nn.trans haz
      have htail := insertAll_refines hys (fun z hz => hbounds z (List.mem_cons_of_mem x hz))
      have hmerged_sn : StrictNonneg (insertAll xs ys) := strictNonneg_insertAll hxs_nn hys
      obtain ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩ := hbounds x List.mem_cons_self
      have hstep := insertNode_refines x hmerged_sn
        ⟨a, (mem_insertAll xs ys a).mpr (Or.inr ha), hax⟩
        ⟨b, (mem_insertAll xs ys b).mpr (Or.inr hb), hxb⟩
      exact ⟨htail.1.trans hstep.1, hstep.2.trans htail.2⟩

/-- Common-refinement overlap: any two strictly increasing partitions of the same interval `[a, b]`
have overlapping Darboux brackets (`darbouxLower P ≤ darbouxUpper Q`). -/
public theorem darboux_common_refinement {P Q : List Rational} {a b : Rational}
    (hP : StrictNonneg P) (hQ : StrictNonneg Q)
    (haP : a ∈ P) (hbP : b ∈ P) (hPbounds : ∀ x ∈ P, a ≤ x ∧ x ≤ b)
    (haQ : a ∈ Q) (hbQ : b ∈ Q) (hQbounds : ∀ x ∈ Q, a ≤ x ∧ x ≤ b) :
    darbouxLower P ≤ darbouxUpper Q := by
  have ha_nn : 0 ≤ a := by
    cases P with
    | nil => cases haP
    | cons p0 tl => exact (strictNonneg_head_nonneg hP).trans (strictNonneg_mem_ge_head hP haP)
  have hP_nn : ∀ x ∈ P, 0 ≤ x := fun x hx => ha_nn.trans (hPbounds x hx).1
  have hQ_nn : ∀ x ∈ Q, 0 ≤ x := fun x hx => ha_nn.trans (hQbounds x hx).1
  have hPQ_eq : insertAll P Q = insertAll Q P := by
    apply strictNonneg_eq_of_mem_iff
      (strictNonneg_insertAll hP_nn hQ) (strictNonneg_insertAll hQ_nn hP)
    intro z
    exact ⟨fun hz => (mem_insertAll Q P z).mpr ((mem_insertAll P Q z).mp hz).symm,
           fun hz => (mem_insertAll P Q z).mpr ((mem_insertAll Q P z).mp hz).symm⟩
  have hrefP := insertAll_refines hP
    (fun x hx => ⟨⟨a, haP, (hQbounds x hx).1⟩, ⟨b, hbP, (hQbounds x hx).2⟩⟩)
  have hrefQ := insertAll_refines hQ
    (fun x hx => ⟨⟨a, haQ, (hPbounds x hx).1⟩, ⟨b, hbQ, (hPbounds x hx).2⟩⟩)
  have hsn := strictNonneg_insertAll hP_nn hQ
  calc
    darbouxLower P ≤ darbouxLower (insertAll Q P) := hrefP.1
    _ = darbouxLower (insertAll P Q) := by rw [hPQ_eq]
    _ ≤ darbouxUpper (insertAll P Q) := darbouxLower_le_upper hsn
    _ ≤ darbouxUpper Q := hrefQ.2

/-! ## Section 2: Uniform partitions, `atanMid`, and exact link to `Pi.Endpoint` -/

public section

/-- Uniform `n`-cell node list `[a + (k/n)(b - a)]_{k=0..n}` (`n ≥ 1`). -/
@[expose] def uniformNodes (a b : Rational) (n : Nat) : List Rational :=
  (List.range (n + 1)).map (fun k : Nat => a + ((k : Rational) / (n : Rational)) * (b - a))

/-- Lower Darboux sum of `1/(1+s²)` on `[a, b]` with `n` uniform cells (`0` if `n = 0`). -/
@[expose] def atanLower (a b : Rational) (n : Nat) : Rational :=
  if n = 0 then 0 else darbouxLower (uniformNodes a b n)

/-- Upper Darboux sum of `1/(1+s²)` on `[a, b]` with `n` uniform cells (`0` if `n = 0`). -/
@[expose] def atanUpper (a b : Rational) (n : Nat) : Rational :=
  if n = 0 then 0 else darbouxUpper (uniformNodes a b n)

/-- Midpoint rational approximation of `∫_a^b ds / (1 + s²)` with `n` uniform cells. -/
@[expose] def atanMid (a b : Rational) (n : Nat) : Rational :=
  (atanLower a b n + atanUpper a b n) / 2

/-- Rational approximation `π_N = 4 * ∫_0^1 ds/(1+s²)` using `N` uniform cells. -/
@[expose] def piApprox (n : Nat) : Rational :=
  4 * atanMid 0 1 n

end

private theorem uniformNodes_from_strict (a b : Rational) (n : Nat) (hn : 0 < n)
    (ha : 0 ≤ a) (hab : a < b) :
    ∀ k m : Nat, StrictNonneg
      ((List.range (m + 1)).map (fun j => a + (((k + j : Nat) : Rational) / (n : Rational)) * (b - a)))
  | k, 0 => by
      change 0 ≤ a + (((k + 0 : Nat) : Rational) / (n : Rational)) * (b - a)
      have hterm : 0 ≤ (((k + 0 : Nat) : Rational) / (n : Rational)) * (b - a) :=
        Arithmetic.mul_nonneg_direct
          (Field.div_nonneg_direct (rat_natCast_le (Nat.zero_le _)) (rat_natCast_pos hn).le)
          (rat_sub_nonneg_of_le hab.le)
      have h := Arithmetic.add_le_add_direct ha hterm
      have h0 : (0 : Rational) + 0 = 0 := by ring1
      rw [h0] at h
      exact h
  | k, m + 1 => by
      rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
      have hrew : (List.range (m + 1)).map ((fun j : Nat =>
            a + (((k + j : Nat) : Rational) / (n : Rational)) * (b - a)) ∘ Nat.succ) =
          (List.range (m + 1)).map (fun j : Nat =>
            a + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (b - a)) := by
        apply Purelib.Data.List.Map.map_congr_left
        intro j _
        change a + (((k + (j + 1) : Nat) : Rational) / (n : Rational)) * (b - a) = _
        have hidx : k + (j + 1) = (k + 1) + j := by omega0
        rw [hidx]
      have hih := uniformNodes_from_strict a b n hn ha hab (k + 1) m
      rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map] at hih
      change StrictNonneg ((a + (((k + 0 : Nat) : Rational) / (n : Rational)) * (b - a)) ::
        (List.range (m + 1)).map ((fun j : Nat =>
          a + (((k + j : Nat) : Rational) / (n : Rational)) * (b - a)) ∘ Nat.succ))
      rw [hrew]
      rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
      have hhead_nn : 0 ≤ a + (((k + 0 : Nat) : Rational) / (n : Rational)) * (b - a) := by
        have hterm : 0 ≤ (((k + 0 : Nat) : Rational) / (n : Rational)) * (b - a) :=
          Arithmetic.mul_nonneg_direct
            (Field.div_nonneg_direct (rat_natCast_le (Nat.zero_le _)) (rat_natCast_pos hn).le)
            (rat_sub_nonneg_of_le hab.le)
        have h := Arithmetic.add_le_add_direct ha hterm
        have h0 : (0 : Rational) + 0 = 0 := by ring1
        rw [h0] at h
        exact h
      have hstep_lt : a + (((k + 0 : Nat) : Rational) / (n : Rational)) * (b - a) <
          a + ((((k + 1) + 0 : Nat) : Rational) / (n : Rational)) * (b - a) := by
        have hklt : ((k + 0 : Nat) : Rational) < (((k + 1) + 0 : Nat) : Rational) :=
          rat_natCast_lt (by omega0)
        have hdiv : ((k + 0 : Nat) : Rational) / (n : Rational) <
            (((k + 1) + 0 : Nat) : Rational) / (n : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          exact Arithmetic.mul_lt_mul_of_pos_right_direct hklt (Field.inv_pos_direct (rat_natCast_pos hn))
        have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct hdiv (rat_sub_pos_of_lt hab)
        exact rat_add_lt_add_left hmul a
      exact ⟨hhead_nn, hstep_lt, hih⟩

private theorem uniformNodes_strictNonneg (a b : Rational) (n : Nat) (hn : 0 < n)
    (ha : 0 ≤ a) (hab : a < b) : StrictNonneg (uniformNodes a b n) := by
  have h := uniformNodes_from_strict a b n hn ha hab 0 n
  have heq : (List.range (n + 1)).map (fun j => a + (((0 + j : Nat) : Rational) / (n : Rational)) * (b - a)) =
      uniformNodes a b n := by
    unfold uniformNodes
    apply Purelib.Data.List.Map.map_congr_left
    intro j _
    rw [Nat.zero_add]
  rw [heq] at h
  exact h

private theorem uniformNodes_endpoints (a b : Rational) (n : Nat) (hn : 0 < n) (hab : a ≤ b) :
    a ∈ uniformNodes a b n ∧ b ∈ uniformNodes a b n ∧
    (∀ x ∈ uniformNodes a b n, a ≤ x ∧ x ≤ b) := by
  have hnPos : (0 : Rational) < (n : Rational) := rat_natCast_pos hn
  refine ⟨?_, ?_, ?_⟩
  · apply Purelib.Data.List.Map.mem_map.mpr
    refine ⟨0, mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
    have h0 : ((0 : Nat) : Rational) = 0 := by decide +kernel
    change a + (((0 : Nat) : Rational) / (n : Rational)) * (b - a) = a
    rw [h0, Fraction.Field.zero_div_direct]
    ring1
  · apply Purelib.Data.List.Map.mem_map.mpr
    refine ⟨n, mem_range.mpr (Nat.lt_succ_self n), ?_⟩
    rw [rat_div_self hnPos.ne']
    ring1
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := Purelib.Data.List.Map.mem_map.mp hx
    have hkle : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    have hba : 0 ≤ b - a := rat_sub_nonneg_of_le hab
    have hk0 : (0 : Rational) ≤ (k : Rational) / (n : Rational) :=
      Field.div_nonneg_direct (rat_natCast_le (Nat.zero_le k)) hnPos.le
    have hk1 : (k : Rational) / (n : Rational) ≤ 1 := by
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct (rat_natCast_le hkle)
        (Field.inv_pos_direct hnPos).le
      rw [Fraction.Field.mul_inv_cancel _ hnPos.ne'] at h1
      rw [Fraction.Field.div_eq_mul_inv_direct]
      exact h1
    constructor
    · have hm := Arithmetic.mul_nonneg_direct hk0 hba
      have h1 := rat_add_le_add_left hm a
      have hL : a + 0 = a := by ring1
      rw [hL] at h1
      exact h1
    · have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hk1 hba
      have h1 := rat_add_le_add_left hm a
      have hR : a + 1 * (b - a) = b := by ring1
      rw [hR] at h1
      exact h1

/-- Exact telescoping width of uniform Darboux sums:
`upper - lower = ((b - a) / n) * (atanIntegrand a - atanIntegrand b)`. -/
private theorem darboux_uniform_width_aux (a b : Rational) (n : Nat) (hn : 0 < n) :
    ∀ k m : Nat,
      let step := (b - a) / (n : Rational)
      let pts := (List.range (m + 1)).map (fun j => a + (((k + j : Nat) : Rational) / (n : Rational)) * (b - a))
      darbouxUpper pts - darbouxLower pts =
        step * (atanIntegrand (a + ((k : Rational) / (n : Rational)) * (b - a)) -
                atanIntegrand (a + (((k + m : Nat) : Rational) / (n : Rational)) * (b - a)))
  | k, 0 => by
      dsimp only
      have h0 : k + 0 = k := Nat.add_zero k
      rw [h0]
      change (0 : Rational) - 0 = _
      ring1
  | k, m + 1 => by
      dsimp only
      have hih := darboux_uniform_width_aux a b n hn (k + 1) m
      dsimp only at hih
      rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
      have hrew : (List.range (m + 1)).map ((fun j : Nat =>
            a + (((k + j : Nat) : Rational) / (n : Rational)) * (b - a)) ∘ Nat.succ) =
          (List.range (m + 1)).map (fun j : Nat =>
            a + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (b - a)) := by
        apply Purelib.Data.List.Map.map_congr_left
        intro j _
        change a + (((k + (j + 1) : Nat) : Rational) / (n : Rational)) * (b - a) = _
        have hidx : k + (j + 1) = (k + 1) + j := by omega0
        rw [hidx]
      rw [hrew]
      let p0 := a + (((k + 0 : Nat) : Rational) / (n : Rational)) * (b - a)
      let p1 := a + ((((k + 1) + 0 : Nat) : Rational) / (n : Rational)) * (b - a)
      let tail := (List.range m).map ((fun j : Nat =>
        a + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (b - a)) ∘ Nat.succ)
      have hsplit : (List.range (m + 1)).map (fun j : Nat =>
            a + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (b - a)) =
          p1 :: tail := by
        rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
      rw [hsplit] at hih ⊢
      change ((p1 - p0) * atanIntegrand p0 + darbouxUpper (p1 :: tail)) -
        ((p1 - p0) * atanIntegrand p1 + darbouxLower (p1 :: tail)) = _
      have hdiff : p1 - p0 = (b - a) / (n : Rational) := by
        dsimp only [p0, p1]
        rw [Nat.add_zero (k + 1), Nat.add_zero k, Fraction.Cast.natCast_add_direct]
        have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
        rw [h1, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1
      have hp0 : p0 = a + ((k : Rational) / (n : Rational)) * (b - a) := rfl
      have hp1 : p1 = a + (((k + 1 : Nat) : Rational) / (n : Rational)) * (b - a) := rfl
      have hkm : k + (m + 1) = k + 1 + m := by omega0
      calc
        ((p1 - p0) * atanIntegrand p0 + darbouxUpper (p1 :: tail)) -
            ((p1 - p0) * atanIntegrand p1 + darbouxLower (p1 :: tail))
            = (p1 - p0) * (atanIntegrand p0 - atanIntegrand p1) +
              (darbouxUpper (p1 :: tail) - darbouxLower (p1 :: tail)) := by ring1
        _ = ((b - a) / (n : Rational)) * (atanIntegrand p0 - atanIntegrand p1) +
            ((b - a) / (n : Rational)) * (atanIntegrand p1 -
              atanIntegrand (a + (((k + 1 + m : Nat) : Rational) / (n : Rational)) * (b - a))) := by
            rw [hdiff, hih, hp1]
        _ = ((b - a) / (n : Rational)) * (atanIntegrand (a + ((k : Rational) / (n : Rational)) * (b - a)) -
              atanIntegrand (a + (((k + (m + 1) : Nat) : Rational) / (n : Rational)) * (b - a))) := by
            rw [hp0, hkm]; ring1

/-- Exact uniform Darboux width bound: `atanUpper a b n - atanLower a b n ≤ (b - a) / n`. -/
public theorem atanUpper_sub_lower_le (a b : Rational) (n : Nat) (hn : 0 < n) (hab : a ≤ b) :
    atanUpper a b n - atanLower a b n ≤ (b - a) / (n : Rational) := by
  unfold atanUpper atanLower
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  rw [ite_eq_right hne, ite_eq_right hne]
  have hw := darboux_uniform_width_aux a b n hn 0 n
  dsimp only at hw
  have heq : (List.range (n + 1)).map (fun j => a + (((0 + j : Nat) : Rational) / (n : Rational)) * (b - a)) =
      uniformNodes a b n := by
    unfold uniformNodes
    apply Purelib.Data.List.Map.map_congr_left
    intro j _
    rw [Nat.zero_add]
  rw [heq] at hw
  have h0 : ((0 : Nat) : Rational) = 0 := by decide +kernel
  have h0n : (0 + n : Nat) = n := Nat.zero_add n
  rw [h0, h0n, Fraction.Field.zero_div_direct,
    rat_div_self (rat_natCast_pos hn).ne'] at hw
  have ha0 : a + 0 * (b - a) = a := by ring1
  have hb0 : a + 1 * (b - a) = b := by ring1
  rw [ha0, hb0] at hw
  rw [hw]
  have hstep_nn : 0 ≤ (b - a) / (n : Rational) :=
    Field.div_nonneg_direct (rat_sub_nonneg_of_le hab) (rat_natCast_pos hn).le
  have hdiff_le : atanIntegrand a - atanIntegrand b ≤ 1 := by
    have h1 := atanIntegrand_le_one a
    have h2 := (atanIntegrand_pos b).le
    have h3 := Arithmetic.add_le_add_direct h1 (Arithmetic.neg_le_neg_direct h2)
    have hR : (1 : Rational) + (-0) = 1 := by ring1
    have hL : atanIntegrand a + (-atanIntegrand b) = atanIntegrand a - atanIntegrand b := by ring1
    rw [hL, hR] at h3
    exact h3
  have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hdiff_le hstep_nn
  have hR : ((b - a) / (n : Rational)) * 1 = (b - a) / (n : Rational) := by ring1
  rw [hR] at hm
  exact hm

/-- On a trivial interval `[a, a]`, `atanLower`, `atanUpper`, and `atanMid` vanish. -/
public theorem atan_self (a : Rational) (n : Nat) :
    atanLower a a n = 0 ∧ atanUpper a a n = 0 ∧ atanMid a a n = 0 := by
  have hconst : ∀ (xs : List Rational), (∀ x ∈ xs, x = a) →
      darbouxLower xs = 0 ∧ darbouxUpper xs = 0 := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons x tl ih =>
        intro hxs
        cases tl with
        | nil => exact ⟨rfl, rfl⟩
        | cons y tl2 =>
            have hx : x = a := hxs x List.mem_cons_self
            have hy : y = a := hxs y (List.mem_cons_of_mem x List.mem_cons_self)
            have htail := ih (fun z hz => hxs z (List.mem_cons_of_mem x hz))
            constructor
            · change (y - x) * atanIntegrand y + darbouxLower (y :: tl2) = 0
              rw [htail.1, hx, hy]; ring1
            · change (y - x) * atanIntegrand x + darbouxUpper (y :: tl2) = 0
              rw [htail.2, hx, hy]; ring1
  have h0 : darbouxLower (uniformNodes a a n) = 0 ∧ darbouxUpper (uniformNodes a a n) = 0 := by
    apply hconst
    intro x hx
    obtain ⟨k, _, rfl⟩ := Purelib.Data.List.Map.mem_map.mp hx
    ring1
  unfold atanMid atanLower atanUpper
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_left hn]
    exact ⟨rfl, rfl, by decide +kernel⟩
  · rw [ite_eq_right hn, ite_eq_right hn, h0.1, h0.2]
    exact ⟨rfl, rfl, by decide +kernel⟩

/-- `atanLower a b n ≤ atanUpper a b n` for `0 ≤ a ≤ b`. -/
public theorem atanLower_le_upper (a b : Rational) (n : Nat) (ha : 0 ≤ a) (hab : a ≤ b) :
    atanLower a b n ≤ atanUpper a b n := by
  by_cases hn : n = 0
  · unfold atanLower atanUpper; rw [ite_eq_left hn, ite_eq_left hn]
  · by_cases heq : a = b
    · subst heq; rw [(atan_self a n).1, (atan_self a n).2.1]
    · have hlt : a < b := ⟨hab, fun hba => heq (Basic.le_antisymm a b hab hba)⟩
      unfold atanLower atanUpper; rw [ite_eq_right hn, ite_eq_right hn]
      exact darbouxLower_le_upper (uniformNodes_strictNonneg a b n (Nat.pos_of_ne_zero hn) ha hlt)

/-- `atanLower a b n ≤ atanMid a b n ≤ atanUpper a b n` for `0 ≤ a ≤ b`. -/
public theorem atanMid_in_bracket (a b : Rational) (n : Nat) (ha : 0 ≤ a) (hab : a ≤ b) :
    atanLower a b n ≤ atanMid a b n ∧ atanMid a b n ≤ atanUpper a b n := by
  have hle := atanLower_le_upper a b n ha hab
  unfold atanMid
  constructor
  · have h1 := rat_add_le_add_left hle (atanLower a b n)
    have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct h1 (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    rw [rat_half_mul_two, rat_div_two_eq_mul_half] at h2
    exact h2
  · have h1 := rat_add_le_add_right hle (atanUpper a b n)
    have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct h1 (by decide +kernel : (0 : Rational) ≤ 1 / 2)
    rw [rat_half_mul_two, rat_div_two_eq_mul_half] at h2
    exact h2

/-- Exact rational lower and upper bounds on `piApprox n`: `2 ≤ piApprox n ≤ 4` for `n ≥ 1`. -/
public theorem piApprox_bounds (n : Nat) (hn : 0 < n) :
    2 ≤ piApprox n ∧ piApprox n ≤ 4 := by
  have hsn_base : StrictNonneg [0, 1] :=
    ⟨Basic.le_refl 0, by decide +kernel, (by decide +kernel : (0 : Rational) ≤ 1)⟩
  have hsn_unif : StrictNonneg (uniformNodes 0 1 n) :=
    uniformNodes_strictNonneg 0 1 n hn (Basic.le_refl 0) (by decide +kernel)
  have hend := uniformNodes_endpoints 0 1 n hn (by decide +kernel)
  have hbase_mem : ∀ x ∈ ([0, 1] : List Rational), (0 : Rational) ≤ x ∧ x ≤ 1 := by
    intro x hx
    cases hx with
    | head => exact ⟨Basic.le_refl 0, by decide +kernel⟩
    | tail _ h1 =>
        cases h1 with
        | head => exact ⟨by decide +kernel, Basic.le_refl 1⟩
        | tail _ h2 => cases h2
  have hbase_nn : ∀ x ∈ ([0, 1] : List Rational), (0 : Rational) ≤ x :=
    fun x hx => (hbase_mem x hx).1
  have hunif_nn : ∀ x ∈ uniformNodes 0 1 n, (0 : Rational) ≤ x :=
    fun x hx => (hend.2.2 x hx).1
  have hmerged_eq : insertAll (uniformNodes 0 1 n) [0, 1] = uniformNodes 0 1 n := by
    apply strictNonneg_eq_of_mem_iff (strictNonneg_insertAll hunif_nn hsn_base) hsn_unif
    intro z
    constructor
    · intro hz
      cases (mem_insertAll (uniformNodes 0 1 n) [0, 1] z).mp hz with
      | inl h => exact h
      | inr h =>
          cases h with
          | head => exact hend.1
          | tail _ h1 =>
              cases h1 with
              | head => exact hend.2.1
              | tail _ h2 => cases h2
    · intro hz; exact (mem_insertAll (uniformNodes 0 1 n) [0, 1] z).mpr (Or.inl hz)
  have href := insertAll_refines hsn_base (fun x hx =>
    ⟨⟨0, List.mem_cons_self, (hend.2.2 x hx).1⟩,
     ⟨1, List.mem_cons_of_mem 0 List.mem_cons_self, (hend.2.2 x hx).2⟩⟩)
  rw [hmerged_eq] at href
  have hlow_base : darbouxLower [0, 1] = 1 / 2 := by
    change (1 - 0) * (1 / (1 + (1 : Rational) ^ 2)) + 0 = 1 / 2
    decide +kernel
  have hupp_base : darbouxUpper [0, 1] = 1 := by
    change (1 - 0) * (1 / (1 + (0 : Rational) ^ 2)) + 0 = 1
    decide +kernel
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  have hlo : (1 / 2 : Rational) ≤ atanLower 0 1 n := by
    unfold atanLower; rw [ite_eq_right hne, ← hlow_base]; exact href.1
  have hhi : atanUpper 0 1 n ≤ 1 := by
    unfold atanUpper; rw [ite_eq_right hne, ← hupp_base]; exact href.2
  have hbr := atanMid_in_bracket 0 1 n (Basic.le_refl 0) (by decide +kernel)
  unfold piApprox
  constructor
  · have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct (hlo.trans hbr.1) (by decide +kernel : (0 : Rational) ≤ 4)
    have hL : (4 : Rational) * (1 / 2) = 2 := by decide +kernel
    rw [hL] at hm
    exact hm
  · have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct (hbr.2.trans hhi) (by decide +kernel : (0 : Rational) ≤ 4)
    have hR : (4 : Rational) * 1 = 4 := by decide +kernel
    rw [hR] at hm
    exact hm

/-! ## Section 3: Exact agreement with `Pi.Endpoint` and CCL `Horner.Sample` -/

private theorem darboux_uniform_zero_one_eq_sum (extra : Nat) :
    ∀ k m : Nat,
      let n := extra + 1
      let pts := (List.range (m + 1)).map
        (fun j : Nat => (0 : Rational) + (((k + j : Nat) : Rational) / (n : Rational)) * (1 - 0))
      4 * darbouxLower pts =
        ((List.range m).map (fun j =>
          (1 / (n : Rational)) * Source.value (point n (k + j + 1)))).sum ∧
      4 * darbouxUpper pts =
        ((List.range m).map (fun j =>
          (1 / (n : Rational)) * Source.value (point n (k + j)))).sum
  | k, 0 => ⟨by change 4 * (0 : Rational) = 0; ring1, by change 4 * (0 : Rational) = 0; ring1⟩
  | k, m + 1 => by
      dsimp only
      let n := extra + 1
      have hih := darboux_uniform_zero_one_eq_sum extra (k + 1) m
      dsimp only at hih
      rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
      have hrew : (List.range (m + 1)).map ((fun j : Nat =>
            (0 : Rational) + (((k + j : Nat) : Rational) / (n : Rational)) * (1 - 0)) ∘ Nat.succ) =
          (List.range (m + 1)).map (fun j =>
            (0 : Rational) + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (1 - 0)) := by
        apply Purelib.Data.List.Map.map_congr_left
        intro j _
        change (0 : Rational) + (((k + (j + 1) : Nat) : Rational) / (n : Rational)) * (1 - 0) = _
        have hidx : k + (j + 1) = (k + 1) + j := by omega0
        rw [hidx]
      rw [hrew]
      let p0 : Rational := 0 + (((k + 0 : Nat) : Rational) / (n : Rational)) * (1 - 0)
      let p1 : Rational := 0 + ((((k + 1) + 0 : Nat) : Rational) / (n : Rational)) * (1 - 0)
      let tail := (List.range m).map ((fun j : Nat =>
        (0 : Rational) + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (1 - 0)) ∘ Nat.succ)
      have hsplit : (List.range (m + 1)).map (fun j : Nat =>
            (0 : Rational) + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (1 - 0)) =
          p1 :: tail := by
        rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
      rw [hsplit] at hih ⊢
      have hdiff : p1 - p0 = 1 / (n : Rational) := by
        dsimp only [p0, p1]
        rw [Nat.add_zero (k + 1), Nat.add_zero k, Fraction.Cast.natCast_add_direct]
        have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
        rw [h1, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1
      have hp0 : p0 = point n (k + 0) := by
        dsimp only [p0, point]
        rw [Nat.add_zero k]; ring1
      have hp1 : p1 = point n (k + 0 + 1) := by
        dsimp only [p1, point]; ring1
      constructor
      · rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
        have hsumrew : (List.range m).map ((fun j : Nat =>
              (1 / (n : Rational)) * Source.value (point n (k + j + 1))) ∘ Nat.succ) =
            (List.range m).map (fun j : Nat =>
              (1 / (n : Rational)) * Source.value (point n ((k + 1) + j + 1))) := by
          apply Purelib.Data.List.Map.map_congr_left
          intro j _
          change (1 / (n : Rational)) * Source.value (point n (k + (j + 1) + 1)) = _
          have hidx : k + (j + 1) + 1 = (k + 1) + j + 1 := by omega0
          rw [hidx]
        rw [hsumrew]
        change 4 * ((p1 - p0) * atanIntegrand p1 + darbouxLower (p1 :: tail)) =
          (1 / (n : Rational)) * Source.value (point n (k + 0 + 1)) +
          ((List.range m).map (fun j : Nat =>
            (1 / (n : Rational)) * Source.value (point n ((k + 1) + j + 1)))).sum
        rw [← hih.1, hdiff, hp1, ← four_mul_atanIntegrand]
        ring1
      · rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
        have hsumrew : (List.range m).map ((fun j : Nat =>
              (1 / (n : Rational)) * Source.value (point n (k + j))) ∘ Nat.succ) =
            (List.range m).map (fun j : Nat =>
              (1 / (n : Rational)) * Source.value (point n ((k + 1) + j))) := by
          apply Purelib.Data.List.Map.map_congr_left
          intro j _
          change (1 / (n : Rational)) * Source.value (point n (k + (j + 1))) = _
          have hidx : k + (j + 1) = (k + 1) + j := by omega0
          rw [hidx]
        rw [hsumrew]
        change 4 * ((p1 - p0) * atanIntegrand p0 + darbouxUpper (p1 :: tail)) =
          (1 / (n : Rational)) * Source.value (point n (k + 0)) +
          ((List.range m).map (fun j : Nat =>
            (1 / (n : Rational)) * Source.value (point n ((k + 1) + j)))).sum
        rw [← hih.2, hdiff, hp0, ← four_mul_atanIntegrand]
        ring1

/-- Exact identity connecting `atanLower`/`atanUpper` on `[0, 1]` to `Pi.Endpoint.frontier`. -/
public theorem four_mul_atan_eq_piEndpoint (extra : Nat) :
    4 * atanLower 0 1 (extra + 1) = Purelib.Integration.lowerIntegral (Endpoint.frontier extra).cells ∧
    4 * atanUpper 0 1 (extra + 1) = Purelib.Integration.upperIntegral (Endpoint.frontier extra).cells := by
  have h := darboux_uniform_zero_one_eq_sum extra 0 (extra + 1)
  dsimp only at h
  have hpts : (List.range (extra + 1 + 1)).map
        (fun j => (0 : Rational) + (((0 + j : Nat) : Rational) / ((extra + 1 : Nat) : Rational)) * (1 - 0)) =
      uniformNodes 0 1 (extra + 1) := by
    unfold uniformNodes
    apply Purelib.Data.List.Map.map_congr_left
    intro j _
    rw [Nat.zero_add]
  rw [hpts] at h
  have hlow_rew : (List.range (extra + 1)).map (fun j =>
        (1 / ((extra + 1 : Nat) : Rational)) *
          Source.value (point (extra + 1) (0 + j + 1))) =
      (List.range (extra + 1)).map (fun j =>
        (1 / ((extra + 1 : Nat) : Rational)) *
          Source.value (point (extra + 1) (j + 1))) := by
    apply Purelib.Data.List.Map.map_congr_left
    intro j _
    rw [Nat.zero_add]
  have hupp_rew : (List.range (extra + 1)).map (fun j =>
        (1 / ((extra + 1 : Nat) : Rational)) *
          Source.value (point (extra + 1) (0 + j))) =
      (List.range (extra + 1)).map (fun j =>
        (1 / ((extra + 1 : Nat) : Rational)) *
          Source.value (point (extra + 1) j)) := by
    apply Purelib.Data.List.Map.map_congr_left
    intro j _
    rw [Nat.zero_add]
  rw [hlow_rew, hupp_rew] at h
  unfold atanLower atanUpper
  have hne : extra + 1 ≠ 0 := Nat.succ_ne_zero extra
  rw [ite_eq_right hne, ite_eq_right hne, Endpoint.lowerIntegral_eq, Endpoint.upperIntegral_eq]
  exact h

/-- Explicit finite alternating polynomial sum `∑_{k=0}^{d} (-1)^k s^(2k+1) / (2k+1)`. -/
@[expose] public def atanSeries (s : Rational) : Nat → Rational
  | 0 => s
  | d + 1 =>
      let sign : Rational := if (d + 1) % 2 = 0 then 1 else -1
      atanSeries s d + sign * (s ^ (2 * (d + 1) + 1) / ((2 * (d + 1) + 1 : Nat) : Rational))

private theorem horner_negSq_real (s : Rational) :
    ∀ index depth : Nat,
      (Basic.horner (Sample.squaredArgument (imaginaryUnit * realPoint s))
        index depth).im = 0 := by
  intro index depth
  induction depth generalizing index with
  | zero =>
      rw [Basic.horner_zero]
      rfl
  | succ d ih =>
      rw [Basic.horner_succ, Basic.step_eq]
      have hw : Sample.squaredArgument (imaginaryUnit * realPoint s) =
          realPoint (-(s ^ 2)) := by
        rw [Sample.squaredArgument_eq]
        apply Canonical.ext
        · change (0 * s - 1 * 0) * (0 * s - 1 * 0) - (0 * 0 + 1 * s) * (0 * 0 + 1 * s) = -(s ^ 2)
          ring1
        · change (0 * s - 1 * 0) * (0 * 0 + 1 * s) + (0 * 0 + 1 * s) * (0 * s - 1 * 0) = 0
          ring1
      rw [hw]
      have htIm := ih (index + 1)
      rw [hw] at htIm
      let tail := Basic.horner (realPoint (-(s ^ 2))) (index + 1) d
      let coeff := Purelib.Data.Gaussian.RationalEmbedding.ComplexLog.scalar
        (Purelib.Approximation.Rat.Logarithm.Horner.Basic.ComplexLog.coefficient index)
      have hprodIm : (coeff * realPoint (-(s ^ 2))).im = 0 := by
        change coeff.re * 0 + coeff.im * (-(s ^ 2)) = 0
        have hcim : coeff.im = 0 := rfl
        rw [hcim]; ring1
      change (1 : Canonical).im +
        ((coeff * realPoint (-(s ^ 2))).re * tail.im +
         (coeff * realPoint (-(s ^ 2))).im * tail.re) = 0
      rw [htIm, hprodIm]
      change (0 : Rational) + (_ * 0 + 0 * _) = 0
      ring1

/-- The CCL local complex logarithm Horner sample at `w = i s` has purely imaginary value
matching the exact Cayley reduced-argument relation `(u - 1)/(u + 1) = i s` for
`u = (1 + i s)/(1 - i s)`. -/
public theorem cayley_reducedArgument_eq_imaginary (s : Rational) :
    let u : Canonical := (1 + imaginaryUnit * realPoint s) /
      (1 - imaginaryUnit * realPoint s)
    (u - 1) / (u + 1) = imaginaryUnit * realPoint s := by
  dsimp only
  let z : Canonical := imaginaryUnit * realPoint s
  have hden_ne : (1 : Canonical) - z ≠ 0 := by
    intro h0
    have hre := congrArg Canonical.re h0
    change (1 : Rational) - (0 * s - 1 * 0) = 0 at hre
    have h1 : (1 : Rational) - (0 * s - 1 * 0) = 1 := by ring1
    rw [h1] at hre
    exact (show (1 : Rational) ≠ 0 by decide +kernel) hre
  have h2_ne : (2 : Canonical) ≠ 0 := by decide +kernel
  have hdiv_def : ∀ a b : Canonical, a / b = a * b⁻¹ := fun _ _ => rfl
  have hmul_inv_eq : ∀ {a : Canonical}, a ≠ 0 → a * a⁻¹ = 1 := fun {a} ha => by
    rw [Purelib.Data.Gaussian.Field.inv_eq]; exact g_mul_inv a ha
  have hsub : (1 + z) / (1 - z) - 1 = (2 * z) * (1 - z)⁻¹ := by
    rw [hdiv_def]
    have h1 : (1 : Canonical) = (1 - z) * (1 - z)⁻¹ := (hmul_inv_eq hden_ne).symm
    conv => lhs; rhs; rw [h1]
    ring0
  have hadd : (1 + z) / (1 - z) + 1 = 2 * (1 - z)⁻¹ := by
    rw [hdiv_def]
    have h1 : (1 : Canonical) = (1 - z) * (1 - z)⁻¹ := (hmul_inv_eq hden_ne).symm
    conv => lhs; rhs; rw [h1]
    ring0
  rw [hsub, hadd]
  have h2div_ne : (2 : Canonical) * (1 - z)⁻¹ ≠ 0 := by
    rw [Purelib.Data.Gaussian.Field.inv_eq]
    exact g_mul_ne_zero_direct h2_ne (by
      rw [← Purelib.Data.Gaussian.Field.inv_eq]
      exact g_inv_ne_zero_direct hden_ne)
  apply g_mul_right_cancel_of_ne h2div_ne
  rw [hdiv_def]
  have hcancel : (2 * z * (1 - z)⁻¹) * (2 * (1 - z)⁻¹)⁻¹ * (2 * (1 - z)⁻¹) =
      2 * z * (1 - z)⁻¹ := by
    have hc := hmul_inv_eq h2div_ne
    calc
      (2 * z * (1 - z)⁻¹) * (2 * (1 - z)⁻¹)⁻¹ * (2 * (1 - z)⁻¹)
          = (2 * z * (1 - z)⁻¹) * ((2 * (1 - z)⁻¹) * (2 * (1 - z)⁻¹)⁻¹) := by ring0
      _ = (2 * z * (1 - z)⁻¹) * 1 := by rw [hc]
      _ = 2 * z * (1 - z)⁻¹ := by ring0
  rw [hcancel]
  ring0

/-- Direct readback of the CCL local complex logarithm Horner sample at `i s`:
its real part is identically zero for every depth `d`. -/
public theorem cclLocalLog_imaginary_re_zero (s : Rational) (d : Nat) :
    (Sample.sample (imaginaryUnit * realPoint s) d).re = 0 := by
  rw [Sample.sample_eq, Sample.outputFactor_eq]
  have hre : (Purelib.Data.Gaussian.RationalEmbedding.ComplexLog.scalar 2 *
      (imaginaryUnit * realPoint s)).re = 0 := by
    change 2 * (0 * s - 1 * 0) - 0 * (0 * 0 + 1 * s) = 0
    ring1
  have him := horner_negSq_real s 1 d
  change _ * _ - _ * _ = 0
  rw [hre, him]
  ring1

/-! ## Section 4: Interval additivity, Möbius shift, and reciprocal reflection -/

private theorem darboux_append_shared :
    ∀ (xs : List Rational) (m : Rational) (ys : List Rational),
      darbouxLower (xs ++ m :: ys) = darbouxLower (xs ++ [m]) + darbouxLower (m :: ys) ∧
      darbouxUpper (xs ++ m :: ys) = darbouxUpper (xs ++ [m]) + darbouxUpper (m :: ys)
  | [], m, ys => by
      constructor
      · change darbouxLower (m :: ys) = 0 + darbouxLower (m :: ys); ring1
      · change darbouxUpper (m :: ys) = 0 + darbouxUpper (m :: ys); ring1
  | [a], m, ys => by
      constructor
      · change (m - a) * atanIntegrand m + darbouxLower (m :: ys) =
          ((m - a) * atanIntegrand m + 0) + darbouxLower (m :: ys); ring1
      · change (m - a) * atanIntegrand a + darbouxUpper (m :: ys) =
          ((m - a) * atanIntegrand a + 0) + darbouxUpper (m :: ys); ring1
  | a :: b :: rest, m, ys => by
      have ih := darboux_append_shared (b :: rest) m ys
      constructor
      · change (b - a) * atanIntegrand b + darbouxLower ((b :: rest) ++ m :: ys) =
          ((b - a) * atanIntegrand b + darbouxLower ((b :: rest) ++ [m])) + darbouxLower (m :: ys)
        rw [ih.1]; ring1
      · change (b - a) * atanIntegrand a + darbouxUpper ((b :: rest) ++ m :: ys) =
          ((b - a) * atanIntegrand a + darbouxUpper ((b :: rest) ++ [m])) + darbouxUpper (m :: ys)
        rw [ih.2]; ring1

private theorem strictNonneg_append_shared :
    ∀ {xs : List Rational} {m : Rational} {ys : List Rational},
      StrictNonneg (xs ++ [m]) → StrictNonneg (m :: ys) → StrictNonneg (xs ++ m :: ys)
  | [], _, _, _, hys => hys
  | [_], _, _, hxs, hys => ⟨hxs.1, hxs.2.1, hys⟩
  | _ :: b :: rest, _, _, hxs, hys =>
      ⟨hxs.1, hxs.2.1, strictNonneg_append_shared (xs := b :: rest) hxs.2.2 hys⟩

private theorem mem_append_or {α : Type} :
    ∀ (xs ys : List α) (z : α), z ∈ xs ++ ys ↔ z ∈ xs ∨ z ∈ ys
  | [], ys, z => by
      constructor
      · intro h; exact Or.inr h
      · intro h; cases h with | inl h0 => cases h0 | inr h1 => exact h1
  | x :: xs, ys, z => by
      constructor
      · intro h
        cases h with
        | head => exact Or.inl List.mem_cons_self
        | tail _ h1 =>
            cases (mem_append_or xs ys z).mp h1 with
            | inl h2 => exact Or.inl (List.mem_cons_of_mem x h2)
            | inr h3 => exact Or.inr h3
      · intro h
        cases h with
        | inl h1 =>
            cases h1 with
            | head => exact List.mem_cons_self
            | tail _ h2 => exact List.mem_cons_of_mem x ((mem_append_or xs ys z).mpr (Or.inl h2))
        | inr h3 => exact List.mem_cons_of_mem x ((mem_append_or xs ys z).mpr (Or.inr h3))

private theorem uniformNodes_head_tail (a b : Rational) (n : Nat) (_hn : 0 < n) :
    ∃ rest : List Rational, uniformNodes a b n = a :: rest := by
  unfold uniformNodes
  rw [range_succ_eq_map, List.map_cons]
  have h0 : a + (((0 : Nat) : Rational) / (n : Rational)) * (b - a) = a := by
    have hz : ((0 : Nat) : Rational) = 0 := by decide +kernel
    rw [hz, Fraction.Field.zero_div_direct]; ring1
  rw [h0]
  exact ⟨_, rfl⟩

private theorem uniformNodes_snoc (a b : Rational) (n : Nat) (hn : 0 < n) :
    ∃ init : List Rational, uniformNodes a b n = init ++ [b] := by
  unfold uniformNodes
  rw [range_succ, Purelib.Data.List.Map.map_append]
  change ∃ init : List Rational, _ ++ [a + ((n : Rational) / (n : Rational)) * (b - a)] = init ++ [b]
  have hb : a + ((n : Rational) / (n : Rational)) * (b - a) = b := by
    rw [rat_div_self (rat_natCast_pos hn).ne']; ring1
  rw [hb]
  exact ⟨_, rfl⟩

/-- Bracket comparison between two arbitrary Darboux intervals that overlap in both directions:
if `l1 ≤ u2` and `l2 ≤ u1`, and `l1 ≤ m1 ≤ u1`, `l2 ≤ m2 ≤ u2`, then
`|m1 - m2| ≤ (u1 - l1) + (u2 - l2)`. -/
private theorem mid_sub_le_of_overlap {l1 m1 u1 l2 m2 u2 : Rational}
    (hm1l : l1 ≤ m1) (hm1u : m1 ≤ u1) (hm2l : l2 ≤ m2) (hm2u : m2 ≤ u2)
    (hov1 : l1 ≤ u2) (hov2 : l2 ≤ u1) :
    Fraction.abs (m1 - m2) ≤ (u1 - l1) + (u2 - l2) := by
  apply rat_abs_le_iff.mpr
  constructor
  · have h1 := Arithmetic.add_le_add_direct hm1l (Arithmetic.neg_le_neg_direct hm2u)
    have h2 : l1 + (-u2) ≥ -((u1 - l1) + (u2 - l2)) := by
      have h3 := rat_sub_nonneg_of_le hov2
      have h4 := rat_le_of_sub_nonneg (show 0 ≤ (l1 + -u2) - -((u1 - l1) + (u2 - l2)) by
        have heq : (l1 + -u2) - -((u1 - l1) + (u2 - l2)) = u1 - l2 := by ring1
        rw [heq]; exact h3)
      exact h4
    have hR : m1 + (-m2) = m1 - m2 := by ring1
    rw [hR] at h1
    exact h2.trans h1
  · have h1 := Arithmetic.add_le_add_direct hm1u (Arithmetic.neg_le_neg_direct hm2l)
    have h2 : u1 + (-l2) ≤ (u1 - l1) + (u2 - l2) := by
      have h3 := rat_sub_nonneg_of_le hov1
      exact rat_le_of_sub_nonneg (show 0 ≤ ((u1 - l1) + (u2 - l2)) - (u1 + -l2) by
        have heq : ((u1 - l1) + (u2 - l2)) - (u1 + -l2) = u2 - l1 := by ring1
        rw [heq]; exact h3)
    have hL : m1 + (-m2) = m1 - m2 := by ring1
    rw [hL] at h1
    exact h1.trans h2

/-- Interval additivity for `atanMid`: for `0 ≤ a ≤ b ≤ c` and `n ≥ 1`,
`|atanMid a b n + atanMid b c n - atanMid a c n| ≤ 2 * (c - a) / n`. -/
public theorem atanMid_add_interval {a b c : Rational} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (n : Nat) (hn : 0 < n) :
    Fraction.abs (atanMid a b n + atanMid b c n - atanMid a c n) ≤ 2 * (c - a) / (n : Rational) := by
  by_cases h1 : a = b
  · subst h1
    rw [(atan_self a n).2.2]
    have h0 : (0 : Rational) + atanMid a c n - atanMid a c n = 0 := by ring1
    rw [h0, abs_of_nonnegative (Basic.le_refl 0)]
    exact Field.div_nonneg_direct
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (rat_sub_nonneg_of_le hbc))
      (rat_natCast_pos hn).le
  · by_cases h2 : b = c
    · subst h2
      rw [(atan_self b n).2.2]
      have h0 : atanMid a b n + 0 - atanMid a b n = 0 := by ring1
      rw [h0, abs_of_nonnegative (Basic.le_refl 0)]
      exact Field.div_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide +kernel) (rat_sub_nonneg_of_le hab))
        (rat_natCast_pos hn).le
    · have hab_lt : a < b := ⟨hab, fun h => h1 (Basic.le_antisymm a b hab h)⟩
      have hbc_lt : b < c := ⟨hbc, fun h => h2 (Basic.le_antisymm b c hbc h)⟩
      have hac_lt : a < c := hab_lt.trans hbc_lt
      have hb_nn : 0 ≤ b := ha.trans hab
      obtain ⟨init, hinit⟩ := uniformNodes_snoc a b n hn
      obtain ⟨tail, htail⟩ := uniformNodes_head_tail b c n hn
      let P := init ++ b :: tail
      have hP_sn : StrictNonneg P :=
        strictNonneg_append_shared
          (hinit ▸ uniformNodes_strictNonneg a b n hn ha hab_lt)
          (htail ▸ uniformNodes_strictNonneg b c n hn hb_nn hbc_lt)
      have hQ_sn : StrictNonneg (uniformNodes a c n) :=
        uniformNodes_strictNonneg a c n hn ha hac_lt
      have hend1 := uniformNodes_endpoints a b n hn hab
      have hend2 := uniformNodes_endpoints b c n hn hbc
      have hend3 := uniformNodes_endpoints a c n hn (hab.trans hbc)
      have haP : a ∈ P := by
        have ha1 : a ∈ init ++ [b] := hinit ▸ hend1.1
        cases (mem_append_or init [b] a).mp ha1 with
        | inl h => exact (mem_append_or init (b :: tail) a).mpr (Or.inl h)
        | inr h =>
            cases h with
            | head => exact (mem_append_or init (a :: tail) a).mpr (Or.inr List.mem_cons_self)
            | tail _ h0 => cases h0
      have hcP : c ∈ P :=
        (mem_append_or init (b :: tail) c).mpr (Or.inr (htail ▸ hend2.2.1))
      have hPbounds : ∀ x ∈ P, a ≤ x ∧ x ≤ c := by
        intro x hx
        cases (mem_append_or init (b :: tail) x).mp hx with
        | inl h =>
            have hx1 := hend1.2.2 x (hinit.symm ▸ (mem_append_or init [b] x).mpr (Or.inl h))
            exact ⟨hx1.1, hx1.2.trans hbc⟩
        | inr h =>
            have hx2 := hend2.2.2 x (htail.symm ▸ h)
            exact ⟨hab.trans hx2.1, hx2.2⟩
      have hov1 : darbouxLower P ≤ darbouxUpper (uniformNodes a c n) :=
        darboux_common_refinement hP_sn hQ_sn haP hcP hPbounds hend3.1 hend3.2.1 hend3.2.2
      have hov2 : darbouxLower (uniformNodes a c n) ≤ darbouxUpper P :=
        darboux_common_refinement hQ_sn hP_sn hend3.1 hend3.2.1 hend3.2.2 haP hcP hPbounds
      have hsplit := darboux_append_shared init b tail
      have hne : n ≠ 0 := Nat.ne_of_gt hn
      have hPlo : darbouxLower P = atanLower a b n + atanLower b c n := by
        unfold atanLower; rw [ite_eq_right hne, ite_eq_right hne, hinit, htail]; exact hsplit.1
      have hPup : darbouxUpper P = atanUpper a b n + atanUpper b c n := by
        unfold atanUpper; rw [ite_eq_right hne, ite_eq_right hne, hinit, htail]; exact hsplit.2
      have hQlo : darbouxLower (uniformNodes a c n) = atanLower a c n := by
        unfold atanLower; rw [ite_eq_right hne]
      have hQup : darbouxUpper (uniformNodes a c n) = atanUpper a c n := by
        unfold atanUpper; rw [ite_eq_right hne]
      rw [hPlo, hQup] at hov1
      rw [hQlo, hPup] at hov2
      have hbr1 := atanMid_in_bracket a b n ha hab
      have hbr2 := atanMid_in_bracket b c n hb_nn hbc
      have hbr3 := atanMid_in_bracket a c n ha (hab.trans hbc)
      have hclose := mid_sub_le_of_overlap
        (Arithmetic.add_le_add_direct hbr1.1 hbr2.1)
        (Arithmetic.add_le_add_direct hbr1.2 hbr2.2)
        hbr3.1 hbr3.2 hov1 hov2
      have hw1 := atanUpper_sub_lower_le a b n hn hab
      have hw2 := atanUpper_sub_lower_le b c n hn hbc
      have hw3 := atanUpper_sub_lower_le a c n hn (hab.trans hbc)
      have hsum : ((atanUpper a b n + atanUpper b c n) - (atanLower a b n + atanLower b c n)) +
          (atanUpper a c n - atanLower a c n) ≤ 2 * (c - a) / (n : Rational) := by
        have hrew : ((atanUpper a b n + atanUpper b c n) - (atanLower a b n + atanLower b c n)) +
            (atanUpper a c n - atanLower a c n) =
            (atanUpper a b n - atanLower a b n) + (atanUpper b c n - atanLower b c n) +
            (atanUpper a c n - atanLower a c n) := by ring1
        rw [hrew]
        have h12 := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hw1 hw2) hw3
        have hR : (b - a) / (n : Rational) + (c - b) / (n : Rational) + (c - a) / (n : Rational) =
            2 * (c - a) / (n : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          ring1
        rw [hR] at h12
        exact h12
      exact hclose.trans hsum

/-- Exact Möbius cellwise bracket lemma for `φ_a(s) = (a + s) / (1 - a s)`:
on `[s0, s1]` with `0 ≤ a`, `0 ≤ s0 ≤ s1`, and `a * s1 < 1`,
`(t1 - t0) * f(t1) ≤ (s1 - s0) * f(s1) ≤ (s1 - s0) * f(s0) ≤ (t1 - t0) * f(t0)`. -/
private theorem mobius_cell_ineq {a s0 s1 : Rational} (ha : 0 ≤ a) (hs0 : 0 ≤ s0) (hs : s0 ≤ s1)
    (hden : a * s1 < 1) :
    let t0 := (a + s0) / (1 - a * s0)
    let t1 := (a + s1) / (1 - a * s1)
    (t1 - t0) * atanIntegrand t1 ≤ (s1 - s0) * atanIntegrand s1 ∧
    (s1 - s0) * atanIntegrand s0 ≤ (t1 - t0) * atanIntegrand t0 ∧
    (t1 - t0) * (atanIntegrand t0 - atanIntegrand t1) ≤
      ((1 + a ^ 2) / (1 - a * s1) ^ 2) * (s1 - s0) := by
  dsimp only
  have hs1 : 0 ≤ s1 := hs0.trans hs
  have h1s1_pos : 0 < 1 - a * s1 := rat_sub_pos_of_lt hden
  have has0_le : a * s0 ≤ a * s1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hs ha
  have h1s1_le_1s0 : 1 - a * s1 ≤ 1 - a * s0 := by
    have h1 := Arithmetic.neg_le_neg_direct has0_le
    have h2 := rat_add_le_add_left h1 1
    exact h2
  have h1s0_pos : 0 < 1 - a * s0 := h1s1_pos.trans_le h1s1_le_1s0
  have hden0 : 1 - a * s0 ≠ 0 := h1s0_pos.ne'
  have hden1 : 1 - a * s1 ≠ 0 := h1s1_pos.ne'
  have h1a2_pos : 0 < 1 + a ^ 2 := Source.denominator_pos a
  have h1s02_pos : 0 < 1 + s0 ^ 2 := Source.denominator_pos s0
  have h1s12_pos : 0 < 1 + s1 ^ 2 := Source.denominator_pos s1
  have htdiff : (a + s1) / (1 - a * s1) - (a + s0) / (1 - a * s0) =
      (1 + a ^ 2) * (s1 - s0) / ((1 - a * s1) * (1 - a * s0)) := by
    rw [Fraction.Field.div_sub_div_direct _ _ _ _ hden1 hden0]
    congr 1; ring1
  have hf_mob : ∀ {s : Rational}, (1 - a * s) ≠ 0 →
      atanIntegrand ((a + s) / (1 - a * s)) = (1 - a * s) ^ 2 / ((1 + a ^ 2) * (1 + s ^ 2)) := by
    intro s hns
    unfold atanIntegrand
    have hsq : 1 + ((a + s) / (1 - a * s)) ^ 2 =
        ((1 + a ^ 2) * (1 + s ^ 2)) / (1 - a * s) ^ 2 := by
      have hsq_ne : (1 - a * s) ^ 2 ≠ 0 := (Arithmetic.exact_rational_sq_pos hns).ne'
      apply Fraction.Field.mul_right_cancel_of_ne hsq_ne
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hsq_ne, rat_div_pow]
      have hmul : (1 + (a + s) ^ 2 / (1 - a * s) ^ 2) * (1 - a * s) ^ 2 =
          (1 - a * s) ^ 2 + (a + s) ^ 2 := by
        rw [rat_add_mul, Fraction.Field.div_mul_cancel_of_ne _ _ hsq_ne]; ring1
      rw [hmul]; ring1
    rw [hsq]
    have hnum_ne : (1 + a ^ 2) * (1 + s ^ 2) ≠ 0 :=
      (Arithmetic.mul_pos_direct h1a2_pos (Source.denominator_pos s)).ne'
    have hsq_ne : (1 - a * s) ^ 2 ≠ 0 := (Arithmetic.exact_rational_sq_pos hns).ne'
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul,
      Fraction.Field.inv_mul_direct]
    have hinv_inv : ((1 - a * s) ^ 2)⁻¹⁻¹ = (1 - a * s) ^ 2 := by
      have hi : ((1 - a * s) ^ 2)⁻¹ ≠ 0 := (Field.inv_pos_direct (Arithmetic.exact_rational_sq_pos hns)).ne'
      apply Fraction.Field.mul_right_cancel_of_ne hi
      rw [Fraction.Field.inv_mul_cancel _ hi, Fraction.Field.mul_inv_cancel _ hsq_ne]
    rw [hinv_inv]
    ring1
  have hf1 := hf_mob hden1
  have hf0 := hf_mob hden0
  have hprod1 : ((a + s1) / (1 - a * s1) - (a + s0) / (1 - a * s0)) *
      atanIntegrand ((a + s1) / (1 - a * s1)) =
      ((1 - a * s1) / (1 - a * s0)) * ((s1 - s0) * atanIntegrand s1) := by
    rw [htdiff, hf1]
    unfold atanIntegrand
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
    have hcancel_a := Fraction.Field.mul_inv_cancel (1 + a ^ 2) h1a2_pos.ne'
    have hcancel_1 := Fraction.Field.mul_inv_cancel (1 - a * s1) hden1
    calc
      (1 + a ^ 2) * (s1 - s0) * ((1 - a * s1)⁻¹ * (1 - a * s0)⁻¹) *
          ((1 - a * s1) ^ 2 * ((1 + a ^ 2)⁻¹ * (1 + s1 ^ 2)⁻¹))
          = ((1 + a ^ 2) * (1 + a ^ 2)⁻¹) * ((1 - a * s1) * (1 - a * s1)⁻¹) *
            ((1 - a * s1) * (1 - a * s0)⁻¹) * ((s1 - s0) * (1 * (1 + s1 ^ 2)⁻¹)) := by ring1
      _ = 1 * 1 * ((1 - a * s1) * (1 - a * s0)⁻¹) * ((s1 - s0) * (1 * (1 + s1 ^ 2)⁻¹)) := by
          rw [hcancel_a, hcancel_1]
      _ = (1 - a * s1) * (1 - a * s0)⁻¹ * ((s1 - s0) * (1 * (1 + s1 ^ 2)⁻¹)) := by ring1
  have hprod0 : ((a + s1) / (1 - a * s1) - (a + s0) / (1 - a * s0)) *
      atanIntegrand ((a + s0) / (1 - a * s0)) =
      ((1 - a * s0) / (1 - a * s1)) * ((s1 - s0) * atanIntegrand s0) := by
    rw [htdiff, hf0]
    unfold atanIntegrand
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.inv_mul_direct, Fraction.Field.inv_mul_direct]
    have hcancel_a := Fraction.Field.mul_inv_cancel (1 + a ^ 2) h1a2_pos.ne'
    have hcancel_0 := Fraction.Field.mul_inv_cancel (1 - a * s0) hden0
    calc
      (1 + a ^ 2) * (s1 - s0) * ((1 - a * s1)⁻¹ * (1 - a * s0)⁻¹) *
          ((1 - a * s0) ^ 2 * ((1 + a ^ 2)⁻¹ * (1 + s0 ^ 2)⁻¹))
          = ((1 + a ^ 2) * (1 + a ^ 2)⁻¹) * ((1 - a * s0) * (1 - a * s0)⁻¹) *
            ((1 - a * s0) * (1 - a * s1)⁻¹) * ((s1 - s0) * (1 * (1 + s0 ^ 2)⁻¹)) := by ring1
      _ = 1 * 1 * ((1 - a * s0) * (1 - a * s1)⁻¹) * ((s1 - s0) * (1 * (1 + s0 ^ 2)⁻¹)) := by
          rw [hcancel_a, hcancel_0]
      _ = (1 - a * s0) * (1 - a * s1)⁻¹ * ((s1 - s0) * (1 * (1 + s0 ^ 2)⁻¹)) := by ring1
  have hratio_le1 : (1 - a * s1) / (1 - a * s0) ≤ 1 := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct h1s1_le_1s0 (Field.inv_pos_direct h1s0_pos).le
    rw [Fraction.Field.mul_inv_cancel _ hden0] at h1
    exact h1
  have hratio_ge1 : 1 ≤ (1 - a * s0) / (1 - a * s1) := by
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct h1s1_le_1s0 (Field.inv_pos_direct h1s1_pos).le
    rw [Fraction.Field.mul_inv_cancel _ hden1] at h1
    exact h1
  have hds_nn : 0 ≤ s1 - s0 := rat_sub_nonneg_of_le hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hprod1]
    have hnn := Arithmetic.mul_nonneg_direct hds_nn (atanIntegrand_pos s1).le
    have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hratio_le1 hnn
    have hR : 1 * ((s1 - s0) * atanIntegrand s1) = (s1 - s0) * atanIntegrand s1 := by ring1
    rw [hR] at hm
    exact hm
  · rw [hprod0]
    have hnn := Arithmetic.mul_nonneg_direct hds_nn (atanIntegrand_pos s0).le
    have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hratio_ge1 hnn
    have hL : 1 * ((s1 - s0) * atanIntegrand s0) = (s1 - s0) * atanIntegrand s0 := by ring1
    rw [hL] at hm
    exact hm
  · have htdiff_nn : 0 ≤ (a + s1) / (1 - a * s1) - (a + s0) / (1 - a * s0) := by
      rw [htdiff]
      exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct h1a2_pos.le hds_nn)
        (Arithmetic.mul_pos_direct h1s1_pos h1s0_pos).le
    have hdiff_le1 : atanIntegrand ((a + s0) / (1 - a * s0)) - atanIntegrand ((a + s1) / (1 - a * s1)) ≤ 1 := by
      have h1 := atanIntegrand_le_one ((a + s0) / (1 - a * s0))
      have h2 := (atanIntegrand_pos ((a + s1) / (1 - a * s1))).le
      have h3 := Arithmetic.add_le_add_direct h1 (Arithmetic.neg_le_neg_direct h2)
      have hL : atanIntegrand ((a + s0) / (1 - a * s0)) + (-atanIntegrand ((a + s1) / (1 - a * s1))) =
          atanIntegrand ((a + s0) / (1 - a * s0)) - atanIntegrand ((a + s1) / (1 - a * s1)) := by ring1
      have hR : (1 : Rational) + (-0) = 1 := by ring1
      rw [hL, hR] at h3
      exact h3
    have hstep1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hdiff_le1 htdiff_nn
    have hR1 : ((a + s1) / (1 - a * s1) - (a + s0) / (1 - a * s0)) * 1 =
        (a + s1) / (1 - a * s1) - (a + s0) / (1 - a * s0) := by ring1
    rw [hR1] at hstep1
    have hden_ge : (1 - a * s1) ^ 2 ≤ (1 - a * s1) * (1 - a * s0) := by
      have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1s1_le_1s0 h1s1_pos.le
      have hL : (1 - a * s1) * (1 - a * s1) = (1 - a * s1) ^ 2 := by ring1
      rw [hL] at h1
      exact h1
    have htdiff_le : (a + s1) / (1 - a * s1) - (a + s0) / (1 - a * s0) ≤
        ((1 + a ^ 2) / (1 - a * s1) ^ 2) * (s1 - s0) := by
      rw [htdiff]
      have hdiv := Field.div_le_div_of_nonneg_left_direct
        (Arithmetic.mul_nonneg_direct h1a2_pos.le hds_nn)
        (Arithmetic.exact_rational_sq_pos hden1) hden_ge
      have hR : (1 + a ^ 2) * (s1 - s0) / (1 - a * s1) ^ 2 =
          ((1 + a ^ 2) / (1 - a * s1) ^ 2) * (s1 - s0) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1
      rw [hR] at hdiv
      exact hdiv
    exact hstep1.trans htdiff_le

private def mobiusMap (a : Rational) (xs : List Rational) : List Rational :=
  xs.map (fun s => (a + s) / (1 - a * s))

private theorem mobiusMap_strictNonneg {a b : Rational} (ha : 0 ≤ a) (hab : a * b < 1) :
    ∀ {xs : List Rational}, StrictNonneg xs → (∀ x ∈ xs, x ≤ b) → StrictNonneg (mobiusMap a xs)
  | [], _, _ => trivial
  | [x], hx, hxb => by
      have hden : 0 < 1 - a * x :=
        rat_sub_pos_of_lt ((Arithmetic.mul_le_mul_of_nonneg_left_direct (hxb x List.mem_cons_self) ha).trans_lt hab)
      have hnum : 0 ≤ a + x := by
        have h1 := Arithmetic.add_le_add_direct ha hx
        have h0 : (0 : Rational) + 0 = 0 := by ring1
        rw [h0] at h1; exact h1
      exact Field.div_nonneg_direct hnum hden.le
  | x :: y :: rest, h, hxb => by
      have hx_le : x ≤ b := hxb x List.mem_cons_self
      have hy_le : y ≤ b := hxb y (List.mem_cons_of_mem x List.mem_cons_self)
      have hdx : 0 < 1 - a * x :=
        rat_sub_pos_of_lt ((Arithmetic.mul_le_mul_of_nonneg_left_direct hx_le ha).trans_lt hab)
      have hdy : 0 < 1 - a * y :=
        rat_sub_pos_of_lt ((Arithmetic.mul_le_mul_of_nonneg_left_direct hy_le ha).trans_lt hab)
      have hnum : 0 ≤ a + x := by
        have h1 := Arithmetic.add_le_add_direct ha h.1
        have h0 : (0 : Rational) + 0 = 0 := by ring1
        rw [h0] at h1; exact h1
      have hlt : (a + x) / (1 - a * x) < (a + y) / (1 - a * y) := by
        apply rat_lt_of_sub_pos
        rw [Fraction.Field.div_sub_div_direct _ _ _ _ hdy.ne' hdx.ne']
        have hnum_eq : (a + y) * (1 - a * x) - (a + x) * (1 - a * y) = (1 + a ^ 2) * (y - x) := by ring1
        rw [hnum_eq]
        exact Field.div_pos_direct
          (Arithmetic.mul_pos_direct (Source.denominator_pos a) (rat_sub_pos_of_lt h.2.1))
          (Arithmetic.mul_pos_direct hdy hdx)
      exact ⟨Field.div_nonneg_direct hnum hdx.le, hlt,
        mobiusMap_strictNonneg ha hab h.2.2 (fun z hz => hxb z (List.mem_cons_of_mem x hz))⟩

private theorem mobiusMap_darboux_bracket {a b : Rational} (ha : 0 ≤ a) (hab : a * b < 1) :
    ∀ {xs : List Rational}, StrictNonneg xs → (∀ x ∈ xs, x ≤ b) →
      darbouxLower (mobiusMap a xs) ≤ darbouxLower xs ∧
      darbouxUpper xs ≤ darbouxUpper (mobiusMap a xs)
  | [], _, _ => ⟨Basic.le_refl 0, Basic.le_refl 0⟩
  | [_], _, _ => ⟨Basic.le_refl 0, Basic.le_refl 0⟩
  | x :: y :: rest, h, hxb => by
      have hy_le : y ≤ b := hxb y (List.mem_cons_of_mem x List.mem_cons_self)
      have hcell := mobius_cell_ineq ha h.1 h.2.1.le
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct hy_le ha).trans_lt hab)
      have ih := mobiusMap_darboux_bracket ha hab h.2.2 (fun z hz => hxb z (List.mem_cons_of_mem x hz))
      exact ⟨Arithmetic.add_le_add_direct hcell.1 ih.1, Arithmetic.add_le_add_direct hcell.2.1 ih.2⟩

private def ConsecBound (step : Rational) : List Rational → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b - a ≤ step ∧ ConsecBound step (b :: rest)

private theorem darboux_width_consecBound_aux (step : Rational) (hstep : 0 ≤ step) :
    ∀ (a : Rational) (rest : List Rational),
      StrictNonneg (a :: rest) → ConsecBound step (a :: rest) →
      ∃ last : Rational, 0 ≤ last ∧
        darbouxUpper (a :: rest) - darbouxLower (a :: rest) ≤
          step * (atanIntegrand a - atanIntegrand last)
  | a, [], ha, _ => ⟨a, ha, by
      change (0 : Rational) - 0 ≤ step * (atanIntegrand a - atanIntegrand a)
      have h0 : (0 : Rational) - 0 = 0 := by ring1
      have hR : step * (atanIntegrand a - atanIntegrand a) = 0 := by ring1
      rw [h0, hR]⟩
  | a, b :: rest, h, hcb => by
      obtain ⟨last, hlast, ih⟩ := darboux_width_consecBound_aux step hstep b rest h.2.2 hcb.2
      refine ⟨last, hlast, ?_⟩
      change ((b - a) * atanIntegrand a + darbouxUpper (b :: rest)) -
        ((b - a) * atanIntegrand b + darbouxLower (b :: rest)) ≤ _
      have hf_nn : 0 ≤ atanIntegrand a - atanIntegrand b :=
        rat_sub_nonneg_of_le (atanIntegrand_antitone h.1 h.2.1.le)
      have hcell := Arithmetic.mul_le_mul_of_nonneg_right_direct hcb.1 hf_nn
      have hsum := Arithmetic.add_le_add_direct hcell ih
      have hL : (b - a) * (atanIntegrand a - atanIntegrand b) +
          (darbouxUpper (b :: rest) - darbouxLower (b :: rest)) =
          ((b - a) * atanIntegrand a + darbouxUpper (b :: rest)) -
          ((b - a) * atanIntegrand b + darbouxLower (b :: rest)) := by ring1
      have hR : step * (atanIntegrand a - atanIntegrand b) +
          step * (atanIntegrand b - atanIntegrand last) =
          step * (atanIntegrand a - atanIntegrand last) := by ring1
      rw [hL, hR] at hsum
      exact hsum

private theorem darboux_width_le_of_consecBound (step : Rational) (hstep : 0 ≤ step)
    {xs : List Rational} (hsn : StrictNonneg xs) (hcb : ConsecBound step xs) :
    darbouxUpper xs - darbouxLower xs ≤ step := by
  cases xs with
  | nil =>
      change (0 : Rational) - 0 ≤ step
      have h0 : (0 : Rational) - 0 = 0 := by ring1
      rw [h0]; exact hstep
  | cons a rest =>
      obtain ⟨last, _, hbound⟩ := darboux_width_consecBound_aux step hstep a rest hsn hcb
      have hdiff_le : atanIntegrand a - atanIntegrand last ≤ 1 := by
        have h1 := atanIntegrand_le_one a
        have h2 := (atanIntegrand_pos last).le
        have h3 := Arithmetic.add_le_add_direct h1 (Arithmetic.neg_le_neg_direct h2)
        have hL : atanIntegrand a + (-atanIntegrand last) = atanIntegrand a - atanIntegrand last := by ring1
        have hR : (1 : Rational) + (-0) = 1 := by ring1
        rw [hL, hR] at h3; exact h3
      have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct hdiff_le hstep
      have hR : step * 1 = step := by ring1
      rw [hR] at hm
      exact hbound.trans hm

private theorem uniformNodes_consecBound_aux (a b : Rational) (n : Nat) (hn : 0 < n) :
    ∀ k m : Nat, ConsecBound ((b - a) / (n : Rational))
      ((List.range (m + 1)).map (fun j => a + (((k + j : Nat) : Rational) / (n : Rational)) * (b - a)))
  | _, 0 => trivial
  | k, m + 1 => by
      have ih := uniformNodes_consecBound_aux a b n hn (k + 1) m
      rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map]
      have hrew : (List.range (m + 1)).map ((fun j : Nat =>
            a + (((k + j : Nat) : Rational) / (n : Rational)) * (b - a)) ∘ Nat.succ) =
          (List.range (m + 1)).map (fun j : Nat =>
            a + ((((k + 1) + j : Nat) : Rational) / (n : Rational)) * (b - a)) := by
        apply Purelib.Data.List.Map.map_congr_left
        intro j _
        change a + (((k + (j + 1) : Nat) : Rational) / (n : Rational)) * (b - a) = _
        have hidx : k + (j + 1) = (k + 1) + j := by omega0
        rw [hidx]
      rw [hrew]
      rw [range_succ_eq_map, List.map_cons, Purelib.Data.List.Map.map_map] at ih ⊢
      refine ⟨?_, ih⟩
      have hdiff : (a + ((((k + 1) + 0 : Nat) : Rational) / (n : Rational)) * (b - a)) -
          (a + (((k + 0 : Nat) : Rational) / (n : Rational)) * (b - a)) = (b - a) / (n : Rational) := by
        rw [Nat.add_zero (k + 1), Nat.add_zero k, Fraction.Cast.natCast_add_direct]
        have h1 : ((1 : Nat) : Rational) = 1 := by decide +kernel
        rw [h1, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hdiff]

private theorem uniformNodes_consecBound (a b : Rational) (n : Nat) (hn : 0 < n) :
    ConsecBound ((b - a) / (n : Rational)) (uniformNodes a b n) := by
  have h := uniformNodes_consecBound_aux a b n hn 0 n
  have heq : (List.range (n + 1)).map (fun j => a + (((0 + j : Nat) : Rational) / (n : Rational)) * (b - a)) =
      uniformNodes a b n := by
    unfold uniformNodes
    apply Purelib.Data.List.Map.map_congr_left
    intro j _
    rw [Nat.zero_add]
  rw [heq] at h
  exact h

private theorem mobiusMap_consecBound {a b step : Rational} (ha : 0 ≤ a) (hab : a * b < 1) :
    ∀ {xs : List Rational}, StrictNonneg xs → (∀ x ∈ xs, x ≤ b) → ConsecBound step xs →
      ConsecBound (((1 + a ^ 2) / (1 - a * b) ^ 2) * step) (mobiusMap a xs)
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, h, hxb, hcb => by
      have hx_le : x ≤ b := hxb x List.mem_cons_self
      have hy_le : y ≤ b := hxb y (List.mem_cons_of_mem x List.mem_cons_self)
      have h1ab_pos : 0 < 1 - a * b := rat_sub_pos_of_lt hab
      have h1ay_ge : 1 - a * b ≤ 1 - a * y :=
        rat_add_le_add_left
          (Arithmetic.neg_le_neg_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct hy_le ha)) 1
      have h1ax_ge : 1 - a * b ≤ 1 - a * x :=
        rat_add_le_add_left
          (Arithmetic.neg_le_neg_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct hx_le ha)) 1
      have h1ay_pos : 0 < 1 - a * y := h1ab_pos.trans_le h1ay_ge
      have h1ax_pos : 0 < 1 - a * x := h1ab_pos.trans_le h1ax_ge
      have hdiff : (a + y) / (1 - a * y) - (a + x) / (1 - a * x) =
          (1 + a ^ 2) * (y - x) / ((1 - a * y) * (1 - a * x)) := by
        rw [Fraction.Field.div_sub_div_direct _ _ _ _ h1ay_pos.ne' h1ax_pos.ne']
        congr 1; ring1
      have hden_ge : (1 - a * b) ^ 2 ≤ (1 - a * y) * (1 - a * x) := by
        have h1 := Arithmetic.mul_le_mul_direct h1ay_ge h1ax_ge h1ab_pos.le h1ay_pos.le
        have hL : (1 - a * b) * (1 - a * b) = (1 - a * b) ^ 2 := by ring1
        rw [hL] at h1
        exact h1
      have hbound : (a + y) / (1 - a * y) - (a + x) / (1 - a * x) ≤
          ((1 + a ^ 2) / (1 - a * b) ^ 2) * step := by
        rw [hdiff]
        have hnum_nn : 0 ≤ (1 + a ^ 2) * (y - x) :=
          Arithmetic.mul_nonneg_direct (Source.denominator_pos a).le (rat_sub_nonneg_of_le h.2.1.le)
        have h1 := Field.div_le_div_of_nonneg_left_direct hnum_nn
          (Arithmetic.exact_rational_sq_pos h1ab_pos.ne') hden_ge
        have h2 : (1 + a ^ 2) * (y - x) / (1 - a * b) ^ 2 =
            ((1 + a ^ 2) / (1 - a * b) ^ 2) * (y - x) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1
        rw [h2] at h1
        have hfac_nn : 0 ≤ (1 + a ^ 2) / (1 - a * b) ^ 2 :=
          Field.div_nonneg_direct (Source.denominator_pos a).le (Arithmetic.exact_rational_sq_pos h1ab_pos.ne').le
        exact h1.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hcb.1 hfac_nn)
      exact ⟨hbound, mobiusMap_consecBound ha hab h.2.2
        (fun z hz => hxb z (List.mem_cons_of_mem x hz)) hcb.2⟩

/-- Exact rational Möbius shift theorem for `atanMid`:
for `0 ≤ a`, `0 ≤ b`, `a * b < 1`, and `c = (a + b) / (1 - a * b)`,
`|atanMid 0 b n - atanMid a c n| ≤ (((1 + a²) / (1 - a b)²) * b + (c - a)) / n`. -/
public theorem atanMid_mobius_shift {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1)
    (n : Nat) (hn : 0 < n) :
    let c := (a + b) / (1 - a * b)
    Fraction.abs (atanMid 0 b n - atanMid a c n) ≤
      (((1 + a ^ 2) / (1 - a * b) ^ 2) * b + (c - a)) / (n : Rational) := by
  dsimp only
  let c := (a + b) / (1 - a * b)
  by_cases hb0 : b = 0
  · subst hb0
    have hc : (a + 0) / (1 - a * 0) = a := by
      have h1 : a + (0 : Rational) = a := by ring1
      have h2 : 1 - a * (0 : Rational) = 1 := by ring1
      rw [h1, h2, rat_div_one]
    change Fraction.abs (atanMid 0 0 n - atanMid a ((a + 0) / (1 - a * 0)) n) ≤
      (((1 + a ^ 2) / (1 - a * 0) ^ 2) * 0 + ((a + 0) / (1 - a * 0) - a)) / (n : Rational)
    rw [hc, (atan_self 0 n).2.2, (atan_self a n).2.2]
    have h0 : (0 : Rational) - 0 = 0 := by ring1
    have hR : (((1 + a ^ 2) / (1 - a * 0) ^ 2) * 0 + (a - a)) / (n : Rational) = 0 := by
      have hnum : ((1 + a ^ 2) / (1 - a * 0) ^ 2) * 0 + (a - a) = 0 := by ring1
      rw [hnum, Fraction.Field.zero_div_direct]
    rw [h0, hR, abs_of_nonnegative (Basic.le_refl 0)]
  · have hb_pos : 0 < b := ⟨hb, fun h => hb0 (Basic.le_antisymm b 0 h hb)⟩
    have h1ab_pos : 0 < 1 - a * b := rat_sub_pos_of_lt hab
    have hac_lt : a < c := by
      apply rat_lt_of_sub_pos
      dsimp only [c]
      have hdiff : (a + b) / (1 - a * b) - a = (1 + a ^ 2) * b / (1 - a * b) := by
        apply Fraction.Field.mul_right_cancel_of_ne h1ab_pos.ne'
        rw [rat_sub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ h1ab_pos.ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ h1ab_pos.ne']
        ring1
      rw [hdiff]
      exact Field.div_pos_direct (Arithmetic.mul_pos_direct (Source.denominator_pos a) hb_pos) h1ab_pos
    let U := uniformNodes 0 b n
    let P := mobiusMap a U
    let Q := uniformNodes a c n
    have hU_sn := uniformNodes_strictNonneg 0 b n hn (Basic.le_refl 0) hb_pos
    have hU_end := uniformNodes_endpoints 0 b n hn hb
    have hP_sn := mobiusMap_strictNonneg ha hab hU_sn (fun x hx => (hU_end.2.2 x hx).2)
    have hQ_sn := uniformNodes_strictNonneg a c n hn ha hac_lt
    have hQ_end := uniformNodes_endpoints a c n hn hac_lt.le
    have haP : a ∈ P := by
      apply Purelib.Data.List.Map.mem_map.mpr
      refine ⟨0, hU_end.1, ?_⟩
      have h1 : a + (0 : Rational) = a := by ring1
      have h2 : 1 - a * (0 : Rational) = 1 := by ring1
      rw [h1, h2, rat_div_one]
    have hcP : c ∈ P := by
      apply Purelib.Data.List.Map.mem_map.mpr
      exact ⟨b, hU_end.2.1, rfl⟩
    have hP_bounds : ∀ y ∈ P, a ≤ y ∧ y ≤ c := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Purelib.Data.List.Map.mem_map.mp hy
      have hx0 := (hU_end.2.2 x hx).1
      have hxb := (hU_end.2.2 x hx).2
      have h1ax_pos : 0 < 1 - a * x :=
        rat_sub_pos_of_lt ((Arithmetic.mul_le_mul_of_nonneg_left_direct hxb ha).trans_lt hab)
      constructor
      · apply rat_le_of_sub_nonneg
        have hdiff : (a + x) / (1 - a * x) - a = (1 + a ^ 2) * x / (1 - a * x) := by
          apply Fraction.Field.mul_right_cancel_of_ne h1ax_pos.ne'
          rw [rat_sub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ h1ax_pos.ne',
            Fraction.Field.div_mul_cancel_of_ne _ _ h1ax_pos.ne']
          ring1
        rw [hdiff]
        exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (Source.denominator_pos a).le hx0) h1ax_pos.le
      · apply rat_le_of_sub_nonneg
        dsimp only [c]
        rw [Fraction.Field.div_sub_div_direct _ _ _ _ h1ab_pos.ne' h1ax_pos.ne']
        have hnum : (a + b) * (1 - a * x) - (a + x) * (1 - a * b) = (1 + a ^ 2) * (b - x) := by ring1
        rw [hnum]
        exact Field.div_nonneg_direct
          (Arithmetic.mul_nonneg_direct (Source.denominator_pos a).le (rat_sub_nonneg_of_le hxb))
          (Arithmetic.mul_pos_direct h1ab_pos h1ax_pos).le
    have hbr_mob := mobiusMap_darboux_bracket ha hab hU_sn (fun x hx => (hU_end.2.2 x hx).2)
    have hov1 : darbouxLower P ≤ darbouxUpper Q :=
      darboux_common_refinement hP_sn hQ_sn haP hcP hP_bounds hQ_end.1 hQ_end.2.1 hQ_end.2.2
    have hov2 : darbouxLower Q ≤ darbouxUpper P :=
      darboux_common_refinement hQ_sn hP_sn hQ_end.1 hQ_end.2.1 hQ_end.2.2 haP hcP hP_bounds
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    have hU_br := atanMid_in_bracket 0 b n (Basic.le_refl 0) hb
    have hQ_br := atanMid_in_bracket a c n ha hac_lt.le
    have hUlo : darbouxLower U = atanLower 0 b n := by unfold atanLower; rw [ite_eq_right hne]
    have hUup : darbouxUpper U = atanUpper 0 b n := by unfold atanUpper; rw [ite_eq_right hne]
    have hQlo : darbouxLower Q = atanLower a c n := by unfold atanLower; rw [ite_eq_right hne]
    have hQup : darbouxUpper Q = atanUpper a c n := by unfold atanUpper; rw [ite_eq_right hne]
    have hm1l : darbouxLower P ≤ atanMid 0 b n := hbr_mob.1.trans (hUlo ▸ hU_br.1)
    have hm1u : atanMid 0 b n ≤ darbouxUpper P := (hU_br.2.trans (hUup ▸ Basic.le_refl _)).trans hbr_mob.2
    have hclose := mid_sub_le_of_overlap hm1l hm1u (hQlo ▸ hQ_br.1) (hQup ▸ hQ_br.2) hov1 hov2
    have hcbU := uniformNodes_consecBound 0 b n hn
    have hcbP := mobiusMap_consecBound ha hab hU_sn (fun x hx => (hU_end.2.2 x hx).2) hcbU
    have hstepP_nn : 0 ≤ ((1 + a ^ 2) / (1 - a * b) ^ 2) * ((b - 0) / (n : Rational)) :=
      Arithmetic.mul_nonneg_direct
        (Field.div_nonneg_direct (Source.denominator_pos a).le (Arithmetic.exact_rational_sq_pos h1ab_pos.ne').le)
        (Field.div_nonneg_direct (rat_sub_nonneg_of_le hb) (rat_natCast_pos hn).le)
    have hwP := darboux_width_le_of_consecBound _ hstepP_nn hP_sn hcbP
    have hwQ : darbouxUpper Q - darbouxLower Q ≤ (c - a) / (n : Rational) := by
      rw [hQup, hQlo]; exact atanUpper_sub_lower_le a c n hn hac_lt.le
    have htot := Arithmetic.add_le_add_direct hwP hwQ
    have hR : ((1 + a ^ 2) / (1 - a * b) ^ 2) * ((b - 0) / (n : Rational)) + (c - a) / (n : Rational) =
        (((1 + a ^ 2) / (1 - a * b) ^ 2) * b + (c - a)) / (n : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct (b - 0) (n : Rational),
        Fraction.Field.div_eq_mul_inv_direct (c - a) (n : Rational),
        Fraction.Field.div_eq_mul_inv_direct _ (n : Rational)]
      ring1
    rw [hR] at htot
    exact hclose.trans htot

/-- Exact Möbius addition law for `atanMid`: for `0 ≤ a`, `0 ≤ b`, `a * b < 1`,
`|atanMid 0 a n + atanMid 0 b n - atanMid 0 ((a + b) / (1 - a * b)) n| ≤ K / n`. -/
public theorem atanMid_mobius_add {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b < 1)
    (n : Nat) (hn : 0 < n) :
    let c := (a + b) / (1 - a * b)
    Fraction.abs (atanMid 0 a n + atanMid 0 b n - atanMid 0 c n) ≤
      (((1 + a ^ 2) / (1 - a * b) ^ 2) * b + (c - a) + 2 * c) / (n : Rational) := by
  dsimp only
  let c := (a + b) / (1 - a * b)
  have h1ab_pos : 0 < 1 - a * b := rat_sub_pos_of_lt hab
  have hac : a ≤ c := by
    apply rat_le_of_sub_nonneg
    dsimp only [c]
    have hdiff : (a + b) / (1 - a * b) - a = (1 + a ^ 2) * b / (1 - a * b) := by
      apply Fraction.Field.mul_right_cancel_of_ne h1ab_pos.ne'
      rw [rat_sub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ h1ab_pos.ne',
        Fraction.Field.div_mul_cancel_of_ne _ _ h1ab_pos.ne']
      ring1
    rw [hdiff]
    exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (Source.denominator_pos a).le hb) h1ab_pos.le
  have hshift := atanMid_mobius_shift ha hb hab n hn
  have hadd := atanMid_add_interval (Basic.le_refl 0) ha hac n hn
  have htri := rat_abs_sub_triangle
    (atanMid 0 a n + atanMid 0 b n)
    (atanMid 0 a n + atanMid a c n)
    (atanMid 0 c n)
  have heq : (atanMid 0 a n + atanMid 0 b n) - (atanMid 0 a n + atanMid a c n) =
      atanMid 0 b n - atanMid a c n := by ring1
  rw [heq] at htri
  have hsum := Arithmetic.add_le_add_direct hshift hadd
  have hR : (((1 + a ^ 2) / (1 - a * b) ^ 2) * b + (c - a)) / (n : Rational) +
      2 * (c - 0) / (n : Rational) =
      (((1 + a ^ 2) / (1 - a * b) ^ 2) * b + (c - a) + 2 * c) / (n : Rational) := by
    rw [Fraction.Field.div_eq_mul_inv_direct _ (n : Rational),
      Fraction.Field.div_eq_mul_inv_direct _ (n : Rational),
      Fraction.Field.div_eq_mul_inv_direct _ (n : Rational)]
    ring1
  rw [hR] at hsum
  exact htri.trans hsum

/-- Exact reciprocal reflection: for `0 < t ≤ 1`,
`|atanMid t 1 n - atanMid 1 (1 / t) n| ≤ ((1 / t ^ 2) * (1 - t) + (1 / t - 1)) / n`. -/
private theorem inv_cell_ineq {s0 s1 : Rational} (hs0 : 0 < s0) (hs : s0 ≤ s1) :
    let u0 := 1 / s1
    let u1 := 1 / s0
    (u1 - u0) * atanIntegrand u1 ≤ (s1 - s0) * atanIntegrand s0 ∧
    (s1 - s0) * atanIntegrand s1 ≤ (u1 - u0) * atanIntegrand u0 := by
  dsimp only
  have hs1 : 0 < s1 := hs0.trans_le hs
  have hdiff : 1 / s0 - 1 / s1 = (s1 - s0) / (s0 * s1) := by
    rw [Fraction.Field.div_sub_div_direct _ _ _ _ hs0.ne' hs1.ne']
    congr 1; ring1
  have hfinv : ∀ {s : Rational}, 0 < s → atanIntegrand (1 / s) = s ^ 2 / (1 + s ^ 2) := by
    intro s hspos
    unfold atanIntegrand
    have hsq_pos : 0 < s ^ 2 := Arithmetic.exact_rational_sq_pos hspos.ne'
    have h1 : 1 + (1 / s) ^ 2 = (1 + s ^ 2) / s ^ 2 := by
      apply Fraction.Field.mul_right_cancel_of_ne hsq_pos.ne'
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hsq_pos.ne', rat_div_pow]
      have h1sq : (1 : Rational) ^ 2 = 1 := by decide +kernel
      rw [h1sq, rat_add_mul, Fraction.Field.div_mul_cancel_of_ne _ _ hsq_pos.ne']
      ring1
    rw [h1, Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct (1 + s ^ 2),
      Fraction.Field.div_eq_mul_inv_direct (s ^ 2), Fraction.Field.one_mul, Fraction.Field.inv_mul_direct]
    have hinv_inv : (s ^ 2)⁻¹⁻¹ = s ^ 2 := by
      have hi : (s ^ 2)⁻¹ ≠ 0 := (Field.inv_pos_direct hsq_pos).ne'
      apply Fraction.Field.mul_right_cancel_of_ne hi
      rw [Fraction.Field.inv_mul_cancel _ hi, Fraction.Field.mul_inv_cancel _ hsq_pos.ne']
    rw [hinv_inv]
    ring1
  have hds_nn : 0 ≤ s1 - s0 := rat_sub_nonneg_of_le hs
  constructor
  · rw [hdiff, hfinv hs0]
    unfold atanIntegrand
    have hprod : ((s1 - s0) / (s0 * s1)) * (s0 ^ 2 / (1 + s0 ^ 2)) =
        (s0 / s1) * ((s1 - s0) * (1 / (1 + s0 ^ 2))) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_mul_direct]
      have hcancel := Fraction.Field.mul_inv_cancel s0 hs0.ne'
      calc
        (s1 - s0) * (s0⁻¹ * s1⁻¹) * (s0 ^ 2 * (1 + s0 ^ 2)⁻¹)
            = (s0 * s0⁻¹) * (s0 * s1⁻¹) * ((s1 - s0) * (1 * (1 + s0 ^ 2)⁻¹)) := by ring1
        _ = 1 * (s0 * s1⁻¹) * ((s1 - s0) * (1 * (1 + s0 ^ 2)⁻¹)) := by rw [hcancel]
        _ = s0 * s1⁻¹ * ((s1 - s0) * (1 * (1 + s0 ^ 2)⁻¹)) := by ring1
    rw [hprod]
    have hrat_le1 : s0 / s1 ≤ 1 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hs (Field.inv_pos_direct hs1).le
      rw [Fraction.Field.mul_inv_cancel _ hs1.ne'] at h1
      exact h1
    have hnn : 0 ≤ (s1 - s0) * (1 / (1 + s0 ^ 2)) := Arithmetic.mul_nonneg_direct hds_nn
      (Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) (Source.denominator_pos s0).le)
    have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hrat_le1 hnn
    have hR : 1 * ((s1 - s0) * (1 / (1 + s0 ^ 2))) = (s1 - s0) * (1 / (1 + s0 ^ 2)) := by ring1
    rw [hR] at hm
    exact hm
  · rw [hdiff, hfinv hs1]
    unfold atanIntegrand
    have hprod : ((s1 - s0) / (s0 * s1)) * (s1 ^ 2 / (1 + s1 ^ 2)) =
        (s1 / s0) * ((s1 - s0) * (1 / (1 + s1 ^ 2))) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.inv_mul_direct]
      have hcancel := Fraction.Field.mul_inv_cancel s1 hs1.ne'
      calc
        (s1 - s0) * (s0⁻¹ * s1⁻¹) * (s1 ^ 2 * (1 + s1 ^ 2)⁻¹)
            = (s1 * s1⁻¹) * (s1 * s0⁻¹) * ((s1 - s0) * (1 * (1 + s1 ^ 2)⁻¹)) := by ring1
        _ = 1 * (s1 * s0⁻¹) * ((s1 - s0) * (1 * (1 + s1 ^ 2)⁻¹)) := by rw [hcancel]
        _ = s1 * s0⁻¹ * ((s1 - s0) * (1 * (1 + s1 ^ 2)⁻¹)) := by ring1
    rw [hprod]
    have hrat_ge1 : 1 ≤ s1 / s0 := by
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hs (Field.inv_pos_direct hs0).le
      rw [Fraction.Field.mul_inv_cancel _ hs0.ne'] at h1
      exact h1
    have hnn : 0 ≤ (s1 - s0) * (1 / (1 + s1 ^ 2)) := Arithmetic.mul_nonneg_direct hds_nn
      (Field.div_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1) (Source.denominator_pos s1).le)
    have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hrat_ge1 hnn
    have hL : 1 * ((s1 - s0) * (1 / (1 + s1 ^ 2))) = (s1 - s0) * (1 / (1 + s1 ^ 2)) := by ring1
    rw [hL] at hm
    exact hm

private def invRevMap : List Rational → List Rational
  | [] => []
  | x :: xs => invRevMap xs ++ [1 / x]

private theorem mem_invRevMap :
    ∀ (xs : List Rational) (z : Rational), z ∈ invRevMap xs ↔ ∃ x ∈ xs, 1 / x = z
  | [], z => by
      constructor
      · intro h; cases h
      · rintro ⟨_, hx, _⟩; cases hx
  | x :: xs, z => by
      constructor
      · intro h
        cases (mem_append_or (invRevMap xs) [1 / x] z).mp h with
        | inl h1 =>
            obtain ⟨y, hy, rfl⟩ := (mem_invRevMap xs z).mp h1
            exact ⟨y, List.mem_cons_of_mem x hy, rfl⟩
        | inr h2 =>
            cases h2 with
            | head => exact ⟨x, List.mem_cons_self, rfl⟩
            | tail _ h3 => cases h3
      · rintro ⟨y, hy, rfl⟩
        apply (mem_append_or (invRevMap xs) [1 / x] (1 / y)).mpr
        cases hy with
        | head => exact Or.inr List.mem_cons_self
        | tail _ h1 => exact Or.inl ((mem_invRevMap xs (1 / y)).mpr ⟨y, h1, rfl⟩)

private theorem invRevMap_snoc_head :
    ∀ (x : Rational) (xs : List Rational),
      ∃ init : List Rational, invRevMap (x :: xs) = init ++ [1 / x] :=
  fun _ xs => ⟨invRevMap xs, rfl⟩

private theorem darboux_append_single :
    ∀ (xs : List Rational) (a b : Rational),
      darbouxLower (xs ++ [a, b]) = darbouxLower (xs ++ [a]) + (b - a) * atanIntegrand b ∧
      darbouxUpper (xs ++ [a, b]) = darbouxUpper (xs ++ [a]) + (b - a) * atanIntegrand a := by
  intro xs a b
  have h := darboux_append_shared xs a [b]
  change darbouxLower (xs ++ [a, b]) = darbouxLower (xs ++ [a]) + ((b - a) * atanIntegrand b + 0) ∧
    darbouxUpper (xs ++ [a, b]) = darbouxUpper (xs ++ [a]) + ((b - a) * atanIntegrand a + 0) at h
  exact ⟨by rw [h.1]; ring1, by rw [h.2]; ring1⟩

private theorem strictNonneg_append_single :
    ∀ {xs : List Rational} {a b : Rational},
      StrictNonneg (xs ++ [a]) → a < b → StrictNonneg (xs ++ [a, b]) := by
  intro xs a b hxa hab
  have ha_nn : 0 ≤ a := by
    have hmem : a ∈ xs ++ [a] := (mem_append_or xs [a] a).mpr (Or.inr List.mem_cons_self)
    cases hxs : xs ++ [a] with
    | nil => rw [hxs] at hmem; cases hmem
    | cons x0 tl =>
        rw [hxs] at hxa hmem
        exact (strictNonneg_head_nonneg hxa).trans (strictNonneg_mem_ge_head hxa hmem)
  exact strictNonneg_append_shared hxa ⟨ha_nn, hab, ha_nn.trans hab.le⟩

private theorem invRevMap_properties {t : Rational} (ht : 0 < t) :
    ∀ {xs : List Rational}, StrictNonneg xs → (∀ x ∈ xs, t ≤ x) →
      StrictNonneg (invRevMap xs) ∧
      darbouxLower (invRevMap xs) ≤ darbouxUpper xs ∧
      darbouxLower xs ≤ darbouxUpper (invRevMap xs)
  | [], _, _ => ⟨trivial, Basic.le_refl 0, Basic.le_refl 0⟩
  | [x], _, hxt => by
      have hx : 0 < x := ht.trans_le (hxt x List.mem_cons_self)
      exact ⟨Field.div_nonneg_direct (by decide +kernel) hx.le, Basic.le_refl 0, Basic.le_refl 0⟩
  | x :: y :: rest, h, hxt => by
      have hx : 0 < x := ht.trans_le (hxt x List.mem_cons_self)
      have hy : 0 < y := hx.trans h.2.1
      have ih := invRevMap_properties ht h.2.2 (fun z hz => hxt z (List.mem_cons_of_mem x hz))
      have hinv_lt : 1 / y < 1 / x := by
        apply rat_lt_of_sub_pos
        rw [Fraction.Field.div_sub_div_direct _ _ _ _ hx.ne' hy.ne']
        have hnum : 1 * y - 1 * x = y - x := by ring1
        rw [hnum]
        exact Field.div_pos_direct (rat_sub_pos_of_lt h.2.1) (Arithmetic.mul_pos_direct hx hy)
      have hcell := inv_cell_ineq hx h.2.1.le
      have hshape : invRevMap (x :: y :: rest) = invRevMap rest ++ [1 / y, 1 / x] := by
        change (invRevMap rest ++ [1 / y]) ++ [1 / x] = invRevMap rest ++ [1 / y, 1 / x]
        exact List.append_assoc _ _ _
      have hprev : invRevMap (y :: rest) = invRevMap rest ++ [1 / y] := rfl
      rw [hshape]
      have hsn := strictNonneg_append_single (hprev ▸ ih.1) hinv_lt
      have hsplit := darboux_append_single (invRevMap rest) (1 / y) (1 / x)
      rw [hsplit.1, hsplit.2, ← hprev]
      refine ⟨hsn, ?_, ?_⟩
      · change darbouxLower (invRevMap (y :: rest)) + (1 / x - 1 / y) * atanIntegrand (1 / x) ≤
          (y - x) * atanIntegrand x + darbouxUpper (y :: rest)
        have hsum := Arithmetic.add_le_add_direct ih.2.1 hcell.1
        have hR : darbouxUpper (y :: rest) + (y - x) * atanIntegrand x =
            (y - x) * atanIntegrand x + darbouxUpper (y :: rest) := by ring1
        rw [hR] at hsum; exact hsum
      · change (y - x) * atanIntegrand y + darbouxLower (y :: rest) ≤
          darbouxUpper (invRevMap (y :: rest)) + (1 / x - 1 / y) * atanIntegrand (1 / y)
        have hsum := Arithmetic.add_le_add_direct ih.2.2 hcell.2
        have hL : darbouxLower (y :: rest) + (y - x) * atanIntegrand y =
            (y - x) * atanIntegrand y + darbouxLower (y :: rest) := by ring1
        rw [hL] at hsum; exact hsum

private theorem consecBound_append_single {step a b : Rational} :
    ∀ {xs : List Rational}, ConsecBound step (xs ++ [a]) → b - a ≤ step →
      ConsecBound step (xs ++ [a, b])
  | [], _, hba => ⟨hba, trivial⟩
  | [_], hxa, hba => ⟨hxa.1, ⟨hba, trivial⟩⟩
  | _ :: y :: rest, hxy, hba =>
      ⟨hxy.1, consecBound_append_single (xs := y :: rest) hxy.2 hba⟩

private theorem invRevMap_consecBound {t step : Rational} (ht : 0 < t) :
    ∀ {xs : List Rational}, StrictNonneg xs → (∀ x ∈ xs, t ≤ x) → ConsecBound step xs →
      ConsecBound ((1 / t ^ 2) * step) (invRevMap xs)
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, h, hxt, hcb => by
      have hx : t ≤ x := hxt x List.mem_cons_self
      have hy : t ≤ y := hxt y (List.mem_cons_of_mem x List.mem_cons_self)
      have hx_pos : 0 < x := ht.trans_le hx
      have hy_pos : 0 < y := ht.trans_le hy
      have ih := invRevMap_consecBound ht h.2.2 (fun z hz => hxt z (List.mem_cons_of_mem x hz)) hcb.2
      have hshape : invRevMap (x :: y :: rest) = invRevMap rest ++ [1 / y, 1 / x] := by
        change (invRevMap rest ++ [1 / y]) ++ [1 / x] = invRevMap rest ++ [1 / y, 1 / x]
        exact List.append_assoc _ _ _
      rw [hshape]
      apply consecBound_append_single ih
      rw [Fraction.Field.div_sub_div_direct _ _ _ _ hx_pos.ne' hy_pos.ne']
      have hnum : 1 * y - 1 * x = y - x := by ring1
      rw [hnum]
      have hden_ge : t ^ 2 ≤ x * y := by
        have h1 := Arithmetic.mul_le_mul_direct hx hy ht.le hx_pos.le
        have hL : t * t = t ^ 2 := by ring1
        rw [hL] at h1; exact h1
      have h1 := Field.div_le_div_of_nonneg_left_direct (rat_sub_nonneg_of_le h.2.1.le)
        (Arithmetic.exact_rational_sq_pos ht.ne') hden_ge
      have h2 : (y - x) / t ^ 2 = (1 / t ^ 2) * (y - x) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]; ring1
      rw [h2] at h1
      have hfac_nn : 0 ≤ 1 / t ^ 2 :=
        Field.div_nonneg_direct (by decide +kernel) (Arithmetic.exact_rational_sq_pos ht.ne').le
      exact h1.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hcb.1 hfac_nn)

/-- Exact reciprocal reflection for `atanMid`: for `0 < t ≤ 1`,
`|atanMid t 1 n - atanMid 1 (1 / t) n| ≤ (2 * (1 / t ^ 2) * (1 - t) + (1 / t - 1) + (1 - t)) / n`. -/
public theorem atanMid_inv_reflect {t : Rational} (ht : 0 < t) (ht1 : t ≤ 1) (n : Nat) (hn : 0 < n) :
    Fraction.abs (atanMid t 1 n - atanMid 1 (1 / t) n) ≤
      (2 * (1 / t ^ 2) * (1 - t) + (1 / t - 1) + (1 - t)) / (n : Rational) := by
  by_cases heq : t = 1
  · subst heq
    have h1 : (1 : Rational) / 1 = 1 := by decide +kernel
    rw [h1, (atan_self 1 n).2.2]
    have h0 : (0 : Rational) - 0 = 0 := by ring1
    have hR : (2 * (1 / (1 : Rational) ^ 2) * (1 - 1) + (1 - 1) + (1 - 1)) / (n : Rational) = 0 := by
      have hnum : 2 * (1 / (1 : Rational) ^ 2) * (1 - 1) + (1 - 1) + (1 - 1) = 0 := by ring1
      rw [hnum, Fraction.Field.zero_div_direct]
    rw [h0, hR, abs_of_nonnegative (Basic.le_refl 0)]
  · have ht_lt1 : t < 1 := ⟨ht1, fun h => heq (Basic.le_antisymm t 1 ht1 h)⟩
    have h1_lt_inv : 1 < 1 / t := by
      have h1 := Arithmetic.mul_lt_mul_of_pos_right_direct ht_lt1 (Field.inv_pos_direct ht)
      rw [Fraction.Field.mul_inv_cancel t ht.ne'] at h1
      rw [Fraction.Field.div_eq_mul_inv_direct]
      exact h1
    let U := uniformNodes t 1 n
    let P := invRevMap U
    let Q := uniformNodes 1 (1 / t) n
    have hU_sn := uniformNodes_strictNonneg t 1 n hn ht.le ht_lt1
    have hU_end := uniformNodes_endpoints t 1 n hn ht1
    have hP_props := invRevMap_properties ht hU_sn (fun x hx => (hU_end.2.2 x hx).1)
    have hQ_sn := uniformNodes_strictNonneg 1 (1 / t) n hn (by decide +kernel) h1_lt_inv
    have hQ_end := uniformNodes_endpoints 1 (1 / t) n hn h1_lt_inv.le
    have h1P : (1 : Rational) ∈ P :=
      (mem_invRevMap U 1).mpr ⟨1, hU_end.2.1, by decide +kernel⟩
    have hinvP : 1 / t ∈ P :=
      (mem_invRevMap U (1 / t)).mpr ⟨t, hU_end.1, rfl⟩
    have hP_bounds : ∀ z ∈ P, 1 ≤ z ∧ z ≤ 1 / t := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := (mem_invRevMap U z).mp hz
      have htx := (hU_end.2.2 x hx).1
      have hx1 := (hU_end.2.2 x hx).2
      have hx_pos : 0 < x := ht.trans_le htx
      constructor
      · have h1 := Field.div_le_div_of_nonneg_left_direct (by decide +kernel : (0 : Rational) ≤ 1) hx_pos hx1
        have hL : (1 : Rational) / 1 = 1 := by decide +kernel
        rw [hL] at h1; exact h1
      · exact Field.div_le_div_of_nonneg_left_direct (by decide +kernel) ht htx
    have hovPQ : darbouxLower P ≤ darbouxUpper Q :=
      darboux_common_refinement hP_props.1 hQ_sn h1P hinvP hP_bounds hQ_end.1 hQ_end.2.1 hQ_end.2.2
    have hovQP : darbouxLower Q ≤ darbouxUpper P :=
      darboux_common_refinement hQ_sn hP_props.1 hQ_end.1 hQ_end.2.1 hQ_end.2.2 h1P hinvP hP_bounds
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    have hUlo : darbouxLower U = atanLower t 1 n := by unfold atanLower; rw [ite_eq_right hne]
    have hUup : darbouxUpper U = atanUpper t 1 n := by unfold atanUpper; rw [ite_eq_right hne]
    have hQlo : darbouxLower Q = atanLower 1 (1 / t) n := by unfold atanLower; rw [ite_eq_right hne]
    have hQup : darbouxUpper Q = atanUpper 1 (1 / t) n := by unfold atanUpper; rw [ite_eq_right hne]
    let hPmid := (darbouxLower P + darbouxUpper P) / 2
    have hPlo_le_mid : darbouxLower P ≤ hPmid := by
      have h1 := darbouxLower_le_upper hP_props.1
      have h2 := rat_add_le_add_left h1 (darbouxLower P)
      have h3 := Arithmetic.mul_le_mul_of_nonneg_right_direct h2 (by decide +kernel : (0 : Rational) ≤ 1 / 2)
      rw [rat_half_mul_two, rat_div_two_eq_mul_half] at h3
      exact h3
    have hPmid_le_up : hPmid ≤ darbouxUpper P := by
      have h1 := darbouxLower_le_upper hP_props.1
      have h2 := rat_add_le_add_right h1 (darbouxUpper P)
      have h3 := Arithmetic.mul_le_mul_of_nonneg_right_direct h2 (by decide +kernel : (0 : Rational) ≤ 1 / 2)
      rw [rat_half_mul_two, rat_div_two_eq_mul_half] at h3
      exact h3
    have hU_br := atanMid_in_bracket t 1 n ht.le ht1
    have hQ_br := atanMid_in_bracket 1 (1 / t) n (by decide +kernel) h1_lt_inv.le
    have hclose1 := mid_sub_le_of_overlap (hUlo ▸ hU_br.1) (hUup ▸ hU_br.2) hPlo_le_mid hPmid_le_up
      hP_props.2.2 hP_props.2.1
    have hclose2 := mid_sub_le_of_overlap hPlo_le_mid hPmid_le_up (hQlo ▸ hQ_br.1) (hQup ▸ hQ_br.2)
      hovPQ hovQP
    have htri := rat_abs_sub_triangle (atanMid t 1 n) hPmid (atanMid 1 (1 / t) n)
    have hwU : darbouxUpper U - darbouxLower U ≤ (1 - t) / (n : Rational) := by
      rw [hUup, hUlo]; exact atanUpper_sub_lower_le t 1 n hn ht1
    have hwQ : darbouxUpper Q - darbouxLower Q ≤ (1 / t - 1) / (n : Rational) := by
      rw [hQup, hQlo]; exact atanUpper_sub_lower_le 1 (1 / t) n hn h1_lt_inv.le
    have hcbU := uniformNodes_consecBound t 1 n hn
    have hcbP := invRevMap_consecBound ht hU_sn (fun x hx => (hU_end.2.2 x hx).1) hcbU
    have hstepP_nn : 0 ≤ (1 / t ^ 2) * ((1 - t) / (n : Rational)) :=
      Arithmetic.mul_nonneg_direct
        (Field.div_nonneg_direct (by decide +kernel) (Arithmetic.exact_rational_sq_pos ht.ne').le)
        (Field.div_nonneg_direct (rat_sub_nonneg_of_le ht1) (rat_natCast_pos hn).le)
    have hwP := darboux_width_le_of_consecBound _ hstepP_nn hP_props.1 hcbP
    have hbound12 := Arithmetic.add_le_add_direct hclose1 hclose2
    have hsum_w := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hwU hwP)
      (Arithmetic.add_le_add_direct hwP hwQ)
    have hR : (1 - t) / (n : Rational) + (1 / t ^ 2) * ((1 - t) / (n : Rational)) +
        ((1 / t ^ 2) * ((1 - t) / (n : Rational)) + (1 / t - 1) / (n : Rational)) =
        (2 * (1 / t ^ 2) * (1 - t) + (1 / t - 1) + (1 - t)) / (n : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct (1 - t) (n : Rational),
        Fraction.Field.div_eq_mul_inv_direct (1 / t - 1) (n : Rational),
        Fraction.Field.div_eq_mul_inv_direct _ (n : Rational)]
      ring1
    rw [hR] at hsum_w
    exact (htri.trans hbound12).trans hsum_w

/-- For any positive `t : Rational`, `atanMid 0 t n + atanMid 0 (1 / t) n` approximates `piApprox n / 2`
with explicit `O(1 / n)` rational bound. -/
public theorem atanMid_add_inv_close_halfPi {t : Rational} (ht : 0 < t) :
    ∃ C : Rational, 0 ≤ C ∧ ∀ n : Nat, 0 < n →
      Fraction.abs (atanMid 0 t n + atanMid 0 (1 / t) n - piApprox n / 2) ≤ C / (n : Rational) := by
  have haux : ∀ {s : Rational}, 0 < s → s ≤ 1 →
      ∃ C : Rational, 0 ≤ C ∧ ∀ n : Nat, 0 < n →
        Fraction.abs (atanMid 0 s n + atanMid 0 (1 / s) n - piApprox n / 2) ≤ C / (n : Rational) := by
    intro s hs hs1
    have h1_le_inv : 1 ≤ 1 / s := by
      have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hs1 (Field.inv_pos_direct hs).le
      rw [Fraction.Field.mul_inv_cancel s hs.ne', ← Fraction.Field.div_eq_mul_inv_direct] at h1
      exact h1
    let C1 : Rational := 2 * (1 - 0)
    let C2 : Rational := 2 * (1 / s - 0)
    let C3 : Rational := 2 * (1 / s ^ 2) * (1 - s) + (1 / s - 1) + (1 - s)
    refine ⟨C1 + C2 + C3, ?_, ?_⟩
    · have hC1 : 0 ≤ C1 := by decide +kernel
      have hC2 : 0 ≤ C2 := Arithmetic.mul_nonneg_direct (by decide +kernel)
        (rat_sub_nonneg_of_le ((by decide +kernel : (0 : Rational) ≤ 1).trans h1_le_inv))
      have hC3 : 0 ≤ C3 := by
        have h1 : 0 ≤ 2 * (1 / s ^ 2) * (1 - s) :=
          Arithmetic.mul_nonneg_direct
            (Arithmetic.mul_nonneg_direct (by decide +kernel)
              (Field.div_nonneg_direct (by decide +kernel) (Arithmetic.exact_rational_sq_pos hs.ne').le))
            (rat_sub_nonneg_of_le hs1)
        have h2 : 0 ≤ 1 / s - 1 := rat_sub_nonneg_of_le h1_le_inv
        have h3 : 0 ≤ 1 - s := rat_sub_nonneg_of_le hs1
        have h12 := Arithmetic.add_le_add_direct h1 h2
        have h123 := Arithmetic.add_le_add_direct h12 h3
        have h0 : (0 : Rational) + 0 + 0 = 0 := by ring1
        rw [h0] at h123; exact h123
      have h12 := Arithmetic.add_le_add_direct hC1 hC2
      have h123 := Arithmetic.add_le_add_direct h12 hC3
      have h0 : (0 : Rational) + 0 + 0 = 0 := by ring1
      rw [h0] at h123; exact h123
    · intro n hn
      have ha1 := atanMid_add_interval (Basic.le_refl 0) hs.le hs1 n hn
      have ha2 := atanMid_add_interval (Basic.le_refl 0) (by decide +kernel : (0 : Rational) ≤ 1) h1_le_inv n hn
      have href := atanMid_inv_reflect hs hs1 n hn
      have hpi : piApprox n / 2 = 2 * atanMid 0 1 n := by
        unfold piApprox; exact rat_four_mul_div_two _
      rw [hpi]
      have hdecomp : atanMid 0 s n + atanMid 0 (1 / s) n - 2 * atanMid 0 1 n =
          (atanMid 0 s n + atanMid s 1 n - atanMid 0 1 n) +
          (-(atanMid 0 1 n + atanMid 1 (1 / s) n - atanMid 0 (1 / s) n)) +
          (-(atanMid s 1 n - atanMid 1 (1 / s) n)) := by ring1
      rw [hdecomp]
      have htri1 := rat_abs_add_le
        ((atanMid 0 s n + atanMid s 1 n - atanMid 0 1 n) +
          (-(atanMid 0 1 n + atanMid 1 (1 / s) n - atanMid 0 (1 / s) n)))
        (-(atanMid s 1 n - atanMid 1 (1 / s) n))
      have htri2 := rat_abs_add_le
        (atanMid 0 s n + atanMid s 1 n - atanMid 0 1 n)
        (-(atanMid 0 1 n + atanMid 1 (1 / s) n - atanMid 0 (1 / s) n))
      rw [abs_neg_direct] at htri1 htri2
      have hsum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct ha1 ha2) href
      have hR : C1 / (n : Rational) + C2 / (n : Rational) + C3 / (n : Rational) =
          (C1 + C2 + C3) / (n : Rational) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hR] at hsum
      exact (htri1.trans (rat_add_le_add_right htri2 _)).trans hsum
  by_cases ht1 : t ≤ 1
  · exact haux ht ht1
  · have h1t : 1 < t := by
      rcases lt_trichotomy t 1 with h | h | h
      · exact False.elim (ht1 h.le)
      · exact False.elim (ht1 (h ▸ Basic.le_refl 1))
      · exact h
    have hinv_pos : 0 < 1 / t := Field.div_pos_direct (by decide +kernel) ht
    have hinv_le1 : 1 / t ≤ 1 := Field.divide_le_self (by decide +kernel) h1t.le
    obtain ⟨C, hC, hbound⟩ := haux hinv_pos hinv_le1
    refine ⟨C, hC, fun n hn => ?_⟩
    have hinv_inv : 1 / (1 / t) = t := by
      rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct 1,
        Fraction.Field.one_mul, Fraction.Field.one_mul]
      have hi : t⁻¹ ≠ 0 := (Field.inv_pos_direct ht).ne'
      apply Fraction.Field.mul_right_cancel_of_ne hi
      rw [Fraction.Field.inv_mul_cancel _ hi, Fraction.Field.mul_inv_cancel _ ht.ne']
    have hb := hbound n hn
    rw [hinv_inv] at hb
    have hcomm : atanMid 0 (1 / t) n + atanMid 0 t n - piApprox n / 2 =
        atanMid 0 t n + atanMid 0 (1 / t) n - piApprox n / 2 := by ring1
    rw [hcomm] at hb
    exact hb

/-! ## Section 5: Principal argument `principalImLog` on `ℚ(i)ˣ` and cocycle law -/

public section

/-- Principal argument `Im log(z) ∈ (-π, π]` on `ℚ(i)ˣ` approximated at `n` Darboux cells.
Matches the exact `RayCocycle` branch-cut convention:
- `R₀` (`Im = 0, Re > 0`): `0`
- `R₊` (`Im > 0 ∨ (Im = 0 ∧ Re < 0)`): in `(0, π]` (with `π` on the negative real axis)
- `R₋` (`Im < 0`): in `(-π, 0)`, defined by `-principalImLog (conj z) n`. -/
@[expose] def principalImLog (z : Canonical) (n : Nat) : Rational :=
  if z.im = 0 then
    if 0 < z.re then 0
    else if z.re < 0 then piApprox n
    else 0
  else if 0 < z.im then
    if 0 < z.re then
      if z.im ≤ z.re then atanMid 0 (z.im / z.re) n
      else piApprox n / 2 - atanMid 0 (z.re / z.im) n
    else if z.re = 0 then piApprox n / 2
    else
      if z.im ≤ -z.re then piApprox n - atanMid 0 (z.im / (-z.re)) n
      else piApprox n / 2 + atanMid 0 ((-z.re) / z.im) n
  else
    -(if 0 < z.re then
        if -z.im ≤ z.re then atanMid 0 ((-z.im) / z.re) n
        else piApprox n / 2 - atanMid 0 (z.re / (-z.im)) n
      else if z.re = 0 then piApprox n / 2
      else
        if -z.im ≤ -z.re then piApprox n - atanMid 0 ((-z.im) / (-z.re)) n
        else piApprox n / 2 + atanMid 0 ((-z.re) / (-z.im)) n)

/-- Exact evaluation at `i`: `principalImLog i n = piApprox n / 2`. -/
theorem principalImLog_i (n : Nat) : principalImLog imaginaryUnit n = piApprox n / 2 := by
  unfold principalImLog
  have him0 : ¬ (imaginaryUnit.im = 0) := by decide +kernel
  have himpos : 0 < imaginaryUnit.im := by decide +kernel
  have hre0 : ¬ (0 < imaginaryUnit.re) := by decide +kernel
  have hreeq : imaginaryUnit.re = 0 := by decide +kernel
  rw [ite_eq_right him0, ite_eq_left himpos, ite_eq_right hre0, ite_eq_left hreeq]

/-- Exact conjugation law (literal equality for every `n` and every `z ≠ 0`):
`principalImLog z n + principalImLog (conj z) n = 2 * piApprox n * w(z, conj z)`. -/
theorem principalImLog_conj_exact {z : Canonical} (hz : z ≠ 0) (n : Nat) :
    principalImLog z n + principalImLog (conj z) n =
      2 * piApprox n * ((rayCocycle z (conj z) : Int) : Rational) := by
  have hcut := rayCocycle_conj hz
  rcases lt_trichotomy z.im 0 with himNeg | himZero | himPos
  · -- `z.im < 0`
    have hnotcut : ¬ (z.im = 0 ∧ z.re < 0) := fun h => himNeg.2 (h.1 ▸ Basic.le_refl 0)
    have hw : rayCocycle z (conj z) = 0 := by
      change rayCocycle z (Canonical.conj z) = 0; rw [hcut]; exact ite_eq_right hnotcut
    rw [hw]
    have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
    rw [h0]
    have hzim_ne : z.im ≠ 0 := himNeg.ne
    have hzim_notpos : ¬ (0 < z.im) := fun hp => himNeg.2 hp.le
    have hcim_pos : 0 < (conj z).im := by
      change 0 < -z.im
      have h1 := Arithmetic.neg_lt_neg_direct himNeg
      have h0' : -(0 : Rational) = 0 := by ring1
      rw [h0'] at h1; exact h1
    have hcim_ne : (conj z).im ≠ 0 := hcim_pos.ne'
    unfold principalImLog
    rw [ite_eq_right hzim_ne, ite_eq_right hzim_notpos, ite_eq_right hcim_ne, ite_eq_left hcim_pos]
    have hcim : (conj z).im = -z.im := rfl
    have hcre : (conj z).re = z.re := rfl
    rw [hcim, hcre]
    ring1
  · -- `z.im = 0`
    have hre_ne : z.re ≠ 0 := fun hre0 => hz (Canonical.ext hre0 himZero)
    have hcim0 : (conj z).im = 0 := by change -z.im = 0; rw [himZero]; ring1
    rcases lt_trichotomy z.re 0 with hreNeg | hreZero | hrePos
    · have hcut' : z.im = 0 ∧ z.re < 0 := ⟨himZero, hreNeg⟩
      have hw : rayCocycle z (conj z) = 1 := by
        change rayCocycle z (Canonical.conj z) = 1; rw [hcut]; exact ite_eq_left hcut'
      rw [hw]
      have h1 : ((1 : Int) : Rational) = 1 := by decide +kernel
      rw [h1]
      have hnotpos : ¬ (0 < z.re) := fun hp => hreNeg.2 hp.le
      unfold principalImLog
      rw [ite_eq_left himZero, ite_eq_left hcim0]
      change (if 0 < z.re then 0 else if z.re < 0 then piApprox n else 0) +
        (if 0 < z.re then 0 else if z.re < 0 then piApprox n else 0) = 2 * piApprox n * 1
      rw [ite_eq_right hnotpos, ite_eq_left hreNeg]
      ring1
    · exact False.elim (hre_ne hreZero)
    · have hnotcut : ¬ (z.im = 0 ∧ z.re < 0) := fun h => hrePos.2 h.2.le
      have hw : rayCocycle z (conj z) = 0 := by
        change rayCocycle z (Canonical.conj z) = 0; rw [hcut]; exact ite_eq_right hnotcut
      rw [hw]
      have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
      rw [h0]
      unfold principalImLog
      rw [ite_eq_left himZero, ite_eq_left hcim0]
      change (if 0 < z.re then 0 else if z.re < 0 then piApprox n else 0) +
        (if 0 < z.re then 0 else if z.re < 0 then piApprox n else 0) = 2 * piApprox n * 0
      rw [ite_eq_left hrePos]
      ring1
  · -- `0 < z.im`
    have hnotcut : ¬ (z.im = 0 ∧ z.re < 0) := fun h => himPos.2 (h.1 ▸ Basic.le_refl 0)
    have hw : rayCocycle z (conj z) = 0 := by
      change rayCocycle z (Canonical.conj z) = 0; rw [hcut]; exact ite_eq_right hnotcut
    rw [hw]
    have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
    rw [h0]
    have hzim_ne : z.im ≠ 0 := himPos.ne'
    have hcim_neg : (conj z).im < 0 := by
      change -z.im < 0
      have h1 := Arithmetic.neg_lt_neg_direct himPos
      have h0' : -(0 : Rational) = 0 := by ring1
      rw [h0'] at h1; exact h1
    have hcim_ne : (conj z).im ≠ 0 := hcim_neg.ne
    have hcim_notpos : ¬ (0 < (conj z).im) := fun hp => hcim_neg.2 hp.le
    unfold principalImLog
    rw [ite_eq_right hzim_ne, ite_eq_left himPos, ite_eq_right hcim_ne, ite_eq_right hcim_notpos]
    have hneg_cim : -((conj z).im) = z.im := by change -(-z.im) = z.im; ring1
    have hcre : (conj z).re = z.re := rfl
    rw [hneg_cim, hcre]
    ring1

end

private theorem mul_i_coords (z : Canonical) :
    (imaginaryUnit * z).re = -z.im ∧ (imaginaryUnit * z).im = z.re := by
  constructor
  · change 0 * z.re - 1 * z.im = -z.im; ring1
  · change 0 * z.im + 1 * z.re = z.re; ring1

private theorem neg_pos_of_neg {a : Rational} (h : a < 0) : 0 < -a := by
  have h1 := Arithmetic.neg_lt_neg_direct h
  have h0 : -(0 : Rational) = 0 := by ring1
  rw [h0] at h1; exact h1

private theorem neg_neg_of_pos {a : Rational} (h : 0 < a) : -a < 0 := by
  have h1 := Arithmetic.neg_lt_neg_direct h
  have h0 : -(0 : Rational) = 0 := by ring1
  rw [h0] at h1; exact h1

private theorem rayRegion_of_im_pos {z : Canonical} (h : 0 < z.im) :
    rayRegion z = RayRegion.upper := by
  unfold rayRegion; rw [ite_eq_left h]

private theorem rayRegion_of_im_neg {z : Canonical} (h : z.im < 0) :
    rayRegion z = RayRegion.lower := by
  unfold rayRegion; rw [ite_eq_right (fun hp : 0 < z.im => h.2 hp.le), ite_eq_left h]

private theorem rayRegion_of_im_zero_re_neg {z : Canonical} (h0 : z.im = 0) (hr : z.re < 0) :
    rayRegion z = RayRegion.upper := by
  unfold rayRegion; rw [h0, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0), ite_eq_left hr]

private theorem rayRegion_of_im_zero_re_pos {z : Canonical} (h0 : z.im = 0) (hr : 0 < z.re) :
    rayRegion z = RayRegion.posReal := by
  unfold rayRegion
  rw [h0, ite_eq_right (lt_irrefl 0), ite_eq_right (lt_irrefl 0),
    ite_eq_right (fun hn : z.re < 0 => hr.2 hn.le)]

private theorem piApprox_half (n : Nat) : piApprox n / 2 = 2 * atanMid 0 1 n := by
  unfold piApprox; exact rat_four_mul_div_two _

private theorem piApprox_quarter (n : Nat) : piApprox n / 4 = atanMid 0 1 n := by
  unfold piApprox; exact rat_four_mul_div_four _

/-- Exact quarter-turn law (literal equality for every `n` and every `z ≠ 0`):
`principalImLog (i * z) n = principalImLog i n + principalImLog z n - 2 * piApprox n * w(i, z)`. -/
public theorem principalImLog_mul_i_exact {z : Canonical} (hz : z ≠ 0) (n : Nat) :
    principalImLog (imaginaryUnit * z) n =
      principalImLog imaginaryUnit n + principalImLog z n -
        2 * piApprox n * ((rayCocycle imaginaryUnit z : Int) : Rational) := by
  have hcoords := mul_i_coords z
  have hreg_i : rayRegion imaginaryUnit = RayRegion.upper := by decide +kernel
  rw [principalImLog_i]
  rcases lt_trichotomy z.im 0 with himNeg | himZero | himPos
  · -- `z.im < 0`, so `z ∈ R₋`, hence `w(i, z) = 0`!
    have hw : rayCocycle imaginaryUnit z = 0 := by
      unfold rayCocycle; rw [hreg_i, rayRegion_of_im_neg himNeg]
    rw [hw]
    have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
    rw [h0]
    have hiz_re_pos : 0 < (imaginaryUnit * z).re := by rw [hcoords.1]; exact neg_pos_of_neg himNeg
    have hzim_ne : z.im ≠ 0 := himNeg.ne
    have hzim_notpos : ¬ (0 < z.im) := fun h => himNeg.2 h.le
    rcases lt_trichotomy z.re 0 with hreNeg | hreZero | hrePos
    · -- `z.re < 0, z.im < 0` (`Q3`): `i * z` has `Re = -z.im > 0, Im = z.re < 0` (`Q4`)
      have hiz_im_neg : (imaginaryUnit * z).im < 0 := by rw [hcoords.2]; exact hreNeg
      unfold principalImLog
      rw [ite_eq_right hiz_im_neg.ne, ite_eq_right (fun h : 0 < (imaginaryUnit * z).im => hiz_im_neg.2 h.le),
        ite_eq_left hiz_re_pos, ite_eq_right hzim_ne, ite_eq_right hzim_notpos,
        ite_eq_right (fun h : 0 < z.re => hreNeg.2 h.le), ite_eq_right hreNeg.ne]
      rw [hcoords.1, hcoords.2]
      rcases lt_trichotomy (-z.re) (-z.im) with hlt | heq | hgt
      · have hnotle : ¬ (-z.im ≤ -z.re) := fun h => hlt.2 h
        rw [ite_eq_left hlt.le, ite_eq_right hnotle, piApprox_half]; unfold piApprox; ring1
      · have h1 : (-z.re) / (-z.im) = 1 := by
          rw [heq]; exact rat_div_self (neg_pos_of_neg himNeg).ne'
        have h2 : (-z.im) / (-z.re) = 1 := by
          rw [heq]; exact rat_div_self (neg_pos_of_neg himNeg).ne'
        rw [ite_eq_left (heq ▸ Basic.le_refl _), ite_eq_left (heq ▸ Basic.le_refl _),
          h1, h2, piApprox_half]
        unfold piApprox; ring1
      · have hnotle : ¬ (-z.re ≤ -z.im) := fun h => hgt.2 h
        rw [ite_eq_right hnotle, ite_eq_left hgt.le, piApprox_half]; unfold piApprox; ring1
    · -- `z.re = 0, z.im < 0`: `i * z = -z.im > 0` (`R₀`)
      have hiz_im0 : (imaginaryUnit * z).im = 0 := by rw [hcoords.2, hreZero]
      unfold principalImLog
      rw [ite_eq_left hiz_im0, ite_eq_left hiz_re_pos,
        ite_eq_right hzim_ne, ite_eq_right hzim_notpos,
        ite_eq_right (by rw [hreZero]; exact lt_irrefl 0), ite_eq_left hreZero]
      ring1
    · -- `z.re > 0, z.im < 0` (`Q4`): `i * z` has `Re = -z.im > 0, Im = z.re > 0` (`Q1`)
      have hiz_im_pos : 0 < (imaginaryUnit * z).im := by rw [hcoords.2]; exact hrePos
      unfold principalImLog
      rw [ite_eq_right hiz_im_pos.ne', ite_eq_left hiz_im_pos, ite_eq_left hiz_re_pos,
        ite_eq_right hzim_ne, ite_eq_right hzim_notpos, ite_eq_left hrePos]
      rw [hcoords.1, hcoords.2]
      rcases lt_trichotomy z.re (-z.im) with hlt | heq | hgt
      · have hnotle : ¬ (-z.im ≤ z.re) := fun h => hlt.2 h
        rw [ite_eq_left hlt.le, ite_eq_right hnotle, piApprox_half]; unfold piApprox; ring1
      · have h1 : z.re / (-z.im) = 1 := by
          rw [heq]; exact rat_div_self (neg_pos_of_neg himNeg).ne'
        have h2 : (-z.im) / z.re = 1 := by
          rw [heq]; exact rat_div_self (neg_pos_of_neg himNeg).ne'
        rw [ite_eq_left (heq ▸ Basic.le_refl _), ite_eq_left (heq ▸ Basic.le_refl _),
          h1, h2, piApprox_half]
        unfold piApprox; ring1
      · have hnotle : ¬ (z.re ≤ -z.im) := fun h => hgt.2 h
        rw [ite_eq_right hnotle, ite_eq_left hgt.le, piApprox_half]; unfold piApprox; ring1
  · -- `z.im = 0`
    have hre_ne : z.re ≠ 0 := fun h => hz (Canonical.ext h himZero)
    rcases lt_trichotomy z.re 0 with hreNeg | hreZero | hrePos
    · -- `z.im = 0, z.re < 0` (cut, `R₊`): `i * z = i * z.re` (`R₋`), `w(i, z) = +1`
      have hiz_im_neg : (imaginaryUnit * z).im < 0 := by rw [hcoords.2]; exact hreNeg
      have hw : rayCocycle imaginaryUnit z = 1 := by
        unfold rayCocycle
        rw [hreg_i, rayRegion_of_im_zero_re_neg himZero hreNeg, rayRegion_of_im_neg hiz_im_neg]
      rw [hw]
      have h1 : ((1 : Int) : Rational) = 1 := by decide +kernel
      rw [h1]
      have hiz_re0 : (imaginaryUnit * z).re = 0 := by rw [hcoords.1, himZero]; ring1
      unfold principalImLog
      rw [ite_eq_right hiz_im_neg.ne, ite_eq_right (fun h : 0 < (imaginaryUnit * z).im => hiz_im_neg.2 h.le),
        ite_eq_right (by rw [hiz_re0]; exact lt_irrefl 0), ite_eq_left hiz_re0,
        ite_eq_left himZero, ite_eq_right (fun h : 0 < z.re => hreNeg.2 h.le), ite_eq_left hreNeg,
        piApprox_half]
      unfold piApprox; ring1
    · exact False.elim (hre_ne hreZero)
    · -- `z.im = 0, z.re > 0` (`R₀`): `i * z = i * z.re` (`R₊`), `w(i, z) = 0`
      have hw : rayCocycle imaginaryUnit z = 0 := by
        unfold rayCocycle; rw [hreg_i, rayRegion_of_im_zero_re_pos himZero hrePos]
      rw [hw]
      have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
      rw [h0]
      have hiz_re0 : (imaginaryUnit * z).re = 0 := by rw [hcoords.1, himZero]; ring1
      have hiz_im_pos : 0 < (imaginaryUnit * z).im := by rw [hcoords.2]; exact hrePos
      unfold principalImLog
      rw [ite_eq_right hiz_im_pos.ne', ite_eq_left hiz_im_pos,
        ite_eq_right (by rw [hiz_re0]; exact lt_irrefl 0), ite_eq_left hiz_re0,
        ite_eq_left himZero, ite_eq_left hrePos]
      ring1
  · -- `z.im > 0` (`z ∈ R₊`)
    have hreg_z := rayRegion_of_im_pos himPos
    have hiz_re_neg : (imaginaryUnit * z).re < 0 := by rw [hcoords.1]; exact neg_neg_of_pos himPos
    rcases lt_trichotomy z.re 0 with hreNeg | hreZero | hrePos
    · -- `z.re < 0, z.im > 0` (`Q2`): `i * z` has `Re = -z.im < 0, Im = z.re < 0` (`Q3`, `R₋`), `w = +1`
      have hiz_im_neg : (imaginaryUnit * z).im < 0 := by rw [hcoords.2]; exact hreNeg
      have hw : rayCocycle imaginaryUnit z = 1 := by
        unfold rayCocycle; rw [hreg_i, hreg_z, rayRegion_of_im_neg hiz_im_neg]
      rw [hw]
      have h1 : ((1 : Int) : Rational) = 1 := by decide +kernel
      rw [h1]
      unfold principalImLog
      rw [ite_eq_right hiz_im_neg.ne, ite_eq_right (fun h : 0 < (imaginaryUnit * z).im => hiz_im_neg.2 h.le),
        ite_eq_right (fun h : 0 < (imaginaryUnit * z).re => hiz_re_neg.2 h.le), ite_eq_right hiz_re_neg.ne,
        ite_eq_right himPos.ne', ite_eq_left himPos,
        ite_eq_right (fun h : 0 < z.re => hreNeg.2 h.le), ite_eq_right hreNeg.ne]
      rw [hcoords.1, hcoords.2]
      have hnn : -(-z.im) = z.im := by ring1
      rw [hnn]
      rcases lt_trichotomy (-z.re) z.im with hlt | heq | hgt
      · have hnotle : ¬ (z.im ≤ -z.re) := fun h => hlt.2 h
        rw [ite_eq_left hlt.le, ite_eq_right hnotle, piApprox_half]; unfold piApprox; ring1
      · have h1' : (-z.re) / z.im = 1 := by rw [heq]; exact rat_div_self himPos.ne'
        have h2' : z.im / (-z.re) = 1 := by rw [heq]; exact rat_div_self himPos.ne'
        rw [ite_eq_left (heq ▸ Basic.le_refl _), ite_eq_left (heq ▸ Basic.le_refl _),
          h1', h2', piApprox_half]
        unfold piApprox; ring1
      · have hnotle : ¬ (-z.re ≤ z.im) := fun h => hgt.2 h
        rw [ite_eq_right hnotle, ite_eq_left hgt.le, piApprox_half]; unfold piApprox; ring1
    · -- `z.re = 0, z.im > 0`: `i * z = -z.im < 0` (cut, `R₊`), `w = 0`
      have hiz_im0 : (imaginaryUnit * z).im = 0 := by rw [hcoords.2, hreZero]
      have hw : rayCocycle imaginaryUnit z = 0 := by
        unfold rayCocycle; rw [hreg_i, hreg_z, rayRegion_of_im_zero_re_neg hiz_im0 hiz_re_neg]
      rw [hw]
      have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
      rw [h0]
      unfold principalImLog
      rw [ite_eq_left hiz_im0, ite_eq_right (fun h : 0 < (imaginaryUnit * z).re => hiz_re_neg.2 h.le),
        ite_eq_left hiz_re_neg, ite_eq_right himPos.ne', ite_eq_left himPos,
        ite_eq_right (by rw [hreZero]; exact lt_irrefl 0), ite_eq_left hreZero, piApprox_half]
      unfold piApprox; ring1
    · -- `z.re > 0, z.im > 0` (`Q1`): `i * z` has `Re = -z.im < 0, Im = z.re > 0` (`Q2`, `R₊`), `w = 0`
      have hiz_im_pos : 0 < (imaginaryUnit * z).im := by rw [hcoords.2]; exact hrePos
      have hw : rayCocycle imaginaryUnit z = 0 := by
        unfold rayCocycle; rw [hreg_i, hreg_z, rayRegion_of_im_pos hiz_im_pos]
      rw [hw]
      have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
      rw [h0]
      unfold principalImLog
      rw [ite_eq_right hiz_im_pos.ne', ite_eq_left hiz_im_pos,
        ite_eq_right (fun h : 0 < (imaginaryUnit * z).re => hiz_re_neg.2 h.le), ite_eq_right hiz_re_neg.ne,
        ite_eq_right himPos.ne', ite_eq_left himPos, ite_eq_left hrePos]
      rw [hcoords.1, hcoords.2]
      have hnn : -(-z.im) = z.im := by ring1
      rw [hnn]
      rcases lt_trichotomy z.re z.im with hlt | heq | hgt
      · have hnotle : ¬ (z.im ≤ z.re) := fun h => hlt.2 h
        rw [ite_eq_left hlt.le, ite_eq_right hnotle, piApprox_half]; unfold piApprox; ring1
      · have h1' : z.re / z.im = 1 := by rw [heq]; exact rat_div_self himPos.ne'
        have h2' : z.im / z.re = 1 := by rw [heq]; exact rat_div_self himPos.ne'
        rw [ite_eq_left (heq ▸ Basic.le_refl _), ite_eq_left (heq ▸ Basic.le_refl _),
          h1', h2', piApprox_half]
        unfold piApprox; ring1
      · have hnotle : ¬ (z.re ≤ z.im) := fun h => hgt.2 h
        rw [ite_eq_right hnotle, ite_eq_left hgt.le, piApprox_half]; unfold piApprox; ring1

/-- For `z` in the half-closed first quadrant `0 < z.re ∧ 0 ≤ z.im`, `principalImLog z n`
agrees with `atanMid 0 (z.im / z.re) n` up to `C / n`. -/
private theorem principalImLog_q1_close_atanMid {z : Canonical} (hre : 0 < z.re) (him : 0 ≤ z.im) :
    ∃ C : Rational, 0 ≤ C ∧ ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog z n - atanMid 0 (z.im / z.re) n) ≤ C / (n : Rational) := by
  by_cases him0 : z.im = 0
  · refine ⟨0, Basic.le_refl 0, fun n _ => ?_⟩
    unfold principalImLog
    rw [ite_eq_left him0, ite_eq_left hre, him0, Fraction.Field.zero_div_direct, (atan_self 0 n).2.2]
    have h0 : (0 : Rational) - 0 = 0 := by ring1
    rw [h0, abs_of_nonnegative (Basic.le_refl 0), Fraction.Field.zero_div_direct]
  · have him_pos : 0 < z.im := ⟨him, fun h => him0 (Basic.le_antisymm z.im 0 h him)⟩
    by_cases hle : z.im ≤ z.re
    · refine ⟨0, Basic.le_refl 0, fun n _ => ?_⟩
      unfold principalImLog
      rw [ite_eq_right him0, ite_eq_left him_pos, ite_eq_left hre, ite_eq_left hle]
      have h0 : atanMid 0 (z.im / z.re) n - atanMid 0 (z.im / z.re) n = 0 := by ring1
      rw [h0, abs_of_nonnegative (Basic.le_refl 0), Fraction.Field.zero_div_direct]
    · have ht_pos : 0 < z.im / z.re := Field.div_pos_direct him_pos hre
      obtain ⟨C, hC, hbound⟩ := atanMid_add_inv_close_halfPi ht_pos
      refine ⟨C, hC, fun n hn => ?_⟩
      unfold principalImLog
      rw [ite_eq_right him0, ite_eq_left him_pos, ite_eq_left hre, ite_eq_right hle]
      have hinv : 1 / (z.im / z.re) = z.re / z.im := by
        rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct z.im,
          Fraction.Field.div_eq_mul_inv_direct z.re, Fraction.Field.one_mul,
          Fraction.Field.inv_mul_direct]
        have hi : z.re⁻¹ ≠ 0 := (Field.inv_pos_direct hre).ne'
        have hii : z.re⁻¹⁻¹ = z.re := by
          apply Fraction.Field.mul_right_cancel_of_ne hi
          rw [Fraction.Field.inv_mul_cancel _ hi, Fraction.Field.mul_inv_cancel _ hre.ne']
        rw [hii]; ring1
      have hb := hbound n hn
      rw [hinv] at hb
      have hneg : piApprox n / 2 - atanMid 0 (z.re / z.im) n - atanMid 0 (z.im / z.re) n =
          -(atanMid 0 (z.im / z.re) n + atanMid 0 (z.re / z.im) n - piApprox n / 2) := by ring1
      rw [hneg, abs_neg_direct]
      exact hb

/-- Multiplication law in the half-closed first quadrant `Q1 × Q1`:
for `0 < u.re, 0 ≤ u.im` and `0 < v.re, 0 ≤ v.im`, `rayCocycle u v = 0` and
`|principalImLog (u * v) n - (principalImLog u n + principalImLog v n)| ≤ C / n`. -/
private theorem principalImLog_q1_mul {u v : Canonical}
    (hu_re : 0 < u.re) (hu_im : 0 ≤ u.im) (hv_re : 0 < v.re) (hv_im : 0 ≤ v.im) :
    rayCocycle u v = 0 ∧
    ∃ C : Rational, 0 ≤ C ∧ ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog (u * v) n - (principalImLog u n + principalImLog v n)) ≤
        C / (n : Rational) := by
  have hw0 : rayCocycle u v = 0 := rayCocycle_rightHalfPlane_zero hu_re hv_re
  refine ⟨hw0, ?_⟩
  let t1 := u.im / u.re
  let t2 := v.im / v.re
  have ht1 : 0 ≤ t1 := Field.div_nonneg_direct hu_im hu_re.le
  have ht2 : 0 ≤ t2 := Field.div_nonneg_direct hv_im hv_re.le
  have huv_im : (u * v).im = u.re * v.im + u.im * v.re := rfl
  have huv_re : (u * v).re = u.re * v.re - u.im * v.im := rfl
  have huv_im_nn : 0 ≤ (u * v).im := by
    rw [huv_im]
    have h1 := Arithmetic.mul_nonneg_direct hu_re.le hv_im
    have h2 := Arithmetic.mul_nonneg_direct hu_im hv_re.le
    have h3 := Arithmetic.add_le_add_direct h1 h2
    have h0 : (0 : Rational) + 0 = 0 := by ring1
    rw [h0] at h3; exact h3
  have huv_re_fac : (u * v).re = (u.re * v.re) * (1 - t1 * t2) := by
    rw [huv_re]
    dsimp only [t1, t2]
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have hcu := Fraction.Field.mul_inv_cancel u.re hu_re.ne'
    have hcv := Fraction.Field.mul_inv_cancel v.re hv_re.ne'
    calc
      u.re * v.re - u.im * v.im
          = u.re * v.re - (u.re * u.re⁻¹) * (v.re * v.re⁻¹) * (u.im * v.im) := by
              rw [hcu, hcv]; ring1
      _ = u.re * v.re * (1 - u.im * u.re⁻¹ * (v.im * v.re⁻¹)) := by ring1
  have huv_im_fac : (u * v).im = (u.re * v.re) * (t1 + t2) := by
    rw [huv_im]
    dsimp only [t1, t2]
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    have hcu := Fraction.Field.mul_inv_cancel u.re hu_re.ne'
    have hcv := Fraction.Field.mul_inv_cancel v.re hv_re.ne'
    calc
      u.re * v.im + u.im * v.re
          = u.re * (v.re * v.re⁻¹) * v.im + (u.re * u.re⁻¹) * u.im * v.re := by
              rw [hcu, hcv]; ring1
      _ = u.re * v.re * (u.im * u.re⁻¹ + v.im * v.re⁻¹) := by ring1
  have hprod_pos : 0 < u.re * v.re := Arithmetic.mul_pos_direct hu_re hv_re
  rcases lt_trichotomy (t1 * t2) 1 with hlt1 | heq1 | hgt1
  · -- Case 1: `t1 * t2 < 1`, so `u * v ∈ Q1` with ratio `(t1 + t2) / (1 - t1 * t2)`.
    have huv_re_pos : 0 < (u * v).re := by
      rw [huv_re_fac]
      exact Arithmetic.mul_pos_direct hprod_pos (rat_sub_pos_of_lt hlt1)
    have hratio : (u * v).im / (u * v).re = (t1 + t2) / (1 - t1 * t2) := by
      rw [huv_im_fac, huv_re_fac]
      have h1pos : 0 < 1 - t1 * t2 := rat_sub_pos_of_lt hlt1
      apply Fraction.Field.mul_right_cancel_of_ne (Arithmetic.mul_pos_direct hprod_pos h1pos).ne'
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct hprod_pos h1pos).ne']
      rw [Fraction.Field.div_eq_mul_inv_direct (t1 + t2)]
      have hc := Fraction.Field.mul_inv_cancel (1 - t1 * t2) h1pos.ne'
      calc
        u.re * v.re * (t1 + t2) = u.re * v.re * (t1 + t2) * ((1 - t1 * t2) * (1 - t1 * t2)⁻¹) := by
            rw [hc]; ring1
        _ = (t1 + t2) * (1 - t1 * t2)⁻¹ * (u.re * v.re * (1 - t1 * t2)) := by ring1
    obtain ⟨Cu, hCu, hbu⟩ := principalImLog_q1_close_atanMid hu_re hu_im
    obtain ⟨Cv, hCv, hbv⟩ := principalImLog_q1_close_atanMid hv_re hv_im
    obtain ⟨Cuv, hCuv, hbuv⟩ := principalImLog_q1_close_atanMid huv_re_pos huv_im_nn
    let c := (t1 + t2) / (1 - t1 * t2)
    let Cm : Rational := ((1 + t1 ^ 2) / (1 - t1 * t2) ^ 2) * t2 + (c - t1) + 2 * c
    have h1pos : 0 < 1 - t1 * t2 := rat_sub_pos_of_lt hlt1
    have hCm_nn : 0 ≤ Cm := by
      have hc_ge : t1 ≤ c := by
        apply rat_le_of_sub_nonneg
        dsimp only [c]
        have hd : (t1 + t2) / (1 - t1 * t2) - t1 = (1 + t1 ^ 2) * t2 / (1 - t1 * t2) := by
          apply Fraction.Field.mul_right_cancel_of_ne h1pos.ne'
          rw [rat_sub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ h1pos.ne',
            Fraction.Field.div_mul_cancel_of_ne _ _ h1pos.ne']
          ring1
        rw [hd]
        exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct (Source.denominator_pos t1).le ht2) h1pos.le
      have h1 : 0 ≤ ((1 + t1 ^ 2) / (1 - t1 * t2) ^ 2) * t2 :=
        Arithmetic.mul_nonneg_direct
          (Field.div_nonneg_direct (Source.denominator_pos t1).le (Arithmetic.exact_rational_sq_pos h1pos.ne').le)
          ht2
      have h2 : 0 ≤ c - t1 := rat_sub_nonneg_of_le hc_ge
      have h3 : 0 ≤ 2 * c := Arithmetic.mul_nonneg_direct (by decide +kernel) (ht1.trans hc_ge)
      have h12 := Arithmetic.add_le_add_direct h1 h2
      have h123 := Arithmetic.add_le_add_direct h12 h3
      have h0 : (0 : Rational) + 0 + 0 = 0 := by ring1
      rw [h0] at h123; exact h123
    refine ⟨Cuv + Cm + Cu + Cv, ?_, fun n hn => ?_⟩
    · have h1 := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hCuv hCm_nn)
        (Arithmetic.add_le_add_direct hCu hCv)
      have h0 : (0 : Rational) + 0 + (0 + 0) = 0 := by ring1
      have hR : Cuv + Cm + (Cu + Cv) = Cuv + Cm + Cu + Cv := by ring1
      rw [h0, hR] at h1; exact h1
    · have hm := atanMid_mobius_add ht1 ht2 hlt1 n hn
      have hbuv' := hbuv n hn
      rw [hratio] at hbuv'
      have hdecomp : principalImLog (u * v) n - (principalImLog u n + principalImLog v n) =
          (principalImLog (u * v) n - atanMid 0 c n) +
          (-(atanMid 0 t1 n + atanMid 0 t2 n - atanMid 0 c n)) +
          (-(principalImLog u n - atanMid 0 t1 n)) +
          (-(principalImLog v n - atanMid 0 t2 n)) := by ring1
      rw [hdecomp]
      have ht1a := rat_abs_add_le
        ((principalImLog (u * v) n - atanMid 0 c n) +
          (-(atanMid 0 t1 n + atanMid 0 t2 n - atanMid 0 c n)) +
          (-(principalImLog u n - atanMid 0 t1 n)))
        (-(principalImLog v n - atanMid 0 t2 n))
      have ht2a := rat_abs_add_le
        ((principalImLog (u * v) n - atanMid 0 c n) +
          (-(atanMid 0 t1 n + atanMid 0 t2 n - atanMid 0 c n)))
        (-(principalImLog u n - atanMid 0 t1 n))
      have ht3a := rat_abs_add_le
        (principalImLog (u * v) n - atanMid 0 c n)
        (-(atanMid 0 t1 n + atanMid 0 t2 n - atanMid 0 c n))
      rw [abs_neg_direct] at ht1a ht2a ht3a
      have htot := ht1a.trans (rat_add_le_add_right
        (ht2a.trans (rat_add_le_add_right ht3a _)) _)
      have hsum := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hbuv' hm) (hbu n hn)) (hbv n hn)
      have hR : Cuv / (n : Rational) + Cm / (n : Rational) + Cu / (n : Rational) + Cv / (n : Rational) =
          (Cuv + Cm + Cu + Cv) / (n : Rational) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hR] at hsum
      exact htot.trans hsum
  · -- Case 2: `t1 * t2 = 1`, so `(u * v).re = 0`, `(u * v).im > 0`, exact equality!
    have ht1_pos : 0 < t1 := by
      rcases lt_trichotomy t1 0 with h | h | h
      · exact False.elim (h.2 ht1)
      · rw [h] at heq1
        have h0 : (0 : Rational) * t2 = 0 := by ring1
        rw [h0] at heq1
        exact False.elim ((by decide +kernel : (0 : Rational) ≠ 1) heq1)
      · exact h
    have ht2_pos : 0 < t2 := by
      rcases lt_trichotomy t2 0 with h | h | h
      · exact False.elim (h.2 ht2)
      · rw [h] at heq1
        have h0 : t1 * (0 : Rational) = 0 := by ring1
        rw [h0] at heq1
        exact False.elim ((by decide +kernel : (0 : Rational) ≠ 1) heq1)
      · exact h
    have huv_re0 : (u * v).re = 0 := by rw [huv_re_fac, heq1]; ring1
    have huv_im_pos : 0 < (u * v).im := by
      rw [huv_im_fac]
      exact Arithmetic.mul_pos_direct hprod_pos (rat_add_pos ht1_pos ht2_pos)
    have hu_im_pos : 0 < u.im := by
      have hm := Arithmetic.mul_pos_direct ht1_pos hu_re
      dsimp only [t1] at hm
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hu_re.ne'] at hm
      exact hm
    have hv_im_pos : 0 < v.im := by
      have hm := Arithmetic.mul_pos_direct ht2_pos hv_re
      dsimp only [t2] at hm
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hv_re.ne'] at hm
      exact hm
    have hprod_eq : u.im * v.im = u.re * v.re := by
      have h0 : u.re * v.re - u.im * v.im = 0 := huv_re ▸ huv_re0
      have h1 := congrArg (· + u.im * v.im) h0
      have hL : (u.re * v.re - u.im * v.im) + u.im * v.im = u.re * v.re := by ring1
      have hR : 0 + u.im * v.im = u.im * v.im := by ring1
      rw [hL, hR] at h1
      exact h1.symm
    refine ⟨0, Basic.le_refl 0, fun n _ => ?_⟩
    have huv_val : principalImLog (u * v) n = piApprox n / 2 := by
      unfold principalImLog
      rw [ite_eq_right huv_im_pos.ne', ite_eq_left huv_im_pos,
        ite_eq_right (by rw [huv_re0]; exact lt_irrefl 0), ite_eq_left huv_re0]
    have hsum_val : principalImLog u n + principalImLog v n = piApprox n / 2 := by
      unfold principalImLog
      rw [ite_eq_right hu_im_pos.ne', ite_eq_left hu_im_pos, ite_eq_left hu_re,
        ite_eq_right hv_im_pos.ne', ite_eq_left hv_im_pos, ite_eq_left hv_re]
      rcases lt_trichotomy u.im u.re with hlt | heq | hgt
      · have hnotv : ¬ (v.im ≤ v.re) := by
          intro hvle
          have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct hlt hv_im_pos
          have hm2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hvle hu_re.le
          have hstrict := hm1.trans_le hm2
          rw [hprod_eq] at hstrict
          exact lt_irrefl _ hstrict
        have hrat : v.re / v.im = u.im / u.re := by
          apply Fraction.Field.mul_right_cancel_of_ne (Arithmetic.mul_pos_direct hv_im_pos hu_re).ne'
          have hL : (v.re / v.im) * (v.im * u.re) = u.re * v.re := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hc := Fraction.Field.mul_inv_cancel v.im hv_im_pos.ne'
            calc
              v.re * v.im⁻¹ * (v.im * u.re) = (v.im * v.im⁻¹) * (u.re * v.re) := by ring1
              _ = 1 * (u.re * v.re) := by rw [hc]
              _ = u.re * v.re := by ring1
          have hR : (u.im / u.re) * (v.im * u.re) = u.im * v.im := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hc := Fraction.Field.mul_inv_cancel u.re hu_re.ne'
            calc
              u.im * u.re⁻¹ * (v.im * u.re) = (u.re * u.re⁻¹) * (u.im * v.im) := by ring1
              _ = 1 * (u.im * v.im) := by rw [hc]
              _ = u.im * v.im := by ring1
          rw [hL, hR, hprod_eq]
        rw [ite_eq_left hlt.le, ite_eq_right hnotv, hrat]; ring1
      · have hv_eq : v.im = v.re := by
          rw [heq] at hprod_eq
          exact rat_mul_left_cancel hu_re.ne' hprod_eq
        rw [ite_eq_left (heq ▸ Basic.le_refl _), ite_eq_left (hv_eq ▸ Basic.le_refl _),
          heq, hv_eq, rat_div_self hu_re.ne',
          rat_div_self hv_re.ne', piApprox_half]
        ring1
      · have hvlt : v.im < v.re := by
          rcases lt_trichotomy v.im v.re with h | h | h
          · exact h
          · rw [h] at hprod_eq
            have heq := Fraction.Field.mul_right_cancel_of_ne hv_re.ne' hprod_eq
            exact False.elim (hgt.2 (heq ▸ Basic.le_refl _))
          · have hm1 := Arithmetic.mul_lt_mul_of_pos_right_direct hgt hv_re
            have hm2 := Arithmetic.mul_lt_mul_of_pos_left_direct hu_im_pos h
            have hstrict := hm1.trans hm2
            rw [hprod_eq] at hstrict
            exact False.elim (lt_irrefl _ hstrict)
        have hnotu : ¬ (u.im ≤ u.re) := fun h => hgt.2 h
        have hrat : u.re / u.im = v.im / v.re := by
          apply Fraction.Field.mul_right_cancel_of_ne (Arithmetic.mul_pos_direct hu_im_pos hv_re).ne'
          have hL : (u.re / u.im) * (u.im * v.re) = u.re * v.re := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hc := Fraction.Field.mul_inv_cancel u.im hu_im_pos.ne'
            calc
              u.re * u.im⁻¹ * (u.im * v.re) = (u.im * u.im⁻¹) * (u.re * v.re) := by ring1
              _ = 1 * (u.re * v.re) := by rw [hc]
              _ = u.re * v.re := by ring1
          have hR : (v.im / v.re) * (u.im * v.re) = u.im * v.im := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            have hc := Fraction.Field.mul_inv_cancel v.re hv_re.ne'
            calc
              v.im * v.re⁻¹ * (u.im * v.re) = (v.re * v.re⁻¹) * (u.im * v.im) := by ring1
              _ = 1 * (u.im * v.im) := by rw [hc]
              _ = u.im * v.im := by ring1
          rw [hL, hR, hprod_eq]
        rw [ite_eq_right hnotu, ite_eq_left hvlt.le, hrat]; ring1
    rw [huv_val, hsum_val]
    have h0 : piApprox n / 2 - piApprox n / 2 = 0 := by ring1
    rw [h0, abs_of_nonnegative (Basic.le_refl 0), Fraction.Field.zero_div_direct]
  · -- Case 3: `1 < t1 * t2`, so `(u * v).re < 0, (u * v).im > 0` (`Q2`).
    -- Reduce to Case 1 by writing `u' = i * conj u`? Even simpler: use `s1 = 1 / t1, s2 = 1 / t2`!
    have ht1_pos : 0 < t1 := by
      rcases lt_trichotomy t1 0 with h | h | h
      · exact False.elim (h.2 ht1)
      · rw [h] at hgt1
        have h0 : (0 : Rational) * t2 = 0 := by ring1
        rw [h0] at hgt1
        exact False.elim ((by decide +kernel : (0 : Rational) < 1).2 hgt1.le)
      · exact h
    have ht2_pos : 0 < t2 := by
      rcases lt_trichotomy t2 0 with h | h | h
      · exact False.elim (h.2 ht2)
      · rw [h] at hgt1
        have h0 : t1 * (0 : Rational) = 0 := by ring1
        rw [h0] at hgt1
        exact False.elim ((by decide +kernel : (0 : Rational) < 1).2 hgt1.le)
      · exact h
    have huv_re_neg : (u * v).re < 0 := by
      rw [huv_re_fac]
      exact Arithmetic.mul_neg_of_pos_of_neg_direct hprod_pos (neg_neg_of_pos (rat_sub_pos_of_lt hgt1) |> fun h => by
        have heq : -(t1 * t2 - 1) = 1 - t1 * t2 := by ring1
        rw [heq] at h; exact h)
    have huv_im_pos : 0 < (u * v).im := by
      rw [huv_im_fac]
      exact Arithmetic.mul_pos_direct hprod_pos (rat_add_pos ht1_pos ht2_pos)
    let w : Canonical := ⟨(u * v).im, -(u * v).re⟩
    have hw_re : 0 < w.re := huv_im_pos
    have hw_im : 0 < w.im := neg_pos_of_neg huv_re_neg
    have huv_eq_iw : u * v = imaginaryUnit * w := by
      apply Canonical.ext
      · change (u * v).re = 0 * (u * v).im - 1 * (-(u * v).re); ring1
      · change (u * v).im = 0 * (-(u * v).re) + 1 * (u * v).im; ring1
    have hw_ne : w ≠ 0 := fun h => hw_re.ne' (congrArg Canonical.re h)
    have hreg_w : rayRegion w = RayRegion.upper := rayRegion_of_im_pos hw_im
    have hreg_iw : rayRegion (imaginaryUnit * w) = RayRegion.upper := by
      rw [← huv_eq_iw]; exact rayRegion_of_im_pos huv_im_pos
    have hwiw : rayCocycle imaginaryUnit w = 0 := by
      unfold rayCocycle; rw [show rayRegion imaginaryUnit = RayRegion.upper by decide +kernel, hreg_w, hreg_iw]
    let s1 := 1 / t1
    let s2 := 1 / t2
    have hs1_pos : 0 < s1 := Field.div_pos_direct (by decide +kernel) ht1_pos
    have hs2_pos : 0 < s2 := Field.div_pos_direct (by decide +kernel) ht2_pos
    have hs_prod_lt : s1 * s2 < 1 := by
      have h1 : s1 * s2 = 1 / (t1 * t2) := by
        dsimp only [s1, s2]
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
        ring1
      rw [h1]
      have hmul := Arithmetic.mul_lt_mul_of_pos_right_direct hgt1
        (Field.inv_pos_direct (Arithmetic.mul_pos_direct ht1_pos ht2_pos))
      rw [Fraction.Field.mul_inv_cancel _ (Arithmetic.mul_pos_direct ht1_pos ht2_pos).ne'] at hmul
      rw [Fraction.Field.div_eq_mul_inv_direct]
      exact hmul
    let cs := (s1 + s2) / (1 - s1 * s2)
    have hcs_pos : 0 < cs :=
      Field.div_pos_direct (rat_add_pos hs1_pos hs2_pos) (rat_sub_pos_of_lt hs_prod_lt)
    have hw_ratio : w.im / w.re = 1 / cs := by
      change (-(u * v).re) / (u * v).im = 1 / ((s1 + s2) / (1 - s1 * s2))
      rw [huv_re_fac, huv_im_fac]
      have hden_ne : (u.re * v.re) * (t1 + t2) ≠ 0 :=
        (Arithmetic.mul_pos_direct hprod_pos (rat_add_pos ht1_pos ht2_pos)).ne'
      have ht1t2_ne : t1 * t2 ≠ 0 := (Arithmetic.mul_pos_direct ht1_pos ht2_pos).ne'
      have h1s_ne : 1 - s1 * s2 ≠ 0 := (rat_sub_pos_of_lt hs_prod_lt).ne'
      have hs12_ne : s1 + s2 ≠ 0 := (rat_add_pos hs1_pos hs2_pos).ne'
      have hrhs : 1 / ((s1 + s2) / (1 - s1 * s2)) = (t1 * t2 - 1) / (t1 + t2) := by
        apply Fraction.Field.mul_right_cancel_of_ne
          (Arithmetic.mul_pos_direct hcs_pos (rat_add_pos ht1_pos ht2_pos)).ne'
        have hL : (1 / cs) * (cs * (t1 + t2)) = t1 + t2 := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hc := Fraction.Field.mul_inv_cancel cs hcs_pos.ne'
          calc
            1 * cs⁻¹ * (cs * (t1 + t2)) = (cs * cs⁻¹) * (t1 + t2) := by ring1
            _ = 1 * (t1 + t2) := by rw [hc]
            _ = t1 + t2 := by ring1
        have hR : ((t1 * t2 - 1) / (t1 + t2)) * (cs * (t1 + t2)) = (t1 * t2 - 1) * cs := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hc := Fraction.Field.mul_inv_cancel (t1 + t2) (rat_add_pos ht1_pos ht2_pos).ne'
          calc
            (t1 * t2 - 1) * (t1 + t2)⁻¹ * (cs * (t1 + t2)) =
                ((t1 + t2) * (t1 + t2)⁻¹) * ((t1 * t2 - 1) * cs) := by ring1
            _ = 1 * ((t1 * t2 - 1) * cs) := by rw [hc]
            _ = (t1 * t2 - 1) * cs := by ring1
        rw [hL, hR]
        dsimp only [cs, s1, s2]
        apply Fraction.Field.mul_right_cancel_of_ne h1s_ne
        have h1s_eq : (1 - 1 / t1 * (1 / t2)) * (t1 * t2) = t1 * t2 - 1 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          have hc1 := Fraction.Field.mul_inv_cancel t1 ht1_pos.ne'
          have hc2 := Fraction.Field.mul_inv_cancel t2 ht2_pos.ne'
          calc
            (1 - 1 * t1⁻¹ * (1 * t2⁻¹)) * (t1 * t2) = t1 * t2 - (t1 * t1⁻¹) * (t2 * t2⁻¹) := by ring1
            _ = t1 * t2 - 1 * 1 := by rw [hc1, hc2]
            _ = t1 * t2 - 1 := by ring1
        have hsum_eq : (1 / t1 + 1 / t2) * (t1 * t2) = t1 + t2 := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
          have hc1 := Fraction.Field.mul_inv_cancel t1 ht1_pos.ne'
          have hc2 := Fraction.Field.mul_inv_cancel t2 ht2_pos.ne'
          calc
            (1 * t1⁻¹ + 1 * t2⁻¹) * (t1 * t2) = (t1 * t1⁻¹) * t2 + (t2 * t2⁻¹) * t1 := by ring1
            _ = 1 * t2 + 1 * t1 := by rw [hc1, hc2]
            _ = t1 + t2 := by ring1
        have hcancel : (t1 * t2 - 1) * ((1 / t1 + 1 / t2) / (1 - 1 / t1 * (1 / t2))) *
            (1 - 1 / t1 * (1 / t2)) = (t1 * t2 - 1) * (1 / t1 + 1 / t2) := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          have hc := Fraction.Field.mul_inv_cancel (1 - 1 / t1 * (1 / t2)) h1s_ne
          calc
            (t1 * t2 - 1) * ((1 / t1 + 1 / t2) * (1 - 1 / t1 * (1 / t2))⁻¹) * (1 - 1 / t1 * (1 / t2))
                = (t1 * t2 - 1) * (1 / t1 + 1 / t2) * ((1 - 1 / t1 * (1 / t2)) * (1 - 1 / t1 * (1 / t2))⁻¹) := by ring1
            _ = (t1 * t2 - 1) * (1 / t1 + 1 / t2) * 1 := by rw [hc]
            _ = (t1 * t2 - 1) * (1 / t1 + 1 / t2) := by ring1
        rw [hcancel]
        apply Fraction.Field.mul_right_cancel_of_ne ht1t2_ne
        calc
          (t1 + t2) * (1 - 1 / t1 * (1 / t2)) * (t1 * t2)
              = (t1 + t2) * ((1 - 1 / t1 * (1 / t2)) * (t1 * t2)) := by ring1
          _ = (t1 + t2) * (t1 * t2 - 1) := by rw [h1s_eq]
          _ = (t1 * t2 - 1) * ((1 / t1 + 1 / t2) * (t1 * t2)) := by rw [hsum_eq]; ring1
          _ = (t1 * t2 - 1) * (1 / t1 + 1 / t2) * (t1 * t2) := by ring1
      rw [hrhs]
      apply Fraction.Field.mul_right_cancel_of_ne hden_ne
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ hden_ne]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      have hc := Fraction.Field.mul_inv_cancel (t1 + t2) (rat_add_pos ht1_pos ht2_pos).ne'
      calc
        -(u.re * v.re * (1 - t1 * t2))
            = (u.re * v.re) * (t1 * t2 - 1) * ((t1 + t2) * (t1 + t2)⁻¹) := by rw [hc]; ring1
        _ = (t1 * t2 - 1) * (t1 + t2)⁻¹ * (u.re * v.re * (t1 + t2)) := by ring1
    obtain ⟨Cu, hCu, hbu⟩ := principalImLog_q1_close_atanMid hu_re hu_im
    obtain ⟨Cv, hCv, hbv⟩ := principalImLog_q1_close_atanMid hv_re hv_im
    obtain ⟨Cw, hCw, hbw⟩ := principalImLog_q1_close_atanMid hw_re hw_im.le
    obtain ⟨Ci1, hCi1, hbi1⟩ := atanMid_add_inv_close_halfPi ht1_pos
    obtain ⟨Ci2, hCi2, hbi2⟩ := atanMid_add_inv_close_halfPi ht2_pos
    obtain ⟨Cic, hCic, hbic⟩ := atanMid_add_inv_close_halfPi hcs_pos
    let Cm : Rational := ((1 + s1 ^ 2) / (1 - s1 * s2) ^ 2) * s2 + (cs - s1) + 2 * cs
    have h1s_pos : 0 < 1 - s1 * s2 := rat_sub_pos_of_lt hs_prod_lt
    have hCm_nn : 0 ≤ Cm := by
      have hcs_ge : s1 ≤ cs := by
        apply rat_le_of_sub_nonneg
        dsimp only [cs]
        have hd : (s1 + s2) / (1 - s1 * s2) - s1 = (1 + s1 ^ 2) * s2 / (1 - s1 * s2) := by
          apply Fraction.Field.mul_right_cancel_of_ne h1s_pos.ne'
          rw [rat_sub_mul, Fraction.Field.div_mul_cancel_of_ne _ _ h1s_pos.ne',
            Fraction.Field.div_mul_cancel_of_ne _ _ h1s_pos.ne']
          ring1
        rw [hd]
        exact Field.div_nonneg_direct
          (Arithmetic.mul_nonneg_direct (Source.denominator_pos s1).le hs2_pos.le) h1s_pos.le
      have h1 : 0 ≤ ((1 + s1 ^ 2) / (1 - s1 * s2) ^ 2) * s2 :=
        Arithmetic.mul_nonneg_direct
          (Field.div_nonneg_direct (Source.denominator_pos s1).le (Arithmetic.exact_rational_sq_pos h1s_pos.ne').le)
          hs2_pos.le
      have h2 : 0 ≤ cs - s1 := rat_sub_nonneg_of_le hcs_ge
      have h3 : 0 ≤ 2 * cs := Arithmetic.mul_nonneg_direct (by decide +kernel) hcs_pos.le
      have h12 := Arithmetic.add_le_add_direct h1 h2
      have h123 := Arithmetic.add_le_add_direct h12 h3
      have h0 : (0 : Rational) + 0 + 0 = 0 := by ring1
      rw [h0] at h123; exact h123
    refine ⟨Cw + Cic + Cm + Ci1 + Ci2 + Cu + Cv, ?_, fun n hn => ?_⟩
    · have ha1 := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hCw hCic)
        (Arithmetic.add_le_add_direct hCm_nn hCi1)
      have ha2 := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hCi2 hCu) hCv
      have htot := Arithmetic.add_le_add_direct ha1 ha2
      have h0 : (0 : Rational) + 0 + (0 + 0) + (0 + 0 + 0) = 0 := by ring1
      have hR : Cw + Cic + (Cm + Ci1) + (Ci2 + Cu + Cv) = Cw + Cic + Cm + Ci1 + Ci2 + Cu + Cv := by ring1
      rw [h0, hR] at htot; exact htot
    · have huv_log : principalImLog (u * v) n = piApprox n / 2 + principalImLog w n := by
        rw [huv_eq_iw, principalImLog_mul_i_exact hw_ne n, principalImLog_i, hwiw]
        have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
        rw [h0]; ring1
      rw [huv_log]
      have hbw' := hbw n hn
      rw [hw_ratio] at hbw'
      have hm := atanMid_mobius_add hs1_pos.le hs2_pos.le hs_prod_lt n hn
      let d1 := principalImLog w n - atanMid 0 (1 / cs) n
      let d2 := atanMid 0 cs n + atanMid 0 (1 / cs) n - piApprox n / 2
      let d3 := atanMid 0 s1 n + atanMid 0 s2 n - atanMid 0 cs n
      let d4 := -(atanMid 0 t1 n + atanMid 0 s1 n - piApprox n / 2)
      let d5 := -(atanMid 0 t2 n + atanMid 0 s2 n - piApprox n / 2)
      let d6 := -(principalImLog u n - atanMid 0 t1 n)
      let d7 := -(principalImLog v n - atanMid 0 t2 n)
      have hdecomp : piApprox n / 2 + principalImLog w n - (principalImLog u n + principalImLog v n) =
          d1 + d2 + d3 + d4 + d5 + d6 + d7 := by
        dsimp only [d1, d2, d3, d4, d5, d6, d7]; ring1
      rw [hdecomp]
      have htr6 := rat_abs_add_le (d1 + d2 + d3 + d4 + d5 + d6) d7
      have htr5 := rat_abs_add_le (d1 + d2 + d3 + d4 + d5) d6
      have htr4 := rat_abs_add_le (d1 + d2 + d3 + d4) d5
      have htr3 := rat_abs_add_le (d1 + d2 + d3) d4
      have htr2 := rat_abs_add_le (d1 + d2) d3
      have htr1 := rat_abs_add_le d1 d2
      have hd4 : Fraction.abs d4 ≤ Ci1 / (n : Rational) := by
        dsimp only [d4]; rw [abs_neg_direct]; exact hbi1 n hn
      have hd5 : Fraction.abs d5 ≤ Ci2 / (n : Rational) := by
        dsimp only [d5]; rw [abs_neg_direct]; exact hbi2 n hn
      have hd6 : Fraction.abs d6 ≤ Cu / (n : Rational) := by
        dsimp only [d6]; rw [abs_neg_direct]; exact hbu n hn
      have hd7 : Fraction.abs d7 ≤ Cv / (n : Rational) := by
        dsimp only [d7]; rw [abs_neg_direct]; exact hbv n hn
      have hchain := htr6.trans (rat_add_le_add_right
        (htr5.trans (rat_add_le_add_right
          (htr4.trans (rat_add_le_add_right
            (htr3.trans (rat_add_le_add_right
              (htr2.trans (rat_add_le_add_right htr1 _)) _)) _)) _)) _)
      have hsum := Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct
            (Arithmetic.add_le_add_direct
              (Arithmetic.add_le_add_direct
                (Arithmetic.add_le_add_direct hbw' (hbic n hn)) hm)
              hd4)
            hd5)
          hd6)
        hd7
      have hR : Cw / (n : Rational) + Cic / (n : Rational) + Cm / (n : Rational) +
          Ci1 / (n : Rational) + Ci2 / (n : Rational) + Cu / (n : Rational) + Cv / (n : Rational) =
          (Cw + Cic + Cm + Ci1 + Ci2 + Cu + Cv) / (n : Rational) := by
        rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
          Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
        ring1
      rw [hR] at hsum
      exact hchain.trans hsum

private theorem q1_decompose {z : Canonical} (hz : z ≠ 0) :
    ∃ (k : Nat) (q : Canonical),
      0 < q.re ∧ 0 ≤ q.im ∧ z = imaginaryUnit ^ k * q := by
  have hi2 : imaginaryUnit ^ 2 = -1 := by decide +kernel
  have hi3 : imaginaryUnit ^ 3 = -imaginaryUnit := by decide +kernel
  rcases lt_trichotomy z.im 0 with himNeg | himZero | himPos
  · rcases lt_trichotomy z.re 0 with hreNeg | hreZero | hrePos
    · -- `Q3`: `z = i^2 * (-z)`
      refine ⟨2, -z, neg_pos_of_neg hreNeg, (neg_pos_of_neg himNeg).le, ?_⟩
      rw [hi2]; ring0
    · -- `-i * y` (`y > 0`): `z = i^3 * (-z.im)`
      refine ⟨3, ⟨-z.im, 0⟩, neg_pos_of_neg himNeg, Basic.le_refl 0, ?_⟩
      rw [hi3]
      apply Canonical.ext
      · change z.re = -(0 : Rational) * (-z.im) - (-1) * 0; rw [hreZero]; ring1
      · change z.im = -(0 : Rational) * 0 + (-1) * (-z.im); ring1
    · -- `Q4`: `z = i^3 * (-z.im + i z.re)`
      refine ⟨3, ⟨-z.im, z.re⟩, neg_pos_of_neg himNeg, hrePos.le, ?_⟩
      rw [hi3]
      apply Canonical.ext
      · change z.re = -(0 : Rational) * (-z.im) - (-1) * z.re; ring1
      · change z.im = -(0 : Rational) * z.re + (-1) * (-z.im); ring1
  · have hre_ne : z.re ≠ 0 := fun h => hz (Canonical.ext h himZero)
    rcases lt_trichotomy z.re 0 with hreNeg | hreZero | hrePos
    · -- `z < 0`: `z = i^2 * (-z)`
      refine ⟨2, -z, neg_pos_of_neg hreNeg, by change -z.im ≥ 0; rw [himZero]; decide +kernel, ?_⟩
      rw [hi2]; ring0
    · exact False.elim (hre_ne hreZero)
    · -- `z > 0`: `z = i^0 * z`
      refine ⟨0, z, hrePos, himZero ▸ Basic.le_refl 0, ?_⟩
      change z = 1 * z; ring0
  · rcases lt_trichotomy z.re 0 with hreNeg | hreZero | hrePos
    · -- `Q2`: `z = i^1 * (z.im + i (-z.re))`
      refine ⟨1, ⟨z.im, -z.re⟩, himPos, (neg_pos_of_neg hreNeg).le, ?_⟩
      apply Canonical.ext
      · change z.re = (0 * 1 - 1 * 0) * z.im - (0 * 0 + 1 * 1) * (-z.re); ring1
      · change z.im = (0 * 1 - 1 * 0) * (-z.re) + (0 * 0 + 1 * 1) * z.im; ring1
    · -- `+i * y`: `z = i^1 * z.im`
      refine ⟨1, ⟨z.im, 0⟩, himPos, Basic.le_refl 0, ?_⟩
      apply Canonical.ext
      · change z.re = (0 * 1 - 1 * 0) * z.im - (0 * 0 + 1 * 1) * 0; rw [hreZero]; ring1
      · change z.im = (0 * 1 - 1 * 0) * 0 + (0 * 0 + 1 * 1) * z.im; ring1
    · -- `Q1`: `z = i^0 * z`
      refine ⟨0, z, hrePos, himPos.le, ?_⟩
      change z = 1 * z; ring0

private theorem principalImLog_mul_left_i_step {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0)
    (C : Rational) (_hC : 0 ≤ C)
    (huv : ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog (u * v) n -
        (principalImLog u n + principalImLog v n -
          2 * piApprox n * ((rayCocycle u v : Int) : Rational))) ≤ C / (n : Rational)) :
    ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog ((imaginaryUnit * u) * v) n -
        (principalImLog (imaginaryUnit * u) n + principalImLog v n -
          2 * piApprox n * ((rayCocycle (imaginaryUnit * u) v : Int) : Rational))) ≤ C / (n : Rational) := by
  intro n hn
  have hi_ne : imaginaryUnit ≠ 0 := by decide +kernel
  have huv_ne : u * v ≠ 0 := g_mul_ne_zero_direct hu hv
  have hassoc := rayCocycle_assoc hi_ne hu hv
  have h1 := principalImLog_mul_i_exact huv_ne n
  have h2 := principalImLog_mul_i_exact hu n
  have hmul_assoc : (imaginaryUnit * u) * v = imaginaryUnit * (u * v) := by ring0
  rw [hmul_assoc, h1, h2]
  have hcast : ((rayCocycle imaginaryUnit u : Int) : Rational) +
      ((rayCocycle (imaginaryUnit * u) v : Int) : Rational) =
      ((rayCocycle u v : Int) : Rational) +
      ((rayCocycle imaginaryUnit (u * v) : Int) : Rational) := by
    have hL : (((rayCocycle imaginaryUnit u + rayCocycle (imaginaryUnit * u) v : Int) : Rational)) =
        ((rayCocycle imaginaryUnit u : Int) : Rational) +
        ((rayCocycle (imaginaryUnit * u) v : Int) : Rational) := by
      exact Fraction.Cast.intCast_add_direct _ _
    have hR : (((rayCocycle u v + rayCocycle imaginaryUnit (u * v) : Int) : Rational)) =
        ((rayCocycle u v : Int) : Rational) +
        ((rayCocycle imaginaryUnit (u * v) : Int) : Rational) := by
      exact Fraction.Cast.intCast_add_direct _ _
    rw [← hL, ← hR, hassoc]
  have heq : principalImLog imaginaryUnit n + principalImLog (u * v) n -
        2 * piApprox n * ((rayCocycle imaginaryUnit (u * v) : Int) : Rational) -
      (principalImLog imaginaryUnit n + principalImLog u n -
        2 * piApprox n * ((rayCocycle imaginaryUnit u : Int) : Rational) + principalImLog v n -
        2 * piApprox n * ((rayCocycle (imaginaryUnit * u) v : Int) : Rational)) =
      principalImLog (u * v) n -
        (principalImLog u n + principalImLog v n - 2 * piApprox n * ((rayCocycle u v : Int) : Rational)) := by
    have hsub : ((rayCocycle imaginaryUnit u : Int) : Rational) +
        ((rayCocycle (imaginaryUnit * u) v : Int) : Rational) -
        ((rayCocycle imaginaryUnit (u * v) : Int) : Rational) =
        ((rayCocycle u v : Int) : Rational) := by
      have h := congrArg (· - ((rayCocycle imaginaryUnit (u * v) : Int) : Rational)) hcast
      have hR' : ((rayCocycle u v : Int) : Rational) +
          ((rayCocycle imaginaryUnit (u * v) : Int) : Rational) -
          ((rayCocycle imaginaryUnit (u * v) : Int) : Rational) =
          ((rayCocycle u v : Int) : Rational) := by ring1
      rw [hR'] at h; exact h
    calc
      principalImLog imaginaryUnit n + principalImLog (u * v) n -
            2 * piApprox n * ((rayCocycle imaginaryUnit (u * v) : Int) : Rational) -
          (principalImLog imaginaryUnit n + principalImLog u n -
            2 * piApprox n * ((rayCocycle imaginaryUnit u : Int) : Rational) + principalImLog v n -
            2 * piApprox n * ((rayCocycle (imaginaryUnit * u) v : Int) : Rational))
          = principalImLog (u * v) n - (principalImLog u n + principalImLog v n -
            2 * piApprox n * (((rayCocycle imaginaryUnit u : Int) : Rational) +
              ((rayCocycle (imaginaryUnit * u) v : Int) : Rational) -
              ((rayCocycle imaginaryUnit (u * v) : Int) : Rational))) := by ring1
      _ = principalImLog (u * v) n -
            (principalImLog u n + principalImLog v n - 2 * piApprox n * ((rayCocycle u v : Int) : Rational)) := by
            rw [hsub]
  rw [heq]
  exact huv n hn

/-- Quantitative cocycle-to-logarithm law with explicit `O(1/n)` rate for all `u, v ∈ ℚ(i)ˣ`. -/
public theorem principalImLog_mul_rayCocycle_rate {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ C : Rational, 0 ≤ C ∧ ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog (u * v) n -
        (principalImLog u n + principalImLog v n -
          2 * piApprox n * ((rayCocycle u v : Int) : Rational))) ≤ C / (n : Rational) := by
  obtain ⟨ku, qu, hqu_re, hqu_im, rfl⟩ := q1_decompose hu
  obtain ⟨kv, qv, hqv_re, hqv_im, rfl⟩ := q1_decompose hv
  have hqu_ne : qu ≠ 0 := fun h => hqu_re.ne' (congrArg Canonical.re h)
  have hqv_ne : qv ≠ 0 := fun h => hqv_re.ne' (congrArg Canonical.re h)
  obtain ⟨hw0, C, hC, hbase⟩ := principalImLog_q1_mul hqu_re hqu_im hqv_re hqv_im
  have hbase' : ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog (qu * qv) n -
        (principalImLog qu n + principalImLog qv n -
          2 * piApprox n * ((rayCocycle qu qv : Int) : Rational))) ≤ C / (n : Rational) := by
    intro n hn
    rw [hw0]
    have h0 : ((0 : Int) : Rational) = 0 := by decide +kernel
    rw [h0]
    have hrew : principalImLog qu n + principalImLog qv n - 2 * piApprox n * 0 =
        principalImLog qu n + principalImLog qv n := by ring1
    rw [hrew]
    exact hbase n hn
  have hpow_ne : ∀ k : Nat, imaginaryUnit ^ k ≠ 0 := by
    intro k
    induction k with
    | zero => decide +kernel
    | succ k ih =>
        rw [pow_succ]
        exact g_mul_ne_zero_direct ih (by decide +kernel)
  have hleft : ∀ k : Nat, ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog ((imaginaryUnit ^ k * qu) * qv) n -
        (principalImLog (imaginaryUnit ^ k * qu) n + principalImLog qv n -
          2 * piApprox n * ((rayCocycle (imaginaryUnit ^ k * qu) qv : Int) : Rational))) ≤ C / (n : Rational) := by
    intro k
    induction k with
    | zero =>
        have h1 : imaginaryUnit ^ 0 * qu = qu := by change 1 * qu = qu; ring0
        rw [h1]; exact hbase'
    | succ k ih =>
        have hstep : imaginaryUnit ^ (k + 1) * qu = imaginaryUnit * (imaginaryUnit ^ k * qu) := by
          rw [pow_succ]; ring0
        rw [hstep]
        exact principalImLog_mul_left_i_step
          (g_mul_ne_zero_direct (hpow_ne k) hqu_ne) hqv_ne C hC ih
  have hcomm_step : ∀ {a b : Canonical},
      (∀ n : Nat, 0 < n →
        Fraction.abs (principalImLog (a * b) n -
          (principalImLog a n + principalImLog b n -
            2 * piApprox n * ((rayCocycle a b : Int) : Rational))) ≤ C / (n : Rational)) →
      ∀ n : Nat, 0 < n →
        Fraction.abs (principalImLog (b * a) n -
          (principalImLog b n + principalImLog a n -
            2 * piApprox n * ((rayCocycle b a : Int) : Rational))) ≤ C / (n : Rational) := by
    intro a b hab n hn
    have hm : b * a = a * b := by ring0
    have ha : principalImLog b n + principalImLog a n = principalImLog a n + principalImLog b n := by ring1
    rw [hm, ha, rayCocycle_comm b a]
    exact hab n hn
  have hboth : ∀ k : Nat, ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog ((imaginaryUnit ^ k * qv) * (imaginaryUnit ^ ku * qu)) n -
        (principalImLog (imaginaryUnit ^ k * qv) n + principalImLog (imaginaryUnit ^ ku * qu) n -
          2 * piApprox n * ((rayCocycle (imaginaryUnit ^ k * qv) (imaginaryUnit ^ ku * qu) : Int) : Rational))) ≤
        C / (n : Rational) := by
    intro k
    induction k with
    | zero =>
        have h1 : imaginaryUnit ^ 0 * qv = qv := by change 1 * qv = qv; ring0
        rw [h1]
        exact hcomm_step (hleft ku)
    | succ k ih =>
        have hstep : imaginaryUnit ^ (k + 1) * qv = imaginaryUnit * (imaginaryUnit ^ k * qv) := by
          rw [pow_succ]; ring0
        rw [hstep]
        exact principalImLog_mul_left_i_step
          (g_mul_ne_zero_direct (hpow_ne k) hqv_ne)
          (g_mul_ne_zero_direct (hpow_ne ku) hqu_ne) C hC ih
  exact ⟨C, hC, hcomm_step (hboth kv)⟩

/-- **Cocycle-to-logarithm identity:**
for all `u, v ∈ ℚ(i)ˣ` and every requested rational accuracy `ε > 0`, there is an explicit `N₀`
such that for all `n ≥ N₀`,
`|Im log_n(u v) - (Im log_n(u) + Im log_n(v) - 2 π_n · w(u, v))| < ε`. -/
public theorem principalImLog_mul_rayCocycle {u v : Canonical} (hu : u ≠ 0) (hv : v ≠ 0)
    (eps : Rational) (heps : 0 < eps) :
    ∃ N₀ : Nat, 0 < N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      Fraction.abs (principalImLog (u * v) n -
        (principalImLog u n + principalImLog v n -
          2 * piApprox n * ((rayCocycle u v : Int) : Rational))) < eps := by
  obtain ⟨C, hC, hrate⟩ := principalImLog_mul_rayCocycle_rate hu hv
  obtain ⟨N₀, hN₀, hlt⟩ := rat_archimedean C eps heps
  refine ⟨N₀, hN₀, fun n hn => ?_⟩
  have hnPos : 0 < n := Nat.lt_of_lt_of_le hN₀ hn
  have hmono : C / (n : Rational) ≤ C / (N₀ : Rational) :=
    Field.div_le_div_of_nonneg_left_direct hC (rat_natCast_pos hN₀) (rat_natCast_le hn)
  exact ((hrate n hnPos).trans hmono).trans_lt hlt

/-! ## Section 6: Exact FHS Berry-curvature sum agreement on any torus `LinkConfig` -/

public section

/-- Structural finite rational sum over `Fin n`. -/
@[expose] def finSumRat : ∀ {n : Nat}, (Fin n → Rational) → Rational
  | 0, _ => 0
  | _ + 1, f => f 0 + finSumRat (fun j => f j.succ)

/-- Double finite rational sum over a periodic torus grid `g`. -/
@[expose] def gridSumRat (g : Grid) (f : Fin g.nx → Fin g.ny → Rational) : Rational :=
  finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => f i j))

/-- Classical Fukui–Hatsugai–Suzuki (FHS) Berry-curvature sum evaluated at `n` Darboux cells:
`(1 / (2 π_n)) ∑_□ Im log_n(h_□)`. -/
@[expose] def fhsSum {g : Grid} (cfg : LinkConfig g) (n : Nat) : Rational :=
  (1 / (2 * piApprox n)) * gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n)

end

private theorem finSumRat_congr : ∀ {n : Nat} {f g : Fin n → Rational},
    (∀ i, f i = g i) → finSumRat f = finSumRat g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 + finSumRat (fun j => f j.succ) = g 0 + finSumRat (fun j => g j.succ)
      rw [h 0, finSumRat_congr (fun j => h j.succ)]

private theorem finSumRat_add : ∀ {n : Nat} (f g : Fin n → Rational),
    finSumRat (fun i => f i + g i) = finSumRat f + finSumRat g
  | 0, _, _ => by change (0 : Rational) = 0 + 0; ring1
  | _ + 1, f, g => by
      change (f 0 + g 0) + finSumRat (fun j => f j.succ + g j.succ) =
        (f 0 + finSumRat (fun j => f j.succ)) + (g 0 + finSumRat (fun j => g j.succ))
      rw [finSumRat_add (fun j => f j.succ) (fun j => g j.succ)]; ring1

private theorem finSumRat_sub : ∀ {n : Nat} (f g : Fin n → Rational),
    finSumRat (fun i => f i - g i) = finSumRat f - finSumRat g
  | 0, _, _ => by change (0 : Rational) = 0 - 0; ring1
  | _ + 1, f, g => by
      change (f 0 - g 0) + finSumRat (fun j => f j.succ - g j.succ) =
        (f 0 + finSumRat (fun j => f j.succ)) - (g 0 + finSumRat (fun j => g j.succ))
      rw [finSumRat_sub (fun j => f j.succ) (fun j => g j.succ)]; ring1

private theorem finSumRat_mul_left : ∀ {n : Nat} (c : Rational) (f : Fin n → Rational),
    finSumRat (fun i => c * f i) = c * finSumRat f
  | 0, c, _ => by change (0 : Rational) = c * 0; ring1
  | _ + 1, c, f => by
      change c * f 0 + finSumRat (fun j => c * f j.succ) = c * (f 0 + finSumRat (fun j => f j.succ))
      rw [finSumRat_mul_left c (fun j => f j.succ)]; ring1

private theorem finSumRat_intCast : ∀ {n : Nat} (f : Fin n → Int),
    finSumRat (fun i => ((f i : Int) : Rational)) = ((finSumInt f : Int) : Rational)
  | 0, _ => by change (0 : Rational) = ((0 : Int) : Rational); decide +kernel
  | _ + 1, f => by
      change ((f 0 : Int) : Rational) + finSumRat (fun j => ((f j.succ : Int) : Rational)) =
        (((f 0 + finSumInt (fun j => f j.succ) : Int) : Rational))
      rw [finSumRat_intCast (fun j => f j.succ), Fraction.Cast.intCast_add_direct]

private theorem finSumRat_snoc : ∀ {n : Nat} (f : Fin (n + 1) → Rational),
    finSumRat f = finSumRat (fun i : Fin n => f i.castSucc) + f (Fin.last n)
  | 0, f => by
      change f 0 + 0 = 0 + f (Fin.last 0)
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0]; ring1
  | n + 1, f => by
      change f 0 + finSumRat (fun j : Fin (n + 1) => f j.succ) =
        (f 0 + finSumRat (fun j : Fin n => f j.succ.castSucc)) + f (Fin.last (n + 1))
      rw [finSumRat_snoc (fun j : Fin (n + 1) => f j.succ)]
      have h1 : ∀ j : Fin n, j.castSucc.succ = j.succ.castSucc := fun j => Fin.ext rfl
      have h2 : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
      rw [finSumRat_congr (fun j => congrArg f (h1 j)), h2]; ring1

private theorem finSumRat_shift {n : Nat} (hn : 0 < n) (f : Fin n → Rational) :
    finSumRat (fun i : Fin n => f (finNext hn i)) = finSumRat f := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
      rw [finSumRat_snoc (fun i : Fin (m + 1) => f (finNext hn i))]
      have hcast : ∀ i : Fin m, finNext hn i.castSucc = i.succ := fun i => by
        apply Fin.ext
        change (i.val + 1) % (m + 1) = i.val + 1
        exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
      have hlast : finNext hn (Fin.last m) = (0 : Fin (m + 1)) := by
        apply Fin.ext
        change (m + 1) % (m + 1) = 0
        exact Nat.mod_self (m + 1)
      rw [finSumRat_congr (fun i => congrArg f (hcast i)), hlast]
      change finSumRat (fun i : Fin m => f i.succ) + f 0 = f 0 + finSumRat (fun i : Fin m => f i.succ)
      ring1

private theorem finSumRat_exists_rate : ∀ {n : Nat} (f : Fin n → Nat → Rational),
    (∀ i, ∃ C : Rational, 0 ≤ C ∧ ∀ m : Nat, 0 < m → Fraction.abs (f i m) ≤ C / (m : Rational)) →
    ∃ C : Rational, 0 ≤ C ∧ ∀ m : Nat, 0 < m → Fraction.abs (finSumRat (fun i => f i m)) ≤ C / (m : Rational)
  | 0, _, _ => ⟨0, Basic.le_refl 0, fun m _ => by
      change Fraction.abs (0 : Rational) ≤ 0 / (m : Rational)
      rw [abs_of_nonnegative (Basic.le_refl 0), Fraction.Field.zero_div_direct]⟩
  | _ + 1, f, hf => by
      obtain ⟨C0, hC0, hb0⟩ := hf 0
      obtain ⟨Ct, hCt, hbt⟩ := finSumRat_exists_rate (fun j => f j.succ) (fun j => hf j.succ)
      refine ⟨C0 + Ct, ?_, fun m hm => ?_⟩
      · have h := Arithmetic.add_le_add_direct hC0 hCt
        have h0 : (0 : Rational) + 0 = 0 := by ring1
        rw [h0] at h; exact h
      · change Fraction.abs (f 0 m + finSumRat (fun j => f j.succ m)) ≤ (C0 + Ct) / (m : Rational)
        have h1 := (rat_abs_add_le _ _).trans (Arithmetic.add_le_add_direct (hb0 m hm) (hbt m hm))
        have hR : C0 / (m : Rational) + Ct / (m : Rational) = (C0 + Ct) / (m : Rational) := by
          rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
            Fraction.Field.div_eq_mul_inv_direct]
          ring1
        rw [hR] at h1; exact h1

/-- Per-plaquette logarithm identity with `O(1/n)` rate:
`Im log(u₁ u₂ u₃ u₄) = Im log(u₁) + Im log(u₂) + Im log(u₃) + Im log(u₄) - 2π · n_□`. -/
private theorem plaquette_imLog_rate {u1 u2 u3 u4 : Canonical}
    (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0) (h4 : u4 ≠ 0) :
    ∃ C : Rational, 0 ≤ C ∧ ∀ n : Nat, 0 < n →
      Fraction.abs (principalImLog (u1 * u2 * u3 * u4) n -
        (principalImLog u1 n + principalImLog u2 n + principalImLog u3 n + principalImLog u4 n -
          2 * piApprox n * ((plaquetteCocycle u1 u2 u3 u4 : Int) : Rational))) ≤ C / (n : Rational) := by
  have h12 := g_mul_ne_zero_direct h1 h2
  have h123 := g_mul_ne_zero_direct h12 h3
  obtain ⟨C1, hC1, hb1⟩ := principalImLog_mul_rayCocycle_rate h1 h2
  obtain ⟨C2, hC2, hb2⟩ := principalImLog_mul_rayCocycle_rate h12 h3
  obtain ⟨C3, hC3, hb3⟩ := principalImLog_mul_rayCocycle_rate h123 h4
  refine ⟨C3 + C2 + C1, ?_, fun n hn => ?_⟩
  · have h := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct hC3 hC2) hC1
    have h0 : (0 : Rational) + 0 + 0 = 0 := by ring1
    rw [h0] at h; exact h
  · have hpc : ((plaquetteCocycle u1 u2 u3 u4 : Int) : Rational) =
        ((rayCocycle u1 u2 : Int) : Rational) +
        ((rayCocycle (u1 * u2) u3 : Int) : Rational) +
        ((rayCocycle (u1 * u2 * u3) u4 : Int) : Rational) := by
      unfold plaquetteCocycle
      rw [Fraction.Cast.intCast_add_direct, Fraction.Cast.intCast_add_direct]
    rw [hpc]
    let e3 := principalImLog ((u1 * u2 * u3) * u4) n -
      (principalImLog (u1 * u2 * u3) n + principalImLog u4 n -
        2 * piApprox n * ((rayCocycle (u1 * u2 * u3) u4 : Int) : Rational))
    let e2 := principalImLog ((u1 * u2) * u3) n -
      (principalImLog (u1 * u2) n + principalImLog u3 n -
        2 * piApprox n * ((rayCocycle (u1 * u2) u3 : Int) : Rational))
    let e1 := principalImLog (u1 * u2) n -
      (principalImLog u1 n + principalImLog u2 n -
        2 * piApprox n * ((rayCocycle u1 u2 : Int) : Rational))
    have hdecomp : principalImLog (u1 * u2 * u3 * u4) n -
        (principalImLog u1 n + principalImLog u2 n + principalImLog u3 n + principalImLog u4 n -
          2 * piApprox n * (((rayCocycle u1 u2 : Int) : Rational) +
            ((rayCocycle (u1 * u2) u3 : Int) : Rational) +
            ((rayCocycle (u1 * u2 * u3) u4 : Int) : Rational))) =
        e3 + e2 + e1 := by
      dsimp only [e1, e2, e3]; ring1
    rw [hdecomp]
    have htr1 := rat_abs_add_le (e3 + e2) e1
    have htr2 := rat_abs_add_le e3 e2
    have hsum := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (hb3 n hn) (hb2 n hn)) (hb1 n hn)
    have hR : C3 / (n : Rational) + C2 / (n : Rational) + C1 / (n : Rational) =
        (C3 + C2 + C1) / (n : Rational) := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    rw [hR] at hsum
    exact (htr1.trans (rat_add_le_add_right htr2 _)).trans hsum

private theorem finSumRat_zero_eq : ∀ n : Nat,
    (0 : Rational) = finSumRat (fun _ : Fin n => (0 : Rational))
  | 0 => rfl
  | k + 1 => by
      change (0 : Rational) = 0 + finSumRat (fun _ : Fin k => (0 : Rational))
      rw [← finSumRat_zero_eq k]; ring1

private theorem finSumRat_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Rational),
    finSumRat (fun i => finSumRat (fun j => f i j)) =
      finSumRat (fun j => finSumRat (fun i => f i j))
  | 0, n, _ => finSumRat_zero_eq n
  | m + 1, n, f => by
      change finSumRat (fun j => f 0 j) + finSumRat (fun i : Fin m => finSumRat (fun j => f i.succ j)) =
        finSumRat (fun j => f 0 j + finSumRat (fun i : Fin m => f i.succ j))
      rw [finSumRat_comm (fun (i : Fin m) j => f i.succ j), finSumRat_add]

/-- **Agreement with classical FHS:**
for every torus link configuration `cfg : LinkConfig g` and every requested rational accuracy
`ε > 0`, there is an explicit `N₀` such that for all `n ≥ N₀`, the classical FHS Berry-curvature
sum `(1 / (2 π_n)) ∑_□ Im log_n(h_□)` agrees with the purely rational integer
`discreteChern cfg` within `< ε`. -/
public theorem discreteChern_eq_fhsSum {g : Grid} (cfg : LinkConfig g)
    (eps : Rational) (heps : 0 < eps) :
    ∃ N₀ : Nat, 0 < N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      Fraction.abs (fhsSum cfg n - ((discreteChern cfg : Int) : Rational)) < eps := by
  -- Step 1: Collect the per-plaquette error rate over the torus grid.
  have hrow : ∀ i : Fin g.nx, ∃ Ci : Rational, 0 ≤ Ci ∧ ∀ n : Nat, 0 < n →
      Fraction.abs (finSumRat (fun j : Fin g.ny =>
        principalImLog (cfg.holonomy i j) n -
        (principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
         principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
         2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)))) ≤ Ci / (n : Rational) := by
    intro i
    apply finSumRat_exists_rate
    intro j
    exact plaquette_imLog_rate (cfg.linkX_ne_zero i j) (cfg.linkY_ne_zero (g.nextX i) j)
      (Canonical.conj_ne_zero (cfg.linkX_ne_zero i (g.nextY j)))
      (Canonical.conj_ne_zero (cfg.linkY_ne_zero i j))
  obtain ⟨C, hC, hgrid⟩ := finSumRat_exists_rate
    (fun i n => finSumRat (fun j : Fin g.ny =>
      principalImLog (cfg.holonomy i j) n -
      (principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
       principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
       2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)))) hrow
  -- Step 2: By periodic Stokes edge pairing + `principalImLog_conj_exact`, the RHS sum is EXACTLY
  -- `2 * piApprox n * discreteChern cfg`!
  have hstokes : ∀ n : Nat,
      gridSumRat g (fun i j =>
        principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
        principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
        2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) =
      2 * piApprox n * ((discreteChern cfg : Int) : Rational) := by
    intro n
    unfold gridSumRat
    have hsplit1 :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
          principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) =
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkX i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkX i (g.nextY j))) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkY (g.nextX i) j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkY i j)) n)) -
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) := by
      have hrow_split : ∀ i : Fin g.nx,
          finSumRat (fun j : Fin g.ny =>
            principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
            principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
            2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) =
          finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkX i j) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkX i (g.nextY j))) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkY (g.nextX i) j) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkY i j)) n) -
          finSumRat (fun j : Fin g.ny => 2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) := by
        intro i
        rw [finSumRat_sub, finSumRat_add, finSumRat_add, finSumRat_add]
        ring1
      rw [finSumRat_congr hrow_split, finSumRat_sub, finSumRat_add, finSumRat_add, finSumRat_add]
    rw [hsplit1]
    have hshiftY :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkX i (g.nextY j))) n)) =
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkX i j)) n)) := by
      apply finSumRat_congr; intro i
      exact finSumRat_shift g.hy (fun j => principalImLog (conj (cfg.linkX i j)) n)
    have hshiftX :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkY (g.nextX i) j) n)) =
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkY i j) n)) := by
      rw [finSumRat_comm]
      have hinner : ∀ j : Fin g.ny,
          finSumRat (fun i : Fin g.nx => principalImLog (cfg.linkY (g.nextX i) j) n) =
          finSumRat (fun i : Fin g.nx => principalImLog (cfg.linkY i j) n) :=
        fun j => finSumRat_shift g.hx (fun i => principalImLog (cfg.linkY i j) n)
      rw [finSumRat_congr hinner, ← finSumRat_comm]
    rw [hshiftY, hshiftX]
    have hpairX :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkX i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkX i j)) n)) =
        2 * piApprox n * ((g.gridSumInt (fun i j =>
          rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j))) : Int) : Rational) := by
      rw [← finSumRat_add]
      have h1 : ∀ i : Fin g.nx,
          finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkX i j) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkX i j)) n) =
          2 * piApprox n * ((finSumInt (fun j : Fin g.ny =>
            rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j))) : Int) : Rational) := by
        intro i
        rw [← finSumRat_add,
          finSumRat_congr (fun j => principalImLog_conj_exact (cfg.linkX_ne_zero i j) n),
          finSumRat_mul_left, finSumRat_intCast]
      rw [finSumRat_congr h1, finSumRat_mul_left, finSumRat_intCast]
      rfl
    have hpairY :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (cfg.linkY i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          principalImLog (conj (cfg.linkY i j)) n)) =
        2 * piApprox n * ((g.gridSumInt (fun i j =>
          rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j))) : Int) : Rational) := by
      rw [← finSumRat_add]
      have h1 : ∀ i : Fin g.nx,
          finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkY i j) n) +
          finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkY i j)) n) =
          2 * piApprox n * ((finSumInt (fun j : Fin g.ny =>
            rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j))) : Int) : Rational) := by
        intro i
        rw [← finSumRat_add,
          finSumRat_congr (fun j => principalImLog_conj_exact (cfg.linkY_ne_zero i j) n),
          finSumRat_mul_left, finSumRat_intCast]
      rw [finSumRat_congr h1, finSumRat_mul_left, finSumRat_intCast]
      rfl
    have hplaq :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) =
        2 * piApprox n * ((g.gridSumInt (fun i j => plaquetteInt cfg i j) : Int) : Rational) := by
      have h1 : ∀ i : Fin g.nx,
          finSumRat (fun j : Fin g.ny => 2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) =
          2 * piApprox n * ((finSumInt (fun j : Fin g.ny => plaquetteInt cfg i j) : Int) : Rational) := by
        intro i
        rw [finSumRat_mul_left, finSumRat_intCast]
      rw [finSumRat_congr h1, finSumRat_mul_left, finSumRat_intCast]
      rfl
    have hregrp :
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkX i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkX i j)) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkY i j) n)) +
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkY i j)) n)) -
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) =
        (finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkX i j) n)) +
         finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkX i j)) n))) +
        (finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (cfg.linkY i j) n)) +
         finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny => principalImLog (conj (cfg.linkY i j)) n))) -
        finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
          2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational))) := by ring1
    rw [hregrp, hpairX, hpairY, hplaq]
    unfold discreteChern
    rw [Grid.gridSumInt_add, rat_intCast_sub, Fraction.Cast.intCast_add_direct]
    have hcx : g.gridSumInt (fun i j => rayCocycle (cfg.linkX i j) (Canonical.conj (cfg.linkX i j))) =
        g.gridSumInt (fun i j => rayCocycle (cfg.linkX i j) (conj (cfg.linkX i j))) := rfl
    have hcy : g.gridSumInt (fun i j => rayCocycle (cfg.linkY i j) (Canonical.conj (cfg.linkY i j))) =
        g.gridSumInt (fun i j => rayCocycle (cfg.linkY i j) (conj (cfg.linkY i j))) := rfl
    rw [hcx, hcy]
    ring1
  -- Step 3: Divide by `2 * piApprox n ≥ 4 > 0`.
  obtain ⟨N₀, hN₀, hlt⟩ := rat_archimedean (C / 4) eps heps
  refine ⟨N₀, hN₀, fun n hn => ?_⟩
  have hnPos : 0 < n := Nat.lt_of_lt_of_le hN₀ hn
  have hpi_ge2 : (2 : Rational) ≤ piApprox n := (piApprox_bounds n hnPos).1
  have h2pi_ge4 : (4 : Rational) ≤ 2 * piApprox n := by
    have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hpi_ge2 (by decide +kernel : (0 : Rational) ≤ 2)
    have hL : (2 : Rational) * 2 = 4 := by decide +kernel
    rw [hL] at h1; exact h1
  have h2pi_pos : (0 : Rational) < 2 * piApprox n := (by decide +kernel : (0 : Rational) < 4).trans_le h2pi_ge4
  have hdiff_eq : fhsSum cfg n - ((discreteChern cfg : Int) : Rational) =
      (1 / (2 * piApprox n)) *
        (gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
         2 * piApprox n * ((discreteChern cfg : Int) : Rational)) := by
    unfold fhsSum
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have hc := Fraction.Field.mul_inv_cancel (2 * piApprox n) h2pi_pos.ne'
    calc
      1 * (2 * piApprox n)⁻¹ * gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
          ((discreteChern cfg : Int) : Rational)
          = 1 * (2 * piApprox n)⁻¹ * gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
            ((2 * piApprox n) * (2 * piApprox n)⁻¹) * ((discreteChern cfg : Int) : Rational) := by
              rw [hc]; ring1
      _ = 1 * (2 * piApprox n)⁻¹ *
            (gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
             2 * piApprox n * ((discreteChern cfg : Int) : Rational)) := by ring1
  rw [hdiff_eq, abs_mul_direct, abs_of_nonnegative (Field.div_nonneg_direct (by decide +kernel) h2pi_pos.le)]
  rw [← hstokes n]
  have hgrid_sub :
      gridSumRat g (fun i j => principalImLog (cfg.holonomy i j) n) -
      gridSumRat g (fun i j =>
        principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
        principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
        2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)) =
      finSumRat (fun i : Fin g.nx => finSumRat (fun j : Fin g.ny =>
        principalImLog (cfg.holonomy i j) n -
        (principalImLog (cfg.linkX i j) n + principalImLog (cfg.linkY (g.nextX i) j) n +
         principalImLog (conj (cfg.linkX i (g.nextY j))) n + principalImLog (conj (cfg.linkY i j)) n -
         2 * piApprox n * ((plaquetteInt cfg i j : Int) : Rational)))) := by
    unfold gridSumRat
    rw [← finSumRat_sub]
    apply finSumRat_congr; intro i
    rw [← finSumRat_sub]
  rw [hgrid_sub]
  have hinv_le : 1 / (2 * piApprox n) ≤ 1 / 4 :=
    Field.div_le_div_of_nonneg_left_direct (by decide +kernel) (by decide +kernel) h2pi_ge4
  have hbound := Arithmetic.mul_le_mul_direct hinv_le (hgrid n hnPos)
    (Arithmetic.abs_nonneg_direct _) (by decide +kernel)
  have hrew : (1 / 4 : Rational) * (C / (n : Rational)) = (C / 4) / (n : Rational) := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [hrew] at hbound
  have hmono : (C / 4) / (n : Rational) ≤ (C / 4) / (N₀ : Rational) :=
    Field.div_le_div_of_nonneg_left_direct (Field.div_nonneg_direct hC (by decide +kernel))
      (rat_natCast_pos hN₀) (rat_natCast_le hn)
  exact (hbound.trans hmono).trans_lt hlt

/-- Uniqueness corollary: `discreteChern cfg` is the unique integer within `< 1 / 4` of the
FHS Berry-curvature sum `fhsSum cfg n` once `n` is sufficiently large. -/
public theorem discreteChern_unique_of_fhs {g : Grid} (cfg : LinkConfig g) (k : Int) (n : Nat)
    (hk : Fraction.abs (fhsSum cfg n - (k : Rational)) < 1 / 4)
    (hc : Fraction.abs (fhsSum cfg n - ((discreteChern cfg : Int) : Rational)) < 1 / 4) :
    k = discreteChern cfg := by
  have hdiff : Fraction.abs (((discreteChern cfg : Int) : Rational) - (k : Rational)) < 1 / 2 := by
    have htri := rat_abs_sub_triangle ((discreteChern cfg : Int) : Rational) (fhsSum cfg n) (k : Rational)
    rw [abs_sub_comm_direct ((discreteChern cfg : Int) : Rational) (fhsSum cfg n)] at htri
    have hsum := rat_add_lt_add hc hk
    have hhalf : (1 / 4 : Rational) + 1 / 4 = 1 / 2 := by decide +kernel
    rw [hhalf] at hsum
    exact htri.trans_lt hsum
  have hcast : ((discreteChern cfg : Int) : Rational) - (k : Rational) =
      (((discreteChern cfg - k : Int) : Rational)) := by
    rw [rat_intCast_sub]
  rw [hcast] at hdiff
  have hlt1 : Fraction.abs (((discreteChern cfg - k : Int) : Rational)) < 1 :=
    hdiff.trans (by decide +kernel : (1 / 2 : Rational) < 1)
  have hbounds := rat_abs_le_iff.mp hlt1.le
  -- Check cases on `discreteChern cfg - k : Int`: any nonzero integer has `|d| ≥ 1`, contradiction!
  by_cases heq : discreteChern cfg - k = 0
  · omega0
  · have hrat_ge1 : (1 : Rational) ≤ Fraction.abs (((discreteChern cfg - k : Int) : Rational)) := by
      cases hd : discreteChern cfg - k with
      | ofNat m =>
          have hm : 1 ≤ m := by
            have hne : Int.ofNat m ≠ 0 := by rw [← hd]; exact heq
            change (m : Int) ≠ 0 at hne
            omega0
          have hnn : (0 : Rational) ≤ ((m : Int) : Rational) :=
            rat_intCast_le (Int.natCast_nonneg m)
          change (1 : Rational) ≤ Fraction.abs (((m : Int) : Rational))
          rw [abs_of_nonnegative hnn]
          exact rat_intCast_le (by omega0 : (1 : Int) ≤ (m : Int))
      | negSucc m =>
          have hnp_int : Int.negSucc m ≤ 0 := by
            change Int.NonNeg (0 - Int.negSucc m)
            have heq : (0 : Int) - Int.negSucc m = ((m + 1 : Nat) : Int) := by omega0
            rw [heq]
            exact Int.NonNeg.mk (m + 1)
          have hnp : ((Int.negSucc m : Int) : Rational) ≤ 0 := rat_intCast_le hnp_int
          rw [abs_of_nonpositive hnp]
          have hneg_eq : -((Int.negSucc m : Int) : Rational) = (((m + 1 : Int) : Rational)) := by
            have h1 : (-(Int.negSucc m) : Int) = (m + 1 : Int) := by omega0
            rw [← rat_intCast_neg, h1]
          rw [hneg_eq]
          exact rat_intCast_le (by omega0 : (1 : Int) ≤ (m + 1 : Int))
    exact False.elim (hlt1.2 hrat_ge1)

end Purelib.Topology.Chern.Analytic.LogarithmBridge
