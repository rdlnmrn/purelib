module

public import Purelib.Data.Function.Iterate
public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
import Purelib.Dynamics.Interval.Sharkovsky.PermGraph
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Algebra.NatCast
import Purelib.Data.Nat.Division
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Rounding.Floor
import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Shrinkable rational bracket cycles and covering-graph realizations

Defines `RatCycleInput P m` (exact rational minimal `m`-cycles) and
`RatBracketCycle P m` (monotonically shrinkable rational bracket families
carrying a single-cycle permutation `perm : Fin m → Fin m` and explicit
lower-period non-fixed floors), together with purely rational covering-graph
realizations for fixed points, short cycles, full-length Stefan long cycles,
clean-swap period-2 orbits, and square-halving `halfOfSquare`.
-/

public section

namespace Purelib.Dynamics.Rational.BracketCycle

open Purelib.Algebra.Field
open Purelib.Data.Function (iterateMap iterateMap_add)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Interval.Sharkovsky
  (anyFin findFin anyFin_of_true eq_false_of_anyFin_false injective_fin_le
   permAdj bounds_of_permAdj permAdj_of_bounds ShortestReturnCycle)
open Purelib.Dynamics.Rational.Covering
open Purelib.Dynamics.Rational.OrbitBracket
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
  (denseEvalSqLipschitzBound denseHornerSqBounds_nonneg eval_sub_sq_le)
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)

/-! ### Rational absolute difference and linear Lipschitz bounds -/

/-- Exact rational absolute difference `|a - b|`. -/
@[expose] def absDiff (a b : Rational) : Rational :=
  if a ≤ b then b - a else a - b

/-- `absDiff a b` is always nonnegative. -/
theorem absDiff_nonneg (a b : Rational) : 0 ≤ absDiff a b := by
  unfold absDiff
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact Arithmetic.sub_nonneg_direct h
  · rw [ite_eq_right h]; exact Arithmetic.sub_nonneg_direct (lt_of_not_ge h).le

/-- `absDiff` is symmetric. -/
theorem absDiff_comm (a b : Rational) : absDiff a b = absDiff b a := by
  unfold absDiff
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have hab : a = b := Basic.le_antisymm a b h1 h2
      rw [ite_eq_left h1, ite_eq_left h2, hab]
    · rw [ite_eq_left h1, ite_eq_right h2]
  · have h2 : b ≤ a := (lt_of_not_ge h1).le
    rw [ite_eq_right h1, ite_eq_left h2]

/-- `absDiff a a = 0`. -/
theorem absDiff_self (a : Rational) : absDiff a a = 0 := by
  unfold absDiff
  rw [ite_eq_left le_rfl]
  ring1

/-- `a - b ≤ absDiff a b`. -/
theorem sub_le_absDiff (a b : Rational) : a - b ≤ absDiff a b := by
  unfold absDiff
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    have h1 : a - b ≤ 0 := by
      have hsub := Arithmetic.add_le_add_right_direct h (-b)
      have hl : a + -b = a - b := by ring1
      have hr : b + -b = 0 := by ring1
      rw [hl, hr] at hsub; exact hsub
    exact h1.trans (Arithmetic.sub_nonneg_direct h)
  · rw [ite_eq_right h]

/-- `b - a ≤ absDiff a b`. -/
theorem sub_le_absDiff_rev (a b : Rational) : b - a ≤ absDiff a b := by
  rw [absDiff_comm]
  exact sub_le_absDiff b a

/-- If `a - b ≤ c` and `b - a ≤ c` then `absDiff a b ≤ c`. -/
theorem absDiff_le_of_bounds {a b c : Rational} (h1 : a - b ≤ c) (h2 : b - a ≤ c) :
    absDiff a b ≤ c := by
  unfold absDiff
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact h2
  · rw [ite_eq_right h]; exact h1

/-- Triangle inequality for `absDiff`. -/
theorem absDiff_triangle (a b c : Rational) : absDiff a c ≤ absDiff a b + absDiff b c := by
  apply absDiff_le_of_bounds
  · have h := Arithmetic.add_le_add_direct (sub_le_absDiff a b) (sub_le_absDiff b c)
    have hl : (a - b) + (b - c) = a - c := by ring1
    rw [hl] at h; exact h
  · have h := Arithmetic.add_le_add_direct (sub_le_absDiff_rev b c) (sub_le_absDiff_rev a b)
    have hl : (c - b) + (b - a) = c - a := by ring1
    have hr : absDiff b c + absDiff a b = absDiff a b + absDiff b c := by ring1
    rw [hl, hr] at h; exact h

/-- `absDiff a b ^ 2 = (a - b) ^ 2`. -/
theorem absDiff_sq (a b : Rational) : absDiff a b ^ 2 = (a - b) ^ 2 := by
  unfold absDiff
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; ring1
  · rw [ite_eq_right h]

/-- Strict positivity of `absDiff` from `a ≠ b`. -/
theorem absDiff_pos_of_ne {a b : Rational} (hne : a ≠ b) : 0 < absDiff a b := by
  unfold absDiff
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact (Basic.lt_iff_zero_lt_sub a b).mp ⟨h, fun hba => hne (Basic.le_antisymm a b h hba)⟩
  · rw [ite_eq_right h]
    exact (Basic.lt_iff_zero_lt_sub b a).mp (lt_of_not_ge h)

/-- Inequality `a ≠ b` from `0 < absDiff a b`. -/
theorem ne_of_absDiff_pos {a b : Rational} (hpos : 0 < absDiff a b) : a ≠ b := by
  intro heq
  rw [heq, absDiff_self] at hpos
  exact lt_irrefl 0 hpos

/-- For `x, y ∈ I`, `absDiff x y ≤ I.width`. -/
theorem absDiff_le_width {I : Interval.Bounds} {x y : Rational}
    (hx : I.Contains x) (hy : I.Contains y) : absDiff x y ≤ I.width := by
  apply absDiff_le_of_bounds
  · have h := Arithmetic.add_le_add_direct hx.2 (Arithmetic.neg_le_neg_direct hy.1)
    have hl : x + -y = x - y := by ring1
    have hr : I.upper + -I.lower = I.width := by unfold Interval.Bounds.width; ring1
    rw [hl, hr] at h; exact h
  · have h := Arithmetic.add_le_add_direct hy.2 (Arithmetic.neg_le_neg_direct hx.1)
    have hl : y + -x = y - x := by ring1
    have hr : I.upper + -I.lower = I.width := by unfold Interval.Bounds.width; ring1
    rw [hl, hr] at h; exact h

/-- Linear Lipschitz constant `M ≥ 1` for a polynomial `f` on `I`, avoiding square roots. -/
@[expose] def linearLipschitz (f : CoordinatePolynomial) (I : Interval.Bounds) : Rational :=
  denseEvalSqLipschitzBound f I + 1

/-- Helper: `a ≤ a + b` when `0 ≤ b`. -/
private theorem le_add_nonneg {a b : Rational} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Arithmetic.add_le_add_direct (le_refl a) hb
  simpa only [add_zero] using h

/-- Helper: `a - b ≤ a` when `0 ≤ b`. -/
private theorem sub_nonneg_le {a b : Rational} (hb : 0 ≤ b) : a - b ≤ a := by
  have h := Arithmetic.add_le_add_direct (le_refl a) (Arithmetic.neg_le_neg_direct hb)
  have hl : a + -b = a - b := by ring1
  rw [hl, neg_zero, add_zero] at h
  exact h

/-- `1 ≤ linearLipschitz f I`. -/
theorem one_le_linearLipschitz (f : CoordinatePolynomial) (I : Interval.Bounds) :
    1 ≤ linearLipschitz f I := by
  unfold linearLipschitz
  have h := Arithmetic.add_le_add_right_direct (denseHornerSqBounds_nonneg f I).2 (1 : Rational)
  rw [zero_add] at h
  exact h

/-- Linear Lipschitz inequality: `absDiff (f.eval x) (f.eval y) ≤ linearLipschitz f I * absDiff x y`. -/
theorem absDiff_eval_le (f : CoordinatePolynomial) (I : Interval.Bounds)
    {x y : Rational} (hx : I.Contains x) (hy : I.Contains y) :
    absDiff (f.eval x) (f.eval y) ≤ linearLipschitz f I * absDiff x y := by
  let M := linearLipschitz f I
  have hM1 : 1 ≤ M := one_le_linearLipschitz f I
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hL : denseEvalSqLipschitzBound f I ≤ M ^ 2 := by
    have hMgeL : denseEvalSqLipschitzBound f I ≤ M :=
      le_add_nonneg (by decide : (0 : Rational) ≤ 1)
    have hMsq : M ≤ M ^ 2 := by
      have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hM1 hMpos.le
      have hl : M * 1 = M := by ring1
      have hr : M * M = M ^ 2 := by ring1
      rw [hl, hr] at h; exact h
    exact hMgeL.trans hMsq
  have hsq : absDiff (f.eval x) (f.eval y) ^ 2 ≤ (M * absDiff x y) ^ 2 := by
    rw [absDiff_sq]
    have hlip := eval_sub_sq_le f I hx hy
    rw [← absDiff_sq x y] at hlip
    have hmul := Arithmetic.mul_le_mul_of_nonneg_right_direct hL (Arithmetic.sq_nonneg_direct (absDiff x y))
    have hr : M ^ 2 * absDiff x y ^ 2 = (M * absDiff x y) ^ 2 := by ring1
    rw [hr] at hmul
    exact hlip.trans hmul
  by_cases hlt : M * absDiff x y < absDiff (f.eval x) (f.eval y)
  · exfalso
    have hRnn : 0 ≤ M * absDiff x y :=
      Arithmetic.mul_nonneg_direct hMpos.le (absDiff_nonneg x y)
    have hLpos : 0 < absDiff (f.eval x) (f.eval y) := lt_of_le_of_lt hRnn hlt
    have h1 := Arithmetic.mul_lt_mul_of_pos_right_direct hlt hLpos
    have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hlt.le hRnn
    have s1 : (M * absDiff x y) ^ 2 = (M * absDiff x y) * (M * absDiff x y) := by ring1
    have s2 : absDiff (f.eval x) (f.eval y) ^ 2 =
        absDiff (f.eval x) (f.eval y) * absDiff (f.eval x) (f.eval y) := by ring1
    rw [s1, s2] at hsq
    exact lt_irrefl _ (lt_of_le_of_lt hsq (lt_of_le_of_lt h2 h1))
  · exact le_of_not_gt hlt

/-- Maximum linear Lipschitz constant over all iterates `0 ≤ s ≤ k` of `P` on `I`. -/
def maxIterLipschitz (P : CoordinatePolynomial) (I : Interval.Bounds) : Nat → Rational
  | 0 => 1
  | k + 1 => max (maxIterLipschitz P I k) (linearLipschitz (iterPoly P (k + 1)) I)

/-- `1 ≤ maxIterLipschitz P I k`. -/
theorem one_le_maxIterLipschitz (P : CoordinatePolynomial) (I : Interval.Bounds) :
    ∀ k : Nat, 1 ≤ maxIterLipschitz P I k
  | 0 => le_rfl
  | k + 1 => (one_le_maxIterLipschitz P I k).trans (Basic.le_max_left _ _)

/-- `linearLipschitz (iterPoly P s) I ≤ maxIterLipschitz P I k` for all `s ≤ k`. -/
theorem iter_absDiff_le_max (P : CoordinatePolynomial) (I : Interval.Bounds) :
    ∀ (k s : Nat), s ≤ k →
      ∀ {x y : Rational}, I.Contains x → I.Contains y →
        absDiff ((iterPoly P s).eval x) ((iterPoly P s).eval y) ≤
          maxIterLipschitz P I k * absDiff x y
  | 0, s, hs, x, y, _, _ => by
      have hs0 : s = 0 := Nat.le_zero.mp hs
      subst hs0
      rw [eval_iterPoly, eval_iterPoly]
      change absDiff x y ≤ 1 * absDiff x y
      have h1 : 1 * absDiff x y = absDiff x y := by ring1
      rw [h1]
  | k + 1, s, hs, x, y, hx, hy => by
      by_cases hEq : s = k + 1
      · subst hEq
        have h1 := absDiff_eval_le (iterPoly P (k + 1)) I hx hy
        have hle : linearLipschitz (iterPoly P (k + 1)) I ≤ maxIterLipschitz P I (k + 1) :=
          Basic.le_max_right _ _
        exact h1.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hle (absDiff_nonneg x y))
      · have hlt : s ≤ k := by omega0
        have h1 := iter_absDiff_le_max P I k s hlt hx hy
        have hle : maxIterLipschitz P I k ≤ maxIterLipschitz P I (k + 1) := Basic.le_max_left _ _
        exact h1.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hle (absDiff_nonneg x y))

/-- Tail-recursive logarithmic search returning the smallest `k` with `m < 2 ^ k`. -/
private def log2CeilAux (m : Nat) : Nat → Nat → Nat → Nat
  | 0, k, _ => k
  | fuel + 1, k, p => if m < p then k else log2CeilAux m fuel (k + 1) (2 * p)

private theorem log2CeilAux_spec (m : Nat) :
    ∀ (fuel k p : Nat), p = 2 ^ k → m < 2 ^ (k + fuel) →
      m < 2 ^ log2CeilAux m fuel k p
  | 0, k, _, _, hbound => by
      dsimp only [log2CeilAux]
      rw [Nat.add_zero] at hbound
      exact hbound
  | fuel + 1, k, p, hp, hbound => by
      dsimp only [log2CeilAux]
      by_cases hlt : m < p
      · rw [ite_eq_left hlt, ← hp]
        exact hlt
      · rw [ite_eq_right hlt]
        have hp' : 2 * p = 2 ^ (k + 1) := by
          rw [hp, Nat.pow_succ, Nat.mul_comm]
        have hb' : m < 2 ^ ((k + 1) + fuel) := by
          have heq : (k + 1) + fuel = k + (fuel + 1) := by omega0
          rw [heq]; exact hbound
        exact log2CeilAux_spec m fuel (k + 1) (2 * p) hp' hb'

/-- Compute a logarithmic bisection depth `k` such that `w / 2^k < target`
(equivalently `w < target * 2^k`). -/
def bisectionDepth (w target : Rational) (htarget : 0 < target) :
    { k : Nat // w < target * (2 : Rational) ^ k } := by
  let M := Rounding.Floor.ceilNat (if 0 ≤ w then w / target else 0)
  have hMle : w / target ≤ (M : Rational) := by
    by_cases hw : 0 ≤ w
    · have hnn : 0 ≤ w / target := Field.div_nonneg_direct hw htarget.le
      have hle := Rounding.Floor.le_natCast_ceilNat_of_nonneg (source := w / target) hnn
      have hite : (if 0 ≤ w then w / target else 0) = w / target := ite_eq_left hw
      dsimp only [M]; rw [hite]; exact hle
    · have hneg : w / target < 0 :=
        (Field.div_lt_iff_pos htarget).mpr (by simpa only [zero_mul] using lt_of_not_ge hw)
      have hMnn : (0 : Rational) ≤ (M : Rational) :=
        Fraction.Cast.Order.natCast_le_direct (Nat.zero_le M)
      exact hneg.le.trans hMnn
  have hNatLtPow : ∀ n : Nat, n < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
        have h1 : 1 ≤ 2 ^ (n + 1) := by
          clear ih
          induction n with
          | zero => decide
          | succ j ihj =>
              rw [Nat.pow_succ, Nat.mul_two]
              exact Nat.le_trans ihj (Nat.le_add_right _ _)
        rw [Nat.pow_succ, Nat.mul_two]
        exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih)
          (Nat.add_le_add_left h1 (2 ^ (n + 1)))
  let k := log2CeilAux M (M + 1) 0 1
  have hMltPow : M < 2 ^ k := by
    exact log2CeilAux_spec M (M + 1) 0 1 rfl (by rw [Nat.zero_add]; exact hNatLtPow M)
  have hcast : (M : Rational) < (2 : Rational) ^ k := by
    have h := Fraction.Cast.Order.natCast_lt_direct hMltPow
    rw [Purelib.Algebra.NatCast.pow] at h
    exact h
  refine ⟨k, ?_⟩
  have hlt2 : w / target < (2 : Rational) ^ k := lt_of_le_of_lt hMle hcast
  have hmul := (Field.div_lt_iff_pos htarget).mp hlt2
  have hr : (2 : Rational) ^ k * target = target * (2 : Rational) ^ k := by ring1
  rw [hr] at hmul
  exact hmul

/-- Enclosure upper bound `≥ 1` on `|P(x)|` over `I`. -/
def polyAbsBound (P : CoordinatePolynomial) (I : Interval.Bounds) : Rational :=
  let enc := evaluate P I
  1 + max (absDiff enc.lower 0) (absDiff enc.upper 0)

/-- `polyAbsBound P I` is always at least `1`. -/
theorem one_le_polyAbsBound (P : CoordinatePolynomial) (I : Interval.Bounds) :
    1 ≤ polyAbsBound P I := by
  unfold polyAbsBound
  exact le_add_nonneg ((absDiff_nonneg _ 0).trans (Basic.le_max_left _ _))

/-- Pointwise polynomial magnitude bound `|P(x)| ≤ polyAbsBound P I` on `I`. -/
theorem absDiff_eval_zero_le_polyAbsBound (P : CoordinatePolynomial) (I : Interval.Bounds)
    {x : Rational} (hx : I.Contains x) :
    absDiff (P.eval x) 0 ≤ polyAbsBound P I := by
  have hm := evaluate_contains P I hx
  have hle : absDiff (P.eval x) 0 ≤ max (absDiff (evaluate P I).lower 0) (absDiff (evaluate P I).upper 0) := by
    unfold absDiff
    by_cases h0 : P.eval x ≤ 0
    · rw [ite_eq_left h0]
      have hL0 : (evaluate P I).lower ≤ 0 := hm.1.trans h0
      have h1 : 0 - P.eval x ≤ 0 - (evaluate P I).lower :=
        Arithmetic.add_le_add_direct (le_refl (0 : Rational)) (Arithmetic.neg_le_neg_direct hm.1)
      have hL : (if (evaluate P I).lower ≤ 0 then 0 - (evaluate P I).lower else (evaluate P I).lower - 0) =
          0 - (evaluate P I).lower := ite_eq_left hL0
      rw [hL]; exact h1.trans (Basic.le_max_left _ _)
    · rw [ite_eq_right h0]
      have hU0 : ¬ ((evaluate P I).upper ≤ 0) := fun hu => h0 (hm.2.trans hu)
      have h1 : P.eval x - 0 ≤ (evaluate P I).upper - 0 :=
        Arithmetic.add_le_add_right_direct hm.2 (-0)
      have hU : (if (evaluate P I).upper ≤ 0 then 0 - (evaluate P I).upper else (evaluate P I).upper - 0) =
          (evaluate P I).upper - 0 := ite_eq_right hU0
      rw [hU]; exact h1.trans (Basic.le_max_right _ _)
  unfold polyAbsBound
  have h2 := le_add_nonneg (a := max (absDiff (evaluate P I).lower 0) (absDiff (evaluate P I).upper 0))
    (by decide : (0 : Rational) ≤ 1)
  have hr : max (absDiff (evaluate P I).lower 0) (absDiff (evaluate P I).upper 0) + 1 =
      1 + max (absDiff (evaluate P I).lower 0) (absDiff (evaluate P I).upper 0) := by ring1
  rw [← hr]; exact hle.trans h2

/-- Minimum positive rational over `1 ≤ d < m` from a family of positive floors. -/
def minFloorBelow (m : Nat) (hm : 2 ≤ m)
    (floors : (d : Nat) → 0 < d → d < m → { eta : Rational // 0 < eta }) :
    { eta : Rational // 0 < eta ∧ ∀ (d : Nat) (hd1 : 0 < d) (hd2 : d < m), eta ≤ (floors d hd1 hd2).1 } := by
  let rec go : (k : Nat) → (hk : k + 1 < m) →
      { eta : Rational // 0 < eta ∧ ∀ (d : Nat) (hd1 : 0 < d) (hd2 : d ≤ k + 1),
          eta ≤ (floors d hd1 (by omega0)).1 }
    | 0, hk =>
        ⟨(floors 1 (by decide) hk).1, (floors 1 (by decide) hk).2, fun d hd1 hd2 => by
          have hd : d = 1 := by omega0
          subst hd; exact le_rfl⟩
    | k + 1, hk =>
        let prev := go k (by omega0)
        let cur := floors (k + 2) (Nat.succ_pos (k + 1)) hk
        ⟨min prev.1 cur.1, Basic.lt_min prev.2.1 cur.2, fun d hd1 hd2 => by
          by_cases heq : d = k + 2
          · subst heq; exact Basic.min_le_right _ _
          · exact (Basic.min_le_left _ _).trans (prev.2.2 d hd1 (by omega0))⟩
  let res := go (m - 2) (by omega0)
  exact ⟨res.1, res.2.1, fun d hd1 hd2 => res.2.2 d hd1 (by omega0)⟩

/-- If `SignChange f J` holds, then `absDiff (f.eval J.lower) 0 ≤ linearLipschitz f J * J.width`. -/
theorem absDiff_lower_le_of_signChange {f : CoordinatePolynomial} {J : Interval.Bounds}
    (sc : SignChange f J) :
    absDiff (f.eval J.lower) 0 ≤ linearLipschitz f J * J.width := by
  have hle : absDiff (f.eval J.lower) 0 ≤ absDiff (f.eval J.lower) (f.eval J.upper) := by
    cases sc with
    | up hl hr =>
        have h1 : f.eval J.lower - 0 ≤ f.eval J.upper - f.eval J.lower := by
          have h := Arithmetic.add_le_add_direct hr (Arithmetic.neg_le_neg_direct hl)
          have hsub : f.eval J.lower - 0 ≤ 0 := by
            have heq : f.eval J.lower - 0 = f.eval J.lower := by ring1
            rw [heq]; exact hl
          have hpos : 0 ≤ f.eval J.upper - f.eval J.lower := by
            have heq : 0 + -0 = (0 : Rational) := by ring1
            have hr2 : f.eval J.upper + -f.eval J.lower = f.eval J.upper - f.eval J.lower := by ring1
            rw [heq, hr2] at h; exact h
          exact hsub.trans hpos
        have h2 : 0 - f.eval J.lower ≤ f.eval J.upper - f.eval J.lower := by
          have h := Arithmetic.add_le_add_right_direct hr (-f.eval J.lower)
          have hl2 : 0 + -f.eval J.lower = 0 - f.eval J.lower := by ring1
          have hr2 : f.eval J.upper + -f.eval J.lower = f.eval J.upper - f.eval J.lower := by ring1
          rw [hl2, hr2] at h; exact h
        exact (absDiff_le_of_bounds h1 h2).trans (sub_le_absDiff_rev _ _)
    | down hl hr =>
        have h1 : f.eval J.lower - 0 ≤ f.eval J.lower - f.eval J.upper := by
          have h := Arithmetic.add_le_add_direct (le_refl (f.eval J.lower)) (Arithmetic.neg_le_neg_direct hr)
          have hl2 : f.eval J.lower + -0 = f.eval J.lower - 0 := by ring1
          have hr2 : f.eval J.lower + -f.eval J.upper = f.eval J.lower - f.eval J.upper := by ring1
          rw [hl2, hr2] at h; exact h
        have h2 : 0 - f.eval J.lower ≤ f.eval J.lower - f.eval J.upper := by
          have h1' : 0 - f.eval J.lower ≤ 0 := by
            have h := Arithmetic.neg_le_neg_direct hl
            have hl2 : -f.eval J.lower = 0 - f.eval J.lower := by ring1
            rw [hl2, neg_zero] at h; exact h
          have h2' : 0 ≤ f.eval J.lower - f.eval J.upper :=
            Arithmetic.sub_nonneg_direct (hr.trans hl)
          exact h1'.trans h2'
        exact (absDiff_le_of_bounds h1 h2).trans (sub_le_absDiff _ _)
  have hlip := absDiff_eval_le f J ⟨le_rfl, J.valid⟩ ⟨J.valid, le_rfl⟩
  have hw : absDiff J.lower J.upper = J.width := by
    unfold absDiff Interval.Bounds.width
    rw [ite_eq_left J.valid]
  rw [hw] at hlip
  exact hle.trans hlip

/-! ### Exact rational minimal `m`-cycles (`RatCycleInput`) -/

set_option genInjectivity false in
/-- An exact rational minimal `m`-cycle (`m ≥ 2`) for `P ∈ ℚ[X]`. -/
structure RatCycleInput (P : CoordinatePolynomial) (m : Nat) where
  /-- Period is at least `2`. -/
  twoLe : 2 ≤ m
  /-- Ordered orbit points `x_0, x_1, …, x_{m-1} ∈ ℚ` with `P(x_k) = x_{(k+1) mod m}`. -/
  points : Fin m → Rational
  /-- `P` steps cyclically around the orbit. -/
  step : ∀ i : Fin m, P.eval (points i) = points ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega0)⟩
  /-- All `m` orbit points are pairwise distinct. -/
  distinct : ∀ i j : Fin m, points i = points j → i = j

constructive_injectivity RatCycleInput

namespace RatCycleInput

/-- Build a `RatCycleInput P m` from a single exact rational minimal period-`m` point `x₀`. -/
def ofStart {P : CoordinatePolynomial} {m : Nat} (hm : 2 ≤ m) (x0 : Rational)
    (hret : (iterPoly P m).eval x0 = x0)
    (hmin : ∀ d : Nat, 0 < d → d < m → (iterPoly P d).eval x0 ≠ x0) :
    RatCycleInput P m where
  twoLe := hm
  points := fun i => (iterPoly P i.val).eval x0
  step := fun i => by
    have heq : P.eval ((iterPoly P i.val).eval x0) = (iterPoly P (i.val + 1)).eval x0 := by
      have hcomm : i.val + 1 = 1 + i.val := Nat.add_comm i.val 1
      rw [hcomm, eval_iterPoly_add P 1 i.val x0, eval_iterPoly P 1]
      rfl
    rw [heq]
    by_cases hlt : i.val + 1 < m
    · change (iterPoly P (i.val + 1)).eval x0 = (iterPoly P ((i.val + 1) % m)).eval x0
      rw [Nat.mod_eq_of_lt hlt]
    · have hmEq : i.val + 1 = m := by have := i.isLt; omega0
      change (iterPoly P (i.val + 1)).eval x0 = (iterPoly P ((i.val + 1) % m)).eval x0
      rw [hmEq, Nat.mod_self, hret, eval_iterPoly]
      rfl
  distinct := fun i j hij => by
    by_cases hlt : i.val < j.val
    · exfalso
      let d := j.val - i.val
      have hdPos : 0 < d := by omega0
      have hdLt : d < m := by have := j.isLt; omega0
      have hsum : d + i.val = j.val := by omega0
      have hmid : (iterPoly P d).eval ((iterPoly P i.val).eval x0) = (iterPoly P i.val).eval x0 := by
        rw [← eval_iterPoly_add P d i.val x0, hsum]
        exact hij.symm
      have hback : (iterPoly P (m - i.val)).eval ((iterPoly P d).eval ((iterPoly P i.val).eval x0)) =
          (iterPoly P (m - i.val)).eval ((iterPoly P i.val).eval x0) := congrArg _ hmid
      rw [← eval_iterPoly_add P (m - i.val) i.val x0] at hback
      have hmi : m - i.val + i.val = m := by have := i.isLt; omega0
      rw [hmi, hret] at hback
      rw [← eval_iterPoly_add P (m - i.val) d ((iterPoly P i.val).eval x0),
          ← eval_iterPoly_add P (m - i.val + d) i.val x0] at hback
      have hrearr : m - i.val + d + i.val = d + m := by have := i.isLt; omega0
      rw [hrearr, eval_iterPoly_add P d m x0, hret] at hback
      exact hmin d hdPos hdLt hback
    · by_cases hgt : j.val < i.val
      · exfalso
        let d := i.val - j.val
        have hdPos : 0 < d := by omega0
        have hdLt : d < m := by have := i.isLt; omega0
        have hsum : d + j.val = i.val := by omega0
        have hmid : (iterPoly P d).eval ((iterPoly P j.val).eval x0) = (iterPoly P j.val).eval x0 := by
          rw [← eval_iterPoly_add P d j.val x0, hsum]
          exact hij
        have hback : (iterPoly P (m - j.val)).eval ((iterPoly P d).eval ((iterPoly P j.val).eval x0)) =
            (iterPoly P (m - j.val)).eval ((iterPoly P j.val).eval x0) := congrArg _ hmid
        rw [← eval_iterPoly_add P (m - j.val) j.val x0] at hback
        have hmj : m - j.val + j.val = m := by have := j.isLt; omega0
        rw [hmj, hret] at hback
        rw [← eval_iterPoly_add P (m - j.val) d ((iterPoly P j.val).eval x0),
            ← eval_iterPoly_add P (m - j.val + d) j.val x0] at hback
        have hrearr : m - j.val + d + j.val = d + m := by have := j.isLt; omega0
        rw [hrearr, eval_iterPoly_add P d m x0, hret] at hback
        exact hmin d hdPos hdLt hback
      · exact Fin.ext (by omega0)

end RatCycleInput

/-! ### Finite sorting of pairwise distinct rationals -/

/-- Count how many elements of `f : Fin n → Rational` are strictly less than `x`. -/
private def rankCount {n : Nat} (f : Fin n → Rational) (x : Rational) : Nat :=
  let rec go : (k : Nat) → k ≤ n → Nat
    | 0, _ => 0
    | k + 1, hk => (if f ⟨k, hk⟩ < x then 1 else 0) + go k (Nat.le_of_succ_le hk)
  go n (Nat.le_refl n)

/-- `rankCount` is monotone with respect to `<` and strictly increases on distinct image points. -/
private theorem rankCount_lt_of_lt {n : Nat} (f : Fin n → Rational)
    (i j : Fin n) (hlt : f i < f j) : rankCount f (f i) < rankCount f (f j) := by
  unfold rankCount
  suffices h : ∀ (k : Nat) (hk : k ≤ n),
      rankCount.go f (f i) k hk ≤ rankCount.go f (f j) k hk ∧
      (i.val < k → rankCount.go f (f i) k hk < rankCount.go f (f j) k hk) from
    (h n (Nat.le_refl n)).2 i.isLt
  intro k
  induction k with
  | zero => intro _; exact ⟨Nat.le_refl 0, fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
      intro hk
      have ⟨hle, hstrict⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [rankCount.go]
      have hterm : (if f ⟨k, hk⟩ < f i then 1 else 0) ≤ (if f ⟨k, hk⟩ < f j then 1 else 0) := by
        by_cases h1 : f ⟨k, hk⟩ < f i
        · rw [ite_eq_left h1, ite_eq_left (h1.trans hlt)]
        · rw [ite_eq_right h1]; exact Nat.zero_le _
      refine ⟨Nat.add_le_add hterm hle, fun hik => ?_⟩
      by_cases heq : i.val = k
      · have hfi : (⟨k, hk⟩ : Fin n) = i := Fin.ext heq.symm
        rw [hfi, ite_eq_right (lt_irrefl _), ite_eq_left hlt]
        omega0
      · have hltK : i.val < k := by omega0
        have hs := hstrict hltK
        omega0

/-- `rankCount f (f i) < n` for every `i : Fin n`. -/
private theorem rankCount_lt_n {n : Nat} (f : Fin n → Rational) (i : Fin n) :
    rankCount f (f i) < n := by
  unfold rankCount
  suffices h : ∀ (k : Nat) (hk : k ≤ n),
      rankCount.go f (f i) k hk ≤ k ∧ (i.val < k → rankCount.go f (f i) k hk < k) from
    (h n (Nat.le_refl n)).2 i.isLt
  intro k
  induction k with
  | zero => intro _; exact ⟨Nat.le_refl 0, fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
      intro hk
      have ⟨hle, hstrict⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [rankCount.go]
      have h1 : (if f ⟨k, hk⟩ < f i then 1 else 0) ≤ 1 := by
        split <;> decide
      refine ⟨by omega0, fun hik => ?_⟩
      by_cases heq : i.val = k
      · have hfi : (⟨k, hk⟩ : Fin n) = i := Fin.ext heq.symm
        rw [hfi, ite_eq_right (lt_irrefl _)]
        omega0
      · have hs := hstrict (by omega0)
        omega0

/-- Constructive rank sorting of pairwise distinct rationals `f : Fin n → Rational`. -/
def sortDistinct {n : Nat} (f : Fin n → Rational)
    (hInj : ∀ i j : Fin n, f i = f j → i = j) :
    { inv : Fin n → Fin n //
      (∀ r1 r2 : Fin n, r1.val < r2.val → f (inv r1) < f (inv r2)) ∧
      (∀ r1 r2 : Fin n, inv r1 = inv r2 → r1 = r2) ∧
      (∀ i : Fin n, ∃ r : Fin n, inv r = i) } := by
  let rank : Fin n → Fin n := fun i => ⟨rankCount f (f i), rankCount_lt_n f i⟩
  have hRankInj : ∀ i j : Fin n, rank i = rank j → i = j := fun i j hEq => by
    by_cases hlt : f i < f j
    · exfalso
      have h1 := rankCount_lt_of_lt f i j hlt
      have hV : rankCount f (f i) = rankCount f (f j) := congrArg Fin.val hEq
      omega0
    · by_cases hgt : f j < f i
      · exfalso
        have h1 := rankCount_lt_of_lt f j i hgt
        have hV : rankCount f (f i) = rankCount f (f j) := congrArg Fin.val hEq
        omega0
      · exact hInj i j (Basic.le_antisymm _ _ (le_of_not_gt hgt) (le_of_not_gt hlt))
  have hRankSurj : ∀ r : Fin n, anyFin n (fun i => decide (rank i = r)) = true := fun r => by
    have ⟨i, hi⟩ := Purelib.Dynamics.Interval.Sharkovsky.surjective_of_injective_fin rank hRankInj r
    exact anyFin_of_true i (decide_eq_true hi)
  let inv : Fin n → Fin n := fun r => (findFin n (fun i => decide (rank i = r)) (hRankSurj r)).val
  have hRankInv : ∀ r : Fin n, rank (inv r) = r := fun r =>
    of_decide_eq_true (findFin n (fun i => decide (rank i = r)) (hRankSurj r)).property
  have hInvInj : ∀ r1 r2 : Fin n, inv r1 = inv r2 → r1 = r2 := fun r1 r2 hEq => by
    rw [← hRankInv r1, ← hRankInv r2, hEq]
  have hMono : ∀ r1 r2 : Fin n, r1.val < r2.val → f (inv r1) < f (inv r2) := fun r1 r2 hlt => by
    by_cases hltF : f (inv r1) < f (inv r2)
    · exact hltF
    · exfalso
      by_cases hgtF : f (inv r2) < f (inv r1)
      · have hRC := rankCount_lt_of_lt f (inv r2) (inv r1) hgtF
        have h1 : rankCount f (f (inv r1)) = r1.val := congrArg Fin.val (hRankInv r1)
        have h2 : rankCount f (f (inv r2)) = r2.val := congrArg Fin.val (hRankInv r2)
        omega0
      · have hEqF : f (inv r1) = f (inv r2) :=
          Basic.le_antisymm _ _ (le_of_not_gt hgtF) (le_of_not_gt hltF)
        have hEqR := hInvInj r1 r2 (hInj _ _ hEqF)
        have hV : r1.val = r2.val := congrArg Fin.val hEqR
        omega0
  exact ⟨inv, hMono, hInvInj, fun i => ⟨rank i, hRankInj _ _ (hRankInv (rank i))⟩⟩

/-! ### Shrinkable rational bracket cycles (`RatBracketCycle`) -/

set_option genInjectivity false in
/-- Structural transitivity, strict ordering, nesting, containment, and step-tracking laws
for a shrinkable rational bracket cycle. -/
structure RatBracketCycleLaws (P : CoordinatePolynomial) (m : Nat)
    (perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1))
    (level : Nat → Fin ((m - 1) + 1) → Interval.Bounds)
    (sample : Nat → Fin ((m - 1) + 1) → Rational)
    (err : Nat → Rational) : Prop where
  /-- `perm` is transitive (single `m`-cycle); injectivity follows automatically (`perm_inj`). -/
  perm_trans : ∀ i j, ∃ t : Nat, iterateMap perm t i = j
  /-- At depth `0`, consecutive brackets are strictly ordered. -/
  strictOrder : ∀ i : Fin (m - 1), (level 0 i.castSucc).upper < (level 0 i.succ).lower
  /-- Each depth refines the previous depth. -/
  monotone : ∀ (k : Nat) (i : Fin ((m - 1) + 1)), (level (k + 1) i).Refines (level k i)
  /-- Sample containment. -/
  sample_mem : ∀ (k : Nat) (i : Fin ((m - 1) + 1)), (level k i).Contains (sample k i)
  /-- Nonnegativity of `err k`. -/
  err_nonneg : ∀ k : Nat, 0 ≤ err k
  /-- `P(sample k i)` lies within `err k` of `sample k (perm i)`. -/
  sample_step : ∀ (k : Nat) (i : Fin ((m - 1) + 1)),
    absDiff (P.eval (sample k i)) (sample k (perm i)) ≤ err k

set_option genInjectivity false in
/-- A shrinkable purely rational bracket cycle of minimal period `m ≥ 2` for `P ∈ ℚ[X]`.

Packages a single-cycle permutation `perm : Fin m → Fin m` on `m` strictly ordered
nested rational bracket families `level k 0 < … < level k (m-1)`, sample points
`sample k i ∈ level k i` tracking `P(sample k i) ≈ sample k (perm i)` within
arbitrarily small `err k`, and explicit positive lower-period floors on `level 0`. -/
structure RatBracketCycle (P : CoordinatePolynomial) (m : Nat) where
  /-- Period is at least `2`. -/
  twoLe : 2 ≤ m
  /-- Induced single-cycle permutation on sorted indices `Fin ((m - 1) + 1)`. -/
  perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1)
  /-- Monotonically shrinking family of `m` rational bracket intervals at depth `k`. -/
  level : Nat → Fin ((m - 1) + 1) → Interval.Bounds
  /-- Rational sample points inside each bracket at depth `k`. -/
  sample : Nat → Fin ((m - 1) + 1) → Rational
  /-- Tracking error bound at depth `k`. -/
  err : Nat → Rational
  /-- Permutation transitivity, bracket ordering/nesting, and sample-tracking laws. -/
  laws : RatBracketCycleLaws P m perm level sample err
  /-- Computable depth achieving width `< eps` and tracking error `< eps`. -/
  depthFor : (eps : Rational) → 0 < eps →
    { k : Nat // err k < eps ∧ ∀ i : Fin ((m - 1) + 1), (level k i).width < eps }
  /-- Explicit positive non-fixed floor on all depth-`0` brackets for every `0 < d < m`. -/
  nonFixedFloor : (d : Nat) → 0 < d → d < m →
    { eta : Rational // 0 < eta ∧
        ∀ (i : Fin ((m - 1) + 1)) (x : Rational),
          (level 0 i).Contains x → eta ≤ absDiff ((iterPoly P d).eval x) x }

constructive_injectivity RatBracketCycle

namespace RatBracketCycle

/-- Injectivity of `bc.perm` follows automatically from `bc.perm_trans` (any forward-transitive
self-map is injective). -/
theorem perm_inj {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m) :
    ∀ i j, bc.perm i = bc.perm j → i = j := by
  intro i j hEq
  obtain ⟨r, hr⟩ := bc.laws.perm_trans (bc.perm i) i
  obtain ⟨s, hs⟩ := bc.laws.perm_trans i j
  have hi : iterateMap bc.perm (r + 1) i = i := by
    rw [show r + 1 = 1 + r from Nat.add_comm r 1, iterateMap_add]
    exact hr
  have hj : iterateMap bc.perm (r + 1) j = i := by
    rw [show r + 1 = 1 + r from Nat.add_comm r 1, iterateMap_add]
    change iterateMap bc.perm r (bc.perm j) = i
    rw [← hEq]
    exact hr
  calc
    i = iterateMap bc.perm (r + 1) j := hj.symm
    _ = iterateMap bc.perm (r + 1) (iterateMap bc.perm s i) := by rw [hs]
    _ = iterateMap bc.perm (s + (r + 1)) i := (iterateMap_add bc.perm s (r + 1) i).symm
    _ = iterateMap bc.perm ((r + 1) + s) i :=
          congrArg (fun k => iterateMap bc.perm k i) (Nat.add_comm s (r + 1))
    _ = iterateMap bc.perm s (iterateMap bc.perm (r + 1) i) := iterateMap_add bc.perm (r + 1) s i
    _ = iterateMap bc.perm s i := by rw [hi]
    _ = j := hs

/-- Monotonicity of `level` across arbitrary `k1 ≤ k2`. -/
theorem level_refines_of_le {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    {k1 k2 : Nat} (hle : k1 ≤ k2) (i : Fin ((m - 1) + 1)) :
    (bc.level k2 i).Refines (bc.level k1 i) := by
  induction k2 with
  | zero =>
      have hk1 : k1 = 0 := Nat.le_zero.mp hle
      subst hk1; exact ⟨le_rfl, le_rfl⟩
  | succ k2 ih =>
      by_cases heq : k1 = k2 + 1
      · subst heq; exact ⟨le_rfl, le_rfl⟩
      · have h1 := ih (by omega0)
        have h2 := bc.laws.monotone k2 i
        exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Strict order of `level k` for arbitrary `i < j`. -/
theorem level_strict_of_lt {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k : Nat) {i j : Fin ((m - 1) + 1)} (hlt : i.val < j.val) :
    (bc.level k i).upper < (bc.level k j).lower := by
  have h0 : ∀ (d : Nat) (a : Nat) (ha : a + d + 1 < (m - 1) + 1),
      (bc.level 0 ⟨a, by omega0⟩).upper < (bc.level 0 ⟨a + d + 1, ha⟩).lower := by
    intro d
    induction d with
    | zero =>
        intro a ha
        exact bc.laws.strictOrder ⟨a, by omega0⟩
    | succ d ih =>
        intro a ha
        have h1 := ih a (by omega0)
        have h2 := bc.laws.strictOrder ⟨a + d + 1, by omega0⟩
        exact h1.trans (lt_of_le_of_lt (bc.level 0 ⟨a + d + 1, by omega0⟩).valid h2)
  have hbase : (bc.level 0 i).upper < (bc.level 0 j).lower := by
    have h := h0 (j.val - i.val - 1) i.val (by have := j.isLt; omega0)
    have hiEq : (⟨i.val, by omega0⟩ : Fin ((m - 1) + 1)) = i := Fin.ext rfl
    have hjEq : (⟨i.val + (j.val - i.val - 1) + 1, by have := j.isLt; omega0⟩ : Fin ((m - 1) + 1)) = j :=
      Fin.ext (by change i.val + (j.val - i.val - 1) + 1 = j.val; omega0)
    rw [hiEq, hjEq] at h
    exact h
  have ri := bc.level_refines_of_le (Nat.zero_le k) i
  have rj := bc.level_refines_of_le (Nat.zero_le k) j
  exact lt_of_le_of_lt ri.2 (lt_of_lt_of_le hbase rj.1)

/-- Bounding hull interval `[level 0 0.lower, level 0 (m-1).upper]` containing all brackets. -/
@[expose] def hull {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m) : Interval.Bounds where
  lower := (bc.level 0 ⟨0, by have := bc.twoLe; omega0⟩).lower
  upper := (bc.level 0 ⟨m - 1, by have := bc.twoLe; omega0⟩).upper
  valid := by
    have hlt := bc.level_strict_of_lt 0 (i := ⟨0, by have := bc.twoLe; omega0⟩)
      (j := ⟨m - 1, by have := bc.twoLe; omega0⟩) (by change 0 < m - 1; have := bc.twoLe; omega0)
    exact ((bc.level 0 _).valid.trans hlt.le).trans (bc.level 0 _).valid

/-- Every `level k i` refines `bc.hull`. -/
theorem level_refines_hull {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k : Nat) (i : Fin ((m - 1) + 1)) : (bc.level k i).Refines bc.hull := by
  have rk := bc.level_refines_of_le (Nat.zero_le k) i
  constructor
  · change (bc.level 0 ⟨0, by have := bc.twoLe; omega0⟩).lower ≤ (bc.level k i).lower
    by_cases h0 : i.val = 0
    · have hi : i = ⟨0, by have := bc.twoLe; omega0⟩ := Fin.ext h0
      rw [← hi]; exact rk.1
    · have hlt := bc.level_strict_of_lt 0 (i := ⟨0, by have := bc.twoLe; omega0⟩) (j := i)
        (by change 0 < i.val; omega0)
      exact ((bc.level 0 _).valid.trans hlt.le).trans rk.1
  · change (bc.level k i).upper ≤ (bc.level 0 ⟨m - 1, by have := bc.twoLe; omega0⟩).upper
    by_cases htop : i.val = m - 1
    · have hi : i = ⟨m - 1, by have := bc.twoLe; omega0⟩ := Fin.ext htop
      rw [← hi]; exact rk.2
    · have hlt := bc.level_strict_of_lt 0 (i := i) (j := ⟨m - 1, by have := bc.twoLe; omega0⟩)
        (by change i.val < m - 1; have := i.isLt; omega0)
      exact rk.2.trans (hlt.le.trans (bc.level 0 _).valid)

/-- Gap interval `G_i(k) = [(level k i).upper, (level k (i+1)).lower]` at depth `k`. -/
@[expose] def gapInterval {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k : Nat) (i : Fin (m - 1)) : Interval.Bounds where
  lower := (bc.level k i.castSucc).upper
  upper := (bc.level k i.succ).lower
  valid := (bc.level_strict_of_lt k (i := i.castSucc) (j := i.succ) (Nat.lt_succ_self _)).le

/-- `gapInterval k i` has strictly positive width. -/
theorem gapInterval_width_pos {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k : Nat) (i : Fin (m - 1)) : 0 < (bc.gapInterval k i).width :=
  (Basic.lt_iff_zero_lt_sub _ _).mp
    (bc.level_strict_of_lt k (i := i.castSucc) (j := i.succ) (Nat.lt_succ_self _))

/-- `gapInterval k i` refines `bc.hull`. -/
theorem gapInterval_refines_hull {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k : Nat) (i : Fin (m - 1)) : (bc.gapInterval k i).Refines bc.hull :=
  ⟨(bc.level_refines_hull k i.castSucc).1.trans (bc.level k i.castSucc).valid,
   (bc.level k i.succ).valid.trans (bc.level_refines_hull k i.succ).2⟩

/-- As `k` increases, `gapInterval k i` grows: `gapInterval k1 i` refines `gapInterval k2 i`. -/
theorem gapInterval_grow {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    {k1 k2 : Nat} (hle : k1 ≤ k2) (i : Fin (m - 1)) :
    (bc.gapInterval k1 i).Refines (bc.gapInterval k2 i) :=
  ⟨(bc.level_refines_of_le hle i.castSucc).2, (bc.level_refines_of_le hle i.succ).1⟩

/-- Covering span interval `H_i(k) = [sample k i, sample k (i+1)]` at depth `k`. -/
@[expose] def spanInterval {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k : Nat) (i : Fin (m - 1)) : Interval.Bounds where
  lower := bc.sample k i.castSucc
  upper := bc.sample k i.succ
  valid :=
    ((bc.laws.sample_mem k i.castSucc).2.trans
      (bc.level_strict_of_lt k (i := i.castSucc) (j := i.succ) (Nat.lt_succ_self _)).le).trans
      (bc.laws.sample_mem k i.succ).1

/-- `spanInterval k i` refines `bc.hull`. -/
theorem spanInterval_refines_hull {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (k : Nat) (i : Fin (m - 1)) : (bc.spanInterval k i).Refines bc.hull :=
  ⟨(bc.level_refines_hull k i.castSucc).1.trans (bc.laws.sample_mem k i.castSucc).1,
   (bc.laws.sample_mem k i.succ).2.trans (bc.level_refines_hull k i.succ).2⟩

/-- No single-cycle iterate `0 < d < m` fixes any index `i`. -/
theorem perm_iterate_ne {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    (i : Fin ((m - 1) + 1)) (d : Nat) (hdPos : 0 < d) (hdLt : d < m) :
    iterateMap bc.perm d i ≠ i := by
  intro hFix
  have hMod : ∀ t : Nat, iterateMap bc.perm t i = iterateMap bc.perm (t % d) i := by
    intro t
    have hdiv := Data.Nat.Division.mod_add_div t d
    have hmul : ∀ q : Nat, iterateMap bc.perm (d * q) i = i := by
      intro q
      induction q with
      | zero => rw [Nat.mul_zero]; rfl
      | succ q ih =>
          have heq : d * (q + 1) = d * q + d := by rw [Nat.mul_succ]
          rw [heq, iterateMap_add, ih, hFix]
    have hdiv' : t = d * (t / d) + t % d := by
      rw [Nat.add_comm]; exact hdiv.symm
    calc
      iterateMap bc.perm t i
          = iterateMap bc.perm (d * (t / d) + t % d) i := congrArg (fun k => iterateMap bc.perm k i) hdiv'
      _ = iterateMap bc.perm (t % d) (iterateMap bc.perm (d * (t / d)) i) := iterateMap_add _ _ _ _
      _ = iterateMap bc.perm (t % d) i := by rw [hmul]
  -- Then every vertex of `Fin m` lies in the image of `Fin d → Fin m`, impossible by pigeonhole!
  let fSub : (j : Fin ((m - 1) + 1)) → { r : Fin d // decide (iterateMap bc.perm r.val i = j) = true } :=
    fun j =>
      let hEx : anyFin d (fun r => decide (iterateMap bc.perm r.val i = j)) = true := by
        obtain ⟨t, ht⟩ := bc.laws.perm_trans i j
        rw [hMod t] at ht
        exact anyFin_of_true ⟨t % d, Nat.mod_lt t hdPos⟩ (decide_eq_true ht)
      findFin d (fun r => decide (iterateMap bc.perm r.val i = j)) hEx
  let f : Fin ((m - 1) + 1) → Fin d := fun j => (fSub j).val
  have hInj : ∀ j1 j2, f j1 = f j2 → j1 = j2 := fun j1 j2 hEq => by
    have h1 : iterateMap bc.perm (f j1).val i = j1 := of_decide_eq_true (fSub j1).property
    have h2 : iterateMap bc.perm (f j2).val i = j2 := of_decide_eq_true (fSub j2).property
    rw [← h1, ← h2, hEq]
  have hLe := injective_fin_le f hInj
  have := bc.twoLe
  omega0

/-- Find the center index `c : Fin (m - 1)` with `c + 1 ≤ perm c` and `perm (c + 1) ≤ c`. -/
def centerIndex {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m) :
    { c : Fin (m - 1) // c.val + 1 ≤ (bc.perm c.castSucc).val ∧ (bc.perm c.succ).val ≤ c.val } := by
  have hNoFix : ∀ i : Fin ((m - 1) + 1), bc.perm i ≠ i := fun i =>
    bc.perm_iterate_ne i 1 (by decide) (by have := bc.twoLe; omega0)
  have h0 : 0 < (bc.perm ⟨0, by have := bc.twoLe; omega0⟩).val := by
    have hne := hNoFix ⟨0, by have := bc.twoLe; omega0⟩
    have hneV : (bc.perm ⟨0, by have := bc.twoLe; omega0⟩).val ≠ 0 := fun h => hne (Fin.ext h)
    omega0
  have hTop : (bc.perm ⟨m - 1, by have := bc.twoLe; omega0⟩).val < m - 1 := by
    have hne := hNoFix ⟨m - 1, by have := bc.twoLe; omega0⟩
    have hneV : (bc.perm ⟨m - 1, by have := bc.twoLe; omega0⟩).val ≠ m - 1 := fun h => hne (Fin.ext h)
    have hlt := (bc.perm ⟨m - 1, by have := bc.twoLe; omega0⟩).isLt
    have := bc.twoLe
    omega0
  let rec scan : (k : Nat) → (hk : k < m - 1) → (bc.perm ⟨k + 1, by omega0⟩).val ≤ k →
      { c : Fin (m - 1) // c.val + 1 ≤ (bc.perm c.castSucc).val ∧ (bc.perm c.succ).val ≤ c.val }
    | 0, hk, hNext =>
        ⟨⟨0, hk⟩,
         by
           have hEq : (⟨0, hk⟩ : Fin (m - 1)).castSucc = ⟨0, by have := bc.twoLe; omega0⟩ := Fin.ext rfl
           rw [hEq]; change 0 + 1 ≤ _; omega0,
         hNext⟩
    | k + 1, hk, hNext =>
        if hUp : k + 1 < (bc.perm ⟨k + 1, by omega0⟩).val then
          ⟨⟨k + 1, hk⟩,
           by
             have hEq : (⟨k + 1, hk⟩ : Fin (m - 1)).castSucc = ⟨k + 1, by omega0⟩ := Fin.ext rfl
             rw [hEq]; change (k + 1) + 1 ≤ _; omega0,
           hNext⟩
        else
          have hne := hNoFix ⟨k + 1, by omega0⟩
          have hneV : (bc.perm ⟨k + 1, by omega0⟩).val ≠ k + 1 := fun h => hne (Fin.ext h)
          scan k (by omega0) (by omega0)
  exact scan (m - 2) (by have := bc.twoLe; omega0) (by
    have hEq : (⟨(m - 2) + 1, by have := bc.twoLe; omega0⟩ : Fin ((m - 1) + 1)) =
        ⟨m - 1, by have := bc.twoLe; omega0⟩ :=
      Fin.ext (by change (m - 2) + 1 = m - 1; have := bc.twoLe; omega0)
    rw [hEq]; omega0)

/-- Every `RatBracketCycle P m` (`m ≥ 2`) immediately yields a fixed-point bracket `RatPeriodicBracket P 1`. -/
def realizeFixedPoint {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m) :
    RatPeriodicBracket P 1 := by
  let ⟨c, hcUp, hcDown⟩ := bc.centerIndex
  have hgap : 0 < (bc.gapInterval 0 c).width := bc.gapInterval_width_pos 0 c
  let ⟨k, hkErr, _⟩ := bc.depthFor (bc.gapInterval 0 c).width hgap
  let I := bc.spanInterval k c
  have hPcGe : bc.sample k c.castSucc ≤ P.eval (bc.sample k c.castSucc) := by
    have h1 : (bc.level k c.castSucc).upper < (bc.level k c.succ).lower :=
      bc.level_strict_of_lt k (i := c.castSucc) (j := c.succ) (Nat.lt_succ_self _)
    have h2 : (bc.level k c.succ).lower ≤ bc.sample k (bc.perm c.castSucc) := by
      by_cases heq : (bc.perm c.castSucc).val = c.val + 1
      · have hE : bc.perm c.castSucc = c.succ := Fin.ext heq
        rw [hE]; exact (bc.laws.sample_mem k c.succ).1
      · have hlt := bc.level_strict_of_lt k (i := c.succ) (j := bc.perm c.castSucc)
          (by change c.val + 1 < (bc.perm c.castSucc).val; omega0)
        exact ((bc.level k c.succ).valid.trans hlt.le).trans (bc.laws.sample_mem k _).1
    have hdiff_ge : (bc.gapInterval 0 c).width ≤
        bc.sample k (bc.perm c.castSucc) - bc.sample k c.castSucc := by
      have hg := bc.gapInterval_grow (Nat.zero_le k) c
      have hw : (bc.gapInterval 0 c).width ≤ (bc.gapInterval k c).width := by
        unfold Interval.Bounds.width
        exact Arithmetic.add_le_add_direct hg.2 (Arithmetic.neg_le_neg_direct hg.1)
      have hsub : (bc.gapInterval k c).width ≤
          bc.sample k (bc.perm c.castSucc) - bc.sample k c.castSucc := by
        unfold Interval.Bounds.width gapInterval
        exact Arithmetic.add_le_add_direct h2 (Arithmetic.neg_le_neg_direct (bc.laws.sample_mem k c.castSucc).2)
      exact hw.trans hsub
    have herr : bc.sample k (bc.perm c.castSucc) - P.eval (bc.sample k c.castSucc) ≤ bc.err k :=
      (sub_le_absDiff_rev _ _).trans (bc.laws.sample_step k c.castSucc)
    have hstep := Arithmetic.add_le_add_direct (Arithmetic.neg_le_neg_direct herr) hdiff_ge
    have hpos : 0 ≤ P.eval (bc.sample k c.castSucc) - bc.sample k c.castSucc := by
      have h0 : 0 ≤ -bc.err k + (bc.gapInterval 0 c).width := by
        have h := Arithmetic.sub_nonneg_direct hkErr.le
        have heq : (bc.gapInterval 0 c).width - bc.err k = -bc.err k + (bc.gapInterval 0 c).width := by ring1
        rw [heq] at h; exact h
      have hr : -(bc.sample k (bc.perm c.castSucc) - P.eval (bc.sample k c.castSucc)) +
          (bc.sample k (bc.perm c.castSucc) - bc.sample k c.castSucc) =
          P.eval (bc.sample k c.castSucc) - bc.sample k c.castSucc := by ring1
      rw [hr] at hstep
      exact h0.trans hstep
    have hadd := Arithmetic.add_le_add_right_direct hpos (bc.sample k c.castSucc)
    have hr : P.eval (bc.sample k c.castSucc) - bc.sample k c.castSucc + bc.sample k c.castSucc =
        P.eval (bc.sample k c.castSucc) := by ring1
    rw [zero_add, hr] at hadd; exact hadd
  have hPc1Le : P.eval (bc.sample k c.succ) ≤ bc.sample k c.succ := by
    have h2 : bc.sample k (bc.perm c.succ) ≤ (bc.level k c.castSucc).upper := by
      by_cases heq : (bc.perm c.succ).val = c.val
      · have hE : bc.perm c.succ = c.castSucc := Fin.ext heq
        rw [hE]; exact (bc.laws.sample_mem k c.castSucc).2
      · have hlt := bc.level_strict_of_lt k (i := bc.perm c.succ) (j := c.castSucc)
          (by change (bc.perm c.succ).val < c.val; omega0)
        exact ((bc.laws.sample_mem k _).2.trans hlt.le).trans (bc.level k c.castSucc).valid
    have hdiff_ge : (bc.gapInterval 0 c).width ≤
        bc.sample k c.succ - bc.sample k (bc.perm c.succ) := by
      have hg := bc.gapInterval_grow (Nat.zero_le k) c
      have hw : (bc.gapInterval 0 c).width ≤ (bc.gapInterval k c).width := by
        unfold Interval.Bounds.width
        exact Arithmetic.add_le_add_direct hg.2 (Arithmetic.neg_le_neg_direct hg.1)
      have hsub : (bc.gapInterval k c).width ≤
          bc.sample k c.succ - bc.sample k (bc.perm c.succ) := by
        unfold Interval.Bounds.width gapInterval
        exact Arithmetic.add_le_add_direct (bc.laws.sample_mem k c.succ).1 (Arithmetic.neg_le_neg_direct h2)
      exact hw.trans hsub
    have herr : P.eval (bc.sample k c.succ) - bc.sample k (bc.perm c.succ) ≤ bc.err k :=
      (sub_le_absDiff _ _).trans (bc.laws.sample_step k c.succ)
    have hstep := Arithmetic.add_le_add_direct (Arithmetic.neg_le_neg_direct herr) hdiff_ge
    have hpos : 0 ≤ bc.sample k c.succ - P.eval (bc.sample k c.succ) := by
      have h0 : 0 ≤ -bc.err k + (bc.gapInterval 0 c).width := by
        have h := Arithmetic.sub_nonneg_direct hkErr.le
        have heq : (bc.gapInterval 0 c).width - bc.err k = -bc.err k + (bc.gapInterval 0 c).width := by ring1
        rw [heq] at h; exact h
      have hr : -(P.eval (bc.sample k c.succ) - bc.sample k (bc.perm c.succ)) +
          (bc.sample k c.succ - bc.sample k (bc.perm c.succ)) =
          bc.sample k c.succ - P.eval (bc.sample k c.succ) := by ring1
      rw [hr] at hstep
      exact h0.trans hstep
    have hadd := Arithmetic.add_le_add_right_direct hpos (P.eval (bc.sample k c.succ))
    have hr : bc.sample k c.succ - P.eval (bc.sample k c.succ) + P.eval (bc.sample k c.succ) =
        bc.sample k c.succ := by ring1
    rw [zero_add, hr] at hadd; exact hadd
  exact
    { nPos := by decide
      bracket := I
      signChange := .down
        (by
          rw [eval_returnPoly, eval_iterPoly]
          exact Arithmetic.sub_nonneg_direct hPcGe)
        (by
          rw [eval_returnPoly, eval_iterPoly]
          have h := Arithmetic.add_le_add_right_direct hPc1Le (-bc.sample k c.succ)
          have hl : P.eval (bc.sample k c.succ) + -bc.sample k c.succ =
              P.eval (bc.sample k c.succ) - bc.sample k c.succ := by ring1
          have hr : bc.sample k c.succ + -bc.sample k c.succ = 0 := by ring1
          rw [hl, hr] at h; exact h)
      minimalPeriod := fun _ hd hlt => (Nat.not_lt_of_ge hd hlt).elim }

/-! ### Builders for `RatBracketCycle`: exact cycles, sign-change divisors, and square halving -/

/-- Build a `RatBracketCycle P m` from an exact rational minimal `m`-cycle `RatCycleInput P m`. -/
def ofExact {P : CoordinatePolynomial} {m : Nat} (inp : RatCycleInput P m) :
    RatBracketCycle P m := by
  let ⟨inv, hMono, hInvInj, hInvSurj⟩ := sortDistinct inp.points inp.distinct
  have hmEq : (m - 1) + 1 = m := by have := inp.twoLe; omega0
  let invF : Fin ((m - 1) + 1) → Fin m := fun r => inv ⟨r.val, by omega0⟩
  let rankSub : (i : Fin m) → { r : Fin ((m - 1) + 1) // decide (invF r = i) = true } := fun i =>
    let hEx : anyFin ((m - 1) + 1) (fun r => decide (invF r = i)) = true := by
      obtain ⟨r, hr⟩ := hInvSurj i
      exact anyFin_of_true ⟨r.val, by omega0⟩ (decide_eq_true (by dsimp only [invF]; exact hr))
    findFin ((m - 1) + 1) (fun r => decide (invF r = i)) hEx
  let rankOf : Fin m → Fin ((m - 1) + 1) := fun i => (rankSub i).val
  have hInvRank : ∀ i : Fin m, invF (rankOf i) = i := fun i =>
    of_decide_eq_true (rankSub i).property
  have hRankInv : ∀ r : Fin ((m - 1) + 1), rankOf (invF r) = r := fun r => by
    have h1 := hInvRank (invF r)
    have h2 := hInvInj _ _ h1
    exact Fin.ext (congrArg (fun x : Fin m => x.val) h2)
  let nextM : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by have := inp.twoLe; omega0)⟩
  let perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1) := fun r => rankOf (nextM (invF r))
  have hPermIter : ∀ (t : Nat) (r : Fin ((m - 1) + 1)),
      invF (iterateMap perm t r) = iterateMap nextM t (invF r) := by
    intro t
    induction t with
    | zero => intro r; rfl
    | succ t ih =>
        intro r
        change invF (iterateMap perm t (perm r)) = iterateMap nextM t (nextM (invF r))
        rw [ih (perm r)]
        dsimp only [perm]
        rw [hInvRank]
  have hNextIter : ∀ (t : Nat) (i : Fin m),
      (iterateMap nextM t i).val = (i.val + t) % m := by
    intro t
    induction t with
    | zero => intro i; exact (Nat.mod_eq_of_lt i.isLt).symm
    | succ t ih =>
        intro i
        change (iterateMap nextM t (nextM i)).val = (i.val + (t + 1)) % m
        rw [ih (nextM i)]
        change ((i.val + 1) % m + t) % m = (i.val + (t + 1)) % m
        by_cases hlt : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]
          have heq : i.val + 1 + t = i.val + (t + 1) := by omega0
          rw [heq]
        · have hmEq2 : i.val + 1 = m := by have := i.isLt; omega0
          rw [hmEq2, Nat.mod_self, Nat.zero_add]
          have heq : i.val + (t + 1) = m + t := by omega0
          rw [heq, Nat.add_mod_left]
  have hPermTrans : ∀ r1 r2, ∃ t : Nat, iterateMap perm t r1 = r2 := fun r1 r2 => by
    let i1 := invF r1
    let i2 := invF r2
    let t := (i2.val + m - i1.val) % m
    refine ⟨t, ?_⟩
    have h1 := hPermIter t r1
    rw [← hRankInv (iterateMap perm t r1), h1]
    have hEq : iterateMap nextM t i1 = i2 := by
      apply Fin.ext
      rw [hNextIter t i1]
      dsimp only [t]
      by_cases hle : i1.val ≤ i2.val
      · have hd : i2.val + m - i1.val = (i2.val - i1.val) + m := by omega0
        have hlt : i2.val - i1.val < m := by have := i2.isLt; omega0
        rw [hd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have hs : i1.val + (i2.val - i1.val) = i2.val := by omega0
        rw [hs, Nat.mod_eq_of_lt i2.isLt]
      · have hlt : i2.val + m - i1.val < m := by omega0
        rw [Nat.mod_eq_of_lt hlt]
        have hs : i1.val + (i2.val + m - i1.val) = i2.val + m := by omega0
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
    rw [hEq]
    exact hRankInv r2
  have hEvalIter : ∀ (d : Nat) (r : Fin ((m - 1) + 1)),
      (iterPoly P d).eval (inp.points (invF r)) = inp.points (invF (iterateMap perm d r)) := by
    intro d
    induction d with
    | zero => intro r; rw [eval_iterPoly]; rfl
    | succ d ih =>
        intro r
        have h1 : d + 1 = d + 1 := rfl
        rw [eval_iterPoly_add P d 1 (inp.points (invF r)), eval_iterPoly P 1]
        change (iterPoly P d).eval (P.eval (inp.points (invF r))) = _
        rw [inp.step (invF r)]
        have hstep : nextM (invF r) = invF (perm r) := (hInvRank (nextM (invF r))).symm
        change (iterPoly P d).eval (inp.points (nextM (invF r))) = _
        rw [hstep, ih (perm r)]
        rfl
  let pts : Fin ((m - 1) + 1) → Rational := fun r => inp.points (invF r)
  have hNonFixed : (d : Nat) → 0 < d → d < m →
      { eta : Rational // 0 < eta ∧
          ∀ (i : Fin ((m - 1) + 1)) (x : Rational),
            (⟨pts i, pts i, le_rfl⟩ : Interval.Bounds).Contains x →
              eta ≤ absDiff ((iterPoly P d).eval x) x } := fun d hdPos hdLt => by
    -- Compute exact minimum of `absDiff (P^[d](pts r)) (pts r)` over all `r : Fin m`.
    have hNe : ∀ r : Fin ((m - 1) + 1), (iterPoly P d).eval (pts r) ≠ pts r := fun r heq => by
      rw [hEvalIter d r] at heq
      have hInjI := inp.distinct _ _ heq
      have hNext := hPermIter d r
      rw [hInjI] at hNext
      have hV := congrArg Fin.val hNext
      rw [hNextIter d (invF r)] at hV
      have hiLt := (invF r).isLt
      by_cases hsum : (invF r).val + d < m
      · rw [Nat.mod_eq_of_lt hsum] at hV; omega0
      · have hsub : (invF r).val + d = m + ((invF r).val + d - m) := by omega0
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega0)] at hV
        omega0
    let rec minDiff : (k : Nat) → (hk : k < (m - 1) + 1) →
        { eta : Rational // 0 < eta ∧ ∀ (j : Fin ((m - 1) + 1)), j.val ≤ k →
            eta ≤ absDiff ((iterPoly P d).eval (pts j)) (pts j) }
      | 0, hk =>
          ⟨absDiff ((iterPoly P d).eval (pts ⟨0, hk⟩)) (pts ⟨0, hk⟩),
           absDiff_pos_of_ne (hNe ⟨0, hk⟩),
           fun j hj => by
             have hj0 : j = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hj)
             rw [hj0]⟩
      | k + 1, hk =>
          let prev := minDiff k (by omega0)
          let cur := absDiff ((iterPoly P d).eval (pts ⟨k + 1, hk⟩)) (pts ⟨k + 1, hk⟩)
          have hcurPos : 0 < cur := absDiff_pos_of_ne (hNe ⟨k + 1, hk⟩)
          ⟨min prev.1 cur, Basic.lt_min prev.2.1 hcurPos, fun j hj => by
            by_cases heq : j.val = k + 1
            · have hjE : j = ⟨k + 1, hk⟩ := Fin.ext heq
              rw [hjE]; exact Basic.min_le_right _ _
            · exact (Basic.min_le_left _ _).trans (prev.2.2 j (by omega0))⟩
    let res := minDiff (m - 1) (Nat.lt_succ_self (m - 1))
    refine ⟨res.1, res.2.1, fun i x hx => ?_⟩
    have hxi : x = pts i := Basic.le_antisymm x (pts i) hx.2 hx.1
    rw [hxi]
    exact res.2.2 i (by have := i.isLt; omega0)
  exact
    { twoLe := inp.twoLe
      perm := perm
      level := fun _ i => ⟨pts i, pts i, le_rfl⟩
      sample := fun _ i => pts i
      err := fun _ => 0
      laws :=
        { perm_trans := hPermTrans
          strictOrder := fun i => hMono ⟨i.val, by omega0⟩ ⟨i.val + 1, by omega0⟩ (Nat.lt_succ_self i.val)
          monotone := fun _ _ => ⟨le_rfl, le_rfl⟩
          sample_mem := fun _ _ => ⟨le_rfl, le_rfl⟩
          err_nonneg := fun _ => le_rfl
          sample_step := fun _ i => by
            dsimp only [pts, perm]
            rw [inp.step (invF i), hInvRank, absDiff_self] }
      depthFor := fun eps heps => ⟨0, heps, fun i => by
        change pts i - pts i < eps
        have h0 : pts i - pts i = 0 := by ring1
        rw [h0]; exact heps⟩
      nonFixedFloor := hNonFixed }

/-- Bounding hull of `I₀` and its first `k` polynomial iterates under `P`. -/
private def orbitHull (P : CoordinatePolynomial) (I₀ : Interval.Bounds) : Nat → Interval.Bounds
  | 0 => I₀
  | s + 1 =>
      let prev := orbitHull P I₀ s
      let enc := evaluate (iterPoly P (s + 1)) I₀
      ⟨min prev.lower enc.lower, max prev.upper enc.upper,
       (Basic.min_le_left _ _).trans (prev.valid.trans (Basic.le_max_left _ _))⟩

/-- `orbitHull P I₀ k` contains `P^[s](x)` for all `s ≤ k` and `x ∈ I₀`. -/
private theorem orbitHull_contains (P : CoordinatePolynomial) (I₀ : Interval.Bounds)
    (s : Nat) : ∀ (k : Nat), s ≤ k → ∀ x : Rational, I₀.Contains x →
      (orbitHull P I₀ k).Contains ((iterPoly P s).eval x)
  | 0, hsk, x, hx => by
      have hs0 : s = 0 := Nat.le_zero.mp hsk
      subst hs0
      change I₀.Contains ((iterPoly P 0).eval x)
      rw [eval_iterPoly]
      exact hx
  | k + 1, hsk, x, hx => by
      change (⟨min (orbitHull P I₀ k).lower (evaluate (iterPoly P (k + 1)) I₀).lower,
               max (orbitHull P I₀ k).upper (evaluate (iterPoly P (k + 1)) I₀).upper, _⟩ :
               Interval.Bounds).Contains ((iterPoly P s).eval x)
      by_cases heq : s = k + 1
      · subst heq
        have hm := evaluate_contains (iterPoly P (k + 1)) I₀ hx
        exact ⟨(Basic.min_le_right _ _).trans hm.1, hm.2.trans (Basic.le_max_right _ _)⟩
      · have hm := orbitHull_contains P I₀ s k (by omega0) x hx
        exact ⟨(Basic.min_le_left _ _).trans hm.1, hm.2.trans (Basic.le_max_left _ _)⟩

/-- `I₀` refines `orbitHull P I₀ k` for every `k`. -/
private theorem orbitHull_refines (P : CoordinatePolynomial) (I₀ : Interval.Bounds) :
    ∀ k : Nat, I₀.Refines (orbitHull P I₀ k)
  | 0 => ⟨le_rfl, le_rfl⟩
  | k + 1 =>
      let ih := orbitHull_refines P I₀ k
      ⟨(Basic.min_le_left _ _).trans ih.1, ih.2.trans (Basic.le_max_left _ _)⟩

/-- Step-by-step bisection sequence of a `SignChange f I₀`. -/
private def bisSeq {f : CoordinatePolynomial} {I₀ : Interval.Bounds} (sc : SignChange f I₀) :
    Nat → Σ I : Interval.Bounds, SignChange f I
  | 0 => ⟨I₀, sc⟩
  | k + 1 =>
      let step := (bisSeq sc k).2.bisect
      ⟨step.sub, step.signChange⟩

/-- Each step of `bisSeq` refines the previous step and halves its width. -/
private theorem bisSeq_succ {f : CoordinatePolynomial} {I₀ : Interval.Bounds}
    (sc : SignChange f I₀) (k : Nat) :
    (bisSeq sc (k + 1)).1.Refines (bisSeq sc k).1 ∧
    (bisSeq sc (k + 1)).1.width * 2 = (bisSeq sc k).1.width := by
  change (bisSeq sc k).2.bisect.sub.Refines (bisSeq sc k).1 ∧
    (bisSeq sc k).2.bisect.sub.width * 2 = (bisSeq sc k).1.width
  refine ⟨(bisSeq sc k).2.bisect.refines, ?_⟩
  have h1 : (2 : Rational) ^ 1 = 2 := by ring1
  have heq := (bisSeq sc k).2.bisect.widthEq
  rw [h1] at heq
  exact heq

/-- Pure scalar helper: if `a - b = u * v`, then `absDiff a b = absDiff u 0 * absDiff v 0`. -/
private theorem absDiff_eq_mul_of_sub_eq {a b u v : Rational} (h : a - b = u * v) :
    absDiff a b = absDiff u 0 * absDiff v 0 := by
  have hsq : absDiff a b ^ 2 = (absDiff u 0 * absDiff v 0) ^ 2 := by
    have h1 : (absDiff u 0 * absDiff v 0) ^ 2 = absDiff u 0 ^ 2 * absDiff v 0 ^ 2 := by ring1
    rw [h1, absDiff_sq, absDiff_sq, absDiff_sq, h]
    ring1
  have hnn1 := absDiff_nonneg a b
  have hnn2 := Arithmetic.mul_nonneg_direct (absDiff_nonneg u 0) (absDiff_nonneg v 0)
  by_cases hlt1 : absDiff a b < absDiff u 0 * absDiff v 0
  · exfalso
    have hp : 0 < absDiff u 0 * absDiff v 0 := lt_of_le_of_lt hnn1 hlt1
    have ha := Arithmetic.mul_le_mul_of_nonneg_left_direct hlt1.le hnn1
    have hb := Arithmetic.mul_lt_mul_of_pos_right_direct hlt1 hp
    have s1 : absDiff a b ^ 2 = absDiff a b * absDiff a b := by ring1
    have s2 : (absDiff u 0 * absDiff v 0) ^ 2 =
        (absDiff u 0 * absDiff v 0) * (absDiff u 0 * absDiff v 0) := by ring1
    rw [s1, s2] at hsq
    exact lt_irrefl _ (hsq ▸ lt_of_le_of_lt ha hb)
  · by_cases hlt2 : absDiff u 0 * absDiff v 0 < absDiff a b
    · exfalso
      have hp : 0 < absDiff a b := lt_of_le_of_lt hnn2 hlt2
      have ha := Arithmetic.mul_le_mul_of_nonneg_left_direct hlt2.le hnn2
      have hb := Arithmetic.mul_lt_mul_of_pos_right_direct hlt2 hp
      have s1 : absDiff a b ^ 2 = absDiff a b * absDiff a b := by ring1
      have s2 : (absDiff u 0 * absDiff v 0) ^ 2 =
          (absDiff u 0 * absDiff v 0) * (absDiff u 0 * absDiff v 0) := by ring1
      rw [s1, s2] at hsq
      exact lt_irrefl _ (hsq.symm ▸ lt_of_le_of_lt ha hb)
    · exact Basic.le_antisymm _ _ (le_of_not_gt hlt2) (le_of_not_gt hlt1)

/-- Pure scalar helper: `mu ≤ e1 + (e2 + (d + e3))` and `e1 + e2 + e3 ≤ 3*mu/4` implies `mu/4 ≤ d`. -/
private theorem quarter_floor_of_errors {mu e1 e2 e3 d : Rational}
    (hchain : mu ≤ e1 + (e2 + (d + e3)))
    (herr : e1 + (e2 + e3) ≤ 3 * mu / 4) :
    mu / 4 ≤ d := by
  have hrearr : e1 + (e2 + (d + e3)) = (e1 + (e2 + e3)) + d := by ring1
  rw [hrearr] at hchain
  have htot : mu ≤ 3 * mu / 4 + d :=
    hchain.trans (Arithmetic.add_le_add_direct herr (le_refl d))
  have hsub := Arithmetic.add_le_add_right_direct htot (-(3 * mu / 4))
  have hl : mu + -(3 * mu / 4) = mu / 4 := by
    simp only [ExplicitField.div_eq_mul_inv]
    have h4 : (1 : Rational) + -(3 * (4 : Rational)⁻¹) = (4 : Rational)⁻¹ := by decide
    calc
      mu + -(3 * mu * (4 : Rational)⁻¹) = mu * (1 + -(3 * (4 : Rational)⁻¹)) := by ring1
      _ = mu * (4 : Rational)⁻¹ := by rw [h4]
  have hr : 3 * mu / 4 + d + -(3 * mu / 4) = d := by ring1
  rw [hl, hr] at hsub
  exact hsub

/-- Pure scalar helper for the error-sum bound in `ofSignChangeDivisor`. -/
private theorem divisor_error_sum_bound {C M w mu : Rational}
    (hC1 : 1 ≤ C) (hM1 : 1 ≤ M) (hw : 0 ≤ w) (hmu : 0 < mu)
    (hwBound : w * (8 * C * M * (M + 1)) < mu) :
    M * (C * M * w) + (M * (M * w) + M * w) ≤ 3 * mu / 4 := by
  have hCpos : 0 < C := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hC1
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hle_d : M * (C * M * w) + (M * (M * w) + M * w) ≤ (w * (8 * C * M * (M + 1))) / 4 := by
    apply (Field.le_div_iff_pos (by decide : (0 : Rational) < 4)).mpr
    have hCM : M ≤ C * M := by
      have h := Arithmetic.mul_le_mul_of_nonneg_right_direct hC1 hMpos.le
      have hl : 1 * M = M := by ring1
      rw [hl] at h; exact h
    have hCMM : M * M ≤ C * M * M := Arithmetic.mul_le_mul_of_nonneg_right_direct hCM hMpos.le
    have hsum1 : C * M * M + M * M ≤ 2 * C * M * M := by
      have h := Arithmetic.add_le_add_direct (le_refl (C * M * M)) hCMM
      have hr : C * M * M + C * M * M = 2 * C * M * M := by ring1
      rw [hr] at h; exact h
    have hMle2CM : M ≤ 2 * C * M := by
      have h1 : C * M ≤ 2 * C * M := by
        have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 2)
          (Arithmetic.mul_pos_direct hCpos hMpos).le
        have hl : 1 * (C * M) = C * M := by ring1
        have hr : 2 * (C * M) = 2 * C * M := by ring1
        rw [hl, hr] at h; exact h
      exact hCM.trans h1
    have htot := Arithmetic.add_le_add_direct hsum1 hMle2CM
    have h4 := Arithmetic.mul_le_mul_of_nonneg_left_direct htot (by decide : (0 : Rational) ≤ 4)
    have hr : 4 * (2 * C * M * M + 2 * C * M) = 8 * C * M * (M + 1) := by ring1
    rw [hr] at h4
    have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct h4 hw
    have hl : 4 * (C * M * M + M * M + M) * w =
        (M * (C * M * w) + (M * (M * w) + M * w)) * 4 := by ring1
    have hr2 : 8 * C * M * (M + 1) * w = w * (8 * C * M * (M + 1)) := by ring1
    rw [hl, hr2] at hm; exact hm
  have h4pos : (0 : Rational) < 4 := by decide
  have h4inv : (0 : Rational) ≤ (4 : Rational)⁻¹ := (Field.inv_pos_direct h4pos).le
  have hq : (w * (8 * C * M * (M + 1))) / 4 ≤ mu / 4 := by
    simp only [ExplicitField.div_eq_mul_inv]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct hwBound.le h4inv
  have h13 : mu / 4 ≤ 3 * mu / 4 := by
    simp only [ExplicitField.div_eq_mul_inv]
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 3) hmu.le
    have hl : 1 * mu = mu := by ring1
    rw [hl] at h
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct h h4inv
  exact (hle_d.trans hq).trans h13

/-- Pure scalar helper: width of `[c - r, c + r]` is `2 * r`. -/
private theorem symInterval_width (c r : Rational) (hr : 0 ≤ r) :
    (⟨c - r, c + r, (sub_nonneg_le hr).trans (le_add_nonneg hr)⟩ : Interval.Bounds).width = 2 * r := by
  unfold Interval.Bounds.width; ring1

/-- Pure scalar helper: `x ∈ [c - r, c + r]` implies `absDiff x c ≤ r`. -/
private theorem absDiff_le_of_symInterval {x c r : Rational}
    (hlo : c - r ≤ x) (hhi : x ≤ c + r) : absDiff x c ≤ r := by
  apply absDiff_le_of_bounds
  · have h := Arithmetic.add_le_add_right_direct hhi (-c)
    have hl : x + -c = x - c := by ring1
    have hr : c + r + -c = r := by ring1
    rw [hl, hr] at h; exact h
  · have h := Arithmetic.add_le_add_direct (le_refl c) (Arithmetic.neg_le_neg_direct hlo)
    have hl : c + -x = c - x := by ring1
    have hr : c + -(c - r) = r := by ring1
    rw [hl, hr] at h; exact h

/-- Construct a `RatBracketCycle P m` (`m ≥ 2`) from ANY polynomial factor `f` dividing
`returnPoly P m` (`returnPoly P m = f * cofac`), a `SignChange f I₀`, and explicit
positive lower-period floors `η_d > 0` on `I₀` for all `0 < d < m`. -/
def ofSignChangeDivisor {P : CoordinatePolynomial} {m : Nat} (hm : 2 ≤ m)
    {f cofac : CoordinatePolynomial} {I₀ : Interval.Bounds}
    (hdiv : ∀ x : Rational, (returnPoly P m).eval x = f.eval x * cofac.eval x)
    (sc : SignChange f I₀)
    (floors : (d : Nat) → 0 < d → d < m →
      { eta : Rational // 0 < eta ∧
          ∀ x : Rational, I₀.Contains x → eta ≤ absDiff ((iterPoly P d).eval x) x }) :
    RatBracketCycle P m := by
  -- 1. Uniform upper bound `C ≥ 1` on `|cofac(x)|` over `I₀` and linear Lipschitz `M ≥ 1` for `P^[0..m]` on `I₀`.
  let encC := evaluate cofac I₀
  let C : Rational := max (absDiff encC.lower 0) (absDiff encC.upper 0) + 1
  have hC1 : 1 ≤ C := by
    have hnn : 0 ≤ max (absDiff encC.lower 0) (absDiff encC.upper 0) :=
      (absDiff_nonneg _ _).trans (Basic.le_max_left _ _)
    have h := Arithmetic.add_le_add_right_direct hnn (1 : Rational)
    simpa only [zero_add] using h
  have hCbound : ∀ x : Rational, I₀.Contains x → absDiff (cofac.eval x) 0 ≤ C := fun x hx => by
    have hmem := evaluate_contains cofac I₀ hx
    have hle : absDiff (cofac.eval x) 0 ≤ max (absDiff encC.lower 0) (absDiff encC.upper 0) := by
      apply absDiff_le_of_bounds
      · have h1 : cofac.eval x - 0 ≤ encC.upper - 0 := by
          have h := Arithmetic.add_le_add_right_direct hmem.2 (-0)
          simpa only [sub_eq_add_neg] using h
        exact h1.trans ((sub_le_absDiff _ _).trans (Basic.le_max_right _ _))
      · have h1 : 0 - cofac.eval x ≤ 0 - encC.lower := by
          have h := Arithmetic.add_le_add_direct (le_refl (0 : Rational)) (Arithmetic.neg_le_neg_direct hmem.1)
          simpa only [sub_eq_add_neg] using h
        exact h1.trans ((sub_le_absDiff_rev _ _).trans (Basic.le_max_left _ _))
    exact (le_add_nonneg (by decide : (0 : Rational) ≤ 1)).trans' hle
  let B0 := orbitHull P I₀ m
  let B : Interval.Bounds := ⟨B0.lower - 1, B0.upper + 1,
    ((sub_nonneg_le (by decide : (0 : Rational) ≤ 1)).trans B0.valid).trans
      (le_add_nonneg (by decide : (0 : Rational) ≤ 1))⟩
  have hI0_ref_B : I₀.Refines B := by
    have h0 : I₀.Refines B0 := orbitHull_refines P I₀ m
    exact ⟨(sub_nonneg_le (by decide : (0 : Rational) ≤ 1)).trans h0.1,
           h0.2.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))⟩
  let M : Rational := max (maxIterLipschitz P B m) (linearLipschitz f I₀) + 1
  have hM1 : 1 ≤ M :=
    ((one_le_maxIterLipschitz P B m).trans (Basic.le_max_left _ _)).trans
      (le_add_nonneg (by decide : (0 : Rational) ≤ 1))
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hM_iter : ∀ (s : Nat), s ≤ m → ∀ {x y : Rational}, B.Contains x → B.Contains y →
      absDiff ((iterPoly P s).eval x) ((iterPoly P s).eval y) ≤ M * absDiff x y :=
    fun s hs {x y} hx hy => by
      have h1 := iter_absDiff_le_max P B m s hs hx hy
      have hle : maxIterLipschitz P B m ≤ M :=
        (Basic.le_max_left _ _).trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))
      exact h1.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hle (absDiff_nonneg x y))
  have hReturnBound : ∀ {J : Interval.Bounds}, J.Refines I₀ → SignChange f J →
      absDiff ((iterPoly P m).eval J.lower) J.lower ≤ C * M * J.width := fun {J} hRef scJ => by
    have hf0 : absDiff (f.eval J.lower) 0 ≤ absDiff (f.eval J.lower) (f.eval J.upper) := by
      cases scJ with
      | up hl hr =>
          apply (absDiff_le_of_bounds ?_ ?_).trans (sub_le_absDiff_rev _ _)
          · have hsub : f.eval J.lower - 0 ≤ 0 := by
              have heq : f.eval J.lower - 0 = f.eval J.lower := by ring1
              rw [heq]; exact hl
            exact hsub.trans (Arithmetic.sub_nonneg_direct (hl.trans hr))
          · have h := Arithmetic.add_le_add_right_direct hr (-f.eval J.lower)
            have hl2 : 0 + -f.eval J.lower = 0 - f.eval J.lower := by ring1
            have hr2 : f.eval J.upper + -f.eval J.lower = f.eval J.upper - f.eval J.lower := by ring1
            rw [hl2, hr2] at h; exact h
      | down hl hr =>
          apply (absDiff_le_of_bounds ?_ ?_).trans (sub_le_absDiff _ _)
          · have h := Arithmetic.add_le_add_direct (le_refl (f.eval J.lower)) (Arithmetic.neg_le_neg_direct hr)
            have hl2 : f.eval J.lower + -0 = f.eval J.lower - 0 := by ring1
            have hr2 : f.eval J.lower + -f.eval J.upper = f.eval J.lower - f.eval J.upper := by ring1
            rw [hl2, hr2] at h; exact h
          · have h1' : 0 - f.eval J.lower ≤ 0 := by
              have h := Arithmetic.neg_le_neg_direct hl
              have hl2 : -f.eval J.lower = 0 - f.eval J.lower := by ring1
              rw [hl2, neg_zero] at h; exact h
            exact h1'.trans (Arithmetic.sub_nonneg_direct (hr.trans hl))
    have hfLip : absDiff (f.eval J.lower) (f.eval J.upper) ≤ M * J.width := by
      have h1 := absDiff_eval_le f I₀ ⟨hRef.1, J.valid.trans hRef.2⟩ ⟨hRef.1.trans J.valid, hRef.2⟩
      have hw : absDiff J.lower J.upper = J.width := by
        unfold absDiff Interval.Bounds.width; rw [ite_eq_left J.valid]
      rw [hw] at h1
      have hleM : linearLipschitz f I₀ ≤ M :=
        (Basic.le_max_right _ _).trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))
      exact h1.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hleM J.width_nonneg)
    have hfl' : absDiff (f.eval J.lower) 0 ≤ M * J.width := hf0.trans hfLip
    have hcl : absDiff (cofac.eval J.lower) 0 ≤ C := hCbound J.lower ⟨hRef.1, J.valid.trans hRef.2⟩
    have hprod_eq : absDiff ((iterPoly P m).eval J.lower) J.lower =
        absDiff (f.eval J.lower) 0 * absDiff (cofac.eval J.lower) 0 :=
      absDiff_eq_mul_of_sub_eq (by rw [← eval_returnPoly, hdiv])
    rw [hprod_eq]
    have hmul1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hfl' (absDiff_nonneg (cofac.eval J.lower) 0)
    have hmul2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hcl (Arithmetic.mul_nonneg_direct hMpos.le J.width_nonneg)
    have hr : M * J.width * C = C * M * J.width := by ring1
    rw [hr] at hmul2
    exact hmul1.trans hmul2
  -- 2. Minimum lower-period floor `η > 0` on `I₀`, separation floor `μ := η / (2 * M)`, and initial depth `k0`.
  let ⟨eta, hetaPos, hetaMin⟩ := minFloorBelow m hm (fun d hd1 hd2 => ⟨(floors d hd1 hd2).1, (floors d hd1 hd2).2.1⟩)
  let mu : Rational := eta / (2 * M)
  have h2Mpos : 0 < 2 * M := Arithmetic.mul_pos_direct (by decide) hMpos
  have hmuPos : 0 < mu := Field.div_pos_direct hetaPos h2Mpos
  -- Choose `k0` so that `C * M * M * w0 < mu / 8`, `M * w0 < min 1 (mu / (8 * (M + 1)))`, and `C * M * w0 < eta / 2`.
  let denomK0 : Rational := 8 * C * M * (M + 1)
  have hCpos : 0 < C := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hC1
  have hM1pos : 0 < M + 1 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
    (hM1.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1)))
  have hdenomK0Pos : 0 < denomK0 :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide) hCpos) hMpos) hM1pos
  let targetW0 : Rational := min (mu / denomK0) (1 / (2 * M))
  have htargetW0Pos : 0 < targetW0 :=
    Basic.lt_min (Field.div_pos_direct hmuPos hdenomK0Pos) (Field.div_pos_direct (by decide) h2Mpos)
  let ⟨k0, hk0⟩ := bisectionDepth I₀.width targetW0 htargetW0Pos
  let ref0 := sc.refineSteps k0
  let J0 := ref0.sub
  have hJ0_w : J0.width < targetW0 := by
    have h2pos : (0 : Rational) < (2 : Rational) ^ k0 := Arithmetic.pow_pos_direct (by decide) k0
    have h1 : J0.width * (2 : Rational) ^ k0 < targetW0 * (2 : Rational) ^ k0 := by
      rw [ref0.widthEq]; exact hk0
    by_cases hge : targetW0 ≤ J0.width
    · exfalso
      exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hge h2pos.le) h1)
    · exact lt_of_not_ge hge
  -- Prove pairwise separation `mu ≤ absDiff (P^[s](J0.lower)) (P^[t](J0.lower))` for `0 ≤ s < t < m`!
  have hCMinv : C * M * J0.width < eta / 2 := by
    have hlt1 : J0.width < mu / denomK0 := lt_of_lt_of_le hJ0_w (Basic.min_le_left _ _)
    have hmul := (Field.lt_div_iff_pos hdenomK0Pos).mp hlt1
    have hle1 : C * M * J0.width ≤ J0.width * denomK0 := by
      have hfac : C * M ≤ denomK0 := by
        dsimp only [denomK0]
        have h8 : (1 : Rational) ≤ 8 * (M + 1) := by
          have h1 : (1 : Rational) ≤ 8 := by decide
          have h2 : (1 : Rational) ≤ M + 1 :=
            hM1.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))
          have hm12 := Arithmetic.mul_le_mul_of_nonneg_left_direct h2 (by decide : (0 : Rational) ≤ 8)
          have hr : (8 : Rational) * 1 = 8 := by ring1
          rw [hr] at hm12; exact h1.trans hm12
        have hcm := Arithmetic.mul_pos_direct hCpos hMpos
        have hm := Arithmetic.mul_le_mul_of_nonneg_left_direct h8 hcm.le
        have hl : C * M * 1 = C * M := by ring1
        have hr : C * M * (8 * (M + 1)) = 8 * C * M * (M + 1) := by ring1
        rw [hl, hr] at hm; exact hm
      have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct hfac J0.width_nonneg
      have hr : denomK0 * J0.width = J0.width * denomK0 := by ring1
      rw [hr] at hm; exact hm
    have hmuLe : mu ≤ eta / 2 := by
      dsimp only [mu]
      have h2le : (2 : Rational) ≤ 2 * M := by
        have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hM1 (by decide : (0 : Rational) ≤ 2)
        have hl : (2 : Rational) * 1 = 2 := by ring1
        rw [hl] at h; exact h
      exact Field.div_le_div_of_nonneg_left_direct hetaPos.le (by decide) h2le
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hmul hmuLe)
  have hSep0 : ∀ (s t : Nat), s < t → t < m →
      mu ≤ absDiff ((iterPoly P s).eval J0.lower) ((iterPoly P t).eval J0.lower) := fun s t hst htm => by
    let d := m - (t - s)
    have hd1 : 0 < d := by omega0
    have hd2 : d < m := by omega0
    have hJ0_in : I₀.Contains J0.lower := ⟨ref0.refines.1, J0.valid.trans ref0.refines.2⟩
    have hfloor : eta ≤ absDiff ((iterPoly P d).eval J0.lower) J0.lower :=
      (hetaMin d hd1 hd2).trans ((floors d hd1 hd2).2.2 J0.lower hJ0_in)
    have htri := absDiff_triangle ((iterPoly P d).eval J0.lower) ((iterPoly P m).eval J0.lower) J0.lower
    have hret : absDiff ((iterPoly P m).eval J0.lower) J0.lower ≤ C * M * J0.width :=
      hReturnBound ref0.refines ref0.signChange
    have hmid : absDiff ((iterPoly P d).eval J0.lower) ((iterPoly P m).eval J0.lower) ≤
        M * absDiff ((iterPoly P s).eval J0.lower) ((iterPoly P t).eval J0.lower) := by
      have hdEq : d = (m - t) + s := by omega0
      have hmEq : m = (m - t) + t := by omega0
      have he1 : (iterPoly P d).eval J0.lower = (iterPoly P (m - t)).eval ((iterPoly P s).eval J0.lower) := by
        rw [hdEq, eval_iterPoly_add P (m - t) s J0.lower]
      have he2 : (iterPoly P m).eval J0.lower = (iterPoly P (m - t)).eval ((iterPoly P t).eval J0.lower) :=
        calc
          (iterPoly P m).eval J0.lower
              = (iterPoly P ((m - t) + t)).eval J0.lower :=
                  congrArg (fun k => (iterPoly P k).eval J0.lower) hmEq
          _ = (iterPoly P (m - t)).eval ((iterPoly P t).eval J0.lower) :=
                eval_iterPoly_add P (m - t) t J0.lower
      rw [he1, he2]
      have hBs : B.Contains ((iterPoly P s).eval J0.lower) := by
        have h0 := orbitHull_contains P I₀ s m (by omega0) J0.lower hJ0_in
        exact ⟨(sub_nonneg_le (by decide : (0 : Rational) ≤ 1)).trans h0.1,
               h0.2.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))⟩
      have hBt : B.Contains ((iterPoly P t).eval J0.lower) := by
        have h0 := orbitHull_contains P I₀ t m (by omega0) J0.lower hJ0_in
        exact ⟨(sub_nonneg_le (by decide : (0 : Rational) ≤ 1)).trans h0.1,
               h0.2.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))⟩
      exact hM_iter (m - t) (by omega0) hBs hBt
    have hsum : eta ≤ M * absDiff ((iterPoly P s).eval J0.lower) ((iterPoly P t).eval J0.lower) + C * M * J0.width :=
      hfloor.trans (htri.trans (Arithmetic.add_le_add_direct hmid hret))
    have hhalf : eta / 2 ≤ M * absDiff ((iterPoly P s).eval J0.lower) ((iterPoly P t).eval J0.lower) := by
      have h1 := Arithmetic.add_le_add_direct hsum (Arithmetic.neg_le_neg_direct hCMinv.le)
      have hl : eta + -(eta / 2) = eta / 2 := by
        simp only [ExplicitField.div_eq_mul_inv]
        have h2 : (1 : Rational) + -(2 : Rational)⁻¹ = (2 : Rational)⁻¹ := by decide
        calc
          eta + -(eta * (2 : Rational)⁻¹) = eta * (1 + -(2 : Rational)⁻¹) := by ring1
          _ = eta * (2 : Rational)⁻¹ := by rw [h2]
      have hr : M * absDiff ((iterPoly P s).eval J0.lower) ((iterPoly P t).eval J0.lower) +
          C * M * J0.width + -(C * M * J0.width) =
          M * absDiff ((iterPoly P s).eval J0.lower) ((iterPoly P t).eval J0.lower) := by ring1
      rw [hl, hr] at h1; exact h1
    apply (Field.div_le_iff_pos h2Mpos).mpr
    have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hhalf (by decide : (0 : Rational) ≤ 2)
    have hl : 2 * (eta / 2) = eta := by
      rw [Fraction.Field.mul_comm]
      exact Fraction.Field.div_mul_cancel_of_ne eta 2 (by decide)
    have hr : 2 * (M * absDiff ((iterPoly P s).eval J0.lower) ((iterPoly P t).eval J0.lower)) =
        absDiff ((iterPoly P s).eval J0.lower) ((iterPoly P t).eval J0.lower) * (2 * M) := by ring1
    rw [hl, hr] at hmul; exact hmul
  -- 3. Sort the `m` distinct base points `y0 s := P^[s](J0.lower)`.
  let y0 : Fin m → Rational := fun s => (iterPoly P s.val).eval J0.lower
  have hy0Inj : ∀ i j : Fin m, y0 i = y0 j → i = j := fun i j hEq => by
    by_cases hlt : i.val < j.val
    · exfalso
      have hs := hSep0 i.val j.val hlt j.isLt
      rw [show (iterPoly P i.val).eval J0.lower = y0 i from rfl,
          show (iterPoly P j.val).eval J0.lower = y0 j from rfl, hEq, absDiff_self] at hs
      exact lt_irrefl 0 (lt_of_lt_of_le hmuPos hs)
    · by_cases hgt : j.val < i.val
      · exfalso
        have hs := hSep0 j.val i.val hgt i.isLt
        rw [show (iterPoly P j.val).eval J0.lower = y0 j from rfl,
            show (iterPoly P i.val).eval J0.lower = y0 i from rfl, hEq, absDiff_self] at hs
        exact lt_irrefl 0 (lt_of_lt_of_le hmuPos hs)
      · exact Fin.ext (by omega0)
  let ⟨inv, hMono, hInvInj, hInvSurj⟩ := sortDistinct y0 hy0Inj
  have hmEq : (m - 1) + 1 = m := by omega0
  let invF : Fin ((m - 1) + 1) → Fin m := fun r => inv ⟨r.val, by omega0⟩
  let rankSub : (i : Fin m) → { r : Fin ((m - 1) + 1) // decide (invF r = i) = true } := fun i =>
    let hEx : anyFin ((m - 1) + 1) (fun r => decide (invF r = i)) = true := by
      obtain ⟨r, hr⟩ := hInvSurj i
      exact anyFin_of_true ⟨r.val, by omega0⟩ (decide_eq_true (by dsimp only [invF]; exact hr))
    findFin ((m - 1) + 1) (fun r => decide (invF r = i)) hEx
  let rankOf : Fin m → Fin ((m - 1) + 1) := fun i => (rankSub i).val
  have hInvRank : ∀ i : Fin m, invF (rankOf i) = i := fun i =>
    of_decide_eq_true (rankSub i).property
  have hRankInv : ∀ r : Fin ((m - 1) + 1), rankOf (invF r) = r := fun r =>
    Fin.ext (congrArg (fun x : Fin m => x.val) (hInvInj _ _ (hInvRank (invF r))))
  let nextM : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega0)⟩
  let perm : Fin ((m - 1) + 1) → Fin ((m - 1) + 1) := fun r => rankOf (nextM (invF r))
  -- Prove `perm` is injective & transitive (same short proof as `ofExact`).
  have hNextIter : ∀ (t : Nat) (i : Fin m), (iterateMap nextM t i).val = (i.val + t) % m := by
    intro t
    induction t with
    | zero => intro i; exact (Nat.mod_eq_of_lt i.isLt).symm
    | succ t ih =>
        intro i
        change (iterateMap nextM t (nextM i)).val = (i.val + (t + 1)) % m
        rw [ih (nextM i)]
        change ((i.val + 1) % m + t) % m = (i.val + (t + 1)) % m
        by_cases hlt : i.val + 1 < m
        · rw [Nat.mod_eq_of_lt hlt]
          have heq : i.val + 1 + t = i.val + (t + 1) := by omega0
          rw [heq]
        · have hmEq2 : i.val + 1 = m := by have := i.isLt; omega0
          rw [hmEq2, Nat.mod_self, Nat.zero_add]
          have heq : i.val + (t + 1) = m + t := by omega0
          rw [heq, Nat.add_mod_left]
  have hPermIter : ∀ (t : Nat) (r : Fin ((m - 1) + 1)),
      invF (iterateMap perm t r) = iterateMap nextM t (invF r) := by
    intro t
    induction t with
    | zero => intro r; rfl
    | succ t ih =>
        intro r
        change invF (iterateMap perm t (perm r)) = iterateMap nextM t (nextM (invF r))
        rw [ih (perm r)]; dsimp only [perm]; rw [hInvRank]
  have hPermTrans : ∀ r1 r2, ∃ t : Nat, iterateMap perm t r1 = r2 := fun r1 r2 => by
    let i1 := invF r1; let i2 := invF r2; let t := (i2.val + m - i1.val) % m
    refine ⟨t, ?_⟩
    rw [← hRankInv (iterateMap perm t r1), hPermIter t r1]
    have hEq : iterateMap nextM t i1 = i2 := by
      apply Fin.ext; rw [hNextIter t i1]; dsimp only [t]
      by_cases hle : i1.val ≤ i2.val
      · have hd : i2.val + m - i1.val = (i2.val - i1.val) + m := by omega0
        have hlt : i2.val - i1.val < m := by have := i2.isLt; omega0
        rw [hd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have hs : i1.val + (i2.val - i1.val) = i2.val := by omega0
        rw [hs, Nat.mod_eq_of_lt i2.isLt]
      · have hlt : i2.val + m - i1.val < m := by omega0
        rw [Nat.mod_eq_of_lt hlt]
        have hs : i1.val + (i2.val + m - i1.val) = i2.val + m := by omega0
        rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt i2.isLt]
    rw [hEq]; exact hRankInv r2
  -- 4. Iteratively bisect `ref0.signChange` via top-level `bisSeq`.
  let J : Nat → Interval.Bounds := fun k => (bisSeq ref0.signChange k).1
  have hJ_succ : ∀ k : Nat, (J (k + 1)).Refines (J k) ∧ (J (k + 1)).width * 2 = (J k).width :=
    fun k => bisSeq_succ ref0.signChange k
  have hJ_ref0 : ∀ k : Nat, (J k).Refines J0 := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ k ih =>
        have hs := (hJ_succ k).1
        exact ⟨ih.1.trans hs.1, hs.2.trans ih.2⟩
  have hJ_width : ∀ k : Nat, (J k).width * (2 : Rational) ^ k = J0.width := by
    intro k
    induction k with
    | zero =>
        change J0.width * 1 = J0.width; ring1
    | succ k ih =>
        have hpow : (2 : Rational) ^ (k + 1) = 2 * (2 : Rational) ^ k := by ring1
        calc
          (J (k + 1)).width * (2 : Rational) ^ (k + 1)
              = ((J (k + 1)).width * 2) * (2 : Rational) ^ k := by rw [hpow]; ring1
          _ = (J k).width * (2 : Rational) ^ k := by rw [(hJ_succ k).2]
          _ = J0.width := ih
  let sample : Nat → Fin ((m - 1) + 1) → Rational :=
    fun k r => (iterPoly P (invF r).val).eval (J k).lower
  let level : Nat → Fin ((m - 1) + 1) → Interval.Bounds := fun k r =>
    ⟨sample k r - M * (J k).width, sample k r + M * (J k).width, by
      have hnn : 0 ≤ M * (J k).width := Arithmetic.mul_nonneg_direct hMpos.le (J k).width_nonneg
      exact (sub_nonneg_le hnn).trans (le_add_nonneg hnn)⟩
  have hlevel_width : ∀ k r, (level k r).width = 2 * M * (J k).width := fun k r => by
    have hnn : 0 ≤ M * (J k).width := Arithmetic.mul_nonneg_direct hMpos.le (J k).width_nonneg
    have hw := symInterval_width (sample k r) (M * (J k).width) hnn
    have hr : 2 * (M * (J k).width) = 2 * M * (J k).width := by ring1
    rw [hr] at hw; exact hw
  have hJ_in_B : ∀ k, B.Contains (J k).lower := fun k => by
    have hr := hJ_ref0 k
    have hi : I₀.Contains (J k).lower :=
      ⟨ref0.refines.1.trans hr.1, ((J k).valid.trans hr.2).trans ref0.refines.2⟩
    exact ⟨hI0_ref_B.1.trans hi.1, hi.2.trans hI0_ref_B.2⟩
  have hMonotone : ∀ (k : Nat) (r : Fin ((m - 1) + 1)), (level (k + 1) r).Refines (level k r) := fun k r => by
    have hs := hJ_succ k
    have hdiff_x : absDiff (J (k + 1)).lower (J k).lower ≤ (J k).width - (J (k + 1)).width := by
      rw [absDiff_comm]
      unfold absDiff
      rw [ite_eq_left hs.1.1]
      have h1 : (J (k + 1)).lower - (J k).lower =
          ((J (k + 1)).upper - (J k).lower) - (J (k + 1)).width := by
        unfold Interval.Bounds.width; ring1
      rw [h1]
      have h2 : (J (k + 1)).upper - (J k).lower ≤ (J k).width := by
        unfold Interval.Bounds.width
        exact Arithmetic.add_le_add_right_direct hs.1.2 (-(J k).lower)
      exact Arithmetic.add_le_add_right_direct h2 (-(J (k + 1)).width)
    have hstep := hM_iter (invF r).val (by have := (invF r).isLt; omega0) (hJ_in_B (k + 1)) (hJ_in_B k)
    have hdiff_s : absDiff (sample (k + 1) r) (sample k r) ≤
        M * (J k).width - M * (J (k + 1)).width := by
      have hmul := Arithmetic.mul_le_mul_of_nonneg_left_direct hdiff_x hMpos.le
      have hr : M * ((J k).width - (J (k + 1)).width) = M * (J k).width - M * (J (k + 1)).width := by ring1
      rw [hr] at hmul
      exact hstep.trans hmul
    constructor
    · change sample k r - M * (J k).width ≤ sample (k + 1) r - M * (J (k + 1)).width
      have h1 : sample k r - sample (k + 1) r ≤ M * (J k).width - M * (J (k + 1)).width :=
        (sub_le_absDiff_rev _ _).trans hdiff_s
      have h2 := Arithmetic.add_le_add_right_direct h1 (sample (k + 1) r - M * (J k).width)
      have hl : sample k r - sample (k + 1) r + (sample (k + 1) r - M * (J k).width) =
          sample k r - M * (J k).width := by ring1
      have hr : M * (J k).width - M * (J (k + 1)).width + (sample (k + 1) r - M * (J k).width) =
          sample (k + 1) r - M * (J (k + 1)).width := by ring1
      rw [hl, hr] at h2; exact h2
    · change sample (k + 1) r + M * (J (k + 1)).width ≤ sample k r + M * (J k).width
      have h1 : sample (k + 1) r - sample k r ≤ M * (J k).width - M * (J (k + 1)).width :=
        (sub_le_absDiff _ _).trans hdiff_s
      have h2 := Arithmetic.add_le_add_right_direct h1 (sample k r + M * (J (k + 1)).width)
      have hl : sample (k + 1) r - sample k r + (sample k r + M * (J (k + 1)).width) =
          sample (k + 1) r + M * (J (k + 1)).width := by ring1
      have hr : M * (J k).width - M * (J (k + 1)).width + (sample k r + M * (J (k + 1)).width) =
          sample k r + M * (J k).width := by ring1
      rw [hl, hr] at h2; exact h2
  have hMJ0_small : M * J0.width < mu / (8 * (M + 1)) := by
    have hlt1 : J0.width < mu / denomK0 := lt_of_lt_of_le hJ0_w (Basic.min_le_left _ _)
    have hmul := (Field.lt_div_iff_pos hdenomK0Pos).mp hlt1
    have h8M1pos : 0 < 8 * (M + 1) := Arithmetic.mul_pos_direct (by decide) hM1pos
    apply (Field.lt_div_iff_pos h8M1pos).mpr
    have hle : M * J0.width * (8 * (M + 1)) ≤ J0.width * denomK0 := by
      dsimp only [denomK0]
      have h1 := Arithmetic.mul_le_mul_of_nonneg_left_direct hC1
        (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hMpos.le J0.width_nonneg) h8M1pos.le)
      have hl : M * J0.width * (8 * (M + 1)) * 1 = M * J0.width * (8 * (M + 1)) := by ring1
      have hr : M * J0.width * (8 * (M + 1)) * C = J0.width * (8 * C * M * (M + 1)) := by ring1
      rw [hl, hr] at h1; exact h1
    exact lt_of_le_of_lt hle hmul
  have hMJ0_lt_mu4 : 2 * M * J0.width < mu / 2 := by
    have h8M1pos : 0 < 8 * (M + 1) := Arithmetic.mul_pos_direct (by decide) hM1pos
    have hmul := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) hMJ0_small
    have hr : 2 * (mu / (8 * (M + 1))) ≤ mu / 2 := by
      have h2pos : (0 : Rational) < 2 := by decide
      apply (Field.le_div_iff_pos h2pos).mpr
      have heq : 2 * (mu / (8 * (M + 1))) * 2 = (4 * mu) / (8 * (M + 1)) := by
        simp only [ExplicitField.div_eq_mul_inv]; ring1
      rw [heq]
      apply (Field.div_le_iff_pos h8M1pos).mpr
      have h4le : (4 : Rational) ≤ 8 * (M + 1) := by
        have h1 : (1 : Rational) ≤ M + 1 :=
          hM1.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))
        have h8 := Arithmetic.mul_le_mul_of_nonneg_left_direct h1 (by decide : (0 : Rational) ≤ 8)
        have hr8 : (8 : Rational) * 1 = 8 := by ring1
        rw [hr8] at h8
        exact (by decide : (4 : Rational) ≤ 8).trans h8
      have hm := Arithmetic.mul_le_mul_of_nonneg_right_direct h4le hmuPos.le
      have hr2 : 8 * (M + 1) * mu = mu * (8 * (M + 1)) := by ring1
      rw [hr2] at hm; exact hm
    have hl : 2 * (M * J0.width) = 2 * M * J0.width := by ring1
    rw [hl] at hmul
    exact lt_of_lt_of_le hmul hr
  have hStrictOrder : ∀ i : Fin (m - 1), (level 0 i.castSucc).upper < (level 0 i.succ).lower := fun i => by
    change y0 (invF i.castSucc) + M * J0.width < y0 (invF i.succ) - M * J0.width
    have hltY : y0 (invF i.castSucc) < y0 (invF i.succ) :=
      hMono ⟨i.val, by omega0⟩ ⟨i.val + 1, by omega0⟩ (Nat.lt_succ_self i.val)
    have hdiffGe : mu ≤ y0 (invF i.succ) - y0 (invF i.castSucc) := by
      have hne : (invF i.castSucc).val ≠ (invF i.succ).val := fun h => by
        have hEq := hInvInj ⟨i.val, by omega0⟩ ⟨i.val + 1, by omega0⟩ (Fin.ext h)
        have hV : i.val = i.val + 1 := congrArg Fin.val hEq
        omega0
      have hsep : mu ≤ absDiff (y0 (invF i.castSucc)) (y0 (invF i.succ)) := by
        by_cases hOrd : (invF i.castSucc).val < (invF i.succ).val
        · exact hSep0 _ _ hOrd (invF i.succ).isLt
        · rw [absDiff_comm]
          exact hSep0 _ _ (by omega0) (invF i.castSucc).isLt
      unfold absDiff at hsep
      rw [ite_eq_left hltY.le] at hsep
      exact hsep
    have hmu2lt : mu / 2 < mu := Field.half_lt_self hmuPos
    have h2lt : 2 * M * J0.width < y0 (invF i.succ) - y0 (invF i.castSucc) :=
      lt_of_lt_of_le (hMJ0_lt_mu4.trans hmu2lt) hdiffGe
    have hadd := Arithmetic.add_lt_add_right_direct h2lt (y0 (invF i.castSucc) - M * J0.width)
    have hl : 2 * M * J0.width + (y0 (invF i.castSucc) - M * J0.width) =
        y0 (invF i.castSucc) + M * J0.width := by ring1
    have hr : y0 (invF i.succ) - y0 (invF i.castSucc) + (y0 (invF i.castSucc) - M * J0.width) =
        y0 (invF i.succ) - M * J0.width := by ring1
    rw [hl, hr] at hadd
    exact hadd
  have hSampleStep : ∀ (k : Nat) (r : Fin ((m - 1) + 1)),
      absDiff (P.eval (sample k r)) (sample k (perm r)) ≤ C * M * (J k).width := fun k r => by
    dsimp only [sample, perm]
    rw [hInvRank]
    have hstep1 : P.eval ((iterPoly P (invF r).val).eval (J k).lower) =
        (iterPoly P ((invF r).val + 1)).eval (J k).lower := by
      have hcomm : (invF r).val + 1 = 1 + (invF r).val := Nat.add_comm _ 1
      rw [hcomm, eval_iterPoly_add P 1 (invF r).val (J k).lower, eval_iterPoly P 1]
      rfl
    rw [hstep1]
    by_cases hlt : (invF r).val + 1 < m
    · dsimp only [nextM]
      rw [Nat.mod_eq_of_lt hlt, absDiff_self]
      exact Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hCpos.le hMpos.le) (J k).width_nonneg
    · have hmEq2 : (invF r).val + 1 = m := by have := (invF r).isLt; omega0
      dsimp only [nextM]
      rw [hmEq2, Nat.mod_self]
      have h0 : (iterPoly P 0).eval (J k).lower = (J k).lower := by rw [eval_iterPoly]; rfl
      rw [h0]
      have hJk_ref : (J k).Refines I₀ :=
        ⟨ref0.refines.1.trans (hJ_ref0 k).1, (hJ_ref0 k).2.trans ref0.refines.2⟩
      exact hReturnBound hJk_ref (bisSeq ref0.signChange k).2
  have hDepthFor : (eps : Rational) → 0 < eps →
      { k : Nat // C * M * (J k).width < eps ∧ ∀ r : Fin ((m - 1) + 1), (level k r).width < eps } :=
    fun eps heps => by
      let fac : Rational := 2 * C * M + 2
      have hfacPos : 0 < fac := by
        have h1 : 0 < 2 * C * M := Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide) hCpos) hMpos
        have h2 := Arithmetic.add_lt_add_direct h1 (by decide : (0 : Rational) < 2)
        simpa only [zero_add] using h2
      have htargetPos : 0 < eps / fac := Field.div_pos_direct heps hfacPos
      let ⟨k, hk⟩ := bisectionDepth J0.width (eps / fac) htargetPos
      have hJw : (J k).width < eps / fac := by
        have h2pos : (0 : Rational) < (2 : Rational) ^ k := Arithmetic.pow_pos_direct (by decide) k
        have h1 : (J k).width * (2 : Rational) ^ k < (eps / fac) * (2 : Rational) ^ k := by
          rw [hJ_width k]; exact hk
        by_cases hge : eps / fac ≤ (J k).width
        · exfalso
          exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hge h2pos.le) h1)
        · exact lt_of_not_ge hge
      have hmulEps : fac * (J k).width < eps := by
        have h1 := (Field.lt_div_iff_pos hfacPos).mp hJw
        have hr : (J k).width * fac = fac * (J k).width := by ring1
        rw [hr] at h1; exact h1
      refine ⟨k, ?_, ?_⟩
      · have hle : C * M ≤ fac := by
          dsimp only [fac]
          have h1 : C * M ≤ 2 * C * M := by
            have h := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 2)
              (Arithmetic.mul_pos_direct hCpos hMpos).le
            have hl : 1 * (C * M) = C * M := by ring1
            have hr : 2 * (C * M) = 2 * C * M := by ring1
            rw [hl, hr] at h; exact h
          have h2 := Arithmetic.add_le_add_direct h1 (by decide : (0 : Rational) ≤ 2)
          simpa only [add_zero] using h2
        exact lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hle (J k).width_nonneg) hmulEps
      · intro r
        rw [hlevel_width k r]
        have hle : 2 * M ≤ fac := by
          dsimp only [fac]
          have h1 : 2 * M ≤ 2 * C * M := by
            have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hC1 (by decide : (0 : Rational) ≤ 2)
            have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct h hMpos.le
            have hl : 2 * 1 * M = 2 * M := by ring1
            rw [hl] at h2; exact h2
          have h2 := Arithmetic.add_le_add_direct h1 (by decide : (0 : Rational) ≤ 2)
          simpa only [add_zero] using h2
        exact lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hle (J k).width_nonneg) hmulEps
  -- 5. Positive non-fixed floor `mu / 4` on `level 0 r` for all `0 < d < m`.
  have hNonFixed : (d : Nat) → 0 < d → d < m →
      { eta' : Rational // 0 < eta' ∧
          ∀ (r : Fin ((m - 1) + 1)) (x : Rational),
            (level 0 r).Contains x → eta' ≤ absDiff ((iterPoly P d).eval x) x } := fun d hd1 hd2 => by
    have hmu4pos : 0 < mu / 4 := Field.div_pos_direct hmuPos (by decide)
    refine ⟨mu / 4, hmu4pos, fun r x hx => ?_⟩
    have hMJ0_lt_half : M * J0.width < 1 / 2 := by
      have hlt2 : J0.width < 1 / (2 * M) := lt_of_lt_of_le hJ0_w (Basic.min_le_right _ _)
      have h1 := (Field.lt_div_iff_pos h2Mpos).mp hlt2
      apply (Field.lt_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
      have hl : M * J0.width * 2 = J0.width * (2 * M) := by ring1
      rw [hl]; exact h1
    have hJ0_in : I₀.Contains J0.lower := ⟨ref0.refines.1, J0.valid.trans ref0.refines.2⟩
    have hy0_in_B0 : B0.Contains (y0 (invF r)) :=
      orbitHull_contains P I₀ (invF r).val m (by have := (invF r).isLt; omega0) J0.lower hJ0_in
    have hx_in_B : B.Contains x := by
      have h1 : y0 (invF r) - M * J0.width ≤ x := hx.1
      have h2 : x ≤ y0 (invF r) + M * J0.width := hx.2
      have hM1le : M * J0.width ≤ 1 := hMJ0_lt_half.le.trans (by decide : (1 : Rational) / 2 ≤ 1)
      constructor
      · have hlo := Arithmetic.add_le_add_direct hy0_in_B0.1 (Arithmetic.neg_le_neg_direct hM1le)
        have hl : B0.lower + -1 = B0.lower - 1 := by ring1
        have hr : y0 (invF r) + -(M * J0.width) = y0 (invF r) - M * J0.width := by ring1
        rw [hl, hr] at hlo
        exact hlo.trans h1
      · have hhi := Arithmetic.add_le_add_direct hy0_in_B0.2 hM1le
        exact h2.trans hhi
    have hy0_in_B : B.Contains (y0 (invF r)) :=
      ⟨(sub_nonneg_le (by decide : (0 : Rational) ≤ 1)).trans hy0_in_B0.1,
       hy0_in_B0.2.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))⟩
    have hxy_le : absDiff x (y0 (invF r)) ≤ M * J0.width :=
      absDiff_le_of_symInterval hx.1 hx.2
    have hPd_lip := hM_iter d (by omega0) hx_in_B hy0_in_B
    have hPd_diff : absDiff ((iterPoly P d).eval x) ((iterPoly P d).eval (y0 (invF r))) ≤ M * (M * J0.width) :=
      hPd_lip.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hxy_le hMpos.le)
    let s := (invF r).val
    let s' := (s + d) % m
    have hsNe : s ≠ s' := by
      have hsLt := (invF r).isLt
      by_cases hsum : s + d < m
      · dsimp only [s']; rw [Nat.mod_eq_of_lt hsum]; omega0
      · dsimp only [s']
        have hsub : s + d = m + (s + d - m) := by omega0
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega0)]
        omega0
    have hy0_sep : mu ≤ absDiff ((iterPoly P s').eval J0.lower) ((iterPoly P s).eval J0.lower) := by
      by_cases hOrd : s' < s
      · exact hSep0 s' s hOrd (invF r).isLt
      · rw [absDiff_comm]
        exact hSep0 s s' (by omega0) (Nat.mod_lt _ (by omega0))
    have hPd_y0_close : absDiff ((iterPoly P d).eval (y0 (invF r))) ((iterPoly P s').eval J0.lower) ≤
        M * (C * M * J0.width) := by
      have hcomp : (iterPoly P d).eval (y0 (invF r)) = (iterPoly P (d + s)).eval J0.lower :=
        (eval_iterPoly_add P d s J0.lower).symm
      rw [hcomp]
      by_cases hsum : s + d < m
      · have hs'Eq : s' = d + s := by dsimp only [s']; rw [Nat.mod_eq_of_lt hsum]; omega0
        rw [hs'Eq, absDiff_self]
        exact Arithmetic.mul_nonneg_direct hMpos.le
          (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hCpos.le hMpos.le) J0.width_nonneg)
      · have hs'Eq : d + s = s' + m := by
          dsimp only [s']
          have hsub : s + d = m + (s + d - m) := by omega0
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (invF r).isLt; omega0)]
          omega0
        rw [hs'Eq, eval_iterPoly_add P s' m J0.lower]
        have hPm_in_B : B.Contains ((iterPoly P m).eval J0.lower) := by
          have h0 := orbitHull_contains P I₀ m m (Nat.le_refl m) J0.lower hJ0_in
          exact ⟨(sub_nonneg_le (by decide : (0 : Rational) ≤ 1)).trans h0.1,
                 h0.2.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))⟩
        have h1 := hM_iter s' (by have := Nat.mod_lt (s + d) (by omega0 : 0 < m); omega0) hPm_in_B (hJ_in_B 0)
        exact h1.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (hReturnBound ref0.refines ref0.signChange) hMpos.le)
    have htri1 := absDiff_triangle ((iterPoly P s').eval J0.lower) ((iterPoly P d).eval (y0 (invF r)))
      ((iterPoly P s).eval J0.lower)
    have htri2 := absDiff_triangle ((iterPoly P d).eval (y0 (invF r))) ((iterPoly P d).eval x)
      ((iterPoly P s).eval J0.lower)
    have htri3 := absDiff_triangle ((iterPoly P d).eval x) x ((iterPoly P s).eval J0.lower)
    have hchain : mu ≤ M * (C * M * J0.width) +
        (M * (M * J0.width) + (absDiff ((iterPoly P d).eval x) x + M * J0.width)) := by
      have h1 := hy0_sep.trans htri1
      have h2 := h1.trans (Arithmetic.add_le_add_direct (le_refl _) htri2)
      have h3 := h2.trans (Arithmetic.add_le_add_direct (le_refl _) (Arithmetic.add_le_add_direct (le_refl _) htri3))
      rw [absDiff_comm ((iterPoly P s').eval J0.lower)] at h3
      rw [absDiff_comm ((iterPoly P d).eval (y0 (invF r))) ((iterPoly P d).eval x)] at h3
      exact h3.trans (Arithmetic.add_le_add_direct hPd_y0_close
        (Arithmetic.add_le_add_direct hPd_diff (Arithmetic.add_le_add_direct (le_refl _) hxy_le)))
    have hlt1 : J0.width < mu / denomK0 := lt_of_lt_of_le hJ0_w (Basic.min_le_left _ _)
    have hwBound : J0.width * (8 * C * M * (M + 1)) < mu := (Field.lt_div_iff_pos hdenomK0Pos).mp hlt1
    exact quarter_floor_of_errors hchain
      (divisor_error_sum_bound hC1 hM1 J0.width_nonneg hmuPos hwBound)
  exact
    { twoLe := hm
      perm := perm
      level := level
      sample := sample
      err := fun k => C * M * (J k).width
      laws :=
        { perm_trans := hPermTrans
          strictOrder := hStrictOrder
          monotone := hMonotone
          sample_mem := fun k r => by
            have hnn : 0 ≤ M * (J k).width := Arithmetic.mul_nonneg_direct hMpos.le (J k).width_nonneg
            exact ⟨sub_nonneg_le hnn, le_add_nonneg hnn⟩
          err_nonneg := fun k =>
            Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct hCpos.le hMpos.le) (J k).width_nonneg
          sample_step := hSampleStep }
      depthFor := hDepthFor
      nonFixedFloor := hNonFixed }

/-- Halve a clean `Left ↔ Right` swapping even `RatBracketCycle P (2 * m')` (`m' ≥ 2`)
onto the left half `{0, …, m' - 1}` for `iterPoly P 2`. -/
def halfOfSquare {P : CoordinatePolynomial} {m' : Nat} (hm'2 : 2 ≤ m')
    (bc : RatBracketCycle P (2 * m'))
    (hLtoR : ∀ r : Fin ((2 * m' - 1) + 1), r.val < m' → m' ≤ (bc.perm r).val)
    (hRtoL : ∀ r : Fin ((2 * m' - 1) + 1), m' ≤ r.val → (bc.perm r).val < m') :
    RatBracketCycle (iterPoly P 2) m' := by
  let emb : Fin ((m' - 1) + 1) → Fin ((2 * m' - 1) + 1) := fun i => ⟨i.val, by have := i.isLt; omega0⟩
  let permSq : Fin ((m' - 1) + 1) → Fin ((m' - 1) + 1) := fun i =>
    ⟨(bc.perm (bc.perm (emb i))).val, by
      have h1 := hLtoR (emb i) (by change i.val < m'; have := i.isLt; omega0)
      have h2 := hRtoL (bc.perm (emb i)) h1
      omega0⟩
  have hEmbPerm : ∀ (t : Nat) (i : Fin ((m' - 1) + 1)),
      emb (iterateMap permSq t i) = iterateMap bc.perm (2 * t) (emb i) := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
        intro i
        change emb (iterateMap permSq t (permSq i)) = iterateMap bc.perm (2 * (t + 1)) (emb i)
        rw [ih (permSq i)]
        have hstep : emb (permSq i) = iterateMap bc.perm 2 (emb i) := Fin.ext rfl
        rw [hstep, ← iterateMap_add]
        have heq : 2 + 2 * t = 2 * (t + 1) := by omega0
        rw [heq]
  have hPermTrans : ∀ i j, ∃ t : Nat, iterateMap permSq t i = j := fun i j => by
    obtain ⟨s, hs⟩ := bc.laws.perm_trans (emb i) (emb j)
    have hParity : ∀ (k : Nat) (x : Fin ((2 * m' - 1) + 1)),
        x.val < m' →
        (k % 2 = 0 → (iterateMap bc.perm k x).val < m') ∧
        (k % 2 = 1 → m' ≤ (iterateMap bc.perm k x).val) := by
      intro k
      induction k with
      | zero => intro x hx; exact ⟨fun _ => hx, fun h => nomatch h⟩
      | succ k ih =>
          intro x hx
          have heq : iterateMap bc.perm (k + 1) x = bc.perm (iterateMap bc.perm k x) := by
            rw [iterateMap_add]; rfl
          rw [heq]
          have hprev := ih x hx
          constructor
          · intro hEv
            have hOddK : k % 2 = 1 := by omega0
            exact hRtoL _ (hprev.2 hOddK)
          · intro hOdd
            have hEvK : k % 2 = 0 := by omega0
            exact hLtoR _ (hprev.1 hEvK)
    have hsEven : s % 2 = 0 := by
      by_cases hOdd : s % 2 = 1
      · exfalso
        have hge := (hParity s (emb i) (by change i.val < m'; have := i.isLt; omega0)).2 hOdd
        rw [hs] at hge
        have hj : (emb j).val < m' := by change j.val < m'; have := j.isLt; omega0
        omega0
      · have hlt := Nat.mod_lt s (by decide : 0 < 2)
        omega0
    have hsEq : 2 * (s / 2) = s := by
      have hd := Data.Nat.Division.mod_add_div s 2
      rw [hsEven, Nat.zero_add] at hd; exact hd
    refine ⟨s / 2, ?_⟩
    have h1 := hEmbPerm (s / 2) i
    rw [hsEq, hs] at h1
    exact Fin.ext (congrArg (fun x : Fin ((2 * m' - 1) + 1) => x.val) h1)
  -- Box containing both `bc.hull` and `evaluate P bc.hull` for global Lipschitz of `P`.
  let encP := evaluate P bc.hull
  let B : Interval.Bounds :=
    ⟨min bc.hull.lower encP.lower, max bc.hull.upper encP.upper,
     (Basic.min_le_left _ _).trans (bc.hull.valid.trans (Basic.le_max_left _ _))⟩
  let M : Rational := linearLipschitz P B
  have hM1 : 1 ≤ M := one_le_linearLipschitz P B
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hM1pos : 0 < M + 1 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
    (hM1.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1)))
  have hStepSq : ∀ (k : Nat) (i : Fin ((m' - 1) + 1)),
      absDiff ((iterPoly P 2).eval (bc.sample k (emb i))) (bc.sample k (emb (permSq i))) ≤
        (M + 1) * bc.err k := fun k i => by
    have hP2 : (iterPoly P 2).eval (bc.sample k (emb i)) = P.eval (P.eval (bc.sample k (emb i))) := by
      rw [eval_iterPoly]; rfl
    rw [hP2]
    have hmem1 : bc.hull.Contains (bc.sample k (emb i)) := by
      have r := bc.level_refines_hull k (emb i)
      have m := bc.laws.sample_mem k (emb i)
      exact ⟨r.1.trans m.1, m.2.trans r.2⟩
    have hPx_in_B : B.Contains (P.eval (bc.sample k (emb i))) := by
      have hm := evaluate_contains P bc.hull hmem1
      exact ⟨(Basic.min_le_right _ _).trans hm.1, hm.2.trans (Basic.le_max_right _ _)⟩
    have hPm_in_B : B.Contains (bc.sample k (bc.perm (emb i))) := by
      have r := bc.level_refines_hull k (bc.perm (emb i))
      have m := bc.laws.sample_mem k (bc.perm (emb i))
      exact ⟨(Basic.min_le_left _ _).trans (r.1.trans m.1), (m.2.trans r.2).trans (Basic.le_max_left _ _)⟩
    have htri := absDiff_triangle
      (P.eval (P.eval (bc.sample k (emb i))))
      (P.eval (bc.sample k (bc.perm (emb i))))
      (bc.sample k (emb (permSq i)))
    have h1 : absDiff (P.eval (P.eval (bc.sample k (emb i)))) (P.eval (bc.sample k (bc.perm (emb i)))) ≤
        M * bc.err k :=
      (absDiff_eval_le P B hPx_in_B hPm_in_B).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (bc.laws.sample_step k (emb i)) hMpos.le)
    have h2 : absDiff (P.eval (bc.sample k (bc.perm (emb i)))) (bc.sample k (emb (permSq i))) ≤ bc.err k := by
      have hEq : emb (permSq i) = bc.perm (bc.perm (emb i)) := Fin.ext rfl
      rw [hEq]
      exact bc.laws.sample_step k (bc.perm (emb i))
    have hsum := htri.trans (Arithmetic.add_le_add_direct h1 h2)
    have hr : M * bc.err k + bc.err k = (M + 1) * bc.err k := by ring1
    rw [hr] at hsum; exact hsum
  have hIterSq : ∀ (d : Nat) (x : Rational),
      (iterPoly (iterPoly P 2) d).eval x = (iterPoly P (2 * d)).eval x := by
    intro d
    induction d with
    | zero => intro x; rw [Nat.mul_zero, eval_iterPoly, eval_iterPoly]; rfl
    | succ d ih =>
        intro x
        have h1 : d + 1 = 1 + d := Nat.add_comm d 1
        have h2 : 2 * (d + 1) = 2 + 2 * d := by omega0
        calc
          (iterPoly (iterPoly P 2) (d + 1)).eval x
              = (iterPoly (iterPoly P 2) (1 + d)).eval x := by rw [h1]
          _ = (iterPoly (iterPoly P 2) 1).eval ((iterPoly (iterPoly P 2) d).eval x) :=
                eval_iterPoly_add (iterPoly P 2) 1 d x
          _ = (iterPoly P 2).eval ((iterPoly (iterPoly P 2) d).eval x) := by
                rw [eval_iterPoly]; rfl
          _ = (iterPoly P 2).eval ((iterPoly P (2 * d)).eval x) := by rw [ih x]
          _ = (iterPoly P (2 + 2 * d)).eval x := (eval_iterPoly_add P 2 (2 * d) x).symm
          _ = (iterPoly P (2 * (d + 1))).eval x := by rw [← h2]
  exact
    { twoLe := hm'2
      perm := permSq
      level := fun k i => bc.level k (emb i)
      sample := fun k i => bc.sample k (emb i)
      err := fun k => (M + 1) * bc.err k
      laws :=
        { perm_trans := hPermTrans
          strictOrder := fun i =>
            bc.level_strict_of_lt 0 (i := emb i.castSucc) (j := emb i.succ) (Nat.lt_succ_self i.val)
          monotone := fun k i => bc.laws.monotone k (emb i)
          sample_mem := fun k i => bc.laws.sample_mem k (emb i)
          err_nonneg := fun k => Arithmetic.mul_nonneg_direct hM1pos.le (bc.laws.err_nonneg k)
          sample_step := hStepSq }
      depthFor := fun eps heps => by
        let target := eps / (M + 1)
        have htPos : 0 < target := Field.div_pos_direct heps hM1pos
        let ⟨k, hkErr, hkW⟩ := bc.depthFor target htPos
        refine ⟨k, ?_, fun i => ?_⟩
        · have h1 := (Field.lt_div_iff_pos hM1pos).mp hkErr
          have hl : bc.err k * (M + 1) = (M + 1) * bc.err k := by ring1
          rw [hl] at h1; exact h1
        · have h1le : (1 : Rational) ≤ M + 1 :=
            hM1.trans (le_add_nonneg (by decide : (0 : Rational) ≤ 1))
          have htle : target ≤ eps := by
            dsimp only [target]
            have h := Field.div_le_div_of_nonneg_left_direct heps.le (by decide : (0 : Rational) < 1) h1le
            have hr : eps / 1 = eps := by simp only [ExplicitField.div_eq_mul_inv]; change eps * 1 = eps; ring1
            rw [hr] at h; exact h
          exact lt_of_lt_of_le (hkW (emb i)) htle
      nonFixedFloor := fun d hd1 hd2 => by
        let ⟨eta, hetaPos, hfl⟩ := bc.nonFixedFloor (2 * d) (by omega0) (by omega0)
        refine ⟨eta, hetaPos, fun i x hx => ?_⟩
        rw [hIterSq d x]
        exact hfl (emb i) x hx }

end RatBracketCycle
end Purelib.Dynamics.Rational.BracketCycle
end
