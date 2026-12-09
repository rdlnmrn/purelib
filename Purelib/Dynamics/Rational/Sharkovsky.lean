module

public import Purelib.Dynamics.Interval.Sharkovsky.Order
public import Purelib.Dynamics.Rational.PeriodThree
public import Purelib.Dynamics.Rational.BracketCycle
public import Purelib.Dynamics.Rational.WalkClose
import Purelib.Dynamics.Interval.Sharkovsky.PermGraph
import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Rational.Bezout.GCD
import Purelib.Polynomial.Dense.Rational.Factorization.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Rational.Enclosure.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.NatCast
import Purelib.Data.Nat.Division
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Purely rational Sharkovsky theorem

Completes the purely rational proof of Sharkovsky's theorem for arbitrary
`P ∈ ℚ[X]` without real numbers, Cauchy processes, or Gaussian root isolation:

```text
3 ▷ 5 ▷ 7 ▷ 9 ▷ ... ▷ 2·3 ▷ 2·5 ▷ ... ▷ 2^r·(2k+1) ▷ ... ▷ 8 ▷ 4 ▷ 2 ▷ 1.
```

Given any `RatBracketCycle P m` (or exact rational cycle `RatCycleInput P m`)
and any `n` with `SharkovskyGt m n`, constructs an explicit `RatPeriodicBracket P n`
using only rational covering pullbacks, Stefan-spiral back-edges (`PermGraph`),
and finite Euclidean stripping + Bézout clearance (`liftFromSquare`).
-/

public section
namespace Purelib.Dynamics.Rational.Sharkovsky

open Purelib.Algebra.Field
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval
open Purelib.Data.Rat.Interval.SignBracket
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Enclosure.Basic (evaluate evaluate_contains)
open Purelib.Dynamics.Interval.Sharkovsky
  (SharkovskyGt SharkovskyGe anyFin findFin anyFin_of_true eq_false_of_anyFin_false
   injective_fin_le permAdj permAdj_of_bounds ShortestReturnCycle findShortestReturnCycle
   sameSide_implies_returnEdge odd_has_sameSide all_reachable_from_center
   stefan_backEdges sharkovskyGt_double sharkovskyGt_of_odd sharkovskyGt_of_three
   odd_sharkovskyGt_cases not_sharkovskyGt_one not_sharkovskyGt_even_odd
   eq_one_of_two_sharkovskyGt)
open Purelib.Dynamics.Rational.Covering (iterPoly eval_iterPoly eval_iterPoly_add)
open Purelib.Dynamics.Rational.OrbitBracket (returnPoly eval_returnPoly SignChange RatPeriodicBracket)
open Purelib.Dynamics.Rational.BracketCycle
  (absDiff absDiff_nonneg absDiff_comm absDiff_triangle absDiff_sq absDiff_self
   linearLipschitz one_le_linearLipschitz absDiff_eval_le maxIterLipschitz
   one_le_maxIterLipschitz iter_absDiff_le_max bisectionDepth
   polyAbsBound one_le_polyAbsBound absDiff_eval_zero_le_polyAbsBound minFloorBelow
   RatCycleInput RatBracketCycle)
open Purelib.Dynamics.Rational.WalkClose
  (FlooredPeriodicBracket GraphWalk closeShortCycle closeLongCycle realizePeriodTwoOfCleanSwap)
open Purelib.Dynamics.Rational.PeriodThree (quad29Over16)

/-! ### Scalar helpers and `FlooredPeriodicBracket → RatBracketCycle` -/

/-- Pure scalar helper: `0 ≤ b` implies `a ≤ a + b`. -/
private theorem le_add_nn {a b : Rational} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := Arithmetic.add_le_add_direct (le_refl a) hb
  have hr : a + 0 = a := by ring1
  rw [hr] at h
  exact h

/-- Pure scalar helper: `|a - b| = |c - 0|` whenever `a - b = c`. -/
private theorem absDiff_eq_absDiff_zero {a b c : Rational} (h : a - b = c) :
    absDiff a b = absDiff c 0 := by
  have hsq : absDiff a b ^ 2 = absDiff c 0 ^ 2 := by
    rw [absDiff_sq, absDiff_sq, h]; ring1
  have hn1 := absDiff_nonneg a b
  have hn2 := absDiff_nonneg c 0
  by_cases h1 : absDiff a b < absDiff c 0
  · exfalso
    have hp := lt_of_le_of_lt hn1 h1
    have ha := Arithmetic.mul_le_mul_of_nonneg_left_direct h1.le hn1
    have hb := Arithmetic.mul_lt_mul_of_pos_right_direct h1 hp
    have s1 : absDiff a b ^ 2 = absDiff a b * absDiff a b := by ring1
    have s2 : absDiff c 0 ^ 2 = absDiff c 0 * absDiff c 0 := by ring1
    rw [s1, s2] at hsq; exact lt_irrefl _ (hsq ▸ lt_of_le_of_lt ha hb)
  · by_cases h2 : absDiff c 0 < absDiff a b
    · exfalso
      have hp := lt_of_le_of_lt hn2 h2
      have ha := Arithmetic.mul_le_mul_of_nonneg_left_direct h2.le hn2
      have hb := Arithmetic.mul_lt_mul_of_pos_right_direct h2 hp
      have s1 : absDiff a b ^ 2 = absDiff a b * absDiff a b := by ring1
      have s2 : absDiff c 0 ^ 2 = absDiff c 0 * absDiff c 0 := by ring1
      rw [s1, s2] at hsq; exact lt_irrefl _ (hsq.symm ▸ lt_of_le_of_lt ha hb)
    · exact Basic.le_antisymm _ _ (le_of_not_gt h2) (le_of_not_gt h1)

/-- Pure scalar helper: `|a * b| = |a| * |b|` expressed via `absDiff · 0`. -/
private theorem absDiff_mul_zero (a b : Rational) :
    absDiff (a * b) 0 = absDiff a 0 * absDiff b 0 := by
  have hsq : absDiff (a * b) 0 ^ 2 = (absDiff a 0 * absDiff b 0) ^ 2 := by
    have h1 : (absDiff a 0 * absDiff b 0) ^ 2 = absDiff a 0 ^ 2 * absDiff b 0 ^ 2 := by ring1
    rw [h1, absDiff_sq, absDiff_sq, absDiff_sq]; ring1
  have hnn1 := absDiff_nonneg (a * b) 0
  have hnn2 := Arithmetic.mul_nonneg_direct (absDiff_nonneg a 0) (absDiff_nonneg b 0)
  by_cases hlt1 : absDiff (a * b) 0 < absDiff a 0 * absDiff b 0
  · exfalso
    have hp : 0 < absDiff a 0 * absDiff b 0 := lt_of_le_of_lt hnn1 hlt1
    have ha := Arithmetic.mul_le_mul_of_nonneg_left_direct hlt1.le hnn1
    have hb := Arithmetic.mul_lt_mul_of_pos_right_direct hlt1 hp
    have s1 : absDiff (a * b) 0 ^ 2 = absDiff (a * b) 0 * absDiff (a * b) 0 := by ring1
    have s2 : (absDiff a 0 * absDiff b 0) ^ 2 =
        (absDiff a 0 * absDiff b 0) * (absDiff a 0 * absDiff b 0) := by ring1
    rw [s1, s2] at hsq
    exact lt_irrefl _ (hsq ▸ lt_of_le_of_lt ha hb)
  · by_cases hlt2 : absDiff a 0 * absDiff b 0 < absDiff (a * b) 0
    · exfalso
      have hp : 0 < absDiff (a * b) 0 := lt_of_le_of_lt hnn2 hlt2
      have ha := Arithmetic.mul_le_mul_of_nonneg_left_direct hlt2.le hnn2
      have hb := Arithmetic.mul_lt_mul_of_pos_right_direct hlt2 hp
      have s1 : absDiff (a * b) 0 ^ 2 = absDiff (a * b) 0 * absDiff (a * b) 0 := by ring1
      have s2 : (absDiff a 0 * absDiff b 0) ^ 2 =
          (absDiff a 0 * absDiff b 0) * (absDiff a 0 * absDiff b 0) := by ring1
      rw [s1, s2] at hsq
      exact lt_irrefl _ (hsq.symm ▸ lt_of_le_of_lt ha hb)
    · exact Basic.le_antisymm _ _ (le_of_not_gt hlt2) (le_of_not_gt hlt1)

/-- Pure scalar helper: `(a * b)⁻¹ = a⁻¹ * b⁻¹` for positive `a, b`. -/
private theorem inv_mul_pos {a b : Rational} (ha : 0 < a) (hb : 0 < b) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have haNe : a ≠ 0 := ne_of_gt ha
  have hbNe : b ≠ 0 := ne_of_gt hb
  have habNe : a * b ≠ 0 := ne_of_gt (Arithmetic.mul_pos_direct ha hb)
  calc
    (a * b)⁻¹ = (a * b)⁻¹ * 1 := by ring1
    _ = (a * b)⁻¹ * ((a * a⁻¹) * (b * b⁻¹)) := by
          rw [ExplicitField.mul_inv_cancel _ haNe, ExplicitField.mul_inv_cancel _ hbNe]; ring1
    _ = ((a * b) * (a * b)⁻¹) * (a⁻¹ * b⁻¹) := by ring1
    _ = 1 * (a⁻¹ * b⁻¹) := by rw [ExplicitField.mul_inv_cancel _ habNe]
    _ = a⁻¹ * b⁻¹ := by ring1

/-- Pure scalar helper: `2 * (x / 2) = x`. -/
private theorem two_mul_half (x : Rational) : 2 * (x / 2) = x := by
  have h2ne : (2 : Rational) ≠ 0 := by decide
  simp only [ExplicitField.div_eq_mul_inv]
  calc
    2 * (x * 2⁻¹) = x * (2 * 2⁻¹) := by ring1
    _ = x * 1 := by rw [ExplicitField.mul_inv_cancel _ h2ne]
    _ = x := by ring1

/-- Pure scalar helper: `-(x / 2) + x = x / 2`. -/
private theorem neg_half_add (x : Rational) : -(x / 2) + x = x / 2 := by
  have h := two_mul_half x
  calc
    -(x / 2) + x = -(x / 2) + 2 * (x / 2) := by rw [h]
    _ = x / 2 := by ring1

/-- Pure scalar helper: `b * (x / (a * b)) = x / a` for positive `a, b`. -/
private theorem mul_div_mul_right_pos {x a b : Rational} (ha : 0 < a) (hb : 0 < b) :
    b * (x / (a * b)) = x / a := by
  have hbNe : b ≠ 0 := ne_of_gt hb
  simp only [ExplicitField.div_eq_mul_inv]
  rw [inv_mul_pos ha hb]
  calc
    b * (x * (a⁻¹ * b⁻¹)) = (x * a⁻¹) * (b * b⁻¹) := by ring1
    _ = (x * a⁻¹) * 1 := by rw [ExplicitField.mul_inv_cancel _ hbNe]
    _ = x * a⁻¹ := by ring1

/-- Convert a `FlooredPeriodicBracket P m` (`m ≥ 2`) into a `RatBracketCycle P m`. -/
def flooredToBracketCycle {P : CoordinatePolynomial} {m : Nat} (hm2 : 2 ≤ m)
    (fpb : FlooredPeriodicBracket P m) : RatBracketCycle P m :=
  RatBracketCycle.ofSignChangeDivisor hm2 (f := returnPoly P m) (cofac := DensePolynomial.constant 1)
    (I₀ := fpb.orb.bracket)
    (fun x => by rw [DensePolynomial.eval_constant]; ring1)
    fpb.orb.signChange
    (fun d hd1 hd2 => fpb.floors d hd1 hd2)

/-- Evaluation identity: `(iterPoly (iterPoly P 2) k).eval x = (iterPoly P (2 * k)).eval x`. -/
private theorem eval_iterPoly_sq (P : CoordinatePolynomial) :
    ∀ (k : Nat) (x : Rational),
      (iterPoly (iterPoly P 2) k).eval x = (iterPoly P (2 * k)).eval x
  | 0, x => by rw [Nat.mul_zero, eval_iterPoly, eval_iterPoly]; rfl
  | k + 1, x => by
      have h1 : k + 1 = 1 + k := Nat.add_comm k 1
      have h2 : 2 * (k + 1) = 2 + 2 * k := by omega0
      calc
        (iterPoly (iterPoly P 2) (k + 1)).eval x
            = (iterPoly (iterPoly P 2) (1 + k)).eval x := by rw [h1]
        _ = (iterPoly (iterPoly P 2) 1).eval ((iterPoly (iterPoly P 2) k).eval x) :=
              eval_iterPoly_add (iterPoly P 2) 1 k x
        _ = (iterPoly P 2).eval ((iterPoly (iterPoly P 2) k).eval x) := by
              rw [eval_iterPoly]; rfl
        _ = (iterPoly P 2).eval ((iterPoly P (2 * k)).eval x) := by rw [eval_iterPoly_sq P k x]
        _ = (iterPoly P (2 + 2 * k)).eval x := (eval_iterPoly_add P 2 (2 * k) x).symm
        _ = (iterPoly P (2 * (k + 1))).eval x := by rw [← h2]

/-- Evaluation identity: `(returnPoly P (2 * k)).eval x = (returnPoly (iterPoly P 2) k).eval x`. -/
private theorem eval_returnPoly_sq (P : CoordinatePolynomial) (k : Nat) (x : Rational) :
    (returnPoly P (2 * k)).eval x = (returnPoly (iterPoly P 2) k).eval x := by
  rw [eval_returnPoly, eval_returnPoly, eval_iterPoly_sq]

/-- Build a `SignChange f I` in `Type` from a propositional disjunction of endpoint inequalities. -/
private def signChangeOfOr {f : CoordinatePolynomial} {I : Interval.Bounds}
    (h : (f.eval I.lower ≤ 0 ∧ 0 ≤ f.eval I.upper) ∨ (0 ≤ f.eval I.lower ∧ f.eval I.upper ≤ 0)) :
    SignChange f I :=
  if hl : f.eval I.lower ≤ 0 then
    if hu : 0 ≤ f.eval I.upper then .up hl hu
    else .down (h.elim (fun h1 => absurd h1.2 hu) (fun h2 => h2.1)) (le_of_not_ge hu)
  else
    .down (le_of_not_ge hl) (h.elim (fun h1 => absurd h1.1 hl) (fun h2 => h2.2))

/-- Transport `SignChange` across pointwise-equal polynomials. -/
private def signChangeOfEvalEq {f g : CoordinatePolynomial} {I : Interval.Bounds}
    (sc : SignChange f I) (heq : ∀ x : Rational, g.eval x = f.eval x) : SignChange g I :=
  match sc with
  | .up hl hu => .up (by rw [heq]; exact hl) (by rw [heq]; exact hu)
  | .down hl hu => .down (by rw [heq]; exact hl) (by rw [heq]; exact hu)

/-- Bounding hull of `I` and its first `k` polynomial iterates under `P`. -/
private def orbitHullS (P : CoordinatePolynomial) (I : Interval.Bounds) : Nat → Interval.Bounds
  | 0 => I
  | s + 1 =>
      let prev := orbitHullS P I s
      let enc := evaluate (iterPoly P (s + 1)) I
      ⟨min prev.lower enc.lower, max prev.upper enc.upper,
       (Basic.min_le_left _ _).trans (prev.valid.trans (Basic.le_max_left _ _))⟩

private theorem orbitHullS_contains (P : CoordinatePolynomial) (I : Interval.Bounds)
    (s : Nat) : ∀ (k : Nat), s ≤ k → ∀ x : Rational, I.Contains x →
      (orbitHullS P I k).Contains ((iterPoly P s).eval x)
  | 0, hsk, x, hx => by
      have hs0 : s = 0 := Nat.le_zero.mp hsk
      subst hs0
      change I.Contains ((iterPoly P 0).eval x)
      rw [eval_iterPoly]; exact hx
  | k + 1, hsk, x, hx => by
      by_cases heq : s = k + 1
      · subst heq
        have hm := evaluate_contains (iterPoly P (k + 1)) I hx
        exact ⟨(Basic.min_le_right _ _).trans hm.1, hm.2.trans (Basic.le_max_right _ _)⟩
      · have hm := orbitHullS_contains P I s k (by omega0) x hx
        exact ⟨(Basic.min_le_left _ _).trans hm.1, hm.2.trans (Basic.le_max_left _ _)⟩

private theorem orbitHullS_mono (P : CoordinatePolynomial) (I : Interval.Bounds) (a : Nat) :
    ∀ b : Nat, a ≤ b → (orbitHullS P I a).Refines (orbitHullS P I b)
  | 0, hab => by
      have ha0 : a = 0 := Nat.le_zero.mp hab
      subst ha0; exact ⟨le_rfl, le_rfl⟩
  | b + 1, hab => by
      by_cases heq : a = b + 1
      · subst heq; exact ⟨le_rfl, le_rfl⟩
      · have hprev := orbitHullS_mono P I a b (by omega0)
        exact ⟨(Basic.min_le_left _ _).trans hprev.1, hprev.2.trans (Basic.le_max_left _ _)⟩

/-- If `SignChange h J` and `J ⊆ I`, then `|h(x)| ≤ linearLipschitz h I * J.width` on `J`. -/
private theorem absDiff_eval_le_of_signChange_ref {h : CoordinatePolynomial} {I J : Interval.Bounds}
    (hRef : J.Refines I) (sc : SignChange h J) {x : Rational} (hx : J.Contains x) :
    absDiff (h.eval x) 0 ≤ linearLipschitz h I * J.width := by
  have hLnn : 0 ≤ linearLipschitz h I :=
    (by decide : (0 : Rational) ≤ 1).trans (one_le_linearLipschitz h I)
  have hDistL : absDiff x J.lower ≤ J.width := by
    rw [absDiff_comm]; unfold absDiff Interval.Bounds.width
    rw [ite_eq_left hx.1]; exact Arithmetic.add_le_add_right_direct hx.2 (-J.lower)
  have hDistU : absDiff x J.upper ≤ J.width := by
    unfold absDiff Interval.Bounds.width
    rw [ite_eq_left hx.2]
    exact Arithmetic.add_le_add_direct (le_refl J.upper) (Arithmetic.neg_le_neg_direct hx.1)
  have hxI : I.Contains x := ⟨hRef.1.trans hx.1, hx.2.trans hRef.2⟩
  have hLI : I.Contains J.lower := ⟨hRef.1, J.valid.trans hRef.2⟩
  have hUI : I.Contains J.upper := ⟨hRef.1.trans J.valid, hRef.2⟩
  have hEL := (absDiff_eval_le h I hxI hLI).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hDistL hLnn)
  have hEU := (absDiff_eval_le h I hxI hUI).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct hDistU hLnn)
  by_cases hx0 : h.eval x ≤ 0
  · cases sc with
    | up _ hu =>
        have hle : absDiff (h.eval x) 0 ≤ absDiff (h.eval x) (h.eval J.upper) := by
          unfold absDiff; rw [ite_eq_left hx0, ite_eq_left (hx0.trans hu)]
          exact Arithmetic.add_le_add_right_direct hu (-(h.eval x))
        exact hle.trans hEU
    | down hl _ =>
        have hle : absDiff (h.eval x) 0 ≤ absDiff (h.eval x) (h.eval J.lower) := by
          unfold absDiff; rw [ite_eq_left hx0, ite_eq_left (hx0.trans hl)]
          exact Arithmetic.add_le_add_right_direct hl (-(h.eval x))
        exact hle.trans hEL
  · have hxPos : 0 < h.eval x := lt_of_not_ge hx0
    cases sc with
    | up hl _ =>
        have hle : absDiff (h.eval x) 0 ≤ absDiff (h.eval x) (h.eval J.lower) := by
          rw [absDiff_comm (h.eval x) (h.eval J.lower)]; unfold absDiff
          rw [ite_eq_right hx0, ite_eq_left (hl.trans hxPos.le)]
          exact Arithmetic.add_le_add_direct (le_refl (h.eval x)) (Arithmetic.neg_le_neg_direct hl)
        exact hle.trans hEL
    | down _ hu =>
        have hle : absDiff (h.eval x) 0 ≤ absDiff (h.eval x) (h.eval J.upper) := by
          rw [absDiff_comm (h.eval x) (h.eval J.upper)]; unfold absDiff
          rw [ite_eq_right hx0, ite_eq_left (hu.trans hxPos.le)]
          exact Arithmetic.add_le_add_direct (le_refl (h.eval x)) (Arithmetic.neg_le_neg_direct hu)
        exact hle.trans hEU

/-- Pure scalar helper: same strict signs multiply to `> 0`. -/
private theorem same_sign_mul_pos {a b : Rational} (h : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) :
    0 < a * b := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Arithmetic.mul_pos_direct ha hb
  · have hna : 0 < -a := by
      have h1 := Arithmetic.neg_lt_neg_direct ha
      have h0 : -(0 : Rational) = 0 := by ring1
      rw [h0] at h1; exact h1
    have hnb : 0 < -b := by
      have h1 := Arithmetic.neg_lt_neg_direct hb
      have h0 : -(0 : Rational) = 0 := by ring1
      rw [h0] at h1; exact h1
    have hp := Arithmetic.mul_pos_direct hna hnb
    have hr : (-a) * (-b) = a * b := by ring1
    rw [hr] at hp; exact hp

/-- Pure scalar helper: opposite strict signs multiply to `< 0`. -/
private theorem opp_sign_mul_neg {a b : Rational} (h : (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)) :
    a * b < 0 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hna : 0 < -a := by
      have h1 := Arithmetic.neg_lt_neg_direct ha
      have h0 : -(0 : Rational) = 0 := by ring1
      rw [h0] at h1; exact h1
    have hp := Arithmetic.mul_pos_direct hna hb
    have hneg := Arithmetic.neg_lt_neg_direct hp
    have hr1 : -((-a) * b) = a * b := by ring1
    have hr2 : -(0 : Rational) = 0 := by ring1
    rw [hr1, hr2] at hneg; exact hneg
  · have hnb : 0 < -b := by
      have h1 := Arithmetic.neg_lt_neg_direct hb
      have h0 : -(0 : Rational) = 0 := by ring1
      rw [h0] at h1; exact h1
    have hp := Arithmetic.mul_pos_direct ha hnb
    have hneg := Arithmetic.neg_lt_neg_direct hp
    have hr1 : -(a * (-b)) = a * b := by ring1
    have hr2 : -(0 : Rational) = 0 := by ring1
    rw [hr1, hr2] at hneg; exact hneg

/-- Pure scalar helper: if `|a| ≥ c > 0`, `|b| ≥ c`, and `|b - a| < c`, then `a` and `b`
have the same strict sign. -/
private theorem same_sign_of_lower_bound_and_close {a b c : Rational} (hc : 0 < c)
    (ha : c ≤ absDiff a 0) (hb : c ≤ absDiff b 0) (hclose : absDiff b a < c) :
    (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  have haNe : a ≠ 0 := fun h => by
    rw [h, absDiff_self] at ha; exact lt_irrefl 0 (lt_of_lt_of_le hc ha)
  have hbNe : b ≠ 0 := fun h => by
    rw [h, absDiff_self] at hb; exact lt_irrefl 0 (lt_of_lt_of_le hc hb)
  by_cases haPos : 0 < a
  · by_cases hbPos : 0 < b
    · exact Or.inl ⟨haPos, hbPos⟩
    · exfalso
      have hbNeg : b < 0 := lt_of_le_of_ne (le_of_not_gt hbPos) hbNe
      have hab : a - b = absDiff a 0 + absDiff b 0 := by
        unfold absDiff
        rw [ite_eq_right (not_le_of_gt haPos), ite_eq_left hbNeg.le]; ring1
      have hba : absDiff b a = a - b := by
        unfold absDiff
        rw [ite_eq_left (hbNeg.le.trans haPos.le)]
      have hge : c + c ≤ absDiff b a := by
        rw [hba, hab]; exact Arithmetic.add_le_add_direct ha hb
      have hlt : c < c + c := by
        have h1 := Arithmetic.add_lt_add_left_direct hc c
        have h0 : c + 0 = c := by ring1
        rw [h0] at h1; exact h1
      exact lt_irrefl c (lt_trans hlt (lt_of_le_of_lt hge hclose))
  · have haNeg : a < 0 := lt_of_le_of_ne (le_of_not_gt haPos) haNe
    by_cases hbPos : 0 < b
    · exfalso
      have hba_eq : b - a = absDiff b 0 + absDiff a 0 := by
        unfold absDiff
        rw [ite_eq_right (not_le_of_gt hbPos), ite_eq_left haNeg.le]; ring1
      have hba : absDiff b a = b - a := by
        rw [absDiff_comm]; unfold absDiff
        rw [ite_eq_left (haNeg.le.trans hbPos.le)]
      have hge : c + c ≤ absDiff b a := by
        rw [hba, hba_eq]; exact Arithmetic.add_le_add_direct hb ha
      have hlt : c < c + c := by
        have h1 := Arithmetic.add_lt_add_left_direct hc c
        have h0 : c + 0 = c := by ring1
        rw [h0] at h1; exact h1
      exact lt_irrefl c (lt_trans hlt (lt_of_le_of_lt hge hclose))
    · exact Or.inr ⟨haNeg, lt_of_le_of_ne (le_of_not_gt hbPos) hbNe⟩

/-- Multiply a weak `SignChange` by a factor with the same strict sign at both endpoints. -/
private theorem signChange_mul_of_same_sign {p1 p2 q1 q2 : Rational}
    (hp : (0 < p1 ∧ 0 < p2) ∨ (p1 < 0 ∧ p2 < 0))
    (hq : (q1 ≤ 0 ∧ 0 ≤ q2) ∨ (0 ≤ q1 ∧ q2 ≤ 0)) :
    (p1 * q1 ≤ 0 ∧ 0 ≤ p2 * q2) ∨ (0 ≤ p1 * q1 ∧ p2 * q2 ≤ 0) := by
  have mul_nonpos_of_pos_nonpos : ∀ {a b : Rational}, 0 < a → b ≤ 0 → a * b ≤ 0 := fun {a b} ha hb => by
    have h := Arithmetic.mul_le_mul_of_nonneg_left_direct hb ha.le
    have h0 : a * (0 : Rational) = 0 := by ring1
    rw [h0] at h; exact h
  have mul_nonpos_of_neg_nonneg : ∀ {a b : Rational}, a < 0 → 0 ≤ b → a * b ≤ 0 := fun {a b} ha hb => by
    have h := Arithmetic.mul_le_mul_of_nonneg_right_direct ha.le hb
    have h0 : (0 : Rational) * b = 0 := by ring1
    rw [h0] at h; exact h
  have mul_nonneg_of_neg_nonpos : ∀ {a b : Rational}, a < 0 → b ≤ 0 → 0 ≤ a * b := fun {a b} ha hb => by
    have hna : 0 ≤ -a := by
      have h := Arithmetic.neg_le_neg_direct ha.le
      have h0 : -(0 : Rational) = 0 := by ring1
      rw [h0] at h; exact h
    have hnb : 0 ≤ -b := by
      have h := Arithmetic.neg_le_neg_direct hb
      have h0 : -(0 : Rational) = 0 := by ring1
      rw [h0] at h; exact h
    have h := Arithmetic.mul_nonneg_direct hna hnb
    have hr : (-a) * (-b) = a * b := by ring1
    rw [hr] at h; exact h
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · exact Or.inl ⟨mul_nonpos_of_pos_nonpos hp1 hq1, Arithmetic.mul_nonneg_direct hp2.le hq2⟩
    · exact Or.inr ⟨Arithmetic.mul_nonneg_direct hp1.le hq1, mul_nonpos_of_pos_nonpos hp2 hq2⟩
  · rcases hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · exact Or.inr ⟨mul_nonneg_of_neg_nonpos hp1 hq1, mul_nonpos_of_neg_nonneg hp2 hq2⟩
    · exact Or.inl ⟨mul_nonpos_of_neg_nonneg hp1 hq1, mul_nonneg_of_neg_nonpos hp2 hq2⟩

/-- Pure scalar helper: if `1 = u * f + v * q`, `|u| ≤ U`, `|v| ≤ V`, and `|q| ≤ 1 / (2 * V)`,
then `1 / (2 * U) ≤ |f|`. -/
private theorem bezout_lower_bound {u f v q U V : Rational}
    (hId : 1 = u * f + v * q) (hU : 0 < U) (hV : 0 < V)
    (hu : absDiff u 0 ≤ U) (hv : absDiff v 0 ≤ V)
    (hq : absDiff q 0 ≤ 1 / (2 * V)) :
    1 / (2 * U) ≤ absDiff f 0 := by
  have h2U : 0 < 2 * U := Arithmetic.mul_pos_direct (by decide) hU
  have hvq : absDiff (v * q) 0 ≤ 1 / 2 := by
    rw [absDiff_mul_zero]
    have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct hv (absDiff_nonneg q 0)
    have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hq hV.le
    have h3 := h1.trans h2
    have hr : V * (1 / (2 * V)) = 1 / 2 := mul_div_mul_right_pos (by decide) hV
    rw [hr] at h3; exact h3
  have huf : 1 / 2 ≤ absDiff (u * f) 0 := by
    have htri := absDiff_triangle 1 (u * f) 0
    have h10 : absDiff 1 0 = 1 := by unfold absDiff; rw [ite_eq_right (by decide)]; ring1
    have hdiff : absDiff 1 (u * f) = absDiff (v * q) 0 :=
      absDiff_eq_absDiff_zero (by rw [hId]; ring1)
    rw [h10, hdiff] at htri
    have hle := htri.trans (Arithmetic.add_le_add_right_direct hvq (absDiff (u * f) 0))
    have hadd := Arithmetic.add_le_add_direct (le_refl (-(1 / 2 : Rational))) hle
    have hl : -(1 / 2 : Rational) + 1 = 1 / 2 := neg_half_add 1
    have hr : -(1 / 2 : Rational) + (1 / 2 + absDiff (u * f) 0) = absDiff (u * f) 0 := by ring1
    rw [hl, hr] at hadd; exact hadd
  have hUf : 1 / 2 ≤ U * absDiff f 0 := by
    rw [absDiff_mul_zero] at huf
    exact huf.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct hu (absDiff_nonneg f 0))
  exact (Field.div_le_iff_pos h2U).mpr (by
    have h1 : 1 = 2 * (1 / 2 : Rational) := (two_mul_half 1).symm
    have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hUf (by decide : (0 : Rational) ≤ 2)
    have hr : 2 * (U * absDiff f 0) = absDiff f 0 * (2 * U) := by ring1
    rw [← h1, hr] at h2; exact h2)

/-! ### Cycle extraction from `ShortestReturnCycle` and odd-period Sharkovsky forcing -/

/-- Close a strictly shorter `ShortestReturnCycle` (`cyc.len < m`) into a `FlooredPeriodicBracket`. -/
private def closeShortOddCycle {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    {c : Fin (m - 1)} (cyc : ShortestReturnCycle (permAdj bc.perm) c)
    (hLtM : cyc.len < m) : FlooredPeriodicBracket P cyc.len := by
  let L := cyc.len
  have hL2 : 2 ≤ L := cyc.twoLe
  let w : GraphWalk bc L :=
    { vert := fun s => if h : s.val < L then cyc.vert ⟨s.val, h⟩ else c
      stepAdj := fun s hs => by
        dsimp only
        rw [dite_eq_left hs]
        by_cases hNext : s + 1 < L
        · rw [dite_eq_left hNext]
          exact cyc.edge_step ⟨s, hs⟩ hNext
        · rw [dite_eq_right hNext]
          have hLast : (⟨s, hs⟩ : Fin L) = ⟨L - 1, by omega0⟩ := Fin.ext (by change s = L - 1; omega0)
          rw [hLast]; exact cyc.edge_close }
  have hClosed : w.vert ⟨0, Nat.zero_lt_succ L⟩ = w.vert ⟨L, Nat.lt_succ_self L⟩ := by
    dsimp only [w]; rw [dite_eq_left (by omega0), dite_eq_right (Nat.lt_irrefl L)]
    exact cyc.start_eq
  exact closeShortCycle (by omega0) hLtM bc w hClosed (fun d hd1 hd2 => by
    refine ⟨(⟨0, by omega0⟩, ⟨d, by omega0⟩), by change d = 0 + d; omega0, ?_⟩
    dsimp only [w]
    rw [dite_eq_left (by omega0), dite_eq_left hd2]
    intro hEq
    have hIdx := cyc.distinct ⟨0, by omega0⟩ ⟨d, hd2⟩ hEq
    have hV : (0 : Nat) = d := congrArg Fin.val hIdx
    omega0)

/-- Close a strictly shorter even `ShortestReturnCycle` (`cyc.len + 1 < m`) by prepending one
self-loop at `c`, yielding a smaller odd `FlooredPeriodicBracket P (cyc.len + 1)`. -/
private def closeShortEvenPlusOne {P : CoordinatePolynomial} {m : Nat} (bc : RatBracketCycle P m)
    {c : Fin (m - 1)} (hSelf : permAdj bc.perm c c = true)
    (cyc : ShortestReturnCycle (permAdj bc.perm) c)
    (hLtM : cyc.len + 1 < m) : FlooredPeriodicBracket P (cyc.len + 1) := by
  let L := cyc.len
  have hL2 : 2 ≤ L := cyc.twoLe
  let w : GraphWalk bc (L + 1) :=
    { vert := fun s =>
        if h0 : s.val = 0 then c
        else if hlt : s.val - 1 < L then cyc.vert ⟨s.val - 1, hlt⟩
        else c
      stepAdj := fun s hs => by
        dsimp only
        by_cases hs0 : s = 0
        · subst hs0
          rw [dite_eq_left rfl, dite_eq_right (by decide : ¬ (1 = 0)),
              dite_eq_left (by omega0), cyc.start_eq]
          exact hSelf
        · rw [dite_eq_right hs0, dite_eq_left (by omega0), dite_eq_right (by omega0)]
          by_cases hNext : s + 1 - 1 < L
          · rw [dite_eq_left hNext]
            have hStep := cyc.edge_step ⟨s - 1, by omega0⟩ (by change (s - 1) + 1 < L; omega0)
            have hEq : (⟨(s - 1) + 1, by omega0⟩ : Fin L) = ⟨(s + 1) - 1, hNext⟩ :=
              Fin.ext (by change (s - 1) + 1 = (s + 1) - 1; omega0)
            rw [hEq] at hStep; exact hStep
          · rw [dite_eq_right hNext]
            have hLast : (⟨s - 1, by omega0⟩ : Fin L) = ⟨L - 1, by omega0⟩ :=
              Fin.ext (by change s - 1 = L - 1; omega0)
            rw [hLast]; exact cyc.edge_close }
  have hClosed : w.vert ⟨0, Nat.zero_lt_succ (L + 1)⟩ = w.vert ⟨L + 1, Nat.lt_succ_self (L + 1)⟩ := by
    dsimp only [w]
    rw [dite_eq_left rfl, dite_eq_right (by omega0), dite_eq_right (by omega0)]
  exact closeShortCycle (by omega0) hLtM bc w hClosed (fun d hd1 hd2 => by
    by_cases hdEq1 : d = 1
    · subst hdEq1
      refine ⟨(⟨1, by omega0⟩, ⟨2, by omega0⟩), rfl, ?_⟩
      dsimp only [w]
      rw [dite_eq_right (by decide), dite_eq_left (by omega0),
          dite_eq_right (by decide), dite_eq_left (by omega0)]
      intro hEq
      have hIdx := cyc.distinct ⟨0, by omega0⟩ ⟨1, by omega0⟩ hEq
      have hV : (0 : Nat) = 1 := congrArg Fin.val hIdx
      nomatch hV
    · refine ⟨(⟨0, by omega0⟩, ⟨d, by omega0⟩), by change d = 0 + d; omega0, ?_⟩
      dsimp only [w]
      rw [dite_eq_left rfl, dite_eq_right (by omega0), dite_eq_left (by omega0)]
      intro hEq
      have hEq0 : cyc.vert ⟨0, by omega0⟩ = cyc.vert ⟨d - 1, by omega0⟩ := cyc.start_eq.trans hEq
      have hIdx := cyc.distinct ⟨0, by omega0⟩ ⟨d - 1, by omega0⟩ hEq0
      have hV : (0 : Nat) = d - 1 := congrArg Fin.val hIdx
      omega0)

/-- Close a Stefan back-edge even cycle of length `2 ≤ n < m` from a full-length `cyc` (`cyc.len = m - 1`). -/
private def closeStefanEven {P : CoordinatePolynomial} {m n : Nat} (hm3 : 3 ≤ m) (hOdd : m % 2 = 1)
    (bc : RatBracketCycle P m)
    (cyc : ShortestReturnCycle (permAdj bc.perm) bc.centerIndex.val)
    (hFull : cyc.len = m - 1) (hn2 : 2 ≤ n) (hnEven : n % 2 = 0) (hnLt : n < m) :
    FlooredPeriodicBracket P n := by
  let q := (m - 1 - n) / 2
  have h2q : 2 * q = m - 1 - n := by
    have hDiv := Data.Nat.Division.mod_add_div (m - 1 - n) 2
    have hMod : (m - 1 - n) % 2 = 0 := by omega0
    rw [hMod, Nat.zero_add] at hDiv; exact hDiv
  have hBack : permAdj bc.perm (cyc.vert ⟨m - 2, by omega0⟩) (cyc.vert ⟨2 * q, by omega0⟩) = true :=
    stefan_backEdges hm3 hOdd bc.perm bc.perm_inj bc.centerIndex.val
      bc.centerIndex.property.1 bc.centerIndex.property.2 cyc hFull q (by omega0)
  let w : GraphWalk bc n :=
    { vert := fun s =>
        if hlt : s.val < n then cyc.vert ⟨2 * q + s.val, by omega0⟩
        else cyc.vert ⟨2 * q, by omega0⟩
      stepAdj := fun s hs => by
        dsimp only
        rw [dite_eq_left hs]
        by_cases hNext : s + 1 < n
        · rw [dite_eq_left hNext]
          have hStep := cyc.edge_step ⟨2 * q + s, by omega0⟩ (by change (2 * q + s) + 1 < cyc.len; omega0)
          have hEq : (⟨(2 * q + s) + 1, by omega0⟩ : Fin cyc.len) = ⟨2 * q + (s + 1), by omega0⟩ :=
            Fin.ext (by change (2 * q + s) + 1 = 2 * q + (s + 1); omega0)
          rw [hEq] at hStep; exact hStep
        · rw [dite_eq_right hNext]
          have hLast : (⟨2 * q + s, by omega0⟩ : Fin cyc.len) = ⟨m - 2, by omega0⟩ :=
            Fin.ext (by change 2 * q + s = m - 2; omega0)
          rw [hLast]; exact hBack }
  have hClosed : w.vert ⟨0, Nat.zero_lt_succ n⟩ = w.vert ⟨n, Nat.lt_succ_self n⟩ := by
    dsimp only [w]
    rw [dite_eq_left (by omega0), dite_eq_right (Nat.lt_irrefl n)]
    exact congrArg cyc.vert (Fin.ext (by change 2 * q + 0 = 2 * q; omega0))
  exact closeShortCycle (by omega0) hnLt bc w hClosed (fun d hd1 hd2 => by
    refine ⟨(⟨0, by omega0⟩, ⟨d, by omega0⟩), by change d = 0 + d; omega0, ?_⟩
    dsimp only [w]
    rw [dite_eq_left (by omega0), dite_eq_left hd2]
    intro hEq
    have hIdx := cyc.distinct ⟨2 * q + 0, by omega0⟩ ⟨2 * q + d, by omega0⟩ hEq
    have hV : 2 * q + 0 = 2 * q + d := congrArg Fin.val hIdx
    omega0)

/-- Close any long cycle `n > m` from a full-length `cyc` (`cyc.len = m - 1`) by prepending
`pad = n - (m - 1) ≥ 2` self-loops at `c` (so `w.vert 0 = w.vert 1 = w.vert 2 = c`). -/
private def closeStefanLong {P : CoordinatePolynomial} {m n : Nat} (hm3 : 3 ≤ m)
    (bc : RatBracketCycle P m)
    (cyc : ShortestReturnCycle (permAdj bc.perm) bc.centerIndex.val)
    (hFull : cyc.len = m - 1) (hnGt : m < n) :
    FlooredPeriodicBracket P n := by
  let c := bc.centerIndex.val
  have hSelf : permAdj bc.perm c c = true :=
    permAdj_of_bounds bc.perm (Or.inr ⟨bc.centerIndex.property.2, bc.centerIndex.property.1⟩)
  let pad := n - (m - 1)
  have hPad2 : 2 ≤ pad := by omega0
  have hPadSum : pad + (m - 1) = n := by omega0
  let w : GraphWalk bc n :=
    { vert := fun s =>
        if hle : s.val ≤ pad then c
        else if hlt : s.val < n then cyc.vert ⟨s.val - pad, by omega0⟩
        else c
      stepAdj := fun s hs => by
        dsimp only
        by_cases h1 : s < pad
        · rw [dite_eq_left (by omega0), dite_eq_left (by omega0)]
          exact hSelf
        · by_cases hEq : s = pad
          · subst hEq
            rw [dite_eq_left (Nat.le_refl _), dite_eq_right (by omega0), dite_eq_left (by omega0)]
            have h0 := cyc.edge_step ⟨0, by omega0⟩ (by change 0 + 1 < cyc.len; omega0)
            rw [cyc.start_eq] at h0
            have hIdx : (⟨(⟨0, by omega0⟩ : Fin cyc.len).val + 1,
                by change (0 : Nat) + 1 < cyc.len; omega0⟩ : Fin cyc.len) =
                ⟨pad + 1 - pad, by omega0⟩ := Fin.ext (by
                  change (0 : Nat) + 1 = pad + 1 - pad; omega0)
            rw [hIdx] at h0; exact h0
          · rw [dite_eq_right (by omega0), dite_eq_left hs, dite_eq_right (by omega0)]
            by_cases hNext : s + 1 < n
            · rw [dite_eq_left hNext]
              have hStep := cyc.edge_step ⟨s - pad, by omega0⟩ (by change (s - pad) + 1 < cyc.len; omega0)
              have hIdx : (⟨(s - pad) + 1, by omega0⟩ : Fin cyc.len) = ⟨(s + 1) - pad, by omega0⟩ :=
                Fin.ext (by change (s - pad) + 1 = (s + 1) - pad; omega0)
              rw [hIdx] at hStep; exact hStep
            · rw [dite_eq_right hNext]
              have hLast : (⟨s - pad, by omega0⟩ : Fin cyc.len) = ⟨cyc.len - 1, by omega0⟩ :=
                Fin.ext (by change s - pad = cyc.len - 1; omega0)
              rw [hLast]; exact cyc.edge_close }
  have hV0 : w.vert ⟨0, Nat.zero_lt_succ n⟩ = c := by
    dsimp only [w]; rw [dite_eq_left (Nat.zero_le pad)]
  have hV1 : w.vert ⟨1, by omega0⟩ = c := by
    dsimp only [w]; rw [dite_eq_left (by omega0)]
  have hV2 : w.vert ⟨2, by omega0⟩ = c := by
    dsimp only [w]; rw [dite_eq_left (by omega0)]
  have hVn : w.vert ⟨n, Nat.lt_succ_self n⟩ = c := by
    dsimp only [w]; rw [dite_eq_right (by omega0), dite_eq_right (Nat.lt_irrefl n)]
  have hClosed : w.vert ⟨0, Nat.zero_lt_succ n⟩ = w.vert ⟨n, Nat.lt_succ_self n⟩ :=
    hV0.trans hVn.symm
  have hVPad1 : w.vert ⟨pad + 1, by omega0⟩ = cyc.vert ⟨1, by omega0⟩ := by
    dsimp only [w]
    rw [dite_eq_right (by omega0), dite_eq_left (by omega0)]
    exact congrArg cyc.vert (Fin.ext (by change (pad + 1) - pad = 1; omega0))
  have hOnlyPad1 : ∀ s : Fin (n + 1), s.val ≠ pad + 1 → w.vert s ≠ cyc.vert ⟨1, by omega0⟩ := by
    intro s hNe hEq
    dsimp only [w] at hEq
    by_cases hle : s.val ≤ pad
    · rw [dite_eq_left hle] at hEq
      have h0 := cyc.start_eq.trans hEq
      have hIdx := cyc.distinct ⟨0, by omega0⟩ ⟨1, by omega0⟩ h0
      have hV : (0 : Nat) = 1 := congrArg Fin.val hIdx; nomatch hV
    · rw [dite_eq_right hle] at hEq
      by_cases hlt : s.val < n
      · rw [dite_eq_left hlt] at hEq
        have hIdx := cyc.distinct ⟨s.val - pad, by omega0⟩ ⟨1, by omega0⟩ hEq
        have hV : s.val - pad = 1 := congrArg Fin.val hIdx; omega0
      · rw [dite_eq_right hlt] at hEq
        have h0 := cyc.start_eq.trans hEq
        have hIdx := cyc.distinct ⟨0, by omega0⟩ ⟨1, by omega0⟩ h0
        have hV : (0 : Nat) = 1 := congrArg Fin.val hIdx; nomatch hV
  exact closeLongCycle hm3 hnGt bc c w hClosed hV0 hV1 hV2 (fun d hd1 hd2 => by
    by_cases h1 : pad + 1 + d ≤ n
    · refine ⟨(⟨pad + 1, by omega0⟩, ⟨pad + 1 + d, by omega0⟩), rfl, ?_⟩
      rw [hVPad1]
      intro hEq
      exact hOnlyPad1 ⟨pad + 1 + d, by omega0⟩ (by change pad + 1 + d ≠ pad + 1; omega0) hEq.symm
    · by_cases h2 : d ≤ pad + 1
      · refine ⟨(⟨pad + 1 - d, by omega0⟩, ⟨pad + 1, by omega0⟩),
          by change pad + 1 = (pad + 1 - d) + d; omega0, ?_⟩
        rw [hVPad1]
        exact hOnlyPad1 ⟨pad + 1 - d, by omega0⟩ (by change pad + 1 - d ≠ pad + 1; omega0)
      · refine ⟨(⟨0, by omega0⟩, ⟨d, by omega0⟩), by change d = 0 + d; omega0, ?_⟩
        rw [hV0]
        dsimp only [w]
        rw [dite_eq_right (by omega0), dite_eq_left hd2]
        intro hEq
        have h0 := cyc.start_eq.trans hEq
        have hIdx := cyc.distinct ⟨0, by omega0⟩ ⟨d - pad, by omega0⟩ h0
        have hV : (0 : Nat) = d - pad := congrArg Fin.val hIdx; omega0)

/-- Helper lemma encapsulating the `Exists` witness for `findShortestReturnCycle` on an odd cycle
so no existential hypothesis remains in scope for downstream `omega0` calls. -/
private theorem odd_return_witness {P : CoordinatePolynomial} {m : Nat}
    (hm2 : 2 ≤ m) (hOddM : m % 2 = 1) (bc : RatBracketCycle P m) :
    ∃ v : Fin (m - 1), v ≠ bc.centerIndex.val ∧
      Purelib.Dynamics.Interval.Sharkovsky.reachableIn (permAdj bc.perm) bc.centerIndex.val (m - 1) v = true ∧
      permAdj bc.perm v bc.centerIndex.val = true := by
  let c := bc.centerIndex.val
  have hSame := odd_has_sameSide hm2 hOddM bc.perm bc.perm_inj c
  have hRet := sameSide_implies_returnEdge hm2 bc.perm c
    bc.centerIndex.property.1 bc.centerIndex.property.2 hSame
  have hReach := all_reachable_from_center hm2 bc.perm bc.laws.perm_trans c
    bc.centerIndex.property.1 bc.centerIndex.property.2
  exact hRet.elim (fun v hv => ⟨v, hv.1, hReach v, hv.2⟩)

/-- Helper lemma encapsulating the `Exists` witness for `findShortestReturnCycle` given a same-side point. -/
private theorem sameSide_return_witness {P : CoordinatePolynomial} {m : Nat}
    (hm2 : 2 ≤ m) (bc : RatBracketCycle P m) (z : Fin ((m - 1) + 1))
    (hz : (z.val ≤ bc.centerIndex.val.val ∧ (bc.perm z).val ≤ bc.centerIndex.val.val) ∨
          (bc.centerIndex.val.val + 1 ≤ z.val ∧ bc.centerIndex.val.val + 1 ≤ (bc.perm z).val)) :
    ∃ v : Fin (m - 1), v ≠ bc.centerIndex.val ∧
      Purelib.Dynamics.Interval.Sharkovsky.reachableIn (permAdj bc.perm) bc.centerIndex.val (m - 1) v = true ∧
      permAdj bc.perm v bc.centerIndex.val = true := by
  let c := bc.centerIndex.val
  have hRet := sameSide_implies_returnEdge hm2 bc.perm c
    bc.centerIndex.property.1 bc.centerIndex.property.2 ⟨z, hz⟩
  have hReach := all_reachable_from_center hm2 bc.perm bc.laws.perm_trans c
    bc.centerIndex.property.1 bc.centerIndex.property.2
  exact hRet.elim (fun v hv => ⟨v, hv.1, hReach v, hv.2⟩)

/-- Fuel-recursive odd-period Sharkovsky realization (`3 ≤ m ≤ fuel`, `m` odd):
either a strictly shorter odd cycle `< m` is found (decreasing `fuel`), or `cyc.len = m - 1`
and Stefan back-edges / self-loops close `n` directly. -/
private def realizeOddFlooredAux :
    (fuel : Nat) → {P : CoordinatePolynomial} → {m : Nat} →
    (hm3 : 3 ≤ m) → (hOddM : m % 2 = 1) → (hLe : m ≤ fuel) →
    (bc : RatBracketCycle P m) → (n : Nat) → (hGt : SharkovskyGt m n) →
    FlooredPeriodicBracket P n
  | 0, _, m, hm3, _, hLe, _, _, _ => False.elim (by omega0)
  | fuel + 1, P, m, hm3, hOddM, hLe, bc, n, hGt =>
      if hn1 : n = 1 then
        hn1 ▸ FlooredPeriodicBracket.ofPeriodOne bc.realizeFixedPoint
      else
        have hm2 : 2 ≤ m := by omega0
        let c := bc.centerIndex.val
        have hCUp := bc.centerIndex.property.1
        have hCDown := bc.centerIndex.property.2
        have hSelf : permAdj bc.perm c c = true :=
          permAdj_of_bounds bc.perm (Or.inr ⟨hCDown, hCUp⟩)
        let cyc := findShortestReturnCycle (permAdj bc.perm) c (m - 1)
          (odd_return_witness hm2 hOddM bc)
        if hShort : cyc.len < m - 1 then
          if hOddL : cyc.len % 2 = 1 then
            have hL3 : 3 ≤ cyc.len := by have := cyc.twoLe; omega0
            let fpbSmall := closeShortOddCycle bc cyc (by omega0)
            let bcSmall := flooredToBracketCycle (by omega0) fpbSmall
            if hEq : cyc.len = n then
              hEq ▸ fpbSmall
            else
              have hGtSmall : SharkovskyGt cyc.len n := by
                have hCases := (odd_sharkovskyGt_cases hOddM hGt).2
                rcases hCases with rfl | hEvenN | ⟨hOddN, hmLtN⟩
                · exact False.elim (hn1 rfl)
                · exact sharkovskyGt_of_odd hOddL hL3 hGt.2.1 (Or.inr (Or.inl hEvenN))
                · exact sharkovskyGt_of_odd hOddL hL3 hGt.2.1 (Or.inr (Or.inr ⟨hOddN, by omega0⟩))
              realizeOddFlooredAux fuel hL3 hOddL (by omega0) bcSmall n hGtSmall
          else
            have hEvenL : cyc.len % 2 = 0 := by
              have hlt := Nat.mod_lt cyc.len (by decide : 0 < 2); omega0
            have hL1Odd : (cyc.len + 1) % 2 = 1 := by omega0
            have hL13 : 3 ≤ cyc.len + 1 := by have := cyc.twoLe; omega0
            have hL1LtM : cyc.len + 1 < m := by omega0
            let fpbSmall := closeShortEvenPlusOne bc hSelf cyc hL1LtM
            let bcSmall := flooredToBracketCycle (by omega0) fpbSmall
            if hEq : cyc.len + 1 = n then
              hEq ▸ fpbSmall
            else
              have hGtSmall : SharkovskyGt (cyc.len + 1) n := by
                have hCases := (odd_sharkovskyGt_cases hOddM hGt).2
                rcases hCases with rfl | hEvenN | ⟨hOddN, hmLtN⟩
                · exact False.elim (hn1 rfl)
                · exact sharkovskyGt_of_odd hL1Odd hL13 hGt.2.1 (Or.inr (Or.inl hEvenN))
                · exact sharkovskyGt_of_odd hL1Odd hL13 hGt.2.1 (Or.inr (Or.inr ⟨hOddN, by omega0⟩))
              realizeOddFlooredAux fuel hL13 hL1Odd (by omega0) bcSmall n hGtSmall
        else
          have hFull : cyc.len = m - 1 := by have := cyc.lenLe; omega0
          if hnLt : n < m then
            have hEvenN : n % 2 = 0 := by
              rcases (odd_sharkovskyGt_cases hOddM hGt).2 with rfl | hEv | ⟨_, hGtN⟩
              · exact False.elim (hn1 rfl)
              · exact hEv
              · omega0
            closeStefanEven hm3 hOddM bc cyc hFull (by have := hGt.2.1; omega0) hEvenN hnLt
          else
            have hnGt : m < n := by
              by_cases hEq : m = n
              · exact False.elim (SharkovskyGt.irrefl m (hEq ▸ hGt))
              · omega0
            closeStefanLong hm3 bc cyc hFull hnGt

/-- Odd-period Sharkovsky forcing on a `RatBracketCycle P m` (`3 ≤ m`, `m` odd). -/
def realizeOddFloored {P : CoordinatePolynomial} {m : Nat}
    (hm3 : 3 ≤ m) (hOddM : m % 2 = 1) (bc : RatBracketCycle P m)
    (n : Nat) (hGt : SharkovskyGt m n) : FlooredPeriodicBracket P n :=
  realizeOddFlooredAux m hm3 hOddM (Nat.le_refl m) bc n hGt

/-! ### Finite Euclidean factor stripping and Bézout lifting from `P^[2]` -/

set_option genInjectivity false in
/-- A single divisor factor of `f` extracted during Euclidean stripping. -/
private structure DivFactor (f : CoordinatePolynomial) where
  div : CoordinatePolynomial
  cof : CoordinatePolynomial
  divEq : ∀ x : Rational, f.eval x = div.eval x * cof.eval x

/-- Evaluate the finite product of divisor factors at `x`. -/
private def evalProd {f : CoordinatePolynomial} : List (DivFactor f) → Rational → Rational
  | [], _ => 1
  | e :: es, x => e.div.eval x * evalProd es x

set_option genInjectivity false in
/-- Result of stripping all common factors of `f` from a nonzero polynomial `g`. -/
private structure StripResult (f g : CoordinatePolynomial) where
  factors : List (DivFactor f)
  rem : CoordinatePolynomial
  remNonzero : rem.isZero = false
  prodEq : ∀ x : Rational, g.eval x = evalProd factors x * rem.eval x
  coprime : Bezout.Basic.CoprimeCertificate f rem

/-- Fuel-bounded finite Euclidean stripping of all common factors of `f` from `g`. -/
private def stripFactorAux (f : CoordinatePolynomial) :
    (fuel : Nat) → (g : CoordinatePolynomial) → g.isZero = false → g.natDegree ≤ fuel →
    StripResult f g
  | 0, g, hg, hdeg => by
      let res := Dense.GCD.extendedGCD f g
      have hGcdNz : res.gcd.isZero = false := res.nonzero (Or.inr hg)
      have hDeg0 : res.gcd.natDegree = 0 := by
        have hle := res.degreeLeRight hg; omega0
      exact
        { factors := []
          rem := g
          remNonzero := hg
          prodEq := fun x => by dsimp only [evalProd]; ring1
          coprime := Bezout.certificateOfConstantGCD f g hGcdNz hDeg0 }
  | fuel + 1, g, hg, hdeg => by
      let res := Dense.GCD.extendedGCD f g
      have hGcdNz : res.gcd.isZero = false := res.nonzero (Or.inr hg)
      by_cases hDeg0 : res.gcd.natDegree = 0
      · exact
          { factors := []
            rem := g
            remNonzero := hg
            prodEq := fun x => by dsimp only [evalProd]; ring1
            coprime := Bezout.certificateOfConstantGCD f g hGcdNz hDeg0 }
      · have hGcdPos : 0 < res.gcd.natDegree := Nat.pos_of_ne_zero hDeg0
        have hGNormNz : g.normalize.isZero = false := by
          rw [DensePolynomial.isZero_normalize]; exact hg
        have hFact : Factorization g.normalize res.gcd res.qFactor := by
          apply Factorization.factorizationOfEvals
          intro x
          rw [DensePolynomial.eval_normalize]
          exact res.qIdentity x
        have hQNz : res.qFactor.isZero = false :=
          Factorization.right_isZero_false hGNormNz (DensePolynomial.normalize_normalize g) hFact
        have hDegAdd : res.gcd.natDegree + res.qFactor.natDegree = g.normalize.natDegree :=
          Factorization.factor_natDegree_add hGNormNz (DensePolynomial.normalize_normalize g)
            hGcdNz hQNz hFact
        rw [DensePolynomial.natDegree_normalize] at hDegAdd
        have hQDegLe : res.qFactor.natDegree ≤ fuel := by omega0
        let tail := stripFactorAux f fuel res.qFactor hQNz hQDegLe
        let entry : DivFactor f :=
          { div := res.gcd
            cof := res.pFactor
            divEq := res.pIdentity }
        exact
          { factors := entry :: tail.factors
            rem := tail.rem
            remNonzero := tail.remNonzero
            prodEq := fun x => by
              dsimp only [evalProd, entry]
              rw [res.qIdentity x, tail.prodEq x]
              ring1
            coprime := tail.coprime }

/-- Strip all common factors of `f` from a nonzero polynomial `g`. -/
private def stripFactor (f g : CoordinatePolynomial) (hg : g.isZero = false) :
    StripResult f g :=
  stripFactorAux f g.natDegree g hg (Nat.le_refl _)

set_option genInjectivity false in
/-- A divisor factor equipped with a weak `SignChange` on `I`. -/
private structure DivisorSignChange (f : CoordinatePolynomial) (I : Interval.Bounds) where
  entry : DivFactor f
  sc : SignChange entry.div I

/-- For ANY list `fs` of divisor factors of `f` and any interval `I`:
either some `e ∈ fs` has a weak `SignChange e.div I` (including vanishing at an endpoint),
or EVERY `e ∈ fs` has the same strict sign at `I.lower` and `I.upper`, so `evalProd fs`
has the same strict sign at `I.lower` and `I.upper`. -/
private def findDivisorSignChange {f : CoordinatePolynomial} (I : Interval.Bounds) :
    (fs : List (DivFactor f)) →
    DivisorSignChange f I ⊕
      PLift ((0 < evalProd fs I.lower ∧ 0 < evalProd fs I.upper) ∨
       (evalProd fs I.lower < 0 ∧ evalProd fs I.upper < 0))
  | [] => Sum.inr ⟨Or.inl ⟨by change (0 : Rational) < 1; decide, by change (0 : Rational) < 1; decide⟩⟩
  | e :: es =>
      if hL0 : e.div.eval I.lower ≤ 0 then
        if hU0 : 0 ≤ e.div.eval I.upper then
          Sum.inl ⟨e, .up hL0 hU0⟩
        else if hLge : 0 ≤ e.div.eval I.lower then
          Sum.inl ⟨e, .down hLge (le_of_not_ge hU0)⟩
        else
          have hLneg : e.div.eval I.lower < 0 := lt_of_not_ge hLge
          have hUneg : e.div.eval I.upper < 0 := lt_of_not_ge hU0
          match findDivisorSignChange I es with
          | Sum.inl found => Sum.inl found
          | Sum.inr ⟨hSame⟩ =>
              Sum.inr ⟨by
                rcases hSame with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
                · exact Or.inr ⟨opp_sign_mul_neg (Or.inl ⟨hLneg, hs1⟩),
                    opp_sign_mul_neg (Or.inl ⟨hUneg, hs2⟩)⟩
                · exact Or.inl ⟨same_sign_mul_pos (Or.inr ⟨hLneg, hs1⟩),
                    same_sign_mul_pos (Or.inr ⟨hUneg, hs2⟩)⟩⟩
      else
        have hLpos : 0 < e.div.eval I.lower := lt_of_not_ge hL0
        if hU0 : e.div.eval I.upper ≤ 0 then
          Sum.inl ⟨e, .down hLpos.le hU0⟩
        else
          have hUpos : 0 < e.div.eval I.upper := lt_of_not_ge hU0
          match findDivisorSignChange I es with
          | Sum.inl found => Sum.inl found
          | Sum.inr ⟨hSame⟩ =>
              Sum.inr ⟨by
                rcases hSame with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
                · exact Or.inl ⟨same_sign_mul_pos (Or.inl ⟨hLpos, hs1⟩),
                    same_sign_mul_pos (Or.inl ⟨hUpos, hs2⟩)⟩
                · exact Or.inr ⟨opp_sign_mul_neg (Or.inr ⟨hLpos, hs1⟩),
                    opp_sign_mul_neg (Or.inr ⟨hUpos, hs2⟩)⟩⟩

/-- Maximum product `C_j * L_j` (cofactor bound times divisor Lipschitz bound) over `fs` on `I`. -/
private def maxFactorScale {f : CoordinatePolynomial} (I : Interval.Bounds) :
    List (DivFactor f) → Rational
  | [] => 1
  | e :: es => max (polyAbsBound e.cof I * linearLipschitz e.div I) (maxFactorScale I es)

private theorem one_le_maxFactorScale {f : CoordinatePolynomial} (I : Interval.Bounds) :
    ∀ fs : List (DivFactor f), 1 ≤ maxFactorScale I fs
  | [] => le_rfl
  | _ :: es => (one_le_maxFactorScale I es).trans (Basic.le_max_right _ _)

/-- If `|f(x)| ≥ c > 0` on `J ⊆ I` and `J.width * maxFactorScale I fs < c`, then
`evalProd fs` has the same strict sign at `J.lower` and `J.upper`. -/
private theorem evalProd_same_sign_of_f_bound {f : CoordinatePolynomial}
    (I J : Interval.Bounds) (hRef : J.Refines I) {c : Rational} (hc : 0 < c)
    (hf : ∀ x : Rational, J.Contains x → c ≤ absDiff (f.eval x) 0) :
    ∀ (fs : List (DivFactor f)),
      J.width * maxFactorScale I fs < c →
      (0 < evalProd fs J.lower ∧ 0 < evalProd fs J.upper) ∨
      (evalProd fs J.lower < 0 ∧ evalProd fs J.upper < 0)
  | [], _ => Or.inl ⟨by change (0 : Rational) < 1; decide, by change (0 : Rational) < 1; decide⟩
  | e :: es, hSmall => by
      have hScaleHead : polyAbsBound e.cof I * linearLipschitz e.div I ≤ maxFactorScale I (e :: es) :=
        Basic.le_max_left _ _
      have hScaleTail : maxFactorScale I es ≤ maxFactorScale I (e :: es) :=
        Basic.le_max_right _ _
      have hTailSmall : J.width * maxFactorScale I es < c :=
        lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_left_direct hScaleTail J.width_nonneg) hSmall
      have hHeadSmall : J.width * (polyAbsBound e.cof I * linearLipschitz e.div I) < c :=
        lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_left_direct hScaleHead J.width_nonneg) hSmall
      let C := polyAbsBound e.cof I
      have hC1 : 1 ≤ C := one_le_polyAbsBound e.cof I
      have hCpos : 0 < C := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hC1
      have hcCpos : 0 < c / C := Field.div_pos_direct hc hCpos
      have hDivBound : ∀ {x : Rational}, J.Contains x → c / C ≤ absDiff (e.div.eval x) 0 := by
        intro x hx
        have hfx := hf x hx
        rw [e.divEq x, absDiff_mul_zero] at hfx
        have hxI : I.Contains x := ⟨hRef.1.trans hx.1, hx.2.trans hRef.2⟩
        have hcof : absDiff (e.cof.eval x) 0 ≤ C := absDiff_eval_zero_le_polyAbsBound e.cof I hxI
        have hmul : absDiff (e.div.eval x) 0 * absDiff (e.cof.eval x) 0 ≤
            absDiff (e.div.eval x) 0 * C :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct hcof (absDiff_nonneg _ 0)
        exact (Field.div_le_iff_pos hCpos).mpr (hfx.trans hmul)
      have hLoInI : I.Contains J.lower := ⟨hRef.1, J.valid.trans hRef.2⟩
      have hHiInI : I.Contains J.upper := ⟨hRef.1.trans J.valid, hRef.2⟩
      have hDiff : absDiff (e.div.eval J.upper) (e.div.eval J.lower) < c / C := by
        have hLip := absDiff_eval_le e.div I hHiInI hLoInI
        have hW : absDiff J.upper J.lower = J.width := by
          rw [absDiff_comm]; unfold absDiff Interval.Bounds.width
          rw [ite_eq_left J.valid]
        rw [hW] at hLip
        have hLtC : (linearLipschitz e.div I * J.width) * C < c := by
          have hr : (linearLipschitz e.div I * J.width) * C =
              J.width * (C * linearLipschitz e.div I) := by ring1
          rw [hr]; exact hHeadSmall
        exact lt_of_le_of_lt hLip ((Field.lt_div_iff_pos hCpos).mpr hLtC)
      have hHeadSame := same_sign_of_lower_bound_and_close hcCpos
        (hDivBound ⟨le_rfl, J.valid⟩) (hDivBound ⟨J.valid, le_rfl⟩) hDiff
      have hTailSame := evalProd_same_sign_of_f_bound I J hRef hc hf es hTailSmall
      rcases hHeadSame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hTailSame with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inl ⟨same_sign_mul_pos (Or.inl ⟨h1, t1⟩), same_sign_mul_pos (Or.inl ⟨h2, t2⟩)⟩
        · exact Or.inr ⟨opp_sign_mul_neg (Or.inr ⟨h1, t1⟩), opp_sign_mul_neg (Or.inr ⟨h2, t2⟩)⟩
      · rcases hTailSame with ⟨t1, t2⟩ | ⟨t1, t2⟩
        · exact Or.inr ⟨opp_sign_mul_neg (Or.inl ⟨h1, t1⟩), opp_sign_mul_neg (Or.inl ⟨h2, t2⟩)⟩
        · exact Or.inl ⟨same_sign_mul_pos (Or.inr ⟨h1, t1⟩), same_sign_mul_pos (Or.inr ⟨h2, t2⟩)⟩

/-- Telescoping bound: `|Q^[2*j + 1](x) - Q(x)| ≤ (j : Rational) * M * |Q^[2](x) - x|` when
`M` is a Lipschitz constant for `Q^[s]` (`s ≤ 2 * j + 1`) on `orbitHullS Q I (2 * j + 1)`. -/
private theorem odd_iterate_drift (Q : CoordinatePolynomial) (I : Interval.Bounds)
    (nMax : Nat) (M : Rational) (hMnn : 0 ≤ M)
    (hLip : ∀ s : Nat, s ≤ nMax → ∀ x y : Rational,
      (orbitHullS Q I nMax).Contains x → (orbitHullS Q I nMax).Contains y →
      absDiff ((iterPoly Q s).eval x) ((iterPoly Q s).eval y) ≤ M * absDiff x y)
    {x : Rational} (hx : I.Contains x) :
    ∀ j : Nat, 2 * j + 1 ≤ nMax →
      absDiff ((iterPoly Q (2 * j + 1)).eval x) (Q.eval x) ≤
        (j : Rational) * (M * absDiff ((iterPoly Q 2).eval x) x)
  | 0, _ => by
      have h1 : (iterPoly Q 1).eval x = Q.eval x := by rw [eval_iterPoly]; rfl
      rw [h1, absDiff_self]
      have h0 : ((0 : Nat) : Rational) * (M * absDiff ((iterPoly Q 2).eval x) x) = 0 := by ring1
      rw [h0]
  | j + 1, hj => by
      have hprev := odd_iterate_drift Q I nMax M hMnn hLip hx j (by omega0)
      have hStep : (iterPoly Q (2 * (j + 1) + 1)).eval x =
          (iterPoly Q (2 * j + 1)).eval ((iterPoly Q 2).eval x) := by
        have hEq : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega0
        rw [hEq, eval_iterPoly_add]
      have hxH : (orbitHullS Q I nMax).Contains x := by
        have h0 := orbitHullS_contains Q I 0 nMax (Nat.zero_le _) x hx
        rw [eval_iterPoly] at h0; exact h0
      have hx2H : (orbitHullS Q I nMax).Contains ((iterPoly Q 2).eval x) :=
        orbitHullS_contains Q I 2 nMax (by omega0) x hx
      have hOne : absDiff ((iterPoly Q (2 * (j + 1) + 1)).eval x) ((iterPoly Q (2 * j + 1)).eval x) ≤
          M * absDiff ((iterPoly Q 2).eval x) x := by
        rw [hStep]
        exact hLip (2 * j + 1) (by omega0) ((iterPoly Q 2).eval x) x hx2H hxH
      have htri := absDiff_triangle ((iterPoly Q (2 * (j + 1) + 1)).eval x)
        ((iterPoly Q (2 * j + 1)).eval x) (Q.eval x)
      have hsum := htri.trans (Arithmetic.add_le_add_direct hOne hprev)
      have hcast : (((j + 1 : Nat) : Rational)) = (j : Rational) + 1 :=
        Purelib.Algebra.NatCast.add j 1
      have hr : M * absDiff ((iterPoly Q 2).eval x) x +
          (j : Rational) * (M * absDiff ((iterPoly Q 2).eval x) x) =
          ((j + 1 : Nat) : Rational) * (M * absDiff ((iterPoly Q 2).eval x) x) := by
        rw [hcast]; ring1
      rw [hr] at hsum; exact hsum

/-- Any `FlooredPeriodicBracket Q n'` (`n' ≥ 3` odd) forces `(returnPoly Q n').isZero = false`
(using the forced period-2 bracket `orb2` of `Q` via `realizeOddFloored`). -/
private theorem returnPoly_sq_isZero_false {P : CoordinatePolynomial} {n' : Nat}
    (hn'3 : 3 ≤ n') (hOdd : n' % 2 = 1)
    (orbSq : FlooredPeriodicBracket (iterPoly P 2) n') :
    (returnPoly P (2 * n')).isZero = false := by
  let Q := iterPoly P 2
  let bcSq := flooredToBracketCycle (by omega0 : 2 ≤ n') orbSq
  let orb2 := realizeOddFloored hn'3 hOdd bcSq 2
    (sharkovskyGt_of_odd hOdd hn'3 (by decide) (Or.inr (Or.inl rfl)))
  let I₂ := orb2.orb.bracket
  let ⟨eta, hetaPos, hfl1⟩ := orb2.floors 1 (by decide) (by decide)
  let H₂ := orbitHullS Q I₂ n'
  let M₂ := maxIterLipschitz Q H₂ n'
  have hM₂1 : 1 ≤ M₂ := one_le_maxIterLipschitz Q H₂ n'
  have hM₂pos : 0 < M₂ := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM₂1
  let L₂ := linearLipschitz (returnPoly Q 2) I₂
  have hL₂pos : 0 < L₂ := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz _ _)
  let k := n' / 2
  have hk2 : 2 * k + 1 = n' := by
    have hd := Data.Nat.Division.mod_add_div n' 2
    rw [hOdd] at hd; omega0
  let k1 : Rational := (k : Rational) + 1
  have hkNn : (0 : Rational) ≤ (k : Rational) := Fraction.Cast.Order.natCast_le_direct (Nat.zero_le k)
  have hk1Pos : 0 < k1 :=
    lt_of_lt_of_le (by decide : (0 : Rational) < 1)
      (by
        have h := Arithmetic.add_le_add_right_direct hkNn (1 : Rational)
        have hl : (0 : Rational) + 1 = 1 := by ring1
        rw [hl] at h; exact h)
  let denom : Rational := 2 * k1 * M₂ * L₂
  have hDenPos : 0 < denom :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct
      (Arithmetic.mul_pos_direct (by decide) hk1Pos) hM₂pos) hL₂pos
  let target : Rational := eta / denom
  have htPos : 0 < target := Field.div_pos_direct hetaPos hDenPos
  let ⟨steps, hSteps⟩ := bisectionDepth I₂.width target htPos
  let ref := SignChange.refineSteps steps orb2.orb.signChange
  let x := ref.sub.lower
  have hxJ : ref.sub.Contains x := ⟨le_rfl, ref.sub.valid⟩
  have hxI : I₂.Contains x := ⟨ref.refines.1, ref.sub.valid.trans ref.refines.2⟩
  have hJw : ref.sub.width < target := by
    have h2pos := Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) steps
    have h1 : ref.sub.width * (2 : Rational) ^ steps < target * (2 : Rational) ^ steps := by
      rw [ref.widthEq]; exact hSteps
    by_cases hle : target ≤ ref.sub.width
    · exfalso; exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hle h2pos.le) h1)
    · exact lt_of_not_ge hle
  have hRet2 : absDiff ((iterPoly Q 2).eval x) x ≤ L₂ * ref.sub.width := by
    rw [absDiff_eq_absDiff_zero (eval_returnPoly Q 2 x).symm]
    exact absDiff_eval_le_of_signChange_ref ref.refines ref.signChange hxJ
  have hDrift := odd_iterate_drift Q I₂ n' M₂ hM₂pos.le
    (fun s hs a b ha hb => iter_absDiff_le_max Q H₂ n' s hs ha hb) hxI k (by omega0)
  rw [hk2] at hDrift
  have hDriftLt : absDiff ((iterPoly Q n').eval x) (Q.eval x) < eta / 2 := by
    have h1 : (k : Rational) ≤ k1 := le_add_nn (by decide : (0 : Rational) ≤ 1)
    have h2 : (k : Rational) * (M₂ * absDiff ((iterPoly Q 2).eval x) x) ≤
        k1 * (M₂ * (L₂ * ref.sub.width)) := by
      have ha := Arithmetic.mul_le_mul_of_nonneg_left_direct hRet2 hM₂pos.le
      have hb := Arithmetic.mul_le_mul_of_nonneg_left_direct ha hkNn
      have hc := Arithmetic.mul_le_mul_of_nonneg_right_direct h1
        (Arithmetic.mul_nonneg_direct hM₂pos.le (Arithmetic.mul_nonneg_direct hL₂pos.le ref.sub.width_nonneg))
      exact hb.trans hc
    have h3 : k1 * (M₂ * (L₂ * ref.sub.width)) < k1 * (M₂ * (L₂ * target)) :=
      Arithmetic.mul_lt_mul_of_pos_left_direct hk1Pos
        (Arithmetic.mul_lt_mul_of_pos_left_direct hM₂pos
          (Arithmetic.mul_lt_mul_of_pos_left_direct hL₂pos hJw))
    have hEq : k1 * (M₂ * (L₂ * target)) = eta / 2 := by
      dsimp only [target, denom]
      have hKMLpos : 0 < k1 * M₂ * L₂ :=
        Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct hk1Pos hM₂pos) hL₂pos
      have hr1 : 2 * k1 * M₂ * L₂ = 2 * (k1 * M₂ * L₂) := by ring1
      have hr2 : k1 * (M₂ * (L₂ * (eta / (2 * (k1 * M₂ * L₂))))) =
          (k1 * M₂ * L₂) * (eta / (2 * (k1 * M₂ * L₂))) := by ring1
      rw [hr1, hr2]
      exact mul_div_mul_right_pos (by decide) hKMLpos
    rw [hEq] at h3
    exact lt_of_le_of_lt (hDrift.trans h2) h3
  have hQ1 : eta ≤ absDiff (Q.eval x) x := by
    have h := hfl1 x hxI
    rw [eval_iterPoly] at h; exact h
  have hNe0 : (returnPoly P (2 * n')).eval x ≠ 0 := by
    intro hZero
    rw [eval_returnPoly_sq P n' x, eval_returnPoly] at hZero
    have hEqX : (iterPoly Q n').eval x = x := by
      have h1 := congrArg (· + x) hZero
      have hl : (iterPoly Q n').eval x - x + x = (iterPoly Q n').eval x := by ring1
      have hr : (0 : Rational) + x = x := by ring1
      rw [hl, hr] at h1; exact h1
    rw [hEqX, absDiff_comm] at hDriftLt
    have hHalfLt : eta / 2 < eta :=
      (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr (by
        have h2 := Arithmetic.add_lt_add_left_direct hetaPos eta
        have hl : eta + 0 = eta := by ring1
        have hr : eta + eta = eta * 2 := by ring1
        rw [hl, hr] at h2; exact h2)
    exact lt_irrefl eta (lt_of_le_of_lt hQ1 (lt_trans hDriftLt hHalfLt))
  cases hz : (returnPoly P (2 * n')).isZero with
  | false => rfl
  | true => exact False.elim (hNe0 (DensePolynomial.eval_eq_zero_of_isZero hz x))

/-- Floor helper for `0 < d < n'` on `I₀` of a period-`n'` bracket of `P^[2]`:
`|(P^[2])^[d](x) - x| ≥ η` implies `|P^[d](x) - x| ≥ η / (M + 1)`. -/
private theorem lower_floor_from_double {P : CoordinatePolynomial} {I : Interval.Bounds}
    {d : Nat} {eta M : Rational} (hM1 : 1 ≤ M)
    (hLip : ∀ x y : Rational, (orbitHullS P I (2 * d)).Contains x →
      (orbitHullS P I (2 * d)).Contains y →
      absDiff ((iterPoly P d).eval x) ((iterPoly P d).eval y) ≤ M * absDiff x y)
    (hFloor2 : ∀ x : Rational, I.Contains x → eta ≤ absDiff ((iterPoly P (2 * d)).eval x) x)
    {x : Rational} (hx : I.Contains x) :
    eta / (M + 1) ≤ absDiff ((iterPoly P d).eval x) x := by
  have hM1pos : 0 < M + 1 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
    (hM1.trans (le_add_nn (by decide : (0 : Rational) ≤ 1)))
  have h2d : (iterPoly P (2 * d)).eval x = (iterPoly P d).eval ((iterPoly P d).eval x) := by
    have hEq : 2 * d = d + d := by omega0
    rw [hEq, eval_iterPoly_add]
  have htri := absDiff_triangle ((iterPoly P (2 * d)).eval x) ((iterPoly P d).eval x) x
  have h1 : absDiff ((iterPoly P (2 * d)).eval x) ((iterPoly P d).eval x) ≤
      M * absDiff ((iterPoly P d).eval x) x := by
    rw [h2d]
    exact hLip ((iterPoly P d).eval x) x
      (orbitHullS_contains P I d (2 * d) (by omega0) x hx)
      (orbitHullS_contains P I 0 (2 * d) (Nat.zero_le _) x hx |> fun h => by
        rw [eval_iterPoly] at h; exact h)
  have hsum := (hFloor2 x hx).trans (htri.trans (Arithmetic.add_le_add_right_direct h1 _))
  have hr : M * absDiff ((iterPoly P d).eval x) x + absDiff ((iterPoly P d).eval x) x =
      absDiff ((iterPoly P d).eval x) x * (M + 1) := by ring1
  rw [hr] at hsum
  exact (Field.div_le_iff_pos hM1pos).mpr hsum

/-- Floor helper for `n' < d < 2 * n'` on a subinterval `J ⊆ I` where
`|P^[2*n'](x) - x| ≤ eta / (2 * M)`: gives `eta / (2 * (M + 1)) ≤ |P^[d](x) - x|`. -/
private theorem upper_floor_from_double {P : CoordinatePolynomial} {I J : Interval.Bounds}
    (hRef : J.Refines I) {n' d : Nat} (hd1 : n' < d) (_hd2 : d < 2 * n')
    {eta M : Rational} (hM1 : 1 ≤ M)
    (hLipD : ∀ x y : Rational, (orbitHullS P I (2 * d)).Contains x →
      (orbitHullS P I (2 * d)).Contains y →
      absDiff ((iterPoly P d).eval x) ((iterPoly P d).eval y) ≤ M * absDiff x y)
    (hLipRem : ∀ x y : Rational, (orbitHullS P I (2 * n')).Contains x →
      (orbitHullS P I (2 * n')).Contains y →
      absDiff ((iterPoly P (2 * (d - n'))).eval x) ((iterPoly P (2 * (d - n'))).eval y) ≤
        M * absDiff x y)
    (hFloorRem : ∀ x : Rational, I.Contains x →
      eta ≤ absDiff ((iterPoly P (2 * (d - n'))).eval x) x)
    (hSmallRet : ∀ x : Rational, J.Contains x →
      absDiff ((iterPoly P (2 * n')).eval x) x ≤ eta / (2 * M))
    {x : Rational} (hx : J.Contains x) :
    eta / (2 * (M + 1)) ≤ absDiff ((iterPoly P d).eval x) x := by
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hM1pos : 0 < M + 1 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
    (hM1.trans (le_add_nn (by decide : (0 : Rational) ≤ 1)))
  have h2M1pos : 0 < 2 * (M + 1) := Arithmetic.mul_pos_direct (by decide) hM1pos
  have hxI : I.Contains x := ⟨hRef.1.trans hx.1, hx.2.trans hRef.2⟩
  have hComp : (iterPoly P (2 * d)).eval x =
      (iterPoly P (2 * (d - n'))).eval ((iterPoly P (2 * n')).eval x) := by
    have hEq : 2 * d = 2 * (d - n') + 2 * n' := by omega0
    rw [hEq, eval_iterPoly_add]
  have hMove : absDiff ((iterPoly P (2 * d)).eval x) ((iterPoly P (2 * (d - n'))).eval x) ≤
      eta / 2 := by
    rw [hComp]
    have h1 := hLipRem ((iterPoly P (2 * n')).eval x) x
      (orbitHullS_contains P I (2 * n') (2 * n') (Nat.le_refl _) x hxI)
      (orbitHullS_contains P I 0 (2 * n') (Nat.zero_le _) x hxI |> fun h => by
        rw [eval_iterPoly] at h; exact h)
    have h2 := h1.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (hSmallRet x hx) hMpos.le)
    rw [mul_div_mul_right_pos (by decide) hMpos] at h2
    exact h2
  have hHalf : eta / 2 ≤ absDiff ((iterPoly P (2 * d)).eval x) x := by
    have htri := absDiff_triangle ((iterPoly P (2 * (d - n'))).eval x) ((iterPoly P (2 * d)).eval x) x
    rw [absDiff_comm ((iterPoly P (2 * (d - n'))).eval x) ((iterPoly P (2 * d)).eval x)] at htri
    have hle := (hFloorRem x hxI).trans (htri.trans (Arithmetic.add_le_add_right_direct hMove _))
    have hsub := Arithmetic.add_le_add_direct (le_refl (-(eta / 2))) hle
    have hl : -(eta / 2) + eta = eta / 2 := neg_half_add eta
    have hr : -(eta / 2) + (eta / 2 + absDiff ((iterPoly P (2 * d)).eval x) x) =
        absDiff ((iterPoly P (2 * d)).eval x) x := by ring1
    rw [hl, hr] at hsub; exact hsub
  have h2d : (iterPoly P (2 * d)).eval x = (iterPoly P d).eval ((iterPoly P d).eval x) := by
    have hEq : 2 * d = d + d := by omega0
    rw [hEq, eval_iterPoly_add]
  have htri2 := absDiff_triangle ((iterPoly P (2 * d)).eval x) ((iterPoly P d).eval x) x
  have h1 := hLipD ((iterPoly P d).eval x) x
    (orbitHullS_contains P I d (2 * d) (by omega0) x hxI)
    (orbitHullS_contains P I 0 (2 * d) (Nat.zero_le _) x hxI |> fun h => by
      rw [eval_iterPoly] at h; exact h)
  rw [← h2d] at h1
  have hsum := hHalf.trans (htri2.trans (Arithmetic.add_le_add_right_direct h1 _))
  have hr : M * absDiff ((iterPoly P d).eval x) x + absDiff ((iterPoly P d).eval x) x =
      absDiff ((iterPoly P d).eval x) x * (M + 1) := by ring1
  rw [hr] at hsum
  have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct hsum (by decide : (0 : Rational) ≤ 2)
  have hl2 : 2 * (eta / 2) = eta := two_mul_half eta
  have hr2 : 2 * (absDiff ((iterPoly P d).eval x) x * (M + 1)) =
      absDiff ((iterPoly P d).eval x) x * (2 * (M + 1)) := by ring1
  rw [hl2, hr2] at h2
  exact (Field.div_le_iff_pos h2M1pos).mpr h2

/-- Lift a `FlooredPeriodicBracket (iterPoly P 2) n'` with `n'` EVEN (`≥ 2`) directly
to a `FlooredPeriodicBracket P (2 * n')` by finite bisection. -/
private def liftFromSquareEven {P : CoordinatePolynomial} {n' : Nat}
    (hn'2 : 2 ≤ n') (hEven : n' % 2 = 0)
    (orbSq : FlooredPeriodicBracket (iterPoly P 2) n') :
    FlooredPeriodicBracket P (2 * n') := by
  let I₀ := orbSq.orb.bracket
  let g := returnPoly P (2 * n')
  let scG : SignChange g I₀ :=
    signChangeOfEvalEq orbSq.orb.signChange (eval_returnPoly_sq P n')
  let H := orbitHullS P I₀ (4 * n')
  let M : Rational := maxIterLipschitz P H (4 * n')
  have hM1 : 1 ≤ M := one_le_maxIterLipschitz P H (4 * n')
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hM1pos : 0 < M + 1 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
    (hM1.trans (le_add_nn (by decide : (0 : Rational) ≤ 1)))
  have hLipAll : ∀ (k b : Nat), k ≤ 4 * n' → b ≤ 4 * n' → ∀ x y : Rational,
      (orbitHullS P I₀ b).Contains x → (orbitHullS P I₀ b).Contains y →
      absDiff ((iterPoly P k).eval x) ((iterPoly P k).eval y) ≤ M * absDiff x y := by
    intro k b hk hb x y hx hy
    have hRef := orbitHullS_mono P I₀ b (4 * n') hb
    exact iter_absDiff_le_max P H (4 * n') k hk
      ⟨hRef.1.trans hx.1, hx.2.trans hRef.2⟩ ⟨hRef.1.trans hy.1, hy.2.trans hRef.2⟩
  let ⟨mu, hmuPos, hmuLe⟩ := minFloorBelow n' hn'2 (fun d h1 h2 =>
    let f := orbSq.floors d h1 h2; ⟨f.1, f.2.1⟩)
  let Lg := linearLipschitz g I₀
  have hLgPos : 0 < Lg := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz g I₀)
  have h2Mpos : 0 < 2 * M := Arithmetic.mul_pos_direct (by decide) hMpos
  let target : Rational := mu / (2 * M * Lg)
  have htPos : 0 < target := Field.div_pos_direct hmuPos (Arithmetic.mul_pos_direct h2Mpos hLgPos)
  let ⟨steps, hSteps⟩ := bisectionDepth I₀.width target htPos
  let ref := SignChange.refineSteps steps scG
  let J := ref.sub
  have hJw : J.width < target := by
    have h2pos := Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) steps
    have h1 : J.width * (2 : Rational) ^ steps < target * (2 : Rational) ^ steps := by
      rw [ref.widthEq]; exact hSteps
    by_cases hle : target ≤ J.width
    · exfalso; exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hle h2pos.le) h1)
    · exact lt_of_not_ge hle
  have hSmallG : ∀ x : Rational, J.Contains x →
      absDiff ((iterPoly P (2 * n')).eval x) x ≤ mu / (2 * M) := by
    intro x hx
    rw [absDiff_eq_absDiff_zero (eval_returnPoly P (2 * n') x).symm]
    have h1 := absDiff_eval_le_of_signChange_ref ref.refines ref.signChange hx
    have h2 := h1.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hJw.le hLgPos.le)
    rw [mul_div_mul_right_pos h2Mpos hLgPos] at h2
    exact h2
  have hFloors : ∀ (d : Nat), 0 < d → d < 2 * n' →
      { eta : Rational // 0 < eta ∧ ∀ x : Rational, J.Contains x →
          eta ≤ absDiff ((iterPoly P d).eval x) x } := fun d hd1 hd2 => by
    by_cases hdLt : d < n'
    · let fl := orbSq.floors d hd1 hdLt
      refine ⟨fl.1 / (M + 1), Field.div_pos_direct fl.2.1 hM1pos, fun x hx => ?_⟩
      have hxI : I₀.Contains x := ⟨ref.refines.1.trans hx.1, hx.2.trans ref.refines.2⟩
      exact lower_floor_from_double hM1 (hLipAll d (2 * d) (by omega0) (by omega0))
        (fun y hy => by rw [← eval_iterPoly_sq P d y]; exact fl.2.2 y hy) hxI
    · by_cases hdEq : d = n'
      · have hHalf : 2 * (n' / 2) = n' := by
          have h := Data.Nat.Division.mod_add_div n' 2
          rw [hEven, Nat.zero_add] at h; exact h
        have hkPos : 0 < n' / 2 := by omega0
        have hkLt : n' / 2 < n' := by omega0
        let fl := orbSq.floors (n' / 2) hkPos hkLt
        refine ⟨fl.1, fl.2.1, fun x hx => ?_⟩
        have hxI : I₀.Contains x := ⟨ref.refines.1.trans hx.1, hx.2.trans ref.refines.2⟩
        have hEq : d = 2 * (n' / 2) := by omega0
        rw [hEq, ← eval_iterPoly_sq P (n' / 2) x]
        exact fl.2.2 x hxI
      · have hdGt : n' < d := by omega0
        have h2M1pos : 0 < 2 * (M + 1) := Arithmetic.mul_pos_direct (by decide) hM1pos
        let fl := orbSq.floors (d - n') (by omega0) (by omega0)
        refine ⟨mu / (2 * (M + 1)), Field.div_pos_direct hmuPos h2M1pos, fun x hx => ?_⟩
        exact upper_floor_from_double ref.refines hdGt hd2 hM1
          (hLipAll d (2 * d) (by omega0) (by omega0))
          (hLipAll (2 * (d - n')) (2 * n') (by omega0) (by omega0))
          (fun y hy => by
            rw [← eval_iterPoly_sq P (d - n') y]
            exact (hmuLe (d - n') (by omega0) (by omega0)).trans (fl.2.2 y hy))
          hSmallG hx
  exact
    { orb :=
        { nPos := by omega0
          bracket := J
          signChange := ref.signChange
          minimalPeriod := fun d hd1 hd2 x hx hEq => by
            let ⟨eta, hetaPos, hfl⟩ := hFloors d hd1 hd2
            have hge := hfl x hx
            rw [hEq, absDiff_self] at hge
            exact lt_irrefl 0 (lt_of_lt_of_le hetaPos hge) }
      floors := hFloors }

/-- For `orbSq : FlooredPeriodicBracket (iterPoly P 2) n'` with `n'` ODD (`≥ 3`),
either produces a `RatBracketCycle P n'` (when a divisor of `returnPoly P n'` changes sign on `I₀`),
or produces `FlooredPeriodicBracket P (2 * n')` directly via Bézout clearance. -/
private def liftFromSquareOddOrCycle {P : CoordinatePolynomial} {n' : Nat}
    (hn'3 : 3 ≤ n') (hOdd : n' % 2 = 1)
    (orbSq : FlooredPeriodicBracket (iterPoly P 2) n') :
    RatBracketCycle P n' ⊕ FlooredPeriodicBracket P (2 * n') := by
  let I₀ := orbSq.orb.bracket
  let f := returnPoly P n'
  let g := returnPoly P (2 * n')
  let scG : SignChange g I₀ :=
    signChangeOfEvalEq orbSq.orb.signChange (eval_returnPoly_sq P n')
  have hgNz : g.isZero = false := returnPoly_sq_isZero_false hn'3 hOdd orbSq
  let H := orbitHullS P I₀ (4 * n')
  let M : Rational := maxIterLipschitz P H (4 * n')
  have hM1 : 1 ≤ M := one_le_maxIterLipschitz P H (4 * n')
  have hMpos : 0 < M := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hM1
  have hM1pos : 0 < M + 1 := lt_of_lt_of_le (by decide : (0 : Rational) < 1)
    (hM1.trans (le_add_nn (by decide : (0 : Rational) ≤ 1)))
  have hLipAll : ∀ (k b : Nat), k ≤ 4 * n' → b ≤ 4 * n' → ∀ x y : Rational,
      (orbitHullS P I₀ b).Contains x → (orbitHullS P I₀ b).Contains y →
      absDiff ((iterPoly P k).eval x) ((iterPoly P k).eval y) ≤ M * absDiff x y := by
    intro k b hk hb x y hx hy
    have hRef := orbitHullS_mono P I₀ b (4 * n') hb
    exact iter_absDiff_le_max P H (4 * n') k hk
      ⟨hRef.1.trans hx.1, hx.2.trans hRef.2⟩ ⟨hRef.1.trans hy.1, hy.2.trans hRef.2⟩
  let lowerFloors : (d : Nat) → 0 < d → d < n' →
      { eta : Rational // 0 < eta ∧ ∀ x : Rational, I₀.Contains x →
          eta ≤ absDiff ((iterPoly P d).eval x) x } := fun d hd1 hd2 =>
    let fl := orbSq.floors d hd1 hd2
    ⟨fl.1 / (M + 1), Field.div_pos_direct fl.2.1 hM1pos, fun x hx =>
      lower_floor_from_double hM1 (hLipAll d (2 * d) (by omega0) (by omega0))
        (fun y hy => by rw [← eval_iterPoly_sq P d y]; exact fl.2.2 y hy) hx⟩
  let sr := stripFactor f g hgNz
  match findDivisorSignChange I₀ sr.factors with
  | Sum.inl found =>
      exact Sum.inl (RatBracketCycle.ofSignChangeDivisor (by omega0 : 2 ≤ n')
        (f := found.entry.div) (cofac := found.entry.cof) (I₀ := I₀)
        found.entry.divEq found.sc lowerFloors)
  | Sum.inr ⟨hProdSame⟩ =>
      -- `evalProd sr.factors` has the same strict sign at `I₀.lower` and `I₀.upper`,
      -- so dividing weak `SignChange g I₀` by that strict sign gives weak `SignChange sr.rem I₀`!
      let scRem : SignChange sr.rem I₀ := signChangeOfOr (by
        have hEqL := sr.prodEq I₀.lower
        have hEqU := sr.prodEq I₀.upper
        have hSignCancelPos : ∀ {p r : Rational}, 0 < p → (p * r ≤ 0 → r ≤ 0) ∧ (0 ≤ p * r → 0 ≤ r) :=
          fun {p r} hp =>
            ⟨fun hle => by
              by_cases hr : r ≤ 0
              · exact hr
              · exfalso; exact lt_irrefl 0 (lt_of_lt_of_le (Arithmetic.mul_pos_direct hp (lt_of_not_ge hr)) hle),
             fun hge => by
              by_cases hr : 0 ≤ r
              · exact hr
              · exfalso; exact lt_irrefl 0 (lt_of_le_of_lt hge (opp_sign_mul_neg (Or.inr ⟨hp, lt_of_not_ge hr⟩)))⟩
        have hSignCancelNeg : ∀ {p r : Rational}, p < 0 → (p * r ≤ 0 → 0 ≤ r) ∧ (0 ≤ p * r → r ≤ 0) :=
          fun {p r} hp =>
            ⟨fun hle => by
              by_cases hr : 0 ≤ r
              · exact hr
              · exfalso; exact lt_irrefl 0 (lt_of_lt_of_le (same_sign_mul_pos (Or.inr ⟨hp, lt_of_not_ge hr⟩)) hle),
             fun hge => by
              by_cases hr : r ≤ 0
              · exact hr
              · exfalso; exact lt_irrefl 0 (lt_of_le_of_lt hge (opp_sign_mul_neg (Or.inl ⟨hp, lt_of_not_ge hr⟩)))⟩
        rcases hProdSame with ⟨pL, pU⟩ | ⟨pL, pU⟩
        · cases scG with
          | up gL gU =>
              rw [hEqL] at gL; rw [hEqU] at gU
              exact Or.inl ⟨(hSignCancelPos pL).1 gL, (hSignCancelPos pU).2 gU⟩
          | down gL gU =>
              rw [hEqL] at gL; rw [hEqU] at gU
              exact Or.inr ⟨(hSignCancelPos pL).2 gL, (hSignCancelPos pU).1 gU⟩
        · cases scG with
          | up gL gU =>
              rw [hEqL] at gL; rw [hEqU] at gU
              exact Or.inr ⟨(hSignCancelNeg pL).1 gL, (hSignCancelNeg pU).2 gU⟩
          | down gL gU =>
              rw [hEqL] at gL; rw [hEqU] at gU
              exact Or.inl ⟨(hSignCancelNeg pL).2 gL, (hSignCancelNeg pU).1 gU⟩)
      let ⟨mu, hmuPos, hmuLe⟩ := minFloorBelow n' (by omega0) (fun d h1 h2 =>
        let fl := orbSq.floors d h1 h2; ⟨fl.1, fl.2.1⟩)
      let U := polyAbsBound sr.coprime.left I₀
      let V := polyAbsBound sr.coprime.right I₀
      let Lr := linearLipschitz sr.rem I₀
      let S := maxFactorScale I₀ sr.factors
      have hUpos : 0 < U := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_polyAbsBound _ _)
      have hVpos : 0 < V := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_polyAbsBound _ _)
      have hLrPos : 0 < Lr := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_linearLipschitz _ _)
      have hSpos : 0 < S := lt_of_lt_of_le (by decide : (0 : Rational) < 1) (one_le_maxFactorScale I₀ sr.factors)
      have h2Mpos : 0 < 2 * M := Arithmetic.mul_pos_direct (by decide) hMpos
      have h2Upos : 0 < 2 * U := Arithmetic.mul_pos_direct (by decide) hUpos
      have h2Vpos : 0 < 2 * V := Arithmetic.mul_pos_direct (by decide) hVpos
      let Bprod : Rational := sr.factors.foldr (fun e acc => polyAbsBound e.div I₀ * acc) 1
      have hBprod1 : 1 ≤ Bprod := by
        dsimp only [Bprod]
        induction sr.factors with
        | nil => exact le_rfl
        | cons e es ih =>
            have h1 := one_le_polyAbsBound e.div I₀
            have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct ih ((by decide : (0 : Rational) ≤ 1).trans h1)
            have hr : polyAbsBound e.div I₀ * 1 = polyAbsBound e.div I₀ := by ring1
            rw [hr] at h2; exact h1.trans h2
      have hBprodPos : 0 < Bprod := lt_of_lt_of_le (by decide : (0 : Rational) < 1) hBprod1
      have hEvalProdBound : ∀ x : Rational, I₀.Contains x → absDiff (evalProd sr.factors x) 0 ≤ Bprod := by
        intro x hx
        dsimp only [Bprod]
        induction sr.factors with
        | nil =>
            dsimp only [evalProd]; unfold absDiff
            rw [ite_eq_right (by decide)]
            have hr : (1 : Rational) - 0 = 1 := by ring1
            rw [hr]; exact le_rfl
        | cons e es ih =>
            dsimp only [evalProd, List.foldr]
            rw [absDiff_mul_zero]
            have h1 := absDiff_eval_zero_le_polyAbsBound e.div I₀ hx
            have h2 := Arithmetic.mul_le_mul_of_nonneg_right_direct h1 (absDiff_nonneg (evalProd es x) 0)
            have h3 := Arithmetic.mul_le_mul_of_nonneg_left_direct ih
              ((by decide : (0 : Rational) ≤ 1).trans (one_le_polyAbsBound e.div I₀))
            exact h2.trans h3
      let t1 : Rational := 1 / (2 * V * Lr)
      let t2 : Rational := mu / (2 * M * (Bprod * Lr))
      let t3 : Rational := 1 / (2 * U * S)
      have hBLpos : 0 < Bprod * Lr := Arithmetic.mul_pos_direct hBprodPos hLrPos
      have ht1Pos : 0 < t1 := Field.div_pos_direct (by decide) (Arithmetic.mul_pos_direct h2Vpos hLrPos)
      have ht2Pos : 0 < t2 := Field.div_pos_direct hmuPos (Arithmetic.mul_pos_direct h2Mpos hBLpos)
      have ht3Pos : 0 < t3 := Field.div_pos_direct (by decide) (Arithmetic.mul_pos_direct h2Upos hSpos)
      let target : Rational := min t1 (min t2 t3)
      have htPos : 0 < target := Basic.lt_min ht1Pos (Basic.lt_min ht2Pos ht3Pos)
      let ⟨steps, hSteps⟩ := bisectionDepth I₀.width target htPos
      let ref := SignChange.refineSteps steps scRem
      let J := ref.sub
      have hJw : J.width < target := by
        have h2pos := Arithmetic.pow_pos_direct (by decide : (0 : Rational) < 2) steps
        have h1 : J.width * (2 : Rational) ^ steps < target * (2 : Rational) ^ steps := by
          rw [ref.widthEq]; exact hSteps
        by_cases hle : target ≤ J.width
        · exfalso; exact lt_irrefl _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_of_nonneg_right_direct hle h2pos.le) h1)
        · exact lt_of_not_ge hle
      have hJw1 : J.width < t1 := lt_of_lt_of_le hJw (Basic.min_le_left _ _)
      have hJw2 : J.width < t2 := lt_of_lt_of_le hJw ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _))
      have hJw3 : J.width < t3 := lt_of_lt_of_le hJw ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))
      have hRemBound : ∀ x : Rational, J.Contains x → absDiff (sr.rem.eval x) 0 ≤ Lr * J.width :=
        fun _ hx => absDiff_eval_le_of_signChange_ref ref.refines ref.signChange hx
      have hFFloor : ∀ x : Rational, J.Contains x → 1 / (2 * U) ≤ absDiff (f.eval x) 0 := by
        intro x hx
        have hxI : I₀.Contains x := ⟨ref.refines.1.trans hx.1, hx.2.trans ref.refines.2⟩
        have hRemLe : absDiff (sr.rem.eval x) 0 ≤ 1 / (2 * V) := by
          have h1 := (hRemBound x hx).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hJw1.le hLrPos.le)
          rw [mul_div_mul_right_pos h2Vpos hLrPos] at h1
          exact h1
        exact bezout_lower_bound (sr.coprime.identity x) hUpos hVpos
          (absDiff_eval_zero_le_polyAbsBound sr.coprime.left I₀ hxI)
          (absDiff_eval_zero_le_polyAbsBound sr.coprime.right I₀ hxI)
          hRemLe
      have hProdSameJ : (0 < evalProd sr.factors J.lower ∧ 0 < evalProd sr.factors J.upper) ∨
          (evalProd sr.factors J.lower < 0 ∧ evalProd sr.factors J.upper < 0) := by
        have hSmall3 : J.width * S < 1 / (2 * U) := by
          have h1 := Arithmetic.mul_lt_mul_of_pos_right_direct hJw3 hSpos
          have hr : t3 * S = S * t3 := by ring1
          rw [hr, mul_div_mul_right_pos h2Upos hSpos] at h1
          exact h1
        exact evalProd_same_sign_of_f_bound I₀ J ref.refines (Field.div_pos_direct (by decide) h2Upos)
          hFFloor sr.factors hSmall3
      let scGJ : SignChange g J :=
        signChangeOfOr (by
          have hRemOr : (sr.rem.eval J.lower ≤ 0 ∧ 0 ≤ sr.rem.eval J.upper) ∨
              (0 ≤ sr.rem.eval J.lower ∧ sr.rem.eval J.upper ≤ 0) :=
            match ref.signChange with
            | .up hl hu => Or.inl ⟨hl, hu⟩
            | .down hl hu => Or.inr ⟨hl, hu⟩
          have h := signChange_mul_of_same_sign hProdSameJ hRemOr
          rw [← sr.prodEq J.lower, ← sr.prodEq J.upper] at h
          exact h)
      have hSmallG : ∀ x : Rational, J.Contains x →
          absDiff ((iterPoly P (2 * n')).eval x) x ≤ mu / (2 * M) := by
        intro x hx
        have hxI : I₀.Contains x := ⟨ref.refines.1.trans hx.1, hx.2.trans ref.refines.2⟩
        rw [absDiff_eq_absDiff_zero (eval_returnPoly P (2 * n') x).symm, sr.prodEq x, absDiff_mul_zero]
        have h1 := Arithmetic.mul_le_mul_of_nonneg_right_direct (hEvalProdBound x hxI)
          (absDiff_nonneg (sr.rem.eval x) 0)
        have h2 := Arithmetic.mul_le_mul_of_nonneg_left_direct
          ((hRemBound x hx).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct hJw2.le hLrPos.le)) hBprodPos.le
        have h3 := h1.trans h2
        have hr : Bprod * (Lr * t2) = (Bprod * Lr) * t2 := by ring1
        rw [hr, mul_div_mul_right_pos h2Mpos hBLpos] at h3
        exact h3
      have hFloors : ∀ (d : Nat), 0 < d → d < 2 * n' →
          { eta : Rational // 0 < eta ∧ ∀ x : Rational, J.Contains x →
              eta ≤ absDiff ((iterPoly P d).eval x) x } := fun d hd1 hd2 => by
        by_cases hdLt : d < n'
        · let fl := lowerFloors d hd1 hdLt
          refine ⟨fl.1, fl.2.1, fun x hx =>
            fl.2.2 x ⟨ref.refines.1.trans hx.1, hx.2.trans ref.refines.2⟩⟩
        · by_cases hdEq : d = n'
          · subst hdEq
            refine ⟨1 / (2 * U), Field.div_pos_direct (by decide) h2Upos, fun x hx => ?_⟩
            rw [absDiff_eq_absDiff_zero (eval_returnPoly P d x).symm]
            exact hFFloor x hx
          · have hdGt : n' < d := by omega0
            have h2M1pos : 0 < 2 * (M + 1) := Arithmetic.mul_pos_direct (by decide) hM1pos
            let fl := orbSq.floors (d - n') (by omega0) (by omega0)
            refine ⟨mu / (2 * (M + 1)), Field.div_pos_direct hmuPos h2M1pos, fun x hx => ?_⟩
            exact upper_floor_from_double ref.refines hdGt hd2 hM1
              (hLipAll d (2 * d) (by omega0) (by omega0))
              (hLipAll (2 * (d - n')) (2 * n') (by omega0) (by omega0))
              (fun y hy => by
                rw [← eval_iterPoly_sq P (d - n') y]
                exact (hmuLe (d - n') (by omega0) (by omega0)).trans (fl.2.2 y hy))
              hSmallG hx
      exact Sum.inr
        { orb :=
            { nPos := by omega0
              bracket := J
              signChange := scGJ
              minimalPeriod := fun d hd1 hd2 x hx hEq => by
                let ⟨eta, hetaPos, hfl⟩ := hFloors d hd1 hd2
                have hge := hfl x hx
                rw [hEq, absDiff_self] at hge
                exact lt_irrefl 0 (lt_of_lt_of_le hetaPos hge) }
          floors := hFloors }

/-- Transport `bc.perm` across an equality of period indices without reverting local context. -/
private theorem perm_cast_val {P : CoordinatePolynomial} {m1 m2 : Nat}
    (h : m1 = m2) (bc : RatBracketCycle P m1) (r : Fin ((m2 - 1) + 1)) :
    ((h ▸ bc).perm r).val = (bc.perm ⟨r.val, by have := r.isLt; omega0⟩).val := by
  subst h; rfl

/-! ### Full Sharkovsky construction on `RatBracketCycle` -/

set_option genInjectivity false in
/-- Helper record for an odd cycle extracted from an even cycle with a same-side vertex. -/
private structure ExtractedOdd (P : CoordinatePolynomial) (m : Nat) where
  period : Nat
  geThree : 3 ≤ period
  odd : period % 2 = 1
  ltM : period < m
  bracket : FlooredPeriodicBracket P period

/-- Fuel-recursive construction of `FlooredPeriodicBracket P n` from any `RatBracketCycle P m`
(`2 ≤ m ≤ fuel`) and `SharkovskyGt m n`. -/
private def constructFlooredAux :
    (fuel : Nat) → {P : CoordinatePolynomial} → {m : Nat} → (hm2 : 2 ≤ m) → (hLe : m ≤ fuel) →
    (bc : RatBracketCycle P m) → (n : Nat) → (hGt : SharkovskyGt m n) →
    FlooredPeriodicBracket P n
  | 0, _, m, hm2, hLe, _, _, _ => False.elim (by omega0)
  | fuel + 1, P, m, hm2, hLe, bc, n, hGt =>
      if hn1 : n = 1 then
        hn1 ▸ FlooredPeriodicBracket.ofPeriodOne bc.realizeFixedPoint
      else if hOddM : m % 2 = 1 then
        realizeOddFloored (by omega0) hOddM bc n hGt
      else
        have hEvenM : m % 2 = 0 := by
          have hlt := Nat.mod_lt m (by decide : 0 < 2); omega0
        have hm4 : 4 ≤ m := by
          by_cases hm2Eq : m = 2
          · have h2n : SharkovskyGt 2 n := hm2Eq ▸ hGt
            exact False.elim (hn1 (eq_one_of_two_sharkovskyGt h2n))
          · omega0
        have hEvenN : n % 2 = 0 := by
          by_cases hOddN : n % 2 = 1
          · have hn3 : 3 ≤ n := by have := hGt.2.1; omega0
            exact False.elim (not_sharkovskyGt_even_odd hEvenM hOddN hn3 hGt)
          · have hlt := Nat.mod_lt n (by decide : 0 < 2); omega0
        let c := bc.centerIndex.val
        have hCUp := bc.centerIndex.property.1
        have hCDown := bc.centerIndex.property.2
        have hSelf : permAdj bc.perm c c = true :=
          permAdj_of_bounds bc.perm (Or.inr ⟨hCDown, hCUp⟩)
        let leftSamePred : Fin (c.val + 1) → Bool := fun i =>
          decide ((bc.perm ⟨i.val, by omega0⟩).val ≤ c.val)
        let rightSamePred : Fin (m - (c.val + 1)) → Bool := fun i =>
          decide (c.val + 1 ≤ (bc.perm ⟨c.val + 1 + i.val, by omega0⟩).val)
        let sameOpt : Option (ExtractedOdd P m) :=
          if hL : anyFin (c.val + 1) leftSamePred = true then
            let sub := findFin (c.val + 1) leftSamePred hL
            let cyc := findShortestReturnCycle (permAdj bc.perm) c (m - 1)
              (sameSide_return_witness hm2 bc ⟨sub.val.val, by omega0⟩
                (Or.inl ⟨by change sub.val.val ≤ c.val; have := sub.val.isLt; omega0,
                         of_decide_eq_true sub.property⟩))
            if hOddL : cyc.len % 2 = 1 then
              some ⟨cyc.len, by have := cyc.twoLe; omega0, hOddL, by have := cyc.lenLe; omega0,
                closeShortOddCycle bc cyc (by have := cyc.lenLe; omega0)⟩
            else
              have hEvenL : cyc.len % 2 = 0 := by
                have hlt := Nat.mod_lt cyc.len (by decide : 0 < 2); omega0
              have hLtM : cyc.len + 1 < m := by have := cyc.lenLe; omega0
              some ⟨cyc.len + 1, by have := cyc.twoLe; omega0, by omega0, hLtM,
                closeShortEvenPlusOne bc hSelf cyc hLtM⟩
          else if hR : anyFin (m - (c.val + 1)) rightSamePred = true then
            let sub := findFin (m - (c.val + 1)) rightSamePred hR
            let cyc := findShortestReturnCycle (permAdj bc.perm) c (m - 1)
              (sameSide_return_witness hm2 bc ⟨c.val + 1 + sub.val.val, by omega0⟩
                (Or.inr ⟨by change c.val + 1 ≤ c.val + 1 + sub.val.val; omega0,
                         of_decide_eq_true sub.property⟩))
            if hOddL : cyc.len % 2 = 1 then
              some ⟨cyc.len, by have := cyc.twoLe; omega0, hOddL, by have := cyc.lenLe; omega0,
                closeShortOddCycle bc cyc (by have := cyc.lenLe; omega0)⟩
            else
              have hEvenL : cyc.len % 2 = 0 := by
                have hlt := Nat.mod_lt cyc.len (by decide : 0 < 2); omega0
              have hLtM : cyc.len + 1 < m := by have := cyc.lenLe; omega0
              some ⟨cyc.len + 1, by have := cyc.twoLe; omega0, by omega0, hLtM,
                closeShortEvenPlusOne bc hSelf cyc hLtM⟩
          else none
        match hOpt : sameOpt with
        | some ex =>
            have hGtOdd : SharkovskyGt ex.period n :=
              sharkovskyGt_of_odd ex.odd ex.geThree hGt.2.1 (Or.inr (Or.inl hEvenN))
            realizeOddFloored ex.geThree ex.odd
              (flooredToBracketCycle (by have := ex.geThree; omega0) ex.bracket) n hGtOdd
        | none =>
            have hLF : anyFin (c.val + 1) leftSamePred = false := by
              cases hB : anyFin (c.val + 1) leftSamePred
              · rfl
              · dsimp only [sameOpt] at hOpt; rw [dite_eq_left hB] at hOpt
                split at hOpt <;> nomatch hOpt
            have hRF : anyFin (m - (c.val + 1)) rightSamePred = false := by
              cases hB : anyFin (m - (c.val + 1)) rightSamePred
              · rfl
              · have hNotL : anyFin (c.val + 1) leftSamePred ≠ true := by rw [hLF]; decide
                dsimp only [sameOpt] at hOpt
                rw [dite_eq_right hNotL, dite_eq_left hB] at hOpt
                split at hOpt <;> nomatch hOpt
            have hLtoR0 : ∀ i : Fin (c.val + 1), c.val + 1 ≤ (bc.perm ⟨i.val, by omega0⟩).val := fun i => by
              have hF := eq_false_of_anyFin_false hLF i
              by_cases hLe : (bc.perm ⟨i.val, by omega0⟩).val ≤ c.val
              · dsimp only [leftSamePred] at hF; rw [decide_eq_true hLe] at hF; nomatch hF
              · omega0
            have hRtoL0 : ∀ i : Fin (m - (c.val + 1)), (bc.perm ⟨c.val + 1 + i.val, by omega0⟩).val ≤ c.val :=
              fun i => by
                have hF := eq_false_of_anyFin_false hRF i
                by_cases hGe : c.val + 1 ≤ (bc.perm ⟨c.val + 1 + i.val, by omega0⟩).val
                · dsimp only [rightSamePred] at hF; rw [decide_eq_true hGe] at hF; nomatch hF
                · omega0
            let f1 : Fin (c.val + 1) → Fin (m - (c.val + 1)) := fun i =>
              ⟨(bc.perm ⟨i.val, by omega0⟩).val - (c.val + 1), by
                have hlt := (bc.perm ⟨i.val, by omega0⟩).isLt; omega0⟩
            have h1Le : c.val + 1 ≤ m - (c.val + 1) := injective_fin_le f1 (fun i j hEq => by
              have hV := congrArg Fin.val hEq
              dsimp only [f1] at hV
              have hi := hLtoR0 i; have hj := hLtoR0 j
              have hP := bc.perm_inj ⟨i.val, by omega0⟩ ⟨j.val, by omega0⟩ (Fin.ext (by omega0))
              have hIJ : i.val = j.val := congrArg (fun u : Fin ((m - 1) + 1) => u.val) hP
              exact Fin.ext hIJ)
            let f2 : Fin (m - (c.val + 1)) → Fin (c.val + 1) := fun i =>
              ⟨(bc.perm ⟨c.val + 1 + i.val, by omega0⟩).val, by have := hRtoL0 i; omega0⟩
            have h2Le : m - (c.val + 1) ≤ c.val + 1 := injective_fin_le f2 (fun i j hEq => by
              have hValEq : (f2 i).val = (f2 j).val := congrArg Fin.val hEq
              dsimp only [f2] at hValEq
              have hP := bc.perm_inj ⟨c.val + 1 + i.val, by omega0⟩ ⟨c.val + 1 + j.val, by omega0⟩
                (Fin.ext hValEq)
              have hV : c.val + 1 + i.val = c.val + 1 + j.val := congrArg Fin.val hP
              exact Fin.ext (by omega0))
            let m' := m / 2
            have hM2 : 2 * m' = m := by
              have h := Data.Nat.Division.mod_add_div m 2
              rw [hEvenM, Nat.zero_add] at h; exact h
            have hCEq : c.val + 1 = m' := by omega0
            have hm'2 : 2 ≤ m' := by omega0
            let bc2 : RatBracketCycle P (2 * m') := hM2.symm ▸ bc
            have hLtoR : ∀ r : Fin ((2 * m' - 1) + 1), r.val < m' → m' ≤ (bc2.perm r).val := by
              intro r hr
              rw [perm_cast_val hM2.symm bc r]
              have h1 := hLtoR0 ⟨r.val, by omega0⟩
              dsimp only at h1; omega0
            have hRtoL : ∀ r : Fin ((2 * m' - 1) + 1), m' ≤ r.val → (bc2.perm r).val < m' := by
              intro r hr
              rw [perm_cast_val hM2.symm bc r]
              have h1 := hRtoL0 ⟨r.val - (c.val + 1), by have := r.isLt; omega0⟩
              have hEqR : (⟨c.val + 1 + (r.val - (c.val + 1)), by omega0⟩ : Fin ((m - 1) + 1)) =
                  ⟨r.val, by have := r.isLt; omega0⟩ :=
                Fin.ext (by change c.val + 1 + (r.val - (c.val + 1)) = r.val; omega0)
              rw [hEqR] at h1; omega0
            if hn2 : n = 2 then
              hn2 ▸ realizePeriodTwoOfCleanSwap hm'2 bc2 hLtoR hRtoL
            else
              let n' := n / 2
              have hN2 : 2 * n' = n := by
                have h := Data.Nat.Division.mod_add_div n 2
                rw [hEvenN, Nat.zero_add] at h; exact h
              have hn'2 : 2 ≤ n' := by
                by_cases h1 : n' = 1
                · rw [h1] at hN2; exact False.elim (hn2 hN2.symm)
                · have := hGt.2.1; omega0
              have hGtHalf : SharkovskyGt m' n' :=
                (sharkovskyGt_double (by omega0) (by omega0)).mpr (by rw [hM2, hN2]; exact hGt)
              let bcHalf := bc2.halfOfSquare hm'2 hLtoR hRtoL
              let orbSq := constructFlooredAux fuel hm'2 (by omega0) bcHalf n' hGtHalf
              if hEvenN' : n' % 2 = 0 then
                hN2 ▸ liftFromSquareEven hn'2 hEvenN' orbSq
              else
                have hOddN' : n' % 2 = 1 := by
                  have hlt := Nat.mod_lt n' (by decide : 0 < 2); omega0
                have hn'3 : 3 ≤ n' := by omega0
                match liftFromSquareOddOrCycle hn'3 hOddN' orbSq with
                | Sum.inr orb2n => hN2 ▸ orb2n
                | Sum.inl bcOdd =>
                    have hGt2n : SharkovskyGt n' (2 * n') :=
                      sharkovskyGt_of_odd hOddN' hn'3 (by omega0)
                        (Or.inr (Or.inl (Nat.mul_mod_right 2 n')))
                    hN2 ▸ realizeOddFloored hn'3 hOddN' bcOdd (2 * n') hGt2n

/-! ### Public Rational Sharkovsky Theorem and concrete `x² - 29/16` examples -/

/-- **Purely Rational Sharkovsky Theorem (bracket-cycle form):**
Given any `RatBracketCycle P m` (`m ≥ 2`) and any `n` with `SharkovskyGt m n`,
constructs a `FlooredPeriodicBracket P n` (carrying both a certified `RatPeriodicBracket P n`
and explicit positive lower-period separation floors). -/
def sharkovsky_floored_ofBracketCycle {P : CoordinatePolynomial} {m : Nat} (hm2 : 2 ≤ m)
    (bc : RatBracketCycle P m) {n : Nat} (hGt : SharkovskyGt m n) :
    FlooredPeriodicBracket P n :=
  constructFlooredAux m hm2 (Nat.le_refl m) bc n hGt

/-- **Purely Rational Sharkovsky Theorem (bracket-cycle to `RatPeriodicBracket`):**
Given any `RatBracketCycle P m` (`m ≥ 2`) and any `n` with `SharkovskyGt m n`,
constructs a certified `RatPeriodicBracket P n`. -/
def sharkovsky_orbit_ofBracketCycle {P : CoordinatePolynomial} {m : Nat} (hm2 : 2 ≤ m)
    (bc : RatBracketCycle P m) {n : Nat} (hGt : SharkovskyGt m n) :
    RatPeriodicBracket P n :=
  (sharkovsky_floored_ofBracketCycle hm2 bc hGt).orb

/-- **Purely Rational Sharkovsky Theorem (exact rational cycle input, strict `m ▷ n`):**
Given any exact rational `m`-cycle `inp : RatCycleInput P m` and any `n` with `SharkovskyGt m n`,
constructs a certified `RatPeriodicBracket P n`. -/
def sharkovsky_orbit {P : CoordinatePolynomial} {m n : Nat}
    (hGt : SharkovskyGt m n) (inp : RatCycleInput P m) : RatPeriodicBracket P n :=
  sharkovsky_orbit_ofBracketCycle inp.twoLe (RatBracketCycle.ofExact inp) hGt

/-- **Purely Rational Sharkovsky Theorem (reflexive `m ▷= n` on `FlooredPeriodicBracket`):**
Given a `FlooredPeriodicBracket P m` and any `n` with `SharkovskyGe m n`, returns a certified
`RatPeriodicBracket P n` (reusing the input bracket when `m = n`). -/
def sharkovsky_orbit_ofFloored {P : CoordinatePolynomial} {m n : Nat}
    (hGe : SharkovskyGe m n) (fpb : FlooredPeriodicBracket P m) : RatPeriodicBracket P n :=
  if hEq : m = n then
    hEq ▸ fpb.orb
  else
    have hGt : SharkovskyGt m n := by
      rcases hGe with ⟨_, h⟩ | hGt
      · exact False.elim (hEq h)
      · exact hGt
    have hm2 : 2 ≤ m := by
      by_cases hm1 : m = 1
      · exact False.elim (not_sharkovskyGt_one n (hm1 ▸ hGt))
      · have := fpb.orb.nPos; omega0
    sharkovsky_orbit_ofBracketCycle hm2 (flooredToBracketCycle hm2 fpb) hGt

/-- Pure arithmetic helper: `(m * q + r) % m = r % m` without `Nat.mul_add_mod`. -/
private theorem mul_add_mod_eq (m r : Nat) : ∀ q : Nat, (m * q + r) % m = r % m
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1 => by
      have h : m * (q + 1) + r = m + (m * q + r) := by
        rw [Nat.mul_succ, Nat.add_comm (m * q) m, Nat.add_assoc]
      rw [h, Nat.add_mod_left]
      exact mul_add_mod_eq m r q

/-- **Purely Rational Sharkovsky Theorem (reflexive `m ▷= n` on `RatCycleInput`):**
Returns a uniform certified `RatPeriodicBracket P n` for every `n` with `SharkovskyGe m n`
(wrapping the exact rational `m`-cycle point as a zero-width bracket when `m = n`). -/
def sharkovsky_orbit_ge {P : CoordinatePolynomial} {m n : Nat}
    (hGe : SharkovskyGe m n) (inp : RatCycleInput P m) : RatPeriodicBracket P n :=
  if hEq : m = n then
    hEq ▸
      have hmPos : 0 < m := by have := inp.twoLe; omega0
      let x0 := inp.points ⟨0, hmPos⟩
      have hIter : ∀ k : Nat, (iterPoly P k).eval x0 = inp.points ⟨k % m, Nat.mod_lt _ hmPos⟩ := by
        intro k
        induction k with
        | zero =>
            rw [eval_iterPoly]
            exact congrArg inp.points (Fin.ext (Nat.zero_mod m).symm)
        | succ k ih =>
            have h1 : k + 1 = 1 + k := Nat.add_comm k 1
            rw [h1, eval_iterPoly_add, eval_iterPoly, ih]
            change P.eval (inp.points ⟨k % m, Nat.mod_lt _ hmPos⟩) =
              inp.points ⟨(1 + k) % m, Nat.mod_lt _ hmPos⟩
            rw [inp.step ⟨k % m, Nat.mod_lt _ hmPos⟩]
            apply congrArg inp.points
            apply Fin.ext
            change (k % m + 1) % m = (1 + k) % m
            have hd := Data.Nat.Division.mod_add_div k m
            have hSub : 1 + k = m * (k / m) + (k % m + 1) := by omega0
            rw [hSub, mul_add_mod_eq]
      RatPeriodicBracket.ofExactPoint hmPos x0
        (by
          rw [hIter m]
          exact congrArg inp.points (Fin.ext (Nat.mod_self m)))
        (fun d hd1 hd2 hEqD => by
          rw [hIter d] at hEqD
          have hFin := inp.distinct ⟨d % m, Nat.mod_lt _ hmPos⟩ ⟨0, hmPos⟩ hEqD
          have hV : d % m = 0 := congrArg Fin.val hFin
          rw [Nat.mod_eq_of_lt hd2] at hV
          omega0)
  else
    have hGt : SharkovskyGt m n := by
      rcases hGe with ⟨_, h⟩ | hGt
      · exact False.elim (hEq h)
      · exact hGt
    sharkovsky_orbit hGt inp

/-! ### Exact arithmetic example: `P(x) = x² - 29/16` -/

/-- Exact rational 3-cycle `-7/4 ↦ 5/4 ↦ -1/4 ↦ -7/4` for `P(x) = x² - 29/16` as a `RatCycleInput`. -/
def quad29Over16_cycleInput : RatCycleInput quad29Over16 3 := by
  have h1 : quad29Over16.eval (-(7 : Rational) / 4) = 5 / 4 := by decide
  have h2 : quad29Over16.eval ((5 : Rational) / 4) = -(1 : Rational) / 4 := by decide
  have h3 : quad29Over16.eval (-(1 : Rational) / 4) = -(7 : Rational) / 4 := by decide
  exact RatCycleInput.ofStart (P := quad29Over16) (m := 3) (by decide) (-(7 : Rational) / 4)
    (by rw [eval_iterPoly]; change quad29Over16.eval (quad29Over16.eval (quad29Over16.eval _)) = _; rw [h1, h2, h3])
    (fun d hd1 hd2 => by
      have h12 : d = 1 ∨ d = 2 := by omega0
      rcases h12 with rfl | rfl
      · rw [eval_iterPoly]; change quad29Over16.eval _ ≠ _; rw [h1]; decide
      · rw [eval_iterPoly]; change quad29Over16.eval (quad29Over16.eval _) ≠ _; rw [h1, h2]; decide)

/-- Certified rational period-`n` bracket for `P(x) = x² - 29/16` for every `n > 0, n ≠ 3`,
via `sharkovsky_orbit`. -/
def quad29Over16_sharkovsky (n : Nat) (hn : 0 < n) (hne : n ≠ 3) :
    RatPeriodicBracket quad29Over16 n :=
  sharkovsky_orbit (sharkovskyGt_of_three hn hne) quad29Over16_cycleInput

/-- Certified rational period-4 bracket for `P(x) = x² - 29/16` (contrasting with Morton's
theorem that `x² + c` has no literal rational 4-cycle in `ℚ`). -/
def quad29Over16_period4 : RatPeriodicBracket quad29Over16 4 :=
  quad29Over16_sharkovsky 4 (by decide) (by decide)

/-- Certified rational period-5 bracket for `P(x) = x² - 29/16`. -/
def quad29Over16_period5 : RatPeriodicBracket quad29Over16 5 :=
  quad29Over16_sharkovsky 5 (by decide) (by decide)

end Purelib.Dynamics.Rational.Sharkovsky
end
