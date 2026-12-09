module

public import Purelib.Data.Rat.Interval.Basic
public import Purelib.Data.Rat.Interval.Width
public import Purelib.Dynamics.Rational.AlgebraicOrbit
public import Purelib.Dynamics.Rational.Covering
public import Purelib.Dynamics.Rational.OrbitBracket
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.Composition
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Purely rational Period-Three theorem

Proves that any rational polynomial `P ∈ ℚ[X]` satisfying weak rational
three-cycle covering `a < b < c` with `P(a) ≤ b`, `c ≤ P(b)`, `P(c) ≤ a` (or
its reflection, or any unordered rational 3-cycle, or any 3 disjoint covering
brackets) admits a certified `RatPeriodicBracket P n` for every `n ≥ 1`,
entirely over constructive rationals without real completions.

Includes the concrete arithmetic-dynamics example `P(x) = x² - 29/16` with
exact rational 3-cycle `-7/4 ↦ 5/4 ↦ -1/4 ↦ -7/4`.
-/

public section

namespace Purelib.Dynamics.Rational.PeriodThree

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Dynamics.Rational.Covering
open Purelib.Dynamics.Rational.OrbitBracket
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Composition (compose eval_compose)

/-! ### Ascending rational three-cycle covering -/

set_option genInjectivity false in
/-- Weak rational three-cycle covering: `a < b < c` in `ℚ` with
`P(a) ≤ b`, `c ≤ P(b)`, and `P(c) ≤ a`.

This gives `A = [a, b]` covering `B = [b, c]` increasingly, and `B = [b, c]`
covering both `A` and `B` decreasingly. -/
structure RatThreeCover (P : CoordinatePolynomial) where
  /-- Left rational endpoint `a`. -/
  a : Rational
  /-- Middle rational endpoint `b`. -/
  b : Rational
  /-- Right rational endpoint `c`. -/
  c : Rational
  /-- Strict ordering `a < b`. -/
  hab : a < b
  /-- Strict ordering `b < c`. -/
  hbc : b < c
  /-- Endpoint bound `P(a) ≤ b`. -/
  hPa : P.eval a ≤ b
  /-- Endpoint bound `c ≤ P(b)`. -/
  hPb : c ≤ P.eval b
  /-- Endpoint bound `P(c) ≤ a`. -/
  hPc : P.eval c ≤ a

constructive_injectivity RatThreeCover

namespace RatThreeCover

/-- The left region `A = [a, b]`. -/
@[expose] def regA {P : CoordinatePolynomial} (tc : RatThreeCover P) : Interval.Bounds :=
  ⟨tc.a, tc.b, tc.hab.le⟩

/-- The right region `B = [b, c]`. -/
@[expose] def regB {P : CoordinatePolynomial} (tc : RatThreeCover P) : Interval.Bounds :=
  ⟨tc.b, tc.c, tc.hbc.le⟩

/-- Convex hull `[a, c]` enclosing both regions `A` and `B`. -/
@[expose] def hull {P : CoordinatePolynomial} (tc : RatThreeCover P) : Interval.Bounds :=
  ⟨tc.a, tc.c, (tc.hab.trans tc.hbc).le⟩

/-- `A` has strictly positive width. -/
theorem widthA_pos {P : CoordinatePolynomial} (tc : RatThreeCover P) : 0 < tc.regA.width :=
  (Basic.lt_iff_zero_lt_sub tc.a tc.b).mp tc.hab

/-- `B` has strictly positive width. -/
theorem widthB_pos {P : CoordinatePolynomial} (tc : RatThreeCover P) : 0 < tc.regB.width :=
  (Basic.lt_iff_zero_lt_sub tc.b tc.c).mp tc.hbc

/-- `A` covers `B` increasingly. -/
theorem coverAB {P : CoordinatePolynomial} (tc : RatThreeCover P) :
    RatCover P .inc tc.regA tc.regB :=
  ⟨tc.hPa, tc.hPb⟩

/-- `B` covers `A` decreasingly. -/
theorem coverBA {P : CoordinatePolynomial} (tc : RatThreeCover P) :
    RatCover P .dec tc.regB tc.regA :=
  ⟨tc.hPc, tc.hbc.le.trans tc.hPb⟩

/-- `B` covers `B` decreasingly. -/
theorem coverBB {P : CoordinatePolynomial} (tc : RatThreeCover P) :
    RatCover P .dec tc.regB tc.regB :=
  ⟨tc.hPc.trans tc.hab.le, tc.hPb⟩

/-- Extract a `RatThreeCover P` from three pairwise-disjoint closed rational intervals
`J₀ < J₁ < J₂` that cover each other cyclically `J₀ → J₁ → J₂ → J₀`. -/
def ofDisjointBrackets {P : CoordinatePolynomial} {o0 o1 o2 : Orientation}
    {J0 J1 J2 : Interval.Bounds}
    (h01 : J0.upper < J1.lower) (h12 : J1.upper < J2.lower)
    (hc0 : RatCover P o0 J0 J1) (hc1 : RatCover P o1 J1 J2) (hc2 : RatCover P o2 J2 J0) :
    RatThreeCover P :=
  let a := match o0 with | .inc => J0.lower | .dec => J0.upper
  let b := match o1 with | .inc => J1.upper | .dec => J1.lower
  let c := match o2 with | .inc => J2.lower | .dec => J2.upper
  have ha_in : J0.Contains a := by
    cases o0 with
    | inc => exact ⟨le_rfl, J0.valid⟩
    | dec => exact ⟨J0.valid, le_rfl⟩
  have hb_in : J1.Contains b := by
    cases o1 with
    | inc => exact ⟨J1.valid, le_rfl⟩
    | dec => exact ⟨le_rfl, J1.valid⟩
  have hc_in : J2.Contains c := by
    cases o2 with
    | inc => exact ⟨le_rfl, J2.valid⟩
    | dec => exact ⟨J2.valid, le_rfl⟩
  { a := a
    b := b
    c := c
    hab := lt_of_le_of_lt ha_in.2 (lt_of_lt_of_le h01 hb_in.1)
    hbc := lt_of_le_of_lt hb_in.2 (lt_of_lt_of_le h12 hc_in.1)
    hPa := by
      cases o0 with
      | inc => exact hc0.1.trans hb_in.1
      | dec => exact hc0.1.trans hb_in.1
    hPb := by
      cases o1 with
      | inc => exact hc_in.2.trans hc1.2
      | dec => exact hc_in.2.trans hc1.2
    hPc := by
      cases o2 with
      | inc => exact hc2.1.trans ha_in.1
      | dec => exact hc2.1.trans ha_in.1 }

end RatThreeCover

/-! ### Building the `A → B → … → B → A` covering chain of length `k + 2` -/

/-- Orientation of `m` decreasing steps followed by one final decreasing step (`m + 1` total). -/
@[expose] def decPow : Nat → Orientation
  | 0 => .dec
  | m + 1 => Orientation.dec.mul (decPow m)

/-- Chain of `m + 1` steps starting and staying in `B`, ending in `A`: `B → … → B → A`. -/
private def tailBChain {P : CoordinatePolynomial} (tc : RatThreeCover P) :
    (m : Nat) → CoverChain P (m + 1) tc.regB tc.regA (decPow m)
  | 0 => .single tc.widthB_pos tc.coverBA
  | m + 1 => .cons tc.widthB_pos tc.coverBB (tailBChain tc m)

/-- Every intermediate region `s ≤ m` of `tailBChain tc m` is `B`. -/
private theorem tailBChain_region_le {P : CoordinatePolynomial} (tc : RatThreeCover P) :
    ∀ (m s : Nat), s ≤ m → (tailBChain tc m).region s = tc.regB
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (Nat.not_succ_le_zero _ h).elim
  | _ + 1, 0, _ => rfl
  | m + 1, s + 1, h => tailBChain_region_le tc m s (Nat.le_of_succ_le_succ h)

/-- Full cycle chain `A → B → … → B → A` of length `m + 2` (`m ≥ 0`). -/
private def cycleABChain {P : CoordinatePolynomial} (tc : RatThreeCover P) (m : Nat) :
    CoverChain P (m + 2) tc.regA tc.regA (Orientation.inc.mul (decPow m)) :=
  .cons tc.widthA_pos tc.coverAB (tailBChain tc m)

/-- For every `1 ≤ s ≤ m + 1`, region `s` of `cycleABChain tc m` is `B`. -/
private theorem cycleABChain_region_mid {P : CoordinatePolynomial} (tc : RatThreeCover P)
    (m s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ m + 1) :
    (cycleABChain tc m).region s = tc.regB := by
  cases s with
  | zero => exact (Nat.not_succ_le_zero 0 h1).elim
  | succ s' => exact tailBChain_region_le tc m s' (Nat.le_of_succ_le_succ h2)

/-- For `m` even, `Orientation.inc.mul (decPow m) = .dec`. -/
private theorem inc_mul_decPow_even : ∀ k : Nat, Orientation.inc.mul (decPow (2 * k)) = .dec
  | 0 => rfl
  | k + 1 => by
      have heq : 2 * (k + 1) = 2 * k + 2 := by omega0
      rw [heq]
      change Orientation.dec.mul (Orientation.dec.mul (decPow (2 * k))) = .dec
      have ih := inc_mul_decPow_even k
      change decPow (2 * k) = .dec at ih
      rw [ih]
      rfl

/-- For `m` odd, `Orientation.inc.mul (decPow m) = .inc`. -/
private theorem inc_mul_decPow_odd : ∀ k : Nat, Orientation.inc.mul (decPow (2 * k + 1)) = .inc
  | 0 => rfl
  | k + 1 => by
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega0
      rw [heq]
      change Orientation.dec.mul (Orientation.dec.mul (decPow (2 * k + 1))) = .inc
      have ih := inc_mul_decPow_odd k
      change decPow (2 * k + 1) = .inc at ih
      rw [ih]
      rfl

/-- Helper: strict interior membership in `A` and `B` implies `(iterPoly P d).eval x ≠ x`. -/
private theorem minimal_of_AB_mapsInto {P : CoordinatePolynomial} (tc : RatThreeCover P)
    {m : Nat} {sub : Interval.Bounds}
    (hmaps : ∀ x : Rational, sub.Contains x →
      ∀ s : Nat, s ≤ m + 2 →
        ((cycleABChain tc m).region s).lower < (iterPoly P s).eval x ∧
          (iterPoly P s).eval x < ((cycleABChain tc m).region s).upper) :
    ∀ d : Nat, 0 < d → d < m + 2 →
      ∀ x : Rational, sub.Contains x → (iterPoly P d).eval x ≠ x := by
  intro d hd hlt x hx
  have hxA : tc.regA.lower < x ∧ x < tc.regA.upper := by
    have h0 := hmaps x hx 0 (Nat.zero_le _)
    rw [CoverChain.region_zero, eval_iterPoly] at h0
    exact h0
  have hxB : tc.regB.lower < (iterPoly P d).eval x ∧ (iterPoly P d).eval x < tc.regB.upper := by
    have h := hmaps x hx d (Nat.le_of_lt hlt)
    rw [cycleABChain_region_mid tc m d hd (Nat.le_of_lt_succ hlt)] at h
    exact h
  exact strict_disjoint_ne (Or.inr le_rfl) hxB hxA

/-- Period-1 bracket on `B = [b, c]` from any `RatThreeCover P`. -/
def periodOne {P : CoordinatePolynomial} (tc : RatThreeCover P) : RatPeriodicBracket P 1 where
  nPos := Nat.zero_lt_one
  bracket := tc.regB
  signChange := .down
    (by
      change 0 ≤ (returnPoly P 1).eval tc.b
      rw [eval_returnPoly, eval_iterPoly]
      exact Arithmetic.sub_nonneg_direct (tc.hbc.le.trans tc.hPb))
    (by
      change (returnPoly P 1).eval tc.c ≤ 0
      rw [eval_returnPoly, eval_iterPoly]
      have hle : P.eval tc.c ≤ tc.c := tc.hPc.trans (tc.hab.trans tc.hbc).le
      have h := Arithmetic.add_le_add_right_direct hle (-tc.c)
      have hl : P.eval tc.c + -tc.c = P.eval tc.c - tc.c := by ring1
      have hr : tc.c + -tc.c = 0 := by ring1
      rw [hl, hr] at h
      exact h)
  minimalPeriod := fun _ hd hlt => (Nat.not_lt_of_ge hd hlt).elim

/-- Casting a `CoverChain` across an orientation equality preserves its `region` function. -/
private theorem coverChain_cast_region {P : CoordinatePolynomial} {n : Nat}
    {I J : Interval.Bounds} {o1 o2 : Orientation} (h : o1 = o2)
    (c : CoverChain P n I J o1) (s : Nat) :
    (h ▸ c).region s = c.region s := by
  subst h
  rfl

/-- Even period `n = 2 * k + 2` (`k ≥ 0`) from any `RatThreeCover P` via `closeCycleDec`. -/
def periodEven {P : CoordinatePolynomial} (tc : RatThreeCover P) (k : Nat) :
    RatPeriodicBracket P (2 * k + 2) := by
  have horient : Orientation.inc.mul (decPow (2 * k)) = .dec := inc_mul_decPow_even k
  let chain : CoverChain P (2 * k + 2) tc.regA tc.regA .dec :=
    horient ▸ cycleABChain tc (2 * k)
  let closed := closeCycleDec tc.widthA_pos chain
  have hmaps : ∀ x : Rational, closed.sub.Contains x →
      ∀ s : Nat, s ≤ 2 * k + 2 →
        ((cycleABChain tc (2 * k)).region s).lower < (iterPoly P s).eval x ∧
          (iterPoly P s).eval x < ((cycleABChain tc (2 * k)).region s).upper := by
    intro x hx s hs
    have h := closed.mapsInto x hx s hs
    rw [coverChain_cast_region horient (cycleABChain tc (2 * k)) s] at h
    exact h
  exact ⟨Nat.succ_pos _, closed.sub, closed.signChange,
    minimal_of_AB_mapsInto tc hmaps⟩

/-- Odd period `n = 2 * k + 3` (`k ≥ 0`) together with hull containment inside `tc.hull`. -/
private def periodOddWithHull {P : CoordinatePolynomial} (tc : RatThreeCover P) (k : Nat) :
    { orb : RatPeriodicBracket P (2 * k + 3) // orb.bracket.Refines tc.hull } := by
  have horient : Orientation.inc.mul (decPow (2 * k + 1)) = .inc := inc_mul_decPow_odd k
  let chain : CoverChain P (2 * k + 3) tc.regA tc.regA .inc :=
    horient ▸ cycleABChain tc (2 * k + 1)
  have hreg_mid : ∀ s : Nat, 1 ≤ s → s ≤ 2 * k + 2 → chain.region s = tc.regB := by
    intro s h1 h2
    rw [coverChain_cast_region horient (cycleABChain tc (2 * k + 1)) s]
    exact cycleABChain_region_mid tc (2 * k + 1) s h1 h2
  -- First handle the exact rational 3-cycle case when k = 0 and P(a)=b, P(b)=c, P(c)=a.
  by_cases hExact3 : k = 0 ∧ P.eval tc.a = tc.b ∧ P.eval tc.b = tc.c ∧ P.eval tc.c = tc.a
  · rcases hExact3 with ⟨hk0, hEa, hEb, hEc⟩
    subst hk0
    refine ⟨RatPeriodicBracket.ofExactPoint (by decide : 0 < 2 * 0 + 3) tc.a ?_ ?_, ?_⟩
    · rw [eval_iterPoly]
      change P.eval (P.eval (P.eval tc.a)) = tc.a
      rw [hEa, hEb, hEc]
    · intro d hd hlt
      have hd12 : d = 1 ∨ d = 2 := by omega0
      rcases hd12 with rfl | rfl
      · rw [eval_iterPoly]
        change P.eval tc.a ≠ tc.a
        rw [hEa]
        exact tc.hab.ne'
      · rw [eval_iterPoly]
        change P.eval (P.eval tc.a) ≠ tc.a
        rw [hEa, hEb]
        exact (tc.hab.trans tc.hbc).ne'
    · rw [RatPeriodicBracket.ofExactPoint_bracket]
      exact ⟨le_rfl, (tc.hab.trans tc.hbc).le⟩
  · -- Construct EndpointClearance for both `tc.a` (lower) and `tc.b` (upper).
    have clrU : EndpointClearance chain tc.regA.upper := by
      change EndpointClearance chain tc.b
      by_cases hPbGt : tc.c < P.eval tc.b
      · exact .escapesAbove 1 (by omega0) (by
          rw [hreg_mid 1 (Nat.le_refl 1) (by omega0), eval_iterPoly]
          exact hPbGt)
      · have hPbEq : P.eval tc.b = tc.c :=
          Basic.le_antisymm _ _ (le_of_not_gt hPbGt) tc.hPb
        exact .escapesBelow 2 (by omega0) (by
          rw [hreg_mid 2 (by decide) (by omega0), eval_iterPoly]
          change P.eval (P.eval tc.b) < tc.b
          rw [hPbEq]
          exact lt_of_le_of_lt tc.hPc tc.hab)
    have clrL : EndpointClearance chain tc.regA.lower := by
      change EndpointClearance chain tc.a
      by_cases hPaLt : P.eval tc.a < tc.b
      · exact .escapesBelow 1 (by omega0) (by
          rw [hreg_mid 1 (Nat.le_refl 1) (by omega0), eval_iterPoly]
          exact hPaLt)
      · have hPaEq : P.eval tc.a = tc.b :=
          Basic.le_antisymm _ _ tc.hPa (le_of_not_gt hPaLt)
        by_cases hPbGt : tc.c < P.eval tc.b
        · exact .escapesAbove 2 (by omega0) (by
            rw [hreg_mid 2 (by decide) (by omega0), eval_iterPoly]
            change tc.c < P.eval (P.eval tc.a)
            rw [hPaEq]
            exact hPbGt)
        · have hPbEq : P.eval tc.b = tc.c :=
            Basic.le_antisymm _ _ (le_of_not_gt hPbGt) tc.hPb
          by_cases hkPos : 1 ≤ k
          · exact .escapesBelow 3 (by omega0) (by
              rw [hreg_mid 3 (by decide) (by omega0), eval_iterPoly]
              change P.eval (P.eval (P.eval tc.a)) < tc.b
              rw [hPaEq, hPbEq]
              exact lt_of_le_of_lt tc.hPc tc.hab)
          · have hk0 : k = 0 := by omega0
            have hPcLt : P.eval tc.c < tc.a := by
              by_cases hge : tc.a ≤ P.eval tc.c
              · exact (hExact3 ⟨hk0, hPaEq, hPbEq, Basic.le_antisymm _ _ tc.hPc hge⟩).elim
              · exact lt_of_not_ge hge
            exact .notFixed (by
              rw [hk0, eval_iterPoly]
              change P.eval (P.eval (P.eval tc.a)) ≠ tc.a
              rw [hPaEq, hPbEq]
              exact hPcLt.ne)
    let closed := closeCycleInc tc.widthA_pos chain clrL clrU
    have hmaps : ∀ x : Rational, closed.sub.Contains x →
        ∀ s : Nat, s ≤ 2 * k + 3 →
          ((cycleABChain tc (2 * k + 1)).region s).lower < (iterPoly P s).eval x ∧
            (iterPoly P s).eval x < ((cycleABChain tc (2 * k + 1)).region s).upper := by
      intro x hx s hs
      have h := closed.mapsInto x hx s hs
      rw [coverChain_cast_region horient (cycleABChain tc (2 * k + 1)) s] at h
      exact h
    exact ⟨⟨Nat.succ_pos _, closed.sub, closed.signChange, minimal_of_AB_mapsInto tc hmaps⟩,
      ⟨closed.interior.refines.1, closed.interior.refines.2.trans tc.hbc.le⟩⟩

/-- Odd period `n = 2 * k + 3` (`k ≥ 0`) from any `RatThreeCover P`. -/
def periodOdd {P : CoordinatePolynomial} (tc : RatThreeCover P) (k : Nat) :
    RatPeriodicBracket P (2 * k + 3) :=
  (periodOddWithHull tc k).1

/-- **Purely Rational Period-Three Theorem:** any rational polynomial `P ∈ ℚ[X]`
with a weak rational three-cycle covering `RatThreeCover P` admits an explicit
certified `RatPeriodicBracket P n` for every positive natural `n ≥ 1`. -/
def periodThree_orbit {P : CoordinatePolynomial} (tc : RatThreeCover P)
    (n : Nat) (hn : 0 < n) : RatPeriodicBracket P n :=
  match n, hn with
  | 0, hn => (Nat.lt_irrefl 0 hn).elim
  | 1, _ => periodOne tc
  | m + 2, _ =>
      if hEven : m % 2 = 0 then
        have hEq : 2 * (m / 2) + 2 = m + 2 := by omega0
        hEq ▸ periodEven tc (m / 2)
      else
        have hEq : 2 * (m / 2) + 3 = m + 2 := by omega0
        hEq ▸ periodOdd tc (m / 2)

/-- Hull containment for `periodOne`: its isolating bracket lies inside `tc.hull = [a, c]`. -/
theorem periodOne_refines_hull {P : CoordinatePolynomial} (tc : RatThreeCover P) :
    (periodOne tc).bracket.Refines tc.hull :=
  ⟨tc.hab.le, le_rfl⟩

/-- Hull containment for `periodEven`: its isolating bracket lies strictly inside `tc.regA ⊆ tc.hull`. -/
theorem periodEven_refines_hull {P : CoordinatePolynomial} (tc : RatThreeCover P) (k : Nat) :
    (periodEven tc k).bracket.Refines tc.hull := by
  dsimp only [periodEven]
  let horient : Orientation.inc.mul (decPow (2 * k)) = .dec := inc_mul_decPow_even k
  let chain : CoverChain P (2 * k + 2) tc.regA tc.regA .dec := horient ▸ cycleABChain tc (2 * k)
  have hInt := (closeCycleDec tc.widthA_pos chain).interior.refines
  exact ⟨hInt.1, hInt.2.trans tc.hbc.le⟩

/-- Hull containment for `periodOdd`: its isolating bracket lies inside `tc.regA ⊆ tc.hull`. -/
theorem periodOdd_refines_hull {P : CoordinatePolynomial} (tc : RatThreeCover P) (k : Nat) :
    (periodOdd tc k).bracket.Refines tc.hull :=
  (periodOddWithHull tc k).2

private theorem cast_bracket_eq {P : CoordinatePolynomial} {m n : Nat} (h : m = n)
    (orb : RatPeriodicBracket P m) : (h ▸ orb).bracket = orb.bracket := by
  subst h; rfl

/-- Tight hull containment: every periodic bracket produced by `periodThree_orbit tc n hn`
lies inside `tc.hull = [tc.a, tc.c]`. -/
theorem periodThree_orbit_refines_hull {P : CoordinatePolynomial} (tc : RatThreeCover P)
    (n : Nat) (hn : 0 < n) :
    (periodThree_orbit tc n hn).bracket.Refines tc.hull := by
  match n, hn with
  | 0, hn => exact (Nat.lt_irrefl 0 hn).elim
  | 1, _ => exact periodOne_refines_hull tc
  | m + 2, _ =>
      dsimp only [periodThree_orbit]
      split
      · rw [cast_bracket_eq]; exact periodEven_refines_hull tc (m / 2)
      · rw [cast_bracket_eq]; exact periodOdd_refines_hull tc (m / 2)

/-! ### Reflection conjugation (`x ↦ -x`) and unordered rational 3-cycles -/

/-- The reflected conjugate polynomial `negPoly P (x) = -P(-x)` in `ℚ[X]`. -/
@[expose] def negPoly (P : CoordinatePolynomial) : CoordinatePolynomial :=
  -(compose P (-polyX))

/-- Evaluating `negPoly P` at `x` equals `-P(-x)`. -/
theorem eval_negPoly (P : CoordinatePolynomial) (x : Rational) :
    (negPoly P).eval x = -(P.eval (-x)) := by
  unfold negPoly
  rw [DensePolynomial.eval_neg, eval_compose, DensePolynomial.eval_neg, eval_polyX]

/-- Iteration commutes with reflection: `(iterPoly (negPoly P) n).eval x = -((iterPoly P n).eval (-x))`. -/
theorem eval_iterPoly_negPoly (P : CoordinatePolynomial) :
    ∀ (n : Nat) (x : Rational), (iterPoly (negPoly P) n).eval x = -((iterPoly P n).eval (-x))
  | 0, x => by
      rw [eval_iterPoly, eval_iterPoly]
      change x = - -x
      ring1
  | n + 1, x => by
      have h1 : n + 1 = 1 + n := Nat.add_comm n 1
      rw [h1, eval_iterPoly_add (negPoly P) 1 n x, eval_iterPoly_add P 1 n (-x)]
      rw [eval_iterPoly (negPoly P) 1, eval_iterPoly P 1]
      change (negPoly P).eval ((iterPoly (negPoly P) n).eval x) =
        -(P.eval ((iterPoly P n).eval (-x)))
      rw [eval_negPoly, eval_iterPoly_negPoly P n x]
      have hneg : - -((iterPoly P n).eval (-x)) = (iterPoly P n).eval (-x) := by ring1
      rw [hneg]

/-- Reflect a closed rational interval `[u, v]` to `[-v, -u]`. -/
@[expose] def negInterval (I : Interval.Bounds) : Interval.Bounds where
  lower := -I.upper
  upper := -I.lower
  valid := Arithmetic.neg_le_neg_direct I.valid

/-- Transport a `RatPeriodicBracket (negPoly P) n` back to `RatPeriodicBracket P n`. -/
def reflectOrbit {P : CoordinatePolynomial} {n : Nat}
    (orb : RatPeriodicBracket (negPoly P) n) : RatPeriodicBracket P n where
  nPos := orb.nPos
  bracket := negInterval orb.bracket
  signChange :=
    match orb.signChange with
    | .up hl hr =>
        .up
          (by
            change (returnPoly P n).eval (-orb.bracket.upper) ≤ 0
            rw [eval_returnPoly]
            have h := hr
            rw [eval_returnPoly, eval_iterPoly_negPoly] at h
            have h1 := Arithmetic.neg_le_neg_direct h
            have hl1 : -(-((iterPoly P n).eval (-orb.bracket.upper)) - orb.bracket.upper) =
                (iterPoly P n).eval (-orb.bracket.upper) - (-orb.bracket.upper) := by ring1
            rw [hl1] at h1
            simpa only [neg_zero] using h1)
          (by
            change 0 ≤ (returnPoly P n).eval (-orb.bracket.lower)
            rw [eval_returnPoly]
            have h := hl
            rw [eval_returnPoly, eval_iterPoly_negPoly] at h
            have h1 := Arithmetic.neg_le_neg_direct h
            have hr1 : -(-((iterPoly P n).eval (-orb.bracket.lower)) - orb.bracket.lower) =
                (iterPoly P n).eval (-orb.bracket.lower) - (-orb.bracket.lower) := by ring1
            rw [hr1] at h1
            simpa only [neg_zero] using h1)
    | .down hl hr =>
        .down
          (by
            change 0 ≤ (returnPoly P n).eval (-orb.bracket.upper)
            rw [eval_returnPoly]
            have h := hr
            rw [eval_returnPoly, eval_iterPoly_negPoly] at h
            have h1 := Arithmetic.neg_le_neg_direct h
            have hr1 : -(-((iterPoly P n).eval (-orb.bracket.upper)) - orb.bracket.upper) =
                (iterPoly P n).eval (-orb.bracket.upper) - (-orb.bracket.upper) := by ring1
            rw [hr1] at h1
            simpa only [neg_zero] using h1)
          (by
            change (returnPoly P n).eval (-orb.bracket.lower) ≤ 0
            rw [eval_returnPoly]
            have h := hl
            rw [eval_returnPoly, eval_iterPoly_negPoly] at h
            have h1 := Arithmetic.neg_le_neg_direct h
            have hl1 : -(-((iterPoly P n).eval (-orb.bracket.lower)) - orb.bracket.lower) =
                (iterPoly P n).eval (-orb.bracket.lower) - (-orb.bracket.lower) := by ring1
            rw [hl1] at h1
            simpa only [neg_zero] using h1)
  minimalPeriod := fun d hd hlt x hx hfix => by
    have hnx : orb.bracket.Contains (-x) := by
      constructor
      · have h : -(-orb.bracket.lower) ≤ -x := Arithmetic.neg_le_neg_direct hx.2
        have hl : -(-orb.bracket.lower) = orb.bracket.lower := by ring1
        rw [hl] at h; exact h
      · have h : -x ≤ -(-orb.bracket.upper) := Arithmetic.neg_le_neg_direct hx.1
        have hr : -(-orb.bracket.upper) = orb.bracket.upper := by ring1
        rw [hr] at h; exact h
    apply orb.minimalPeriod d hd hlt (-x) hnx
    rw [eval_iterPoly_negPoly]
    have hnn : -(-x) = x := by ring1
    rw [hnn, hfix]

/-- Build a `RatThreeCover (negPoly P)` from a descending rational three-cycle covering
`a < b < c` with `c ≤ P(a)`, `P(b) ≤ a`, `b ≤ P(c)`. -/
def ofDescending {P : CoordinatePolynomial} {a b c : Rational}
    (hab : a < b) (hbc : b < c)
    (hPa : c ≤ P.eval a) (hPb : P.eval b ≤ a) (hPc : b ≤ P.eval c) :
    RatThreeCover (negPoly P) where
  a := -c
  b := -b
  c := -a
  hab := Arithmetic.neg_lt_neg_direct hbc
  hbc := Arithmetic.neg_lt_neg_direct hab
  hPa := by
    rw [eval_negPoly]
    have hnn : -(-c) = c := by ring1
    rw [hnn]
    exact Arithmetic.neg_le_neg_direct hPc
  hPb := by
    rw [eval_negPoly]
    have hnn : -(-b) = b := by ring1
    rw [hnn]
    exact Arithmetic.neg_le_neg_direct hPb
  hPc := by
    rw [eval_negPoly]
    have hnn : -(-a) = a := by ring1
    rw [hnn]
    exact Arithmetic.neg_le_neg_direct hPa

/-- **Unordered Rational Three-Cycle Theorem:** given any rational three-cycle
`P(x0) = x1, P(x1) = x2, P(x2) = x0` with `x0 ≠ x1` (which automatically forces
`x1 ≠ x2` and `x2 ≠ x0`), construct a certified `RatPeriodicBracket P n` for
every positive natural `n ≥ 1`. -/
def orbitOfThreeCycle {P : CoordinatePolynomial} (x0 x1 x2 : Rational)
    (h01 : x0 ≠ x1)
    (hf0 : P.eval x0 = x1) (hf1 : P.eval x1 = x2) (hf2 : P.eval x2 = x0)
    (n : Nat) (hn : 0 < n) : RatPeriodicBracket P n :=
  have h12 : x1 ≠ x2 := fun h => h01 (by rw [← hf2, ← h, hf1, h])
  have h20 : x2 ≠ x0 := fun h => h01 (by rw [← hf0, ← h, hf2, h])
  -- Rotate so the smallest element is first, then dispatch on ascending vs descending order.
  let runSorted (u v w : Rational) (huv : u < v) (huw : u < w) (hvw : v ≠ w)
      (h1 : P.eval u = v) (h2 : P.eval v = w) (h3 : P.eval w = u) :
      RatPeriodicBracket P n :=
    if hlt : v < w then
      periodThree_orbit
        ⟨u, v, w, huv, hlt, h1.le, h2.symm.le, h3.le⟩ n hn
    else
      have hgt : w < v :=
        ⟨le_of_not_gt hlt, fun h => hvw (Basic.le_antisymm _ _ h (le_of_not_gt hlt))⟩
      reflectOrbit (periodThree_orbit
        (ofDescending huw hgt h1.symm.le h3.le h2.symm.le) n hn)
  if h01lt : x0 < x1 then
    if h02lt : x0 < x2 then
      runSorted x0 x1 x2 h01lt h02lt h12 hf0 hf1 hf2
    else
      have h20lt : x2 < x0 :=
        ⟨le_of_not_gt h02lt, fun h => h20 (Basic.le_antisymm _ _ (le_of_not_gt h02lt) h)⟩
      runSorted x2 x0 x1 h20lt (h20lt.trans h01lt) h01 hf2 hf0 hf1
  else
    have h10lt : x1 < x0 :=
      ⟨le_of_not_gt h01lt, fun h => h01 (Basic.le_antisymm _ _ h (le_of_not_gt h01lt))⟩
    if h12lt : x1 < x2 then
      runSorted x1 x2 x0 h12lt h10lt (fun h => h20 h) hf1 hf2 hf0
    else
      have h21lt : x2 < x1 :=
        ⟨le_of_not_gt h12lt, fun h => h12 (Basic.le_antisymm _ _ h (le_of_not_gt h12lt))⟩
      runSorted x2 x0 x1 (h21lt.trans h10lt) h21lt h01 hf2 hf0 hf1

/-! ### Concrete arithmetic-dynamics example: `P(x) = x² - 29/16` -/

/-- The quadratic polynomial `P(x) = x² - 29/16 ∈ ℚ[X]`, which has an exact rational
3-cycle `-7/4 ↦ 5/4 ↦ -1/4 ↦ -7/4` (yet by Morton 1998 has no rational 4-cycles in `ℚ`). -/
@[expose] def quad29Over16 : CoordinatePolynomial :=
  DensePolynomial.mk [1, 0, -(29 : Rational) / 16]

/-- A period-four orbit of `x² - 29/16` starts in `[-16168/10000, -16167/10000]`.

Its successive signs are negative, positive, negative and negative.
-/
def quad29Over16_algebraicPeriod4 : AlgebraicOrbit.Orbit quad29Over16 4 where
  periodPos := by decide
  interval := ⟨Fraction.Cast.fromInt (-16168) / Fraction.Cast.fromInt 10000,
    Fraction.Cast.fromInt (-16167) / Fraction.Cast.fromInt 10000, by decide +kernel⟩
  lowerClear := by decide +kernel
  upperClear := by decide +kernel
  rootCount := by decide +kernel
  itinerary := some ⟨fun i => i.val == 1, by decide +kernel⟩
  minimality := .itinerary _ (by
    intro shift divides
    have within := shift.isLt
    have cases : shift.val = 0 ∨ shift.val = 1 ∨ shift.val = 2 := by
      change shift.val < 3 at within
      omega0
    rcases cases with zero | one | two
    · have same : shift = 0 := Fin.ext zero
      subst shift
      exact ⟨⟨0, by decide +kernel⟩, by decide +kernel⟩
    · have same : shift = 1 := Fin.ext one
      subst shift
      exact ⟨⟨1, by decide +kernel⟩, by decide +kernel⟩
    · have same : shift = 2 := Fin.ext two
      subst shift
      exact False.elim ((by decide +kernel : ¬ (4 : Nat) % 3 = 0) divides))

/-- Certified `RatPeriodicBracket quad29Over16 n` for every `n ≥ 1` (including `n = 4, 5`). -/
def quad29Over16_orbit (n : Nat) (hn : 0 < n) : RatPeriodicBracket quad29Over16 n :=
  orbitOfThreeCycle (-(7 : Rational) / 4) ((5 : Rational) / 4) (-(1 : Rational) / 4)
    (by decide) (by decide) (by decide) (by decide)
    n hn

end Purelib.Dynamics.Rational.PeriodThree

end
