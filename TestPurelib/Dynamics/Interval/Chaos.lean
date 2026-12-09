module

public import Purelib.Dynamics.Interval.Chaos
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Examples.Dynamics.Interval.LogisticThreeCycle
import Purelib.Examples.Dynamics.Interval.ThreeCycle
import Purelib.Polynomial.Dense.Rational.Ascending
import Purelib.Tactic.Ring

/-!
# Constructive Li–Yorke chaos regressions

Verifies the universal quantified `ScrambledPair.build` and `ScrambledPair.ofStreams` contracts
over arbitrary validated three-cycle inputs, constructs certified pure-rational `MonotoneABSystem`
scrambled pairs for both `quadratic` (`1 - x/2 - 3*x^2/2`) and `logistic` (`4*x*(1-x)`), and
exposes an executable runtime check `check : IO Unit`.
-/

namespace TestPurelib.Dynamics.Interval.Chaos

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.Chaos
open Purelib.Examples.Dynamics.Interval.ThreeCycle (quadratic)
open Purelib.Examples.Dynamics.Interval.LogisticThreeCycle (logistic)

/-- Quantified contract: EVERY validated three-cycle `Input` produces a certified `ScrambledPair`. -/
private def universal_scrambled_pair_contract (input : Input) : ScrambledPair input.polynomial :=
  ScrambledPair.build input

/-- Quantified family contract: ANY two binary streams differing unboundedly yield a `ScrambledPair`
whose `first` and `second` channels both separate from EVERY periodic channel (real or complex). -/
private def universal_scrambled_family_contract (input : Input) (σ τ : Nat → Bool)
    (hDiff : ∀ k, { j : Nat // k ≤ j ∧ σ j ≠ τ j }) :
    ScrambledPair input.polynomial :=
  let pair := ScrambledPair.ofStreams input σ τ hDiff
  let _ := pair.periodic.separatedFromPeriodic
  let _ := pair.periodic.secondSeparatedFromPeriodic
  pair

/-- Algebraic closed form for `evalAt quadratic x = 1 - (1/2) * x - (3/2) * x^2`. -/
private theorem evalAt_quadratic (x : Rational) :
    evalAt quadratic x = 1 - (1 / 2) * x - (3 / 2) * x ^ 2 := by
  unfold evalAt quadratic
  change ((0 * x + -(3 / 2)) * x + -(1 / 2)) * x + 1 = _
  ring1

/-- Algebraic closed form for `evalAt logistic x = 4 * x * (1 - x)`. -/
private theorem evalAt_logistic (x : Rational) :
    evalAt logistic x = 4 * x * (1 - x) := by
  unfold evalAt logistic
  change ((0 * x + -4) * x + 4) * x + 0 = _
  ring1

/-- Certified strictly disjoint monotone `{A, B}` system for `quadratic` (`1 - x/2 - 3*x^2/2`):
`A = [-1, -1/3]` (strictly increasing), `B = [0, 1]` (strictly decreasing), gap `1/3`. -/
private def quadraticABSystem : MonotoneABSystem quadratic :=
  { a0 := -1
    a1 := -(1 / 3)
    b0 := 0
    b1 := 1
    a_lt := by decide
    gap_lt := by decide
    b_lt := by decide
    laws :=
      { incA := fun {x y} _ hxy hy => by
          rw [evalAt_quadratic, evalAt_quadratic]
          have hDiff : (1 - (1 / 2) * y - (3 / 2) * y ^ 2) - (1 - (1 / 2) * x - (3 / 2) * x ^ 2) =
              (y - x) * (-(1 / 2) - (3 / 2) * (x + y)) := by ring1
          have hPos1 : 0 < y - x := sub_pos_direct hxy
          have hSumLt : x + y < -(2 / 3) := by
            have h1 : x + y < -(1 / 3) + y := add_lt_add_right_direct (hxy.trans_le hy) y
            have h2 : -(1 / 3) + y ≤ -(1 / 3) + -(1 / 3) := add_le_add_direct (le_refl _) hy
            have h3 := h1.trans_le h2
            have e : -(1 / 3 : Rational) + -(1 / 3) = -(2 / 3) := by decide
            rwa [e] at h3
          have hPos2 : 0 < -(1 / 2) - (3 / 2) * (x + y) := by
            have hMul := mul_lt_mul_of_pos_left_direct (show (0 : Rational) < 3 / 2 by decide) hSumLt
            have hSub := sub_lt_sub_left_direct hMul (-(1 / 2))
            have eL : -(1 / 2 : Rational) - (3 / 2) * -(2 / 3) = 1 / 2 := by decide
            rw [eL] at hSub
            exact (show (0 : Rational) < 1 / 2 by decide).trans hSub
          have hProd : 0 < (y - x) * (-(1 / 2) - (3 / 2) * (x + y)) := mul_pos_direct hPos1 hPos2
          rw [← hDiff] at hProd
          exact lt_of_sub_pos_direct hProd
        decB := fun {x y} hx hxy _ => by
          rw [evalAt_quadratic, evalAt_quadratic]
          have hDiff : (1 - (1 / 2) * x - (3 / 2) * x ^ 2) - (1 - (1 / 2) * y - (3 / 2) * y ^ 2) =
              (y - x) * (1 / 2 + (3 / 2) * (x + y)) := by ring1
          have hPos1 : 0 < y - x := sub_pos_direct hxy
          have hSumNonneg : 0 ≤ x + y := by
            have h1 := add_le_add_direct hx (hx.trans hxy.le)
            have e : (0 : Rational) + 0 = 0 := by decide
            rwa [e] at h1
          have hPos2 : 0 < 1 / 2 + (3 / 2) * (x + y) :=
            add_pos_of_pos_of_nonneg_direct (by decide) (mul_nonneg_direct (by decide) hSumNonneg)
          have hProd : 0 < (y - x) * (1 / 2 + (3 / 2) * (x + y)) := mul_pos_direct hPos1 hPos2
          rw [← hDiff] at hProd
          exact lt_of_sub_pos_direct hProd
        cov_a0 := by rw [evalAt_quadratic]; decide
        cov_a1 := by rw [evalAt_quadratic]; decide
        cov_b1 := by rw [evalAt_quadratic]; decide
        cov_b0 := by rw [evalAt_quadratic]; decide } }

/-- Certified strictly disjoint monotone `{A, B}` system for `logistic` (`4*x*(1 - x)`):
`A = [1/8, 15/32]` (strictly increasing), `B = [17/32, 63/64]` (strictly decreasing), gap `1/16`. -/
private def logisticABSystem : MonotoneABSystem logistic :=
  { a0 := 1 / 8
    a1 := 15 / 32
    b0 := 17 / 32
    b1 := 63 / 64
    a_lt := by decide
    gap_lt := by decide
    b_lt := by decide
    laws :=
      { incA := fun {x y} _ hxy hy => by
          rw [evalAt_logistic, evalAt_logistic]
          have hDiff : 4 * y * (1 - y) - 4 * x * (1 - x) = 4 * (y - x) * (1 - (x + y)) := by ring1
          have hPos1 : 0 < 4 * (y - x) := mul_pos_direct (by decide) (sub_pos_direct hxy)
          have hSumLt : x + y < 15 / 16 := by
            have h1 : x + y < 15 / 32 + y := add_lt_add_right_direct (hxy.trans_le hy) y
            have h2 : 15 / 32 + y ≤ 15 / 32 + 15 / 32 := add_le_add_direct (le_refl _) hy
            have h3 := h1.trans_le h2
            have e : (15 / 32 : Rational) + 15 / 32 = 15 / 16 := by decide
            rwa [e] at h3
          have hPos2 : 0 < 1 - (x + y) := by
            have hSub := sub_lt_sub_left_direct hSumLt 1
            have e : (1 : Rational) - 15 / 16 = 1 / 16 := by decide
            rw [e] at hSub
            exact (show (0 : Rational) < 1 / 16 by decide).trans hSub
          have hProd : 0 < 4 * (y - x) * (1 - (x + y)) := mul_pos_direct hPos1 hPos2
          rw [← hDiff] at hProd
          exact lt_of_sub_pos_direct hProd
        decB := fun {x y} hx hxy _ => by
          rw [evalAt_logistic, evalAt_logistic]
          have hDiff : 4 * x * (1 - x) - 4 * y * (1 - y) = 4 * (y - x) * ((x + y) - 1) := by ring1
          have hPos1 : 0 < 4 * (y - x) := mul_pos_direct (by decide) (sub_pos_direct hxy)
          have hSumGt : 17 / 16 < x + y := by
            have h1 : 17 / 32 + 17 / 32 ≤ x + 17 / 32 := add_le_add_direct hx (le_refl _)
            have h2 : 17 / 32 + x < y + x := add_lt_add_right_direct (hx.trans_lt hxy) x
            have eC1 : (17 / 32 : Rational) + x = x + 17 / 32 := by ring1
            have eC2 : y + x = x + y := by ring1
            rw [eC1, eC2] at h2
            have h3 := h1.trans_lt h2
            have e : (17 / 32 : Rational) + 17 / 32 = 17 / 16 := by decide
            rwa [e] at h3
          have hPos2 : 0 < (x + y) - 1 := by
            have hSub := sub_lt_sub_right_direct hSumGt 1
            have e : (17 / 16 : Rational) - 1 = 1 / 16 := by decide
            rw [e] at hSub
            exact (show (0 : Rational) < 1 / 16 by decide).trans hSub
          have hProd : 0 < 4 * (y - x) * ((x + y) - 1) := mul_pos_direct hPos1 hPos2
          rw [← hDiff] at hProd
          exact lt_of_sub_pos_direct hProd
        cov_a0 := by rw [evalAt_logistic]; decide
        cov_a1 := by rw [evalAt_logistic]; decide
        cov_b1 := by rw [evalAt_logistic]; decide
        cov_b0 := by rw [evalAt_logistic]; decide } }

/-- Concrete fast scrambled pair for `quadratic`. -/
private def quadraticScrambledPair (_ : Unit := ()) : ScrambledPair quadratic :=
  quadraticABSystem.buildScrambledPair

/-- Concrete fast scrambled pair for `logistic`. -/
private def logisticScrambledPair (_ : Unit := ()) : ScrambledPair logistic :=
  logisticABSystem.buildScrambledPair

/-- Helper: verify positive separation gaps, unbounded schedules, and effective approach box
shrinking below `1/16` on a certified `ScrambledPair`. -/
private def checkPair {P} (label : String) (pair : ScrambledPair P) : IO Unit := do
  unless 0 < pair.limsup.sepGap && 0 < pair.periodic.periodicSepGap do
    throw (IO.userError s!"{label}: separation gap thresholds not positive")
  unless pair.limsup.divergeIndex 2 ≥ 2 && pair.liminf.approachIndex 2 ≥ 2 do
    throw (IO.userError s!"{label}: unbounded schedule check failed")
  -- Verify effective liminf approach to `< 1/16`: check threshold `K` and concrete box width.
  let ⟨K, _⟩ := pair.liminf.liminfApproach (1 / 16) (by decide)
  let box := pair.liminf.approachBox K
  if !(box.upper - box.lower < (1 / 16 : Rational)) then
    throw (IO.userError s!"{label}: approach box width not < 1/16 at stage {K}")

/-- Executable regression verifying constructive Li–Yorke scrambled pairs on `quadratic` and `logistic`. -/
public def check : IO Unit := do
  checkPair "quadratic" (quadraticScrambledPair ())
  checkPair "logistic" (logisticScrambledPair ())

end TestPurelib.Dynamics.Interval.Chaos
