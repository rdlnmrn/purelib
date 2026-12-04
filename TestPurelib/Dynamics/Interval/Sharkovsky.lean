module

import Purelib.Dynamics.Interval.Sharkovsky
import Purelib.Examples.Dynamics.Interval.ThreeCycle.Validated

/-!
# Regressions for the full constructive Sharkovsky theorem

Checks:
1. Quantified `sharkovsky_contract` for `Sharkovsky.construct` (return identity,
   all-time periodicity, minimal-period divisibility, and pairwise separation)
   and `sharkovsky_three_cycle_contract` recovering period-three forcing.
2. Executable Sharkovsky order chain `3 ▷ 5 ▷ 7 ▷ 6 ▷ 10 ▷ 12 ▷ 8 ▷ 4 ▷ 2 ▷ 1`
   and negative check `¬ (5 ▷ 3)`.
3. Worked concrete `CycleInput` examples:
   - Stefan 5-cycle cubic `2 + (25/6)*x - (5/2)*x^2 + (1/3)*x^3` (`0 → 2 → 3 → 1 → 4 → 0`)
     forcing periods `1, 2, 4, 6, 7`.
   - Degree-5 rational period-6 map (`0 → 3 → 1 → 5 → 2 → 4 → 0`) forcing `10, 4, 2, 1`.
   - Degree-1 involution `P(x) = -x` (`1 → -1 → 1`) forcing period `1` (`2 ▷ 1`).
4. Runtime `check : IO Unit` verifying computed orbit separations.
-/

namespace TestPurelib.Dynamics.Interval.Sharkovsky

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration (iterateChannel)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Dynamics.Interval
open Purelib.Dynamics.Interval.Sharkovsky
open Purelib.Examples.Dynamics.Interval.ThreeCycle

/-- Quantified contract for `Sharkovsky.construct`: every minimal `m`-cycle and
dominated period `n` (`m ▷ n`) produces a certified `MinimalOrbit` with return,
all-time periodicity, divisibility, and pairwise separation. -/
theorem sharkovsky_contract {m n : Nat} (input : CycleInput m) (hGt : SharkovskyGt m n) :
    let orb := Sharkovsky.construct input n hGt
    Nonempty (NamedEquivalent (iterateChannel input.polynomial n orb.base).name orb.base.name) ∧
      (∀ k : Nat, Nonempty (NamedEquivalent
        (iterateChannel input.polynomial k orb.base).name
        (iterateChannel input.polynomial (k % n) orb.base).name)) ∧
      (∀ k : Nat, NamedEquivalent (iterateChannel input.polynomial k orb.base).name orb.base.name →
        n ∣ k) ∧
      (∀ i j : Nat, i < j → j < n →
        ¬ Nonempty (NamedEquivalent (iterateChannel input.polynomial i orb.base).name
          (iterateChannel input.polynomial j orb.base).name)) := by
  intro orb
  refine ⟨⟨orb.returns⟩, fun k => ⟨orb.iterate_mod_period k⟩, fun k hRet => orb.period_dvd_of_returns hRet, ?_⟩
  intro i j hLt hjLt
  exact (orb.pairwiseSeparation (Nat.lt_trans hLt hjLt) hjLt hLt).distinct

/-- Quantified recovery of period-three forcing from `Sharkovsky.constructOfThreeCycle`. -/
theorem sharkovsky_three_cycle_contract (input : Input) (n : Nat) (pos : 0 < n) :
    let orb := Sharkovsky.constructOfThreeCycle input n pos
    Nonempty (NamedEquivalent (iterateChannel input.polynomial n orb.base).name orb.base.name) ∧
      (∀ k : Nat, NamedEquivalent (iterateChannel input.polynomial k orb.base).name orb.base.name →
        n ∣ k) := by
  intro orb
  exact ⟨⟨orb.returns⟩, fun k hRet => orb.period_dvd_of_returns hRet⟩

/-- Quantified reflexive Sharkovsky contract (`SharkovskyGe` + `constructGe` + `CycleInput.ofStart`). -/
theorem sharkovsky_ge_contract {m n : Nat} (input : CycleInput m) (hGe : SharkovskyGe m n) :
    let orb := Sharkovsky.constructGe input n hGe
    Nonempty (NamedEquivalent (iterateChannel input.polynomial n orb.base).name orb.base.name) ∧
      (∀ k : Nat, NamedEquivalent (iterateChannel input.polynomial k orb.base).name orb.base.name →
        n ∣ k) := by
  intro orb
  let _ := CycleInput.ofStart input.polynomial n orb.positive orb.base orb.baseOwner orb.baseReal
    orb.returns orb.distinctFromBase
  exact ⟨⟨orb.returns⟩, fun k hRet => orb.period_dvd_of_returns hRet⟩

/-- Compile-time verification of the Sharkovsky order chain `3 ▷ 5 ▷ 7 ▷ 6 ▷ 10 ▷ 12 ▷ 8 ▷ 4 ▷ 2 ▷ 1`
and non-forcing `¬ (5 ▷ 3)`. -/
theorem sharkovsky_order_chain :
    SharkovskyGt 3 5 ∧ SharkovskyGt 5 7 ∧ SharkovskyGt 7 6 ∧ SharkovskyGt 6 10 ∧
    SharkovskyGt 10 12 ∧ SharkovskyGt 12 8 ∧ SharkovskyGt 8 4 ∧ SharkovskyGt 4 2 ∧
    SharkovskyGt 2 1 ∧ ¬ SharkovskyGt 5 3 := by
  decide

/-- Helper: distinctness of two exact rational channels with `a < b`. -/
private theorem exactNeOfLt {a b : Rational} (hLt : a < b) :
    ¬ Nonempty (NamedEquivalent (exactChannel a).name (exactChannel b).name) := fun ⟨hEq⟩ =>
  ((exactStrict a b hLt).replaceSecond hEq.symm).2.val.false_of_self

/-- Helper: distinctness of two exact rational channels with `b < a`. -/
private theorem exactNeOfGt {a b : Rational} (hLt : b < a) :
    ¬ Nonempty (NamedEquivalent (exactChannel a).name (exactChannel b).name) := fun ⟨hEq⟩ =>
  ((exactStrict b a hLt).replaceFirst hEq.symm).2.val.false_of_self

/-- Stefan 5-cycle cubic `2 + (25/6)*x - (5/2)*x^2 + (1/3)*x^3` with cycle `0 → 2 → 3 → 1 → 4 → 0`. -/
private abbrev stefanCubic : CoefficientPolynomial := ⟨[2, 25 / 6, -(5 / 2), 1 / 3]⟩

private def stefanPoints : Fin 5 → Rational
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 4

/-- Certified minimal 5-cycle `CycleInput 5` for `stefanCubic`. -/
private def stefanFiveInput : CycleInput 5 where
  pos := by decide
  polynomial := stefanCubic
  points i := exactChannel (stefanPoints i)
  owners i := exactOwner (stefanPoints i)
  firstReal := exactReal 0
  step i := match i with
    | ⟨0, _⟩ => exactHornerStep stefanCubic 0 2 (by decide)
    | ⟨1, _⟩ => exactHornerStep stefanCubic 2 3 (by decide)
    | ⟨2, _⟩ => exactHornerStep stefanCubic 3 1 (by decide)
    | ⟨3, _⟩ => exactHornerStep stefanCubic 1 4 (by decide)
    | ⟨4, _⟩ => exactHornerStep stefanCubic 4 0 (by decide)
  distinctFromFirst i hPos := match i with
    | ⟨0, _⟩ => False.elim (Nat.lt_irrefl 0 hPos)
    | ⟨1, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 2)
    | ⟨2, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 3)
    | ⟨3, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 1)
    | ⟨4, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 4)

/-- Forced orbits of periods `1, 2, 4, 6, 7` from `stefanFiveInput`. -/
private def stefanForced (n : Nat) (hGt : SharkovskyGt 5 n) : MinimalOrbit stefanCubic n :=
  Sharkovsky.construct stefanFiveInput n hGt

/-- Degree-5 rational polynomial with minimal 6-cycle `0 → 3 → 1 → 5 → 2 → 4 → 0`. -/
private abbrev periodSixPoly : CoefficientPolynomial :=
  ⟨[3, 113 / 60, 15 / 8, -(7 / 3), 5 / 8, -(1 / 20)]⟩

private def periodSixPoints : Fin 6 → Rational
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 4

/-- Certified minimal 6-cycle `CycleInput 6` for `periodSixPoly`. -/
private def periodSixInput : CycleInput 6 where
  pos := by decide
  polynomial := periodSixPoly
  points i := exactChannel (periodSixPoints i)
  owners i := exactOwner (periodSixPoints i)
  firstReal := exactReal 0
  step i := match i with
    | ⟨0, _⟩ => exactHornerStep periodSixPoly 0 3 (by decide +kernel)
    | ⟨1, _⟩ => exactHornerStep periodSixPoly 3 1 (by decide +kernel)
    | ⟨2, _⟩ => exactHornerStep periodSixPoly 1 5 (by decide +kernel)
    | ⟨3, _⟩ => exactHornerStep periodSixPoly 5 2 (by decide +kernel)
    | ⟨4, _⟩ => exactHornerStep periodSixPoly 2 4 (by decide +kernel)
    | ⟨5, _⟩ => exactHornerStep periodSixPoly 4 0 (by decide +kernel)
  distinctFromFirst i hPos := match i with
    | ⟨0, _⟩ => False.elim (Nat.lt_irrefl 0 hPos)
    | ⟨1, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 3)
    | ⟨2, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 1)
    | ⟨3, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 5)
    | ⟨4, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 2)
    | ⟨5, _⟩ => exactNeOfLt (by decide : (0 : Rational) < 4)

/-- Forced orbits of periods `10, 4, 2, 1` from `periodSixInput`. -/
private def periodSixForced (n : Nat) (hGt : SharkovskyGt 6 n) : MinimalOrbit periodSixPoly n :=
  Sharkovsky.construct periodSixInput n hGt

/-- Degree-1 involution `P(x) = -x` with minimal 2-cycle `1 → -1 → 1`, exercising `2 ▷ 1`. -/
private abbrev negPoly : CoefficientPolynomial := ⟨[0, -1]⟩

private def negTwoInput : CycleInput 2 where
  pos := by decide
  polynomial := negPoly
  points i := match i with | ⟨0, _⟩ => exactChannel 1 | ⟨1, _⟩ => exactChannel (-1)
  owners i := match i with | ⟨0, _⟩ => exactOwner 1 | ⟨1, _⟩ => exactOwner (-1)
  firstReal := exactReal 1
  step i := match i with
    | ⟨0, _⟩ => exactHornerStep negPoly 1 (-1) (by decide)
    | ⟨1, _⟩ => exactHornerStep negPoly (-1) 1 (by decide)
  distinctFromFirst i hPos := match i with
    | ⟨0, _⟩ => False.elim (Nat.lt_irrefl 0 hPos)
    | ⟨1, _⟩ => exactNeOfGt (by decide : (-1 : Rational) < 1)

/-- Type-level check of forced periods `1, 2, 4, 6, 7` from `stefanFiveInput`,
`10, 4, 2, 1` from `periodSixInput`, and `1` from `negTwoInput`. -/
theorem worked_examples_forced :
    Nonempty (MinimalOrbit stefanCubic 1) ∧
    Nonempty (MinimalOrbit stefanCubic 2) ∧
    Nonempty (MinimalOrbit stefanCubic 4) ∧
    Nonempty (MinimalOrbit stefanCubic 6) ∧
    Nonempty (MinimalOrbit stefanCubic 7) ∧
    Nonempty (MinimalOrbit periodSixPoly 10) ∧
    Nonempty (MinimalOrbit periodSixPoly 4) ∧
    Nonempty (MinimalOrbit periodSixPoly 2) ∧
    Nonempty (MinimalOrbit periodSixPoly 1) ∧
    Nonempty (MinimalOrbit negPoly 1) :=
  ⟨⟨stefanForced 1 (by decide)⟩,
   ⟨stefanForced 2 (by decide)⟩,
   ⟨stefanForced 4 (by decide)⟩,
   ⟨stefanForced 6 (by decide)⟩,
   ⟨stefanForced 7 (by decide)⟩,
   ⟨periodSixForced 10 (by decide)⟩,
   ⟨periodSixForced 4 (by decide)⟩,
   ⟨periodSixForced 2 (by decide)⟩,
   ⟨periodSixForced 1 (by decide)⟩,
   ⟨Sharkovsky.construct negTwoInput 1 (by decide)⟩⟩

/-- Runtime regression checking concrete Stefan 5-cycle (`n = 1`), period-6 (`n = 1`),
degree-1 (`2 ▷ 1`), and degree-2 quadratic (`n = 1, 3`) forced orbits with positive separation. -/
public def check : IO Unit := do
  let _ := stefanForced 1 (by decide)
  let _ := periodSixForced 1 (by decide)
  let _ := Sharkovsky.construct negTwoInput 1 (by decide)
  let _ := Sharkovsky.constructOfThreeCycle quadraticInput 1 (by decide)
  let q3 := Sharkovsky.constructOfThreeCycle quadraticInput 3 (by decide)
  let sepQ3 := q3.pairwiseSeparation (i := 0) (j := 1) (by decide) (by decide) (by decide)
  unless 0 < sepQ3.gap do
    throw (IO.userError "quadraticInput Sharkovsky period-3 pairwise separation gap is not positive")
  pure ()

end TestPurelib.Dynamics.Interval.Sharkovsky
