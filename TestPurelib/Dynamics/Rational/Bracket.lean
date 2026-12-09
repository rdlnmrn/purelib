module

import Purelib.Dynamics.Rational.AlgebraicOrbit.Multiplier
import Purelib.Dynamics.Rational.OrbitBracket
import Purelib.Dynamics.Rational.PeriodThree
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.Residue
import Purelib.Polynomial.Dense.Rational.CauchyIndex.SignQuery.SturmTarski

/-!
# Regressions for rational covering, orbit brackets, and Period Three

Exercises `Covering`, `OrbitBracket`, and `PeriodThree`:
1. Quantified `periodThree_orbit` contract (return sign change, refinement width halving,
   and strict lower-period minimality).
2. Concrete arithmetic-dynamics example `quad29Over16` (`x² - 29/16`) with exact
   rational 3-cycle `-7/4 ↦ 5/4 ↦ -1/4 ↦ -7/4` and certified brackets of periods `1..6`.
-/

namespace TestPurelib.Dynamics.Rational.Bracket

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Dynamics.Rational
open Purelib.Dynamics.Rational.OrbitBracket
open Purelib.Dynamics.Rational.PeriodThree
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Quantified Period-Three contract: every `RatThreeCover P` and positive `n` produces
a certified `RatPeriodicBracket P n` contained in `tc.hull` whose `k`-step refinement halves
width by `2^k`. -/
theorem periodThree_bracket_contract {P : CoordinatePolynomial} (tc : RatThreeCover P)
    (n k : Nat) (hn : 0 < n) :
    let orb := periodThree_orbit tc n hn
    let ref := orb.refineSteps k
    orb.bracket.Refines tc.hull ∧
      ref.refined.bracket.Refines orb.bracket ∧
      ref.refined.bracket.width * (2 : Rational) ^ k = orb.bracket.width := by
  intro orb ref
  exact ⟨periodThree_orbit_refines_hull tc n hn, ref.refines, ref.widthEq⟩

/-- Quantified unordered 3-cycle contract requiring only a single distinctness proof `x0 ≠ x1`. -/
theorem orbitOfThreeCycle_single_ne_contract {P : CoordinatePolynomial}
    (x0 x1 x2 : Rational) (h01 : x0 ≠ x1)
    (hf0 : P.eval x0 = x1) (hf1 : P.eval x1 = x2) (hf2 : P.eval x2 = x0)
    (n : Nat) (hn : 0 < n) :
    let orb := orbitOfThreeCycle x0 x1 x2 h01 hf0 hf1 hf2 n hn
    orb.bracket.lower ≤ orb.bracket.upper :=
  (orbitOfThreeCycle x0 x1 x2 h01 hf0 hf1 hf2 n hn).bracket.valid

/-- Exact 3-cycle verification for `quad29Over16` (`P(x) = x² - 29/16`). -/
theorem quad29Over16_exact_threeCycle :
    quad29Over16.eval (-(7 / 4)) = 5 / 4 ∧
    quad29Over16.eval (5 / 4) = -(1 / 4) ∧
    quad29Over16.eval (-(1 / 4)) = -(7 / 4) :=
  ⟨by decide, by decide, by decide⟩

/-- At the double fixed point of `x + x²`, the weight `2x` has only
a single zero and still cancels the full reduced multiplier pole. -/
private theorem doubleFixedPoint_pole_cancels :
    let defining : CoordinatePolynomial := ⟨[1, 0, 0]⟩
    let weight : CoordinatePolynomial := ⟨[2, 0]⟩
    (Purelib.Polynomial.Dense.Rational.Pair.Reduction.reducedDenominator
      (Purelib.Polynomial.Dense.Rational.CauchyIndex.signQueryNumerator defining weight) defining).eval 0 ≠ 0 := by
  intro defining weight
  exact (Purelib.Polynomial.Dense.Rational.CauchyIndex.signQuery_pole_cancels_iff
    (defining := defining) (queried := weight) (by decide +kernel) (by decide +kernel)).mp (by decide +kernel)

open Purelib.Algebra.Galois (RationalOrderedRoot evalPolyRing)
open Purelib.Algebra.Galois.ArchimedeanOrderedField
  (TaylorBounds rationalArchimedeanOrderedField rationalArchimedeanOrderedField_le_iff
   rationalArchimedeanOrderedField_nonneg_iff)
open Purelib.Polynomial.Dense.Rational.CauchyIndex (RootSign signQuery2 reducedDerivative_residue)

/-- The cut `(1, 2)` selects the positive square root of two of multiplicity two.
The exact algebraic query vanishes for `x² - 2`, is negative for `-x`, and is positive for `x`. -/
private theorem doubleIrrationalRoot_queries :
    let defining : CoordinatePolynomial := ⟨[1, 0, -4, 0, 4]⟩
    (∃ root : RationalOrderedRoot defining 1 2, RootSign.HoldsAtRoot .zero ⟨[1, 0, -2]⟩ root) ∧
      (∃ root : RationalOrderedRoot defining 1 2, RootSign.HoldsAtRoot .negative ⟨[-1, 0]⟩ root) ∧
      ∃ root : RationalOrderedRoot defining 1 2, RootSign.HoldsAtRoot .positive ⟨[1, 0]⟩ root := by
  intro defining
  let cut : Interval.Bounds := ⟨1, 2, by decide +kernel⟩
  have exactSign (queried : CoordinatePolynomial) (sign : RootSign)
      (query : signQuery2 defining queried cut = sign.doubled) :
      ∃ root : RationalOrderedRoot defining 1 2, RootSign.HoldsAtRoot sign queried root :=
    (RootSign.Certificate.of_query (by decide +kernel) (by decide +kernel) (by decide +kernel) query).holdsAtRoot
  exact ⟨exactSign ⟨[1, 0, -2]⟩ .zero (by decide +kernel),
    exactSign ⟨[-1, 0]⟩ .negative (by decide +kernel),
    exactSign ⟨[1, 0]⟩ .positive (by decide +kernel)⟩

/-- Direct contract checks for `reducedDerivative_residue`, `RationalOrderedRoot.of_crossing`,
and `TaylorBounds.eval_bounds`. -/
private theorem signQuery_surface_contracts :
    let defining : CoordinatePolynomial := ⟨[1, 0, -2]⟩
    (∃ root : RationalOrderedRoot defining 1 2,
      root.order.Le (root.order.abs (evalPolyRing root.embedding.ringMap defining root.point))
        (root.embedding.ringMap.toFun
          (TaylorBounds.ofPolynomial rationalArchimedeanOrderedField 2 defining).value)) ∧
      (∃ m : Nat, 0 < m ∧
        (Purelib.Polynomial.Dense.Rational.Pair.Reduction.reducedDenominator
          (Purelib.Polynomial.Dense.Derivative.derivative (⟨[1, 0, 0]⟩ : CoordinatePolynomial))
          ⟨[1, 0, 0]⟩).eval 0 = 0) := by
  intro defining
  let cut : Interval.Bounds := ⟨1, 2, by decide +kernel⟩
  refine ⟨?_, ?_⟩
  · let root := RationalOrderedRoot.of_crossing defining cut.valid (by decide +kernel)
    have hLow : root.order.Le (-root.point) (root.embedding.ringMap.toFun (2 : Rational)) := by
      have negLe : root.order.Le (-root.point) (-(root.embedding.ringMap.toFun (1 : Rational))) :=
        root.order.neg_le_neg (root.order.le_of_lt root.above)
      rw [← root.embedding.ringMap.map_neg] at negLe
      exact root.order.le_trans negLe
        (root.embedding.le ((rationalArchimedeanOrderedField_le_iff _ _).mpr (by decide +kernel)))
    have hBound : root.order.Le (root.order.abs root.point) (root.embedding.ringMap.toFun (2 : Rational)) :=
      root.order.abs_le_of_bounds (root.order.le_of_lt root.below) hLow
    exact ⟨root, (TaylorBounds.eval_bounds root.embedding defining hBound hBound).1⟩
  · obtain ⟨m, hm, hZero, _, _⟩ :=
      reducedDerivative_residue
        (defining := (⟨[1, 0, 0]⟩ : CoordinatePolynomial)) (point := 0) (by decide +kernel) (by decide +kernel)
    exact ⟨m, hm, hZero⟩

/-- Read a fixed point and check its exact neutral classification. -/
private def checkNeutral (map : CoordinatePolynomial) (kind : AlgebraicOrbit.MultiplierKind) : IO Unit := do
  let interval : Interval.Bounds := ⟨-1 / 16, 1 / 16, by decide +kernel⟩
  match AlgebraicOrbit.check map 1 (by decide) interval none with
  | .ok ⟨orbit, _⟩ =>
    match orbit.multiplierSigns with
    | .ok signs =>
      unless signs.kind = some kind do
        throw (IO.userError "the fixed point has the wrong neutral multiplier class")
    | .error _ => throw (IO.userError "a neutral multiplier sign query was inconclusive")
  | .error _ => throw (IO.userError "the neutral fixed point failed isolation")

/-- Runtime verification of `quad29Over16` brackets of periods `1..6` and 4-step bisection. -/
public def check : IO Unit := do
  for n in [1, 2, 3, 4, 5, 6] do
    if hn : 0 < n then
      let orb := quad29Over16_orbit n hn
      let ref := orb.refineSteps 4
      unless ref.refined.bracket.lower ≤ ref.refined.bracket.upper do
        throw (IO.userError s!"quad29Over16 period {n}: invalid refined bracket")
      unless orb.bracket.lower ≤ ref.refined.bracket.lower &&
          ref.refined.bracket.upper ≤ orb.bracket.upper do
        throw (IO.userError s!"quad29Over16 period {n}: refined bracket escaped parent")
      unless ref.refined.bracket.width * (16 : Rational) = orb.bracket.width do
        throw (IO.userError s!"quad29Over16 period {n}: width did not scale by 2^4")
  checkNeutral ⟨[-1, 0]⟩ .negativeNeutral
  checkNeutral ⟨[1, 1, 0]⟩ .positiveNeutral
  let exactOrbit := quad29Over16_algebraicPeriod4
  match exactOrbit.multiplierSigns with
  | .ok signs =>
    unless signs.kind = some .negativeRepelling do
      throw (IO.userError "period-four multiplier should be below minus one")
  | .error _ => throw (IO.userError "period-four multiplier sign queries were inconclusive")
  match AlgebraicOrbit.check quad29Over16 4 (by decide) exactOrbit.interval (some (fun i => i.val == 1)) with
  | .ok ⟨{ minimality := .itinerary .., .. }, _⟩ => pure ()
  | _ => throw (IO.userError "period-four algebraic orbit failed itinerary certification")
  match AlgebraicOrbit.check quad29Over16 4 (by decide) exactOrbit.interval (some (fun _ => true)) with
  | .error (.itinerary _ _) => pure ()
  | _ => throw (IO.userError "period-four certification failed to reject a wrong sign itinerary")
  let zeroCycle : CoordinatePolynomial := ⟨[1, 0, -1]⟩
  let nearZero : Interval.Bounds := ⟨-1 / 16, 1 / 16, by decide +kernel⟩
  match AlgebraicOrbit.check zeroCycle 2 (by decide) nearZero with
  | .ok ⟨{ itinerary := none, .. }, _⟩ => pure ()
  | _ => throw (IO.userError "zero-coordinate cycle failed sign-free certification")

end TestPurelib.Dynamics.Rational.Bracket
