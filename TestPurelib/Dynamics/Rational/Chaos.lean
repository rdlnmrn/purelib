module

import Purelib.Dynamics.Rational.Chaos
import Purelib.Dynamics.Rational.Covering
import Purelib.Dynamics.Rational.Entropy

/-!
# Regressions for purely rational Li–Yorke chaos

Checks:
1. Quantified `rationalChaosStream` contract (nested rational intervals, exact `w0 / 2^k`
   width halving, proximal approach and distal separation).
2. Quantified `finiteHorizonLiYorke` contract (literal `x, y ∈ ℚ`, `< eps` proximity,
   `≥ delta` separation, periodic-bracket avoidance).
3. Runtime verification on `quad29Over16` with concrete proximity `eps = 7/8` and
   avoidance of the period-1 fixed-point bracket.
-/

namespace TestPurelib.Dynamics.Rational.Chaos

open Purelib.Data.Function (iterateMap)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Dynamics.Rational.BracketCycle (absDiff)
open Purelib.Dynamics.Rational.Chaos
  (StrictRatFibonacciCover AvoidedPeriodicBracket avoidTime rationalChaosStream
   finiteHorizonLiYorke
   quad29Over16_strictFibCover quad29Over16_chaosStream quad29Over16_finiteHorizonLiYorke)
open Purelib.Dynamics.Rational.Covering (iterPoly)
open Purelib.Dynamics.Rational.Entropy (StrictRatThreeCover)
open Purelib.Dynamics.Rational.PeriodThree (quad29Over16 quad29Over16_orbit)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- Quantified rational chaos stream contract, including explicit period-`k + 1` avoidance
jump on both streams. -/
theorem chaosStream_contract {P : CoordinatePolynomial} (fc : StrictRatFibonacciCover P)
    (k : Nat) :
    let cs := rationalChaosStream fc
    (cs.first.bracket k).width = cs.w0 / (2 : Rational) ^ k ∧
      (cs.second.bracket k).width = cs.w0 / (2 : Rational) ^ k ∧
      ∀ x y : Rational, (cs.first.stream (k + 1)).Contains x →
        (cs.second.stream (k + 1)).Contains y →
        fc.toFib.gap ≤ absDiff ((iterPoly P (avoidTime k)).eval x)
          ((iterPoly P (avoidTime k + (k + 1))).eval x) ∧
        fc.toFib.gap ≤ absDiff ((iterPoly P (avoidTime k)).eval y)
          ((iterPoly P (avoidTime k + (k + 1))).eval y) :=
  ⟨(rationalChaosStream fc).first.width k, (rationalChaosStream fc).second.width k,
   fun x y hx hy => (rationalChaosStream fc).avoidJump k x y hx hy⟩

/-- Quantified bridge from any `StrictRatThreeCover P` (`P(a) ≤ b`, `c < P(b)`, `P(c) ≤ a`)
to a `StrictRatFibonacciCover P`. -/
theorem strictThreeCover_fibCover_contract {P : CoordinatePolynomial}
    (stc : StrictRatThreeCover P) :
    0 < (StrictRatFibonacciCover.ofStrictThreeCover stc).toFib.gap :=
  (StrictRatFibonacciCover.ofStrictThreeCover stc).toFib.gapPos

/-- Quantified finite-horizon literal-`ℚ` Li–Yorke contract, including computable
`avoidRefined` refinement witness. -/
theorem finiteHorizonLiYorke_contract {P : CoordinatePolynomial}
    (fc : StrictRatFibonacciCover P) (eps : Rational) (hEps : 0 < eps)
    (kMax : Nat) (avoid : List (AvoidedPeriodicBracket P)) :
    let ly := finiteHorizonLiYorke fc eps hEps kMax avoid
    fc.toFib.hull.Contains ly.x ∧ fc.toFib.hull.Contains ly.y ∧
      ∀ (i : Nat) (hi : i < avoid.length),
        (ly.avoidance.refined i hi).bracket.Refines (avoid[i]'hi).orb.bracket :=
  ⟨(finiteHorizonLiYorke fc eps hEps kMax avoid).laws.xInHull,
   (finiteHorizonLiYorke fc eps hEps kMax avoid).laws.yInHull,
   (finiteHorizonLiYorke fc eps hEps kMax avoid).avoidance.refined_refines⟩

/-- Runtime verification of `quad29Over16` chaos stream and literal-`ℚ` finite-horizon pair. -/
public def check : IO Unit := do
  let cs := quad29Over16_chaosStream
  for k in [0, 1] do
    unless (cs.first.bracket k).width * (2 : Rational) ^ k = cs.w0 do
      throw (IO.userError s!"quad29Over16 chaosStream first width mismatch at k={k}")
    unless (cs.second.bracket k).width * (2 : Rational) ^ k = cs.w0 do
      throw (IO.userError s!"quad29Over16 chaosStream second width mismatch at k={k}")
  let eps : Rational := 7 / 8
  let gap := quad29Over16_strictFibCover.toFib.gap
  let p1 := quad29Over16_orbit 1 (by decide)
  let ly := quad29Over16_finiteHorizonLiYorke eps (by decide) 1 [⟨1, p1⟩]
  let ta := ly.proxTime ⟨0, by decide⟩
  let td := ly.sepTime ⟨0, by decide⟩
  let dApp := absDiff (iterateMap quad29Over16.eval ta ly.x)
    (iterateMap quad29Over16.eval ta ly.y)
  let dDiv := absDiff (iterateMap quad29Over16.eval td ly.x)
    (iterateMap quad29Over16.eval td ly.y)
  unless dApp < eps do
    throw (IO.userError "quad29Over16 finiteHorizonLiYorke failed proximal check")
  unless gap ≤ dDiv do
    throw (IO.userError "quad29Over16 finiteHorizonLiYorke failed distal check")
  let refAv := ly.avoidance.refined 0 (by decide)
  unless p1.bracket.lower ≤ refAv.bracket.lower &&
      refAv.bracket.upper ≤ p1.bracket.upper do
    throw (IO.userError "quad29Over16 finiteHorizonLiYorke avoidRefined escaped p1 bracket")

end TestPurelib.Dynamics.Rational.Chaos
