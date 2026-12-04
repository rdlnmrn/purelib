module

public import Purelib.Data.Rat.Interval.Bisection.Bracket

/-! # Pointwise map transport of retained inverse brackets -/

namespace Purelib.Data.Rat.Interval.Bisection.Bracket

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)

variable {map other : Rational → Rational} {target : Rational}

/-- Keep the interval and both cached endpoint values under a pointwise equal evaluator. -/
private def withMap (bracket : Bracket map target) (agrees : ∀ time, map time = other time) :
    Bracket other target :=
  Bracket.ofValues bracket.interval bracket.lowerValue bracket.upperValue
    (bracket.lower_eq.trans (agrees _)) (bracket.upper_eq.trans (agrees _)) bracket.below bracket.above

/-- The interval and evaluator determine the retained signed bracket. -/
private theorem eq_of_interval {first last : Bracket map target} (interval : first.interval = last.interval) :
    first = last := by
  cases first with
  | mk firstInterval firstLow firstHigh firstLowEq firstHighEq firstBelow firstAbove =>
    cases last with
    | mk lastInterval lastLow lastHigh lastLowEq lastHighEq lastBelow lastAbove =>
      change firstInterval = lastInterval at interval
      cases interval
      have sameLow := firstLowEq.trans lastLowEq.symm
      have sameHigh := firstHighEq.trans lastHighEq.symm
      cases sameLow
      cases sameHigh
      rfl

/-- Pointwise equal midpoint evaluations choose the same half and retain the same endpoint values. -/
private theorem withMap_bisect (bracket : Bracket map target) (agrees : ∀ time, map time = other time) :
    bracket.bisect.withMap agrees = (bracket.withMap agrees).bisect := by
  apply eq_of_interval
  let time := midpoint bracket.interval
  dsimp only [withMap, Bracket.ofValues, Bracket.bisect]
  by_cases before : map time ≤ target
  · have original : map (midpoint bracket.interval) ≤ target := before
    have alternative : other (midpoint bracket.interval) ≤ target := agrees time ▸ before
    rw [dite_eq_left original, dite_eq_left alternative]
  · have original : ¬ map (midpoint bracket.interval) ≤ target := before
    have alternative : ¬ other (midpoint bracket.interval) ≤ target :=
      fun after => before ((agrees time).symm ▸ after)
    rw [dite_eq_right original, dite_eq_right alternative]

/-- Transporting the newest bracket agrees with refining the transported original bracket. -/
private theorem withMap_latest (bracket : Bracket map target) (agrees : ∀ time, map time = other time)
    (depth : Nat) :
    (latest (bracket.refine depth)).withMap agrees = latest ((bracket.withMap agrees).refine depth) := by
  induction depth with
  | zero => rfl
  | succ depth earlier =>
      rw [refine_latest_succ, refine_latest_succ, withMap_bisect, earlier]

/-- Refine with one supplied exact evaluator, keeping the original signed bracket type.

The initial bracket supplies the two cached values. All midpoint steps
use the supplied evaluator. The final type recovers the same original
map without evaluating either endpoint again.
-/
public def latestUsing (bracket : Bracket map target) (evaluate : Rational → Rational)
    (agrees : ∀ time, evaluate time = map time) (depth : Nat) : Bracket map target :=
  (latest ((bracket.withMap (fun time => (agrees time).symm)).refine depth)).withMap agrees

/-- The supplied evaluator gives the exact original refinement, including both cached endpoint values. -/
public theorem latestUsing_eq (bracket : Bracket map target) (evaluate : Rational → Rational)
    (agrees : ∀ time, evaluate time = map time) (depth : Nat) :
    bracket.latestUsing evaluate agrees depth = latest (bracket.refine depth) := by
  unfold latestUsing
  rw [← withMap_latest bracket (fun time => (agrees time).symm) depth]
  rfl

end Purelib.Data.Rat.Interval.Bisection.Bracket
