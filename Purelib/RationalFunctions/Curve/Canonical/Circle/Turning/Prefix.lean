module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Loop
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Tactic.QuotientFreeOmega

/-!
# Signed words of the retained original circle traversals

Each orientation occurrence reads the same supplied four original comparison
caches. Forward occurrences use their original order; backward occurrences
use their genuine descending views in reverse order. Finite composition
derives the signed count and the factor-four raw reading, including the
original axis endpoints and included cut ray.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve

variable {firstPrepared : Turning.Prepared (circle 1) 0 1}
  {secondPrepared : Turning.Prepared (circle Constants.imaginaryUnit) 0 1}
  {thirdPrepared : Turning.Prepared (circle (-1)) 0 1}
  {fourthPrepared : Turning.Prepared (circle (-Constants.imaginaryUnit)) 0 1}

/-- Sum the signed orientation occurrences of a finite word, with `true` denoting clockwise traversal. -/
@[expose] def prefixCount : List Bool → Int
  | [] => 0
  | clockwise :: tail => (if clockwise then -1 else 1) + prefixCount tail

/-- Compose the actual retained forward or descending four-quarter turn at each original word occurrence. -/
@[expose] def prefixTurn (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (word : List Bool) : Lifted (1 : Rational) :=
  let forward := unitTurn first second third fourth
  let backward := unitTurnReverse first second third fourth
  Lifted.sum first.1.traversal.positive (fun clockwise => if clockwise then backward else forward) word

/-- The actual scan fold is the complete signed turn derived from the same original orientation occurrences. -/
theorem prefixTurn_readback (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (word : List Bool) :
    prefixTurn first second third fourth word = Lifted.integerTurns first.1.traversal.positive (prefixCount word) := by
  induction word with
  | nil => rfl
  | cons clockwise tail retained =>
      change Lifted.compose (if clockwise then unitTurnReverse first second third fourth else
        unitTurn first second third fourth) (prefixTurn first second third fourth tail) = _
      rewrite [retained]
      cases clockwise with
      | false =>
          rewrite [unitTurn_eq_fullTurn]
          exact Lifted.integerTurns_compose _ 1 _
      | true =>
          rewrite [unitTurnReverse_eq_integerTurns]
          exact Lifted.integerTurns_compose _ (-1) _

/-- Read the genuine original raw Cauchy programs once for every forward or reversed word occurrence. -/
@[expose] def prefixRaw (first : Turning.Prepared (circle 1) 0 1)
    (second : Turning.Prepared (circle Constants.imaginaryUnit) 0 1)
    (third : Turning.Prepared (circle (-1)) 0 1)
    (fourth : Turning.Prepared (circle (-Constants.imaginaryUnit)) 0 1) (word : List Bool) : Int :=
  let forward := (first.edge.doubledWinding + second.edge.doubledWinding) +
    (third.edge.doubledWinding + fourth.edge.doubledWinding)
  let backward := (fourth.edge.reverse.doubledWinding + third.edge.reverse.doubledWinding) +
    (second.edge.reverse.doubledWinding + first.edge.reverse.doubledWinding)
  word.foldr (fun clockwise total => (if clockwise then backward else forward) + total) 0

/-- The original ordered raw readings have factor four times the independently composed signed prefix winding. -/
theorem prefixRaw_eq (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (word : List Bool) :
    prefixRaw firstPrepared secondPrepared thirdPrepared fourthPrepared word =
      4 * (prefixTurn first second third fourth word).winding := by
  rewrite [prefixTurn_readback]
  change prefixRaw firstPrepared secondPrepared thirdPrepared fourthPrepared word = 4 * prefixCount word
  induction word with
  | nil => rfl
  | cons clockwise tail retained =>
      dsimp only [prefixRaw, List.foldr, prefixCount]
      cases clockwise with
      | false =>
          change ((firstPrepared.edge.doubledWinding + secondPrepared.edge.doubledWinding) +
            (thirdPrepared.edge.doubledWinding + fourthPrepared.edge.doubledWinding)) +
              prefixRaw _ _ _ _ tail = 4 * (1 + prefixCount tail)
          rewrite [unitRaw_eq, retained]
          omega0
      | true =>
          change ((fourthPrepared.edge.reverse.doubledWinding + thirdPrepared.edge.reverse.doubledWinding) +
            (secondPrepared.edge.reverse.doubledWinding + firstPrepared.edge.reverse.doubledWinding)) +
              prefixRaw _ _ _ _ tail = 4 * (-1 + prefixCount tail)
          have raw := unitTurnReverse_raw_eq first second third fourth
          rewrite [unitTurnReverse_winding] at raw
          rewrite [raw, retained]
          omega0

/-- Adopt the cached original prefix turn as its computed displacement correction from the zero branch. -/
@[expose] def prefixCorrection (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (word : List Bool) (turn : Lifted (1 : Rational))
    (turn_eq : turn = prefixTurn first second third fourth word) :
    Lifted.Correction (Lifted.zero first.1.traversal.positive) turn :=
  Lifted.Correction.ofDirections _ _ (congrArg Lifted.direction
    (turn_eq.trans (prefixTurn_readback first second third fourth word))).symm

/-- The original geometric prefix correction reads exactly the signed count derived from its retained scan fold. -/
theorem prefixCorrection_value (first : Turning.Reduction firstPrepared kernel 1)
    (second : Turning.Reduction secondPrepared kernel 1) (third : Turning.Reduction thirdPrepared kernel 1)
    (fourth : Turning.Reduction fourthPrepared kernel 1) (word : List Bool) (turn : Lifted (1 : Rational))
    (turn_eq : turn = prefixTurn first second third fourth word)
    (correction : Lifted.Correction (Lifted.zero first.1.traversal.positive) turn) :
    correction.value = prefixCount word := by
  have winding := congrArg Lifted.winding (turn_eq.trans (prefixTurn_readback first second third fourth word))
  change turn.winding = prefixCount word at winding
  have reading := correction.value_eq
  change correction.value = turn.winding - 0 at reading
  omega0

end Purelib.RationalFunctions.Curve.Canonical.Circle
