module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Preparation.Segment
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.RootIsolation.Track.Separation.Separated
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

/-!
# Closure of short circuits of retained power-root fibres

Four actual local moves between fibres using the same preparation budget
return every original source label. Finite root-program comparisons bound
the successive cached centres, and derivative uniqueness excludes a
different returned root in their common small square.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation

variable {lowerBound ceiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget lowerBound ceiling degree}

/-- Four stored local moves between fibres using one common budget return the same original finite source label.

Each matched target centre lies within three original radii of its retained
source centre. The entire circuit therefore fits in a thirty-two-radius
square below the common derivative uniqueness threshold. Separation of
different original source occurrences forces the returned label to agree.
-/
theorem four_move_return
    {a b c d : Gaussian.Basic.Canonical}
    {aLower : lowerBound ≤ Gaussian.Norm.Basic.normSq a}
    {bLower : lowerBound ≤ Gaussian.Norm.Basic.normSq b}
    {cLower : lowerBound ≤ Gaussian.Norm.Basic.normSq c}
    {dLower : lowerBound ≤ Gaussian.Norm.Basic.normSq d}
    (first : Preparation.Budget.FibreAt budget a aLower) (second : Preparation.Budget.FibreAt budget b bLower)
    (third : Preparation.Budget.FibreAt budget c cLower) (fourth : Preparation.Budget.FibreAt budget d dLower)
    (bottom : Move first.frame second.frame) (right : Move second.frame third.frame)
    (top : Move third.frame fourth.frame) (left : Move fourth.frame first.frame) (index : Fin degree.value) :
    left.targetIndex (top.targetIndex (right.targetIndex (bottom.targetIndex index))) = index := by
  let radius := budget.radius
  have radiusPositive : 0 < radius := budget.radius_positive
  have tripleNonnegative : 0 ≤ 3 * radius := Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) radiusPositive.le
  have sumNonnegative {x y : Fraction.Rational} (left : 0 ≤ x) (right : 0 ≤ y) : 0 ≤ x + y := by
    have sum := Fraction.Order.Arithmetic.add_le_add_direct left right
    rewrite [Fraction.Field.zero_add] at sum
    exact sum
  let secondIndex := bottom.targetIndex index
  let thirdIndex := right.targetIndex secondIndex
  let fourthIndex := top.targetIndex thirdIndex
  let finalIndex := left.targetIndex fourthIndex
  have firstStep := first.move_centers_close second bottom index
  have secondStep := second.move_centers_close third right secondIndex
  have thirdStep := third.move_centers_close fourth top thirdIndex
  have fourthStep := fourth.move_centers_close first left fourthIndex
  have twoSteps := Box.CenteredSquare.centeredSquare_contains_trans tripleNonnegative tripleNonnegative
    (sumNonnegative tripleNonnegative tripleNonnegative) firstStep secondStep
  have threeSteps := Box.CenteredSquare.centeredSquare_contains_trans
    (sumNonnegative tripleNonnegative tripleNonnegative) tripleNonnegative
    (sumNonnegative (sumNonnegative tripleNonnegative tripleNonnegative) tripleNonnegative) twoSteps thirdStep
  have fourSteps := Box.CenteredSquare.centeredSquare_contains_trans
    (sumNonnegative (sumNonnegative tripleNonnegative tripleNonnegative) tripleNonnegative) tripleNonnegative
    (sumNonnegative (sumNonnegative (sumNonnegative tripleNonnegative tripleNonnegative) tripleNonnegative)
      tripleNonnegative) threeSteps fourthStep
  have outerNonnegative : 0 ≤ 32 * radius := Fraction.Order.Arithmetic.mul_nonneg_direct
    (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).le radiusPositive.le
  let common := Box.Square.Centered.Affine.centeredSquare (first.center index) (32 * radius) outerNonnegative
  have firstInside :
      (Box.Square.Centered.Affine.centeredSquare (first.center index) radius radiusPositive.le).Contains
        (first.center index) := by
    have inside := (first.frame.owners index).2.initial.box.contains_center
    rewrite [first.frame_box index, Box.CenteredSquare.centeredSquare_center] at inside
    exact inside
  have firstCommon : (first.frame.owners index).2.initial.box.Refines common := by
    rewrite [first.frame_box index]
    exact Box.CenteredSquare.centeredSquare_refines_of_center_contains radiusPositive.le radiusPositive.le
      outerNonnegative firstInside (by
        have paid := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
          (Fraction.Cast.Order.natCast_le_direct (m := 2) (n := 32) (by decide)) radiusPositive.le
        exact (show radius + radius = 2 * radius by ring1).trans_le paid)
  have lastCommon : (first.frame.owners finalIndex).2.initial.box.Refines common := by
    rewrite [first.frame_box finalIndex]
    apply Box.CenteredSquare.centeredSquare_refines_of_center_contains radiusPositive.le _ outerNonnegative fourSteps
    have paid := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct (m := 13) (n := 32) (by decide)) radiusPositive.le
    exact (show ((3 * radius + 3 * radius) + 3 * radius) + 3 * radius + radius = 13 * radius by ring1).trans_le paid
  have commonSmall : common.diagonalSq <
      Dense.Gaussian.Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold budget.ambient
        (budget.separationAt a aLower) :=
    (Box.Square.Centered.Affine.centeredSquare_diagonalSq _ outerNonnegative).trans_lt
      (budget.radiusExpandedSmallAt a aLower)
  by_cases same : finalIndex = index
  · exact same
  · have separated := bottom.separated index finalIndex (fun equal => same equal.symm)
    have degreePositive : 0 < (Polynomial.Power.Gaussian.rootPolynomial a degree).natDegree := by
      rewrite [Polynomial.Power.Gaussian.rootPolynomial_degree]
      exact degree.positive
    exact (Track.Separation.Separated.separated_tracks_not_supported_in_small_common_box_of_refines
      degreePositive (budget.separationAt a aLower) (first.frame.owners index).2 (first.frame.owners finalIndex).2
      (first.frame.owners index).2.initial (first.frame.owners finalIndex).2.initial
      (first.frame_supported index) (first.frame_supported finalIndex) separated common firstCommon lastCommon
      commonSmall).elim

/-- Materialize an actual stationary local move on the same retained prepared fibre. -/
def stationary {parameter : Gaussian.Basic.Canonical}
    {lower : lowerBound ≤ Gaussian.Norm.Basic.normSq parameter}
    (fibre : Preparation.Budget.FibreAt budget parameter lower) (atLeastTwo : 2 ≤ degree.value) :
    Move fibre.frame fibre.frame :=
  Move.ofFrames atLeastTwo fibre.frame fibre.frame fibre.separated (fun index => by
    rewrite [fibre.bound index, show parameter - parameter = 0 from by
      apply Gaussian.Basic.ext <;> simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.zero_re, Gaussian.Basic.zero_im] <;> ring1,
      Gaussian.Norm.Basic.normSq_zero]
    exact budget.bound_positive)

/-- Two actual opposite moves between same-budget fibres return the same original source label. -/
theorem two_move_return
    {a b : Gaussian.Basic.Canonical}
    {aLower : lowerBound ≤ Gaussian.Norm.Basic.normSq a}
    {bLower : lowerBound ≤ Gaussian.Norm.Basic.normSq b}
    (first : Preparation.Budget.FibreAt budget a aLower) (second : Preparation.Budget.FibreAt budget b bLower)
    (atLeastTwo : 2 ≤ degree.value)
    (forward : Move first.frame second.frame) (backward : Move second.frame first.frame) (index : Fin degree.value) :
    backward.targetIndex (forward.targetIndex index) = index := by
  let same := stationary first atLeastTwo
  have returned := four_move_return first second first first forward backward same same index
  rewrite [same.stationary_targetIndex atLeastTwo, same.stationary_targetIndex atLeastTwo] at returned
  exact returned

/-- Three actual same-budget moves around a triangle return the same original source label. -/
theorem three_move_return
    {a b c : Gaussian.Basic.Canonical}
    {aLower : lowerBound ≤ Gaussian.Norm.Basic.normSq a}
    {bLower : lowerBound ≤ Gaussian.Norm.Basic.normSq b}
    {cLower : lowerBound ≤ Gaussian.Norm.Basic.normSq c}
    (first : Preparation.Budget.FibreAt budget a aLower) (second : Preparation.Budget.FibreAt budget b bLower)
    (third : Preparation.Budget.FibreAt budget c cLower)
    (atLeastTwo : 2 ≤ degree.value) (firstMove : Move first.frame second.frame)
    (secondMove : Move second.frame third.frame) (lastMove : Move third.frame first.frame) (index : Fin degree.value) :
    lastMove.targetIndex (secondMove.targetIndex (firstMove.targetIndex index)) = index := by
  let same := stationary first atLeastTwo
  have returned := four_move_return first second third first firstMove secondMove lastMove same index
  rewrite [same.stationary_targetIndex atLeastTwo] at returned
  exact returned

/-- Two-step and direct actual transports between the same retained fibres have the same original target label.

An actual reverse move closes both routes. The two- and three-move return
laws identify its outputs, and injectivity of that same stored reverse
transport identifies the original target indices.
-/
theorem targetIndex_comp
    {a b c : Gaussian.Basic.Canonical}
    {aLower : lowerBound ≤ Gaussian.Norm.Basic.normSq a}
    {bLower : lowerBound ≤ Gaussian.Norm.Basic.normSq b}
    {cLower : lowerBound ≤ Gaussian.Norm.Basic.normSq c}
    (first : Preparation.Budget.FibreAt budget a aLower) (second : Preparation.Budget.FibreAt budget b bLower)
    (third : Preparation.Budget.FibreAt budget c cLower)
    (atLeastTwo : 2 ≤ degree.value) (firstMove : Move first.frame second.frame)
    (secondMove : Move second.frame third.frame) (direct : Move first.frame third.frame)
    (reverse : Move third.frame first.frame) (index : Fin degree.value) :
    secondMove.targetIndex (firstMove.targetIndex index) = direct.targetIndex index :=
  reverse.targetIndex_injective
    ((three_move_return first second third atLeastTwo firstMove secondMove reverse index).trans
      (two_move_return first third atLeastTwo direct reverse index).symm)

/-- Actual moves between the same retained source and target fibres classify each original label identically. -/
theorem targetIndex_eq
    {a b : Gaussian.Basic.Canonical}
    {aLower : lowerBound ≤ Gaussian.Norm.Basic.normSq a}
    {bLower : lowerBound ≤ Gaussian.Norm.Basic.normSq b}
    (first : Preparation.Budget.FibreAt budget a aLower) (second : Preparation.Budget.FibreAt budget b bLower)
    (atLeastTwo : 2 ≤ degree.value)
    (left right : Move first.frame second.frame) (reverse : Move second.frame first.frame) (index : Fin degree.value) :
    left.targetIndex index = right.targetIndex index :=
  reverse.targetIndex_injective
    ((two_move_return first second atLeastTwo left reverse index).trans
      (two_move_return first second atLeastTwo right reverse index).symm)

end Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt
