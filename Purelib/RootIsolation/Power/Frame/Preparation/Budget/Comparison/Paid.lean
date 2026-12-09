module

public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Frame.Move
public import Purelib.Approximation.Gaussian.Name.Sampling
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Process.Sampling
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RootIsolation.Power.Track.Comparison
import Purelib.Geometry.Rational.Box.CenteredSquare
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Tactic.Ring

/-! # Identify a numerical move by close readings of its actual endpoint roots -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Equivalence
open Rat.Fraction.Order

variable {lowerBound ceiling : Fraction.Rational} {degree : Nat.Positive.RootDegree}
  {budget : Preparation.Budget lowerBound ceiling degree} {a b : Gaussian.Basic.Canonical}
  {aLower : lowerBound ≤ Gaussian.Norm.Basic.normSq a} {bLower : lowerBound ≤ Gaussian.Norm.Basic.normSq b}

/-- Actual endpoint samples within one radius identify the stored numerical move's selected target.

The continued track retains the same source square. Both that square and
the candidate target square fit in the budget's derivative-small square
centred at the paid source sample. The uniqueness certificate compares
the actual target tracks in that common square before identifying their
bounded labels.
-/
public theorem move_targetIndex_of_samples
    (first : FibreAt budget a aLower) (last : FibreAt budget b bLower)
    (move : Move first.frame last.frame) (index selected : Fin degree.value)
    (u v : Gaussian.Basic.Canonical)
    (firstInside : (first.frame.owners index).2.initial.box.Contains u)
    (lastInside : (last.frame.owners selected).2.initial.box.Contains v)
    (close : Gaussian.Norm.Basic.normSq (v - u) ≤ budget.radius ^ 2) :
    move.targetIndex index = selected := by
  let radius := budget.radius
  let nonnegative := budget.radius_positive.le
  have twice : 0 ≤ 2 * radius := Arithmetic.mul_nonneg_direct (by decide) nonnegative
  have wide : 0 ≤ 32 * radius := Arithmetic.mul_nonneg_direct (by decide) nonnegative
  let common := Box.Square.Centered.Affine.centeredSquare u (32 * radius) wide
  have budgetPadding : radius + 2 * radius ≤ 32 * radius :=
    (show radius + 2 * radius = 3 * radius by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (3 : Fraction.Rational) ≤ 32) nonnegative)
  have coordinates := Gaussian.Norm.Bounds.coordinate_bounds_of_normSq_le nonnegative close
  have containsCoordinate {x y : Fraction.Rational} (lower : -radius ≤ y - x) (upper : y - x ≤ radius) :
      x - radius ≤ y ∧ y ≤ x + radius :=
    ⟨(show x - radius = -radius + x by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct lower x).trans_eq (by ring1)),
      (show y = y - x + x by ring1).trans_le
        ((Arithmetic.add_le_add_right_direct upper x).trans_eq (by ring1))⟩
  have real := containsCoordinate coordinates.1 coordinates.2.1
  have imaginary := containsCoordinate coordinates.2.2.1 coordinates.2.2.2
  have closePoint : (Box.Square.Centered.Affine.centeredSquare u radius nonnegative).Contains v :=
    ⟨real.1, real.2, imaginary.1, imaginary.2⟩
  let row := move.row index
  have originalBox := row.initial_eq.trans
    (congrArg (fun occurrence : Occurrence a degree => occurrence.2.initial.box) row.original_eq)
  have continuedIn : row.continued.2.initial.box.Refines common := by
    rewrite [originalBox, first.frame_box index]
    have inSquare := Eq.mp (congrArg (·.Contains u) (first.frame_box index)) firstInside
    exact (Box.CenteredSquare.centeredSquare_refines_double_at_member nonnegative inSquare).trans
      (Box.CenteredSquare.centeredSquare_refines_of_center_contains twice nonnegative wide
        (Box.Square.Centered.centeredSquare_contains_center u radius nonnegative) budgetPadding)
  have selectedIn : (last.frame.owners selected).2.initial.box.Refines common := by
    rewrite [last.frame_box selected]
    have inSquare := Eq.mp (congrArg (·.Contains v) (last.frame_box selected)) lastInside
    exact (Box.CenteredSquare.centeredSquare_refines_double_at_member nonnegative inSquare).trans
      (Box.CenteredSquare.centeredSquare_refines_of_center_contains twice nonnegative wide closePoint budgetPadding)
  have supported : row.continued.2.initial.box.Refines budget.ambient :=
    Eq.mpr (congrArg (·.Refines budget.ambient) originalBox) (first.frame_supported index)
  have small : common.diagonalSq <
      Dense.Gaussian.Derivative.Separation.Uniqueness.separatedUniquenessDiagonalThreshold budget.ambient
        (budget.separationAt b bLower) :=
    (Box.Square.Centered.Affine.centeredSquare_diagonalSq u wide).trans_lt
      (budget.radiusExpandedSmallAt b bLower)
  let same := Power.Track.rootEquivalent_of_initial_commonSmall last.original.1
    (budget.separationAt b bLower) row.continued.2 (last.frame.owners selected).2
    supported (last.frame_supported selected) common continuedIn selectedIn small
  exact last.frame.distinguish _ _ (row.selected.equivalent.symm.trans same)

/-- A paid carried-root step sufficiently small for this radius yields the same retained numerical label.

The input name agreements identify the original carried programs in the
two actual prepared caches. Two independent comparison stages transfer
the one saved displacement comparison to the named root tracks, whose
paid samples lie in the original endpoint squares.
-/
public theorem move_targetIndex_of_carried_payment
    (first : FibreAt budget a aLower) (last : FibreAt budget b bLower)
    (move : Move first.frame last.frame) (index selected : Fin degree.value)
    {source target : Named} {sourceStart targetStart : Nat} {requested : Fraction.Rational}
    (sourceRead : NamedEquivalent source (first.preparedCache index).approximation.val.toNamed)
    (targetRead : NamedEquivalent target (last.preparedCache selected).approximation.val.toNamed)
    (paid : Comparison (Name.Sampling.approximation target) (Name.Sampling.approximation source)
      targetStart sourceStart requested) (within : requested ≤ budget.radius ^ 2 / 16) :
    move.targetIndex index = selected := by
  let sourceTrack := (first.frame.owners index).2
  let targetTrack := (last.frame.owners selected).2
  let sourceName := ((first.frame.owners index).value first.original.1).name
  let targetName := ((last.frame.owners selected).value last.original.1).name
  have sourceCache := congrArg (fun value : Riemann.RootContinuation.CoherentRoot.Approximation => value.toNamed)
    (first.preparedCache index).approximation_eq
  have targetCache := congrArg (fun value : Riemann.RootContinuation.CoherentRoot.Approximation => value.toNamed)
    (last.preparedCache selected).approximation_eq
  have sourceNameRead : NamedEquivalent source sourceName :=
    sourceRead.trans ((Power.Track.root_equivalent_named first.original.1 sourceTrack).transport
      rfl sourceCache.symm).symm
  have targetNameRead : NamedEquivalent target targetName :=
    targetRead.trans ((Power.Track.root_equivalent_named last.original.1 targetTrack).transport
      rfl targetCache.symm).symm
  let error := budget.radius ^ 2 / 16
  have positive : 0 < error :=
    Field.div_pos_direct (Arithmetic.pow_pos_direct budget.radius_positive 2) (by decide)
  let left := sourceNameRead.symm.compare 0 sourceStart error positive
  let right := targetNameRead.compare targetStart 0 error positive
  let settled := left.trans (paid.symm.trans right)
  have limit : 2 * (error + 2 * (requested + error)) ≤ budget.radius ^ 2 := by
    have firstBound := Arithmetic.add_le_add_right_direct within error
    have two : (0 : Fraction.Rational) ≤ 2 := by decide
    have addInner := Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound two
    have addOuter := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl error) addInner
    have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct addOuter two
    calc
      _ ≤ 2 * (error + 2 * (error + error)) := bounded
      _ = 10 * error := by ring1
      _ ≤ 16 * error :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (10 : Fraction.Rational) ≤ 16) positive.le
      _ = budget.radius ^ 2 :=
        (Fraction.Field.mul_comm 16 error).trans
          (Fraction.Field.div_mul_cancel_of_ne (budget.radius ^ 2) 16 (by decide))
  let u := (Name.Sampling.approximation sourceName).sample settled.leftIndex
  let v := (Name.Sampling.approximation targetName).sample settled.rightIndex
  have sourceInside : sourceTrack.initial.box.Contains u :=
    Power.Track.root_possible_inside_initial first.original.1 sourceTrack sourceName.state
      (Process.Sampling.witnessAt_possible_start sourceName.process sourceName.state settled.leftIndex)
  have targetInside : targetTrack.initial.box.Contains v :=
    Power.Track.root_possible_inside_initial last.original.1 targetTrack targetName.state
      (Process.Sampling.witnessAt_possible_start targetName.process targetName.state settled.rightIndex)
  have close := (Gaussian.Norm.Bounds.normSq_sub_symm v u).trans_le
    ((settled.close (Nat.le_refl _) (Nat.le_refl _)).le.trans limit)
  exact first.move_targetIndex_of_samples last move index selected u v sourceInside targetInside close

end Purelib.RootIsolation.Power.Frame.Preparation.Budget.FibreAt
