module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Power.Gaussian.Reference
import Purelib.RootIsolation.Exact.Ownership.Radius
import Purelib.RootIsolation.Owner.Bridge.Basic
public import Purelib.RootIsolation.Owner.Bridge.Transport
import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.RootIsolation.Power.Isolation
public import Purelib.RootIsolation.Progressive.Chamber.Overlap
import Purelib.RootIsolation.Progressive.Power.EqualNorm.Move.Budget
import Purelib.RootIsolation.Progressive.Power.EqualNorm.Move.Frame
import Purelib.RootIsolation.Progressive.Power.EqualNorm.Move.Track
public import Purelib.RootIsolation.Progressive.Power.EqualNorm.Rebase.Matching
import Purelib.RootIsolation.Progressive.Power.Frame.Basic
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.RootIsolation.Exact.Basic
import Purelib.RootIsolation.Exact.Ownership.Basic
import Purelib.RootIsolation.FTA.Squarefree.Basic
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Track.Basic

/-! Common refined bridge states and chamber overlaps for equal-norm power-family rebasing. -/

public section

namespace Purelib.RootIsolation.Progressive.Power.EqualNorm.Rebase.Overlap

open Purelib.Polynomial.Power.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.RootIsolation.Progressive.Power.EqualNorm.Move.Budget (GlobalMoveSmall)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data
open Purelib
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Data.Gaussian

/-- The common refined target-polynomial state used as the actual bridge
box between the transported frame and the independent target isolation. -/
@[expose] def rebaseRefinedState
    {source target : Canonical}
    (sourceNonzero : source ≠ 0) (targetNonzero : target ≠ 0)
    (equalNorm : normSq source = normSq target)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : GlobalMoveSmall sourceNonzero target degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    State.WindingOne.Basic.WindingOneState (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
        degree)) :=
  let output :=
    (Power.Isolation.isolationResult targetNonzero degree degreeAtLeastTwo).boxes.isolation
  let track := Move.Track.transportedFrameTrack sourceNonzero targetNonzero equalNorm
    degree degreeAtLeastTwo small index
  track.refine track.initial
    (Exact.Ownership.Radius.assignmentRadius (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
        degree))
        output)
    (Exact.Ownership.Radius.assignmentRadius_pos
      (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
        degree))
        output)

/-- Same-polynomial bridge on the common refined owner box. -/
@[expose] def rebaseBridge
    {source target : Canonical}
    (sourceNonzero : source ≠ 0) (targetNonzero : target ≠ 0)
    (equalNorm : normSq source = normSq target)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : GlobalMoveSmall sourceNonzero target degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    OwnerBridge
      (Move.Frame.transportedFrame sourceNonzero targetNonzero degree degreeAtLeastTwo
        small.toMoveSmall).polynomial
      (Frame.Basic.chamberFrame targetNonzero degree degreeAtLeastTwo).polynomial := by
  let state := rebaseRefinedState sourceNonzero targetNonzero equalNorm
    degree
    degreeAtLeastTwo small index
  let owner : Owner.Local.Basic.LocalOwner
      (Power.Gaussian.rootPolynomial target degree) :=
    { box := state.box
      proper := state.proper
      clearance := state.clearance
      rawWindingFour := state.rawWindingFour }
  exact (OwnerBridge.reflexive owner).cast
    (Move.Frame.transportedFrame_polynomial sourceNonzero targetNonzero degree
      degreeAtLeastTwo small.toMoveSmall).symm
    (Frame.Basic.chamberFrame_polynomial targetNonzero degree degreeAtLeastTwo).symm

/-- The overlap bridge keeps exactly the common refined target-polynomial state box. -/
@[simp] theorem rebaseBridge_box
    {source target : Canonical}
    (sourceNonzero : source ≠ 0) (targetNonzero : target ≠ 0)
    (equalNorm : normSq source = normSq target)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : GlobalMoveSmall sourceNonzero target degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (rebaseBridge sourceNonzero targetNonzero equalNorm degree
      degreeAtLeastTwo small index).box =
      (rebaseRefinedState sourceNonzero targetNonzero equalNorm degree
        degreeAtLeastTwo small index).box := by
  rw [rebaseBridge]
  rw [OwnerBridge.cast_box]
  rfl

/-- The common bridge box refines its retained owner in the transported frame. -/
theorem rebaseBridge_refines_transported
    {source target : Canonical}
    (sourceNonzero : source ≠ 0) (targetNonzero : target ≠ 0)
    (equalNorm : normSq source = normSq target)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : GlobalMoveSmall sourceNonzero target degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (rebaseBridge sourceNonzero targetNonzero equalNorm degree
      degreeAtLeastTwo
      small index).box.Refines
      ((Move.Frame.transportedFrame sourceNonzero targetNonzero degree degreeAtLeastTwo
        small.toMoveSmall).owner index).box := by
  rw [rebaseBridge_box]
  exact ((Move.Track.transportedFrameTrack sourceNonzero targetNonzero equalNorm degree
    degreeAtLeastTwo small index).nested _ _ _).trans
      (Move.Track.transportedFrameTrack_initial_refines sourceNonzero targetNonzero
        equalNorm degree degreeAtLeastTwo small index)

/-- The selected target-isolation box equals the independent chamber owner box at the retained rebase-map index. -/
theorem selectedTargetBox_eq_rebaseMap_owner
    {source target : Canonical}
    (sourceNonzero : source ≠ 0) (targetNonzero : target ≠ 0)
    (equalNorm : normSq source = normSq target)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : GlobalMoveSmall sourceNonzero target degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    ((Power.Isolation.isolationResult targetNonzero degree
        degreeAtLeastTwo).boxes.isolation.tracks.get
      (Matching.transportedOwnerSelection sourceNonzero targetNonzero equalNorm
        degree
        degreeAtLeastTwo small index).owner).initial.box =
      ((Frame.Basic.chamberFrame targetNonzero degree degreeAtLeastTwo).owner
        (Matching.rebaseMap sourceNonzero targetNonzero equalNorm degree
          degreeAtLeastTwo small index)).box := by
  exact Matching.targetTrack_get_box_eq_chamber_owner targetNonzero degree
    degreeAtLeastTwo _

/-- The common bridge box lies in the strict interior of the target chamber owner selected by the original matching. -/
theorem rebaseBridge_refines_target
    {source target : Canonical}
    (sourceNonzero : source ≠ 0) (targetNonzero : target ≠ 0)
    (equalNorm : normSq source = normSq target)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : GlobalMoveSmall sourceNonzero target degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (rebaseBridge sourceNonzero targetNonzero equalNorm degree
      degreeAtLeastTwo
      small index).box.StrictInterior
      ((Frame.Basic.chamberFrame targetNonzero degree degreeAtLeastTwo).owner
        ((Matching.rebaseMatching sourceNonzero targetNonzero equalNorm degree
          degreeAtLeastTwo small).forward index)).box := by
  have strict :=
    (Matching.transportedOwnerSelection sourceNonzero targetNonzero equalNorm degree
      degreeAtLeastTwo small index).strict
  rw [rebaseBridge_box,
    Matching.rebaseMatching_forward]
  rw [← selectedTargetBox_eq_rebaseMap_owner sourceNonzero targetNonzero
    equalNorm degree degreeAtLeastTwo small index]
  exact strict

/-- Complete same-polynomial overlap which rebases the moved owners to the
independently computed target frame. -/
@[expose] def rebaseOverlap
    {source target : Canonical}
    (sourceNonzero : source ≠ 0) (targetNonzero : target ≠ 0)
    (equalNorm : normSq source = normSq target)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : GlobalMoveSmall sourceNonzero target degree degreeAtLeastTwo) :
    Chamber.Overlap.ChamberOverlap
      (Move.Frame.transportedFrame sourceNonzero targetNonzero degree degreeAtLeastTwo
        small.toMoveSmall)
      (Frame.Basic.chamberFrame targetNonzero degree degreeAtLeastTwo) where
  matching := Matching.rebaseMatching sourceNonzero targetNonzero equalNorm degree
    degreeAtLeastTwo small
  bridge := rebaseBridge sourceNonzero targetNonzero equalNorm degree
    degreeAtLeastTwo small
  bridge_refines_left := rebaseBridge_refines_transported sourceNonzero
    targetNonzero equalNorm degree degreeAtLeastTwo small
  bridge_refines_right := fun index =>
    Box.Refinement.StrictInterior.refines
      (rebaseBridge_refines_target sourceNonzero targetNonzero equalNorm degree degreeAtLeastTwo small index)

end Purelib.RootIsolation.Progressive.Power.EqualNorm.Rebase.Overlap

end
