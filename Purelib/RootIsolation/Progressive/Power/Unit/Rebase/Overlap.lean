module

import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Nonzero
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
import Purelib.RootIsolation.Power.Unit.Move.Budget
public import Purelib.RootIsolation.Progressive.Chamber.Overlap
import Purelib.RootIsolation.Progressive.Power.Frame.Basic
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Frame
import Purelib.RootIsolation.Progressive.Power.Unit.Move.Track
public import Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Matching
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

/-! Common refined bridge states and chamber overlaps for unit-circle power-family rebasing. -/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Overlap

open Purelib.Polynomial.Power.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation.Owner.Bridge.Basic (OwnerBridge)
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data
open Purelib
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Data.Gaussian

/-- Refine the original transported track at its retained owner-assignment radius. -/
@[expose] def unitRebaseRefinedState
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    State.WindingOne.Basic.WindingOneState (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
        degree)) :=
  let output :=
    (Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree
      degreeAtLeastTwo).boxes.isolation
  let track := Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree
    degreeAtLeastTwo small index
  track.refine track.initial
    (Exact.Ownership.Radius.assignmentRadius (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
        degree))
        output)
    (Exact.Ownership.Radius.assignmentRadius_pos (Power.Gaussian.rootPolynomial target degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial target
        degree))
        output)

/-- Package the refined transported state as the bridge to its assigned independent target owner. -/
@[expose] def unitRebaseBridge
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    OwnerBridge
      (Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo
        small).polynomial
      (Frame.Basic.chamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree
        degreeAtLeastTwo).polynomial := by
  let state := unitRebaseRefinedState sourceUnit targetUnit degree
    degreeAtLeastTwo small index
  let owner : Owner.Local.Basic.LocalOwner
      (Power.Gaussian.rootPolynomial target degree) :=
    { box := state.box
      proper := state.proper
      clearance := state.clearance
      rawWindingFour := state.rawWindingFour }
  exact (OwnerBridge.reflexive owner).cast
    (Move.Frame.unitTransportedFrame_polynomial sourceUnit targetUnit degree
      degreeAtLeastTwo small).symm
    (Frame.Basic.chamberFrame_polynomial (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit)
      degree
      degreeAtLeastTwo).symm

/-- The rebase bridge retains the exact refined transported state box. -/
@[simp] theorem unitRebaseBridge_box
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (unitRebaseBridge sourceUnit targetUnit degree degreeAtLeastTwo small
      index).box =
      (unitRebaseRefinedState sourceUnit targetUnit degree degreeAtLeastTwo
        small index).box := by
  unfold unitRebaseBridge
  rw [OwnerBridge.cast_box]
  rfl

/-- The rebase bridge refines the original transported chamber owner. -/
theorem unitRebaseBridge_refines_transported
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (unitRebaseBridge sourceUnit targetUnit degree degreeAtLeastTwo small
      index).box.Refines
      ((Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo
        small).owner index).box := by
  rw [unitRebaseBridge_box]
  exact ((Move.Track.unitTransportedFrameTrack sourceUnit targetUnit degree
    degreeAtLeastTwo small index).nested _ _ _).trans
      (Move.Track.unitTransportedFrameTrack_initial_refines sourceUnit targetUnit degree
        degreeAtLeastTwo small index)

/-- The selected target box equals the chamber owner selected by the original rebase map. -/
theorem unitSelectedTargetBox_eq_rebaseMap_owner
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    ((Power.Isolation.isolationResult (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree
        degreeAtLeastTwo).boxes.isolation.tracks.get
      (Matching.unitTransportedOwnerSelection sourceUnit targetUnit degree
        degreeAtLeastTwo small index).owner).initial.box =
      ((Frame.Basic.chamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree
        degreeAtLeastTwo).owner
        (Matching.unitRebaseMap sourceUnit targetUnit degree degreeAtLeastTwo small
          index)).box :=
  Matching.unitTargetTrack_get_box_eq_chamber_owner targetUnit degree degreeAtLeastTwo _

/-- The rebase bridge lies in the strict interior of its assigned independent target owner. -/
theorem unitRebaseBridge_refines_target
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo)
    (index : Fin (Power.Gaussian.reference target degree).degree) :
    (unitRebaseBridge sourceUnit targetUnit degree degreeAtLeastTwo small
      index).box.StrictInterior
      ((Frame.Basic.chamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree
        degreeAtLeastTwo).owner
        ((Matching.unitRebaseMatching sourceUnit targetUnit degree degreeAtLeastTwo
          small).forward index)).box := by
  have strict :=
    (Matching.unitTransportedOwnerSelection sourceUnit targetUnit degree
      degreeAtLeastTwo
      small index).strict
  rw [unitRebaseBridge_box,
    Matching.unitRebaseMatching_forward]
  rw [← unitSelectedTargetBox_eq_rebaseMap_owner sourceUnit targetUnit degree
    degreeAtLeastTwo small index]
  exact strict

/-- Build the rebase overlap using the retained finite matching and original refinement bridges. -/
@[expose] def unitRebaseOverlap
    {source target : Canonical}
    (sourceUnit : normSq source = 1) (targetUnit : normSq target = 1)
    (degree : RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (small : UnitMoveSmall sourceUnit targetUnit degree degreeAtLeastTwo) :
    Chamber.Overlap.ChamberOverlap
      (Move.Frame.unitTransportedFrame sourceUnit targetUnit degree degreeAtLeastTwo small)
      (Frame.Basic.chamberFrame (Norm.Nonzero.nonzero_of_normSq_eq_one targetUnit) degree
        degreeAtLeastTwo) where
  matching := Matching.unitRebaseMatching sourceUnit targetUnit degree degreeAtLeastTwo
    small
  bridge := unitRebaseBridge sourceUnit targetUnit degree degreeAtLeastTwo small
  bridge_refines_left := unitRebaseBridge_refines_transported sourceUnit
    targetUnit degree degreeAtLeastTwo small
  bridge_refines_right := fun index =>
    Box.Refinement.StrictInterior.refines
      (unitRebaseBridge_refines_target sourceUnit targetUnit degree degreeAtLeastTwo small index)

end Purelib.RootIsolation.Progressive.Power.Unit.Rebase.Overlap

end
