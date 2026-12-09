module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.RootIsolation.State.WindingOne.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.RootIsolation.SquareRoot.Preparation.Bank.Adaptive
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Rational.Box.Sample
public import Purelib.Riemann.Topology.PreparedCycleModels
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Riemann.Topology.SquareRootContinuationChain

@[expose] public section

/-!
Reassemble the original cycle from exact adaptive bank selections.  These
inputs retain the original geometry and sheet owners before any banks are
forced.  The equations identify the full prepared objects, including depths
and ordered banks, rather than only the value of an integral.
-/

namespace Purelib.Riemann.Topology.PreparedCycleBankReplay

open PreparedCycleModels (PreparedBoundaryDoublePath PreparedDoublePath Owner Box Coordinate Gaussian)
open _root_.Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Curves.Hyperelliptic.Branches.Cuts (refinedState refinedTrackAnchor connectorAt connectorAt_withinAmbient)
open Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts (ownerBoundaryPath ownerBoundaryPath_withinAmbient)
open Purelib.RootIsolation.SquareRoot.Preparation.Bank
open Purelib.RootIsolation.SquareRoot.Preparation.Bank.Adaptive (Task Selected)

variable {genus : Nat} {curve : Curves.Hyperelliptic.Basic.HyperellipticCurve genus}

open Purelib.Curves.Hyperelliptic in
open Purelib.RootIsolation in
set_option genInjectivity false in
/-- One endpoint ambient box paired with its winding-one state for boundary replay. -/
structure BoundaryEndpointState (curve : Basic.HyperellipticCurve genus) where
  /-- Original ambient box of the winding-one state. -/
  ambient : Box
  /-- Actual winding-one state on the retained ambient box. -/
  state : State.WindingOne.Basic.WindingOneState curve.polynomial ambient

open Purelib.Curves.Hyperelliptic in
set_option genInjectivity false in
/-- The four endpoint root owners retained for a four-part boundary replay. -/
structure BoundaryOwners (curve : Basic.HyperellipticCurve genus) (leftAnchor rightAnchor : Gaussian) where
  /-- Original root owner at the forward path's start. -/
  forward : Owner (curve.polynomial.eval leftAnchor)
  /-- Original root owner for the right-state boundary. -/
  right : Owner (curve.polynomial.eval rightAnchor)
  /-- Original root owner at the backward path's start. -/
  backward : Owner (curve.polynomial.eval rightAnchor)
  /-- Original root owner for the left-state boundary. -/
  left : Owner (curve.polynomial.eval leftAnchor)

open Purelib.Curves.Hyperelliptic in
open Purelib.Polynomial in
set_option genInjectivity false in
/-- Original owners and paths for a four-part boundary replay.

Retains both winding-one states, the clear connector and its containment, four distinct root owners and a positive
target root diameter. -/
structure BoundaryInput (curve : Basic.HyperellipticCurve genus) where
  /-- Original ambient box and winding-one state on the left endpoint. -/
  leftEndpoint : BoundaryEndpointState curve
  /-- Original ambient box and winding-one state on the right endpoint. -/
  rightEndpoint : BoundaryEndpointState curve
  /-- Ambient box for the retained clear connector. -/
  connectorAmbient : Box
  /-- Original clear connector between the retained state anchors. -/
  connector : ClearPath curve.polynomial connectorAmbient
    leftEndpoint.state.box.anchor rightEndpoint.state.box.anchor
  /-- Containment certificate for the actual retained path. -/
  within : connector.WithinAmbient
  /-- Four endpoint root owners for the forward, right, backward and left parts. -/
  owners : BoundaryOwners curve leftEndpoint.state.box.anchor rightEndpoint.state.box.anchor
  /-- Requested positive root diameter. -/
  diameter : Coordinate
  /-- Strict positivity of the retained diameter. -/
  positive : 0 < diameter

constructive_injectivity BoundaryInput

namespace BoundaryInput

/-- Original ambient box of the left winding-one state. -/
abbrev leftAmbient (input : BoundaryInput curve) : Box :=
  input.leftEndpoint.ambient

/-- Original ambient box of the right winding-one state. -/
abbrev rightAmbient (input : BoundaryInput curve) : Box :=
  input.rightEndpoint.ambient

open Purelib.RootIsolation in
/-- Actual left winding-one state. -/
abbrev leftState (input : BoundaryInput curve) :
    State.WindingOne.Basic.WindingOneState curve.polynomial input.leftAmbient :=
  input.leftEndpoint.state

open Purelib.RootIsolation in
/-- Actual right winding-one state. -/
abbrev rightState (input : BoundaryInput curve) :
    State.WindingOne.Basic.WindingOneState curve.polynomial input.rightAmbient :=
  input.rightEndpoint.state

/-- Original root owner at the forward path's start. -/
abbrev forwardOwner (input : BoundaryInput curve) : Owner (curve.polynomial.eval input.leftState.box.anchor) :=
  input.owners.forward

/-- Original root owner for the right-state boundary. -/
abbrev rightOwner (input : BoundaryInput curve) : Owner (curve.polynomial.eval input.rightState.box.anchor) :=
  input.owners.right

/-- Original root owner at the backward path's start. -/
abbrev backwardOwner (input : BoundaryInput curve) : Owner (curve.polynomial.eval input.rightState.box.anchor) :=
  input.owners.backward

/-- Original root owner for the left-state boundary. -/
abbrev leftOwner (input : BoundaryInput curve) : Owner (curve.polynomial.eval input.leftState.box.anchor) :=
  input.owners.left

open Purelib.RootIsolation in
/-- Singleton adaptive task for the original forward connector and owner. -/
def forward (input : BoundaryInput curve) := [Task.ofPath input.connector
  input.within input.forwardOwner]
section
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.RootIsolation
/-- Singleton adaptive task for the original right-state boundary and owner. -/
def right (input : BoundaryInput curve) :=
  [Task.ofPath (ownerBoundaryPath input.rightState)
    (ownerBoundaryPath_withinAmbient input.rightState) input.rightOwner]
/-- Singleton adaptive task for the reversed connector and backward owner. -/
def backward (input : BoundaryInput curve) :=
  [Task.ofPath (BranchCutLifts.ClearPath.reverse input.connector)
    (BranchCutLifts.ClearPath.reverse_withinAmbient input.connector input.within)
    input.backwardOwner]
/-- Singleton adaptive task for the original left-state boundary and owner. -/
def left (input : BoundaryInput curve) :=
  [Task.ofPath (ownerBoundaryPath input.leftState)
    (ownerBoundaryPath_withinAmbient input.leftState) input.leftOwner]

end

/-- Construct the original four-part boundary from the retained input.

Uses its actual geometric path data, endpoint owners and positive diameter. -/
def original (input : BoundaryInput curve) : PreparedBoundaryDoublePath curve :=
  PreparedBoundaryDoublePath.total input.leftState input.rightState input.connector input.within
    input.forwardOwner input.rightOwner input.backwardOwner input.leftOwner input.diameter input.positive

open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.RootIsolation in
/-- Restore the prepared four-part boundary from retained adaptive selections.

Keeps the four independently selected singleton banks and their separate depths, preserving the input geometry, original
root owners and selected executable banks. -/
def restore (input : BoundaryInput curve)
    (forward : Selected input.forward input.diameter input.positive)
    (right : Selected input.right input.diameter input.positive)
    (backward : Selected input.backward input.diameter input.positive)
    (left : Selected input.left input.diameter input.positive) :
      PreparedBoundaryDoublePath curve where
  geometry :=
    { left :=
        { ambient := input.leftAmbient
          state := input.leftState
          boundaryPath := ownerBoundaryPath input.leftState }
      right :=
        { ambient := input.rightAmbient
          state := input.rightState
          boundaryPath := ownerBoundaryPath input.rightState }
      connectorAmbient := input.connectorAmbient
      connector := input.connector }
  rootDiameter := input.diameter
  rootDiameterPositive := input.positive
  forwardBank :=
    { depth := forward.depth
      owner := input.forwardOwner
      checked := forward.banks.head }
  rightBoundaryBank :=
    { depth := right.depth
      owner := input.rightOwner
      checked := right.banks.head }
  backwardBank :=
    { depth := backward.depth
      owner := input.backwardOwner
      checked := backward.banks.head }
  leftBoundaryBank :=
    { depth := left.depth
      owner := input.leftOwner
      checked := left.banks.head }

open Purelib.RootIsolation in
/-- The restored four-part boundary equals its original construction.

Requires exact equality of the supplied selections with the original adaptive selector results, preserving every
retained bank and depth. -/
theorem restore_eq (input : BoundaryInput curve)
    (forward : Selected input.forward input.diameter input.positive)
    (right : Selected input.right input.diameter input.positive)
    (backward : Selected input.backward input.diameter input.positive)
    (left : Selected input.left input.diameter input.positive)
    (forwardEq : forward = Adaptive.select input.forward input.diameter input.positive)
    (rightEq : right = Adaptive.select input.right input.diameter input.positive)
    (backwardEq : backward = Adaptive.select input.backward input.diameter input.positive)
    (leftEq : left = Adaptive.select input.left input.diameter input.positive) :
    input.restore forward right backward left = input.original := by
  calc
    input.restore forward right backward left =
        input.restore
          (Adaptive.select input.forward input.diameter input.positive)
          (Adaptive.select input.right input.diameter input.positive)
          backward left :=
      congrArg₂ (fun forward right => input.restore forward right backward left) forwardEq rightEq
    _ = input.restore
        (Adaptive.select input.forward input.diameter input.positive)
        (Adaptive.select input.right input.diameter input.positive)
        (Adaptive.select input.backward input.diameter input.positive)
        (Adaptive.select input.left input.diameter input.positive) :=
      congrArg₂ (fun backward left => input.restore
        (Adaptive.select input.forward input.diameter input.positive)
        (Adaptive.select input.right input.diameter input.positive)
        backward left) backwardEq leftEq
    _ = input.original := by rfl

open Purelib.Curves.Hyperelliptic.Branches in
/-- Build four-part boundary input from original refined branch owners.

Uses the branch bank at the supplied refinement and its exact connector containment, retaining the supplied root owners
and unit diameter. -/
def ofOwners (branches : BranchIsolation.Data curve) (higher : 1 < curve.polynomial.natDegree)
    (left right : BranchIsolation.Data.Index branches) (refinement : Nat)
    (forwardOwner : Owner (curve.polynomial.eval (refinedTrackAnchor branches higher left refinement)))
    (rightOwner backwardOwner : Owner (curve.polynomial.eval (refinedTrackAnchor branches higher right
      refinement)))
    (leftOwner : Owner (curve.polynomial.eval (refinedTrackAnchor branches higher left refinement))) :
      BoundaryInput curve :=
  { leftEndpoint :=
      { ambient := _
        state := refinedState branches higher left refinement }
    rightEndpoint :=
      { ambient := _
        state := refinedState branches higher right refinement }
    connectorAmbient := _
    connector := connectorAt branches higher left right refinement
    within := connectorAt_withinAmbient branches higher left right refinement
    owners :=
      { forward := forwardOwner
        right := rightOwner
        backward := backwardOwner
        left := leftOwner }
    diameter := 1
    positive := by decide }

end BoundaryInput

open Purelib.Curves.Hyperelliptic in
open Purelib.Polynomial in
set_option genInjectivity false in
/-- Original two-direction bridge replay input.

Retains one clear path and its containment, distinct forward and backward endpoint owners, and a positive root diameter.
-/
structure BridgeInput (curve : Basic.HyperellipticCurve genus) where
  /-- Ambient box of the original bridge path. -/ ambient : Box
  /-- Original bridge start coordinate. -/ start : Gaussian
  /-- Original bridge finish coordinate. -/ finish : Gaussian
  /-- Actual clear bridge path with its retained endpoints. -/ path : ClearPath curve.polynomial
    ambient start finish
  /-- Containment certificate for the actual retained path. -/ within : path.WithinAmbient
  /-- Original root owner at the forward path's start. -/ forwardOwner : Owner (curve.polynomial.eval start)
  /-- Original root owner at the backward path's start. -/ backwardOwner : Owner (curve.polynomial.eval finish)
  /-- Requested positive root diameter. -/ diameter : Coordinate
  /-- Strict positivity of the retained diameter. -/ positive : 0 < diameter

constructive_injectivity BridgeInput

namespace BridgeInput

open Purelib.Curves.Hyperelliptic.Branches in
open Purelib.RootIsolation in
/-- Ordered forward and reversed adaptive tasks for the retained bridge.

Each task keeps its original endpoint owner and the exact path containment witness. -/
def tasks (input : BridgeInput curve) :=
  [Task.ofPath input.path input.within input.forwardOwner,
   Task.ofPath (BranchCutLifts.ClearPath.reverse input.path)
     (BranchCutLifts.ClearPath.reverse_withinAmbient input.path input.within) input.backwardOwner]

/-- Construct the original two-direction bridge from the retained input.

Uses its actual geometric path data, endpoint owners and positive diameter. -/
def original (input : BridgeInput curve) : PreparedDoublePath curve :=
  PreparedDoublePath.total input.path input.within input.forwardOwner input.backwardOwner input.diameter input.positive

section
open Purelib.RootIsolation
/-- Restore the prepared two-direction bridge from retained adaptive selections.

Keeps the two original tasks in one selected bank and their common depth, preserving the input geometry, original root
owners and selected executable banks. -/
def restore (input : BridgeInput curve) (selected : Selected input.tasks
  input.diameter input.positive) :
    PreparedDoublePath curve where
  geometry :=
    { ambient := input.ambient
      start := input.start
      finish := input.finish
      basePath := input.path }
  depth := selected.depth
  rootDiameter := input.diameter
  rootDiameterPositive := input.positive
  forwardOwner := input.forwardOwner
  forwardChecked := selected.banks.head
  backwardOwner := input.backwardOwner
  backwardChecked := selected.banks.tail.head

/-- The restored two-direction bridge equals its original construction.

Requires exact equality of the supplied selections with the original adaptive selector results, preserving every
retained bank and depth. -/
theorem restore_eq (input : BridgeInput curve) (selected : Selected input.tasks
  input.diameter input.positive)
    (equal : selected = Adaptive.select input.tasks input.diameter input.positive) :
    input.restore selected = input.original := by
  cases equal
  rfl

end

open Purelib.Curves.Hyperelliptic.Branches in
/-- Build two-direction bridge input from original refined branch owners.

Uses the branch bank at the supplied refinement and its exact connector containment, retaining the supplied root owners
and unit diameter. -/
def ofOwners (branches : BranchIsolation.Data curve) (higher : 1 < curve.polynomial.natDegree)
    (left right : BranchIsolation.Data.Index branches) (refinement : Nat)
    (forwardOwner : Owner (curve.polynomial.eval (refinedTrackAnchor branches higher left refinement)))
    (backwardOwner : Owner (curve.polynomial.eval (refinedTrackAnchor branches higher right refinement))) :
      BridgeInput curve :=
  { ambient := _, start := _, finish := _
    path := connectorAt branches higher left right refinement
    within := connectorAt_withinAmbient branches higher left right refinement
    forwardOwner := forwardOwner, backwardOwner := backwardOwner, diameter := 1, positive := by decide }

end BridgeInput

end Purelib.Riemann.Topology.PreparedCycleBankReplay
