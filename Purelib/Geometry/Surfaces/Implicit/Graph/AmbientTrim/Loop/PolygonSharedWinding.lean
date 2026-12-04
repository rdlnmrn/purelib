module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.PolygonSharedSeams
-- Read the two literal shared wall points when proving the directed displacement.
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentHalfPlane
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockChord
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum.Reindex
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Winding of the original shared level tangents and directed polygon chords -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank.SharedCycle

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicBijection cyclicBijection_forward)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Surfaces.Implicit.Graph (contactTangent_entry_pos displacement_component
  portComparison portComparison_compose portComparison_turn_eq)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)

variable {root : Box} {mesh : Mesh root} {model : Sparse Rational 2}
variable {source : Canonical → Rational} {original : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation original model} {bank : PieceBank clip depth}
variable {order : List (Fin bank.rows.length)} (cycle : SharedCycle order)

/-- The directed polygon side velocity between the actual shared points of one original leaf. -/
@[expose] public def chordVelocity (slot : Fin order.length) (steps : Nat) : Canonical :=
  cycle.exitTag slot steps - cycle.entryTag slot steps

/-- The original polygon chord is strictly directed through the leaf's incoming transverse clock. -/
public theorem chordVelocity_forward (slot : Fin order.length) (steps : Nat) :
    let piece := (cycle.arc slot).2
    0 < orientedValue piece.forwardClock ((piece.port false).axis.other.read (cycle.chordVelocity slot steps)) := by
  let piece := (cycle.arc slot).2
  dsimp only [chordVelocity]
  rw [displacement_component]
  unfold entryTag exitTag
  exact Arithmetic.sub_pos_direct (piece.portChord_forwardAt (cycle.entryParameter slot steps)
    (cycle.parameter slot steps) (cycle.parameter_strict slot steps).1)

/-- The retained original affine tangent reading uses the positive unit parameter. -/
public theorem unitPositive : (0 : Rational) < 1 := by decide +kernel

/-- Both original shared level tangents are strict in the original arc's incoming transverse clock. -/
public theorem tangentEndpoints_forward (slot : Fin order.length) (steps : Nat) :
    let piece := (cycle.arc slot).2
    let axis := (piece.port false).axis.other
    0 < orientedValue piece.forwardClock (axis.read (clipTangent model (cycle.entryTag slot steps))) ∧
      0 < orientedValue piece.forwardClock (axis.read (clipTangent model (cycle.exitTag slot steps))) :=
  ⟨contactTangent_entry_pos _ _ (cycle.entryTag_inside slot steps),
    contactTangent_entry_pos _ _ (cycle.exitTag_inside slot steps)⟩

/-- The directed turn between the two original level tangent rays through one admitted leaf. -/
@[expose] public def tangentArcTurn (slot : Fin order.length) (steps : Nat) : Lifted (1 : Rational) :=
  let piece := (cycle.arc slot).2
  (portComparison (piece.port false).axis.other piece.forwardClock
    (clipTangent model (cycle.entryTag slot steps)) (clipTangent model (cycle.exitTag slot steps))
    (cycle.tangentEndpoints_forward slot steps).1 (cycle.tangentEndpoints_forward slot steps).2).val.traversal.turn

/-- The original directed polygon corner between two genuine consecutive shared chord occurrences. -/
@[expose] public def chordCornerTurn (slot : Fin order.length) (steps : Nat) : Lifted (1 : Rational) :=
  let port := (cycle.arc slot).2.port true
  (portComparison port.axis.other port.upper (cycle.chordVelocity slot steps)
    (cycle.chordVelocity (cyclicSucc cycle.nonempty slot) steps)
    (cycle.cornerHalfPlane slot steps).1 (cycle.cornerHalfPlane slot steps).2.2).val.traversal.turn

/-- Sum the displayed original shared level tangent turns in their actual cyclic order. -/
@[expose] public def tangentTurn (steps : Nat) : Lifted (1 : Rational) :=
  Lifted.sum unitPositive (fun slot => cycle.tangentArcTurn slot steps) (List.ofFn fun slot : Fin order.length => slot)

/-- Sum the displayed original directed polygon corner turns in actual cyclic order. -/
@[expose] public def chordTurn (steps : Nat) : Lifted (1 : Rational) :=
  Lifted.sum unitPositive (fun slot => cycle.chordCornerTurn slot steps) (List.ofFn fun slot : Fin order.length => slot)

/-- Transit from the incoming tangent to the original chord in the leaf's incoming clock. -/
private def entryConnector (slot : Fin order.length) (steps : Nat) : Lifted (1 : Rational) :=
  let piece := (cycle.arc slot).2
  (portComparison (piece.port false).axis.other piece.forwardClock
    (clipTangent model (cycle.entryTag slot steps)) (cycle.chordVelocity slot steps)
    (cycle.tangentEndpoints_forward slot steps).1 (cycle.chordVelocity_forward slot steps)).val.traversal.turn

/-- Transit from the original chord to the outgoing tangent in the leaf's incoming clock. -/
private def exitConnector (slot : Fin order.length) (steps : Nat) : Lifted (1 : Rational) :=
  let piece := (cycle.arc slot).2
  (portComparison (piece.port false).axis.other piece.forwardClock
    (cycle.chordVelocity slot steps) (clipTangent model (cycle.exitTag slot steps))
    (cycle.chordVelocity_forward slot steps) (cycle.tangentEndpoints_forward slot steps).2).val.traversal.turn

/-- The two same-leaf connectors turn between the original tangent rays. -/
private theorem tangentArc_eq (slot : Fin order.length) (steps : Nat) :
    cycle.tangentArcTurn slot steps =
      Lifted.compose (cycle.entryConnector slot steps) (cycle.exitConnector slot steps) :=
  let piece := (cycle.arc slot).2
  (portComparison_compose (piece.port false).axis.other piece.forwardClock
    (clipTangent model (cycle.entryTag slot steps)) (cycle.chordVelocity slot steps)
    (clipTangent model (cycle.exitTag slot steps)) (cycle.tangentEndpoints_forward slot steps).1
    (cycle.chordVelocity_forward slot steps) (cycle.tangentEndpoints_forward slot steps).2).symm

attribute [local irreducible] entryTag exitTag polygonLoop in
/-- The same two connectors across the common physical wall give the original polygon corner. -/
private theorem chordCorner_eq (slot : Fin order.length) (steps : Nat) :
    cycle.chordCornerTurn slot steps = Lifted.compose (cycle.exitConnector slot steps)
      (cycle.entryConnector (cyclicSucc cycle.nonempty slot) steps) := by
  let next := cyclicSucc cycle.nonempty slot
  let piece := (cycle.arc slot).2
  let after := (cycle.arc next).2
  let port := piece.port true
  let axis := port.axis.other
  let before := cycle.chordVelocity slot steps
  let last := cycle.chordVelocity next steps
  let tangent := clipTangent model (cycle.exitTag slot steps)
  have halfPlane := cycle.cornerHalfPlane slot steps
  have joined : tangent = clipTangent model (cycle.entryTag next steps) :=
    congrArg (clipTangent model) (cycle.exit_eq_next_entry slot steps)
  have lead := portComparison_turn_eq axis (piece.port false).axis.other port.upper piece.forwardClock
    (a := before) (b := tangent) (c := before) (d := tangent) rfl rfl halfPlane.1 halfPlane.2.1
    (cycle.chordVelocity_forward slot steps) (cycle.tangentEndpoints_forward slot steps).2
  have follow := portComparison_turn_eq axis (after.port false).axis.other port.upper after.forwardClock
    (a := tangent) (b := last) (c := clipTangent model (cycle.entryTag next steps)) (d := last) joined rfl
    halfPlane.2.1 halfPlane.2.2 (cycle.tangentEndpoints_forward next steps).1 (cycle.chordVelocity_forward next steps)
  exact (portComparison_compose axis port.upper before tangent last halfPlane.1 halfPlane.2.1 halfPlane.2.2).symm.trans
    (congrArg₂ Lifted.compose lead follow)

/-- The original trim tangents and the actual directed shared polygon have equal full lifted winding.

The common signed wall half-plane joins the actual neighboring chord
velocities through the original shared gradient. The cyclic successor
permutes the entry connectors, so the identical exact terms add to the
original tangent turn and to the affine corner turn.
-/
public theorem tangentTurn_eq_chordTurn (steps : Nat) : cycle.tangentTurn steps = cycle.chordTurn steps := by
  exact Lifted.sum_reconnect unitPositive (cyclicBijection cycle.nonempty)
    (fun slot => cycle.entryConnector slot steps) (fun slot => cycle.exitConnector slot steps)
    (fun slot => cycle.tangentArcTurn slot steps) (fun slot => cycle.chordCornerTurn slot steps)
    (fun slot => cycle.tangentArc_eq slot steps) (fun slot => by
      rw [cyclicBijection_forward]
      exact cycle.chordCorner_eq slot steps)

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.PieceBank.SharedCycle
