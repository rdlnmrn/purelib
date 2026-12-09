module

public import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.Progressive.Power.Owner.Transport
public import Purelib.RootIsolation.FTA.Squarefree.Input
public import Purelib.RootIsolation.Newton.Search.Extraction
public import Purelib.RootIsolation.Track.Newton.Build
public import Purelib.RootIsolation.Owner.Local.Track
public import Purelib.Geometry.Rational.Box.Hull
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Power.Gaussian
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Polynomial.Clearance.Box.Line
open Purelib.Polynomial.Elimination.Axis

/-!
# Finite continuation of one original power-root occurrence

A parameter displacement smaller than the source boundary clearance retains
that occurrence by finite Rouché transport. Checked extraction supplies a
fresh target state in the hull of the original ambient and target global box.
The supplied elimination and line-clearance provider govern that extraction;
the resulting track retains the same original transported owner.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Continuation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)
open Purelib.RootIsolation.Track.Basic (WindingOneTrack)

/-- The hull of the source ambient and the displayed target power polynomial's global square. -/
@[expose] def commonAmbient {source : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (_sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (target : Gaussian.Basic.Canonical) : Box :=
  Box.Hull.hull ambient (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
    (Power.Gaussian.rootPolynomial target degree))

/-- Transport the source state's local owner through a certified small parameter displacement.

The original box, properness, clearance and winding certificate form the
source local owner. The returned owner keeps that box and the finite Rouché
connection for the same displayed power degree.
-/
@[expose] def transportedOwner {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    Owner.Local.Basic.LocalOwner (Power.Gaussian.rootPolynomial target degree) :=
  Progressive.Power.Owner.Transport.transportedOwner degree
    { box := sourceState.box
      proper := sourceState.proper
      clearance := sourceState.clearance
      rawWindingFour := sourceState.rawWindingFour } small

/-- Retain the transported target owner as a raw winding state in the same common hull. -/
@[expose] def transportedRawState {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    State.Raw.RawWindingState (Power.Gaussian.rootPolynomial target degree)
      (commonAmbient sourceState target) :=
  let owner := transportedOwner sourceState small
  { box := owner.box
    refinesAmbient := sourceState.refinesAmbient.trans (Box.Hull.left_refines ambient _)
    proper := owner.proper
    clearance := owner.clearance
    rawWinding_ne := by
      intro zero
      have fourZero : (4 : Int) = 0 := by
        rw [← owner.rawWindingFour]
        exact zero
      exact (by decide : (4 : Int) ≠ 0) fourZero }

/-- The transported raw state retains the exact original source box. -/
theorem transportedRawState_box {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    (transportedRawState sourceState small).box = sourceState.box := rfl

/-- Extract a globally line-cleared target state strictly inside the original transported owner.

The retained target squarefree input, eliminant and provider supply checked
Newton extraction and its total fallback. The extraction request is the
original unit accuracy request.
-/
@[expose] def extraction {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial target degree))
    {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial target degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :=
  Newton.Search.Extraction.extract input.degreeAtLeastTwo input.squarefree elimination
    (transportedRawState sourceState small) (epsilon := (1 : Fraction.Rational)) (by decide) clearances

/-- Read the exact extracted target state with its original common ambient and line clearances. -/
@[expose] def continuedState {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial target degree))
    {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial target degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    WindingOneState (Power.Gaussian.rootPolynomial target degree) (commonAmbient sourceState target) :=
  (extraction input elimination clearances sourceState small).state

/-- The continued state's box lies strictly inside the original source box. -/
theorem continuedState_strict_source {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial target degree))
    {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial target degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    (continuedState input elimination clearances sourceState small).box.StrictInterior sourceState.box := by
  change (extraction input elimination clearances sourceState small).state.box.StrictInterior sourceState.box
  rw [← transportedRawState_box sourceState small]
  exact (extraction input elimination clearances sourceState small).strict

/-- The continued state's box refines the same original source box. -/
theorem continuedState_refines_source {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial target degree))
    {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial target degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    (continuedState input elimination clearances sourceState small).box.Refines sourceState.box :=
  Box.Refinement.StrictInterior.refines (continuedState_strict_source input elimination clearances sourceState small)

/-- Build the target shrinking track from the exact extracted state and retained elimination.

The original source occurrence determines the initial target owner. Every
later refinement uses the same displayed target polynomial, squarefree input
and elimination certificate.
-/
@[expose] def continuedTrack {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial target degree))
    {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial target degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    WindingOneTrack (Power.Gaussian.rootPolynomial target degree) (commonAmbient sourceState target) :=
  RootIsolation.Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree elimination
    (continuedState input elimination clearances sourceState small)

/-- The continued track begins strictly inside its original source occurrence's box. -/
theorem continuedTrack_initial_strict_source
    {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree} {ambient : Box}
    (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial target degree)) {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial target degree) degreeBound)
    (clearances : Elimination.Provider.AxisClearances elimination)
    (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    (continuedTrack input elimination clearances sourceState small).initial.box.StrictInterior sourceState.box :=
  continuedState_strict_source input elimination clearances sourceState small

/-- Retain the complete transported winding owner as a target track before extracting smaller occurrences.

The initial box is the original source box. Its finite Rouché owner and
boundary-derived line clearances supply the initial state; the supplied
target squarefree input and elimination govern its refinement program.
-/
@[expose] def transportedTrack {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial target degree))
    {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial target degree) degreeBound)
    (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    WindingOneTrack (Power.Gaussian.rootPolynomial target degree) sourceState.box :=
  let owner := transportedOwner sourceState small
  RootIsolation.Track.Newton.Build.ofInitial input.degreeAtLeastTwo input.squarefree elimination owner.initialState

/-- The complete transported target track keeps the exact original source box as its initial occurrence. -/
theorem transportedTrack_initial_box {source target : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
    {ambient : Box} (input : FTA.Squarefree.Input (Power.Gaussian.rootPolynomial target degree))
    {degreeBound : Nat}
    (elimination : Certificate.AxisSafeCuts.AxisEliminationCertificate
      (Power.Gaussian.rootPolynomial target degree) degreeBound)
    (sourceState : WindingOneState (Power.Gaussian.rootPolynomial source degree) ambient)
    (small : Gaussian.Norm.Basic.normSq (source - target) < sourceState.clearance.bound) :
    (transportedTrack input elimination sourceState small).initial.box = sourceState.box := rfl

end Purelib.RootIsolation.Power.Track.Continuation
