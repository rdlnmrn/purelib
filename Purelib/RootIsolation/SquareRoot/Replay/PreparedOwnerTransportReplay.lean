module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Lines

import Purelib.Riemann.RootContinuation.SquareRootContinuation
import Purelib.Riemann.Topology.SquareRootContinuationChain
import Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance
public import Purelib.RootIsolation.SquareRoot.Replay.PreparedRootStateReplay

import Purelib.Elab.Deriving.Repr
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.Polynomial.Clearance.Box.Line.Restriction
import Purelib.Polynomial.Power.Gaussian
import Purelib.Riemann.RootContinuation.SquareRootDegree
import Purelib.RootIsolation.Owner.Local.Basic
import Purelib.RootIsolation.SquareRoot.Replay.PreparedBoundaryReplay
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib

open Purelib.RootIsolation

@[expose] public section

/-!
# Restoring nonstationary owner transport from its finite source state

A genuine parameter move forgets the incoming refinement function.  Every
branch of reserved transport constructs a fresh owner using only the finite
initial state.  A stationary move deliberately retains the original owner,
so this exact dependency boundary must not be extended to that case.
-/

namespace Purelib.RootIsolation.SquareRoot.Replay.PreparedOwnerTransportReplay

open Purelib.Riemann
open Purelib.Riemann.RootContinuation Purelib.Riemann.Integration

/-- The rational coordinate field of the retained replay measurements. -/
abbrev Coordinate := Fraction.Rational
/-- The exact Gaussian parameter type of the quadratic source. -/
abbrev Gaussian := Gaussian.Basic.Canonical
/-- The rational rectangular box used by the retained quadratic state. -/
abbrev Box := Geometry.Rational.Box
/-- The original quadratic owner, including its actual track and refinement function. -/
abbrev Owner := Topology.SquareRootContinuationChain.Owner
/-- The original winding-one state for the quadratic parameter and its retained ambient box. -/
abbrev State := PreparedRootStateReplay.State

open Purelib.RootIsolation.SquareRoot.Clearance.ExactQuadraticOwnerClearance (reservedTransport ownerOfState)

/-- Nonstationary reserved transport depends on the complete finite initial
state, but not the incoming track's refinement function.  This covers the
same-box and fallback branches of the original total constructor alike. -/
theorem reservedTransport_eq_of_initial_eq
    {source target : Gaussian} (different : source ≠ target)
    (first second : Owner source) (ambient : first.ambient =
      second.ambient)
    (initial : ambient ▸ first.track.initial = second.track.initial)
    (targetNonzero : target ≠ 0)
    (firstSmall : Gaussian.Norm.Basic.normSq (source - target) < first.track.initial.clearance.bound)
    (secondSmall : Gaussian.Norm.Basic.normSq (source - target) < second.track.initial.clearance.bound)
    (reserve : Coordinate) :
    reservedTransport first targetNonzero firstSmall reserve =
      reservedTransport second targetNonzero secondSmall reserve := by
  cases first with
  | mk firstNonzero firstAmbient firstTrack =>
    cases second with
    | mk secondNonzero secondAmbient secondTrack =>
      cases ambient
      cases firstTrack
      cases secondTrack
      cases initial
      unfold reservedTransport
      rw [dite_eq_right different, dite_eq_right different]
      rfl

/-- A finite source-state checkpoint is enough to reproduce a nonstationary
transport exactly.  The arbitrary deferred representative is only an internal
input to the move, not a claim about the original source owner's history. -/
theorem reservedTransport_from_restored_state
    {source target : Gaussian} (original :
      Owner source)
    (different : source ≠ target) (targetNonzero : target ≠ 0)
    (restored : PreparedRootStateReplay.Checked source original.ambient
      (PreparedRootStateReplay.capture original.track.initial))
    (small : Gaussian.Norm.Basic.normSq (source - target) < restored.state.clearance.bound)
    (originalSmall : Gaussian.Norm.Basic.normSq (source - target) < original.track.initial.clearance.bound)
    (reserve : Coordinate) :
    reservedTransport (ownerOfState original.parameterNonzero restored.state)
        targetNonzero small reserve =
      reservedTransport original targetNonzero originalSmall reserve := by
  apply reservedTransport_eq_of_initial_eq different
    (ownerOfState original.parameterNonzero restored.state) original rfl _
    targetNonzero small originalSmall reserve
  exact restored.eq_original original.track.initial

/-- One of the retained state's boundary or four ambient-line clearance fields. -/
inductive Field where
  /-- The original box-boundary clearance field. -/ | boundary /-- The original left ambient-line clearance field. -/ |
    left /-- The original right ambient-line clearance field. -/ | right /-- The original bottom ambient-line clearance
    field. -/ | bottom /-- The original top ambient-line clearance field. -/ | top
deriving DecidableEq
derive_exposed_repr PreparedOwnerTransportReplay.Field

/-- Read the original bound at the selected state-clearance field. -/
def Field.bound {source : Gaussian} {ambient :
  Box} (state : State
  source ambient) : Field →
  Coordinate
  | .boundary => state.clearance.bound
  | .left => state.ambientLeftClearance.bound
  | .right => state.ambientRightClearance.bound
  | .bottom => state.ambientBottomClearance.bound
  | .top => state.ambientTopClearance.bound

set_option genInjectivity false in
/-- A retained failure of the finite nonstationary ambient-transport replay checks.

Zero or stationary parameters, failed clearance and missed reserve identify this attempted reconstruction, without
asserting failure of the original total transport procedure. -/
inductive Failure {source : Gaussian} {ambient :
  Box}
    (state : State source ambient) (target :
      Gaussian) (reserve :
      Coordinate) where
  /-- The supplied source parameter is zero. -/ | sourceZero (zero : source = 0)
  /-- The supplied target parameter is zero. -/ | targetZero (zero : target = 0)
  /-- The source and target parameters coincide, so this state-only nonstationary replay is inapplicable. -/ |
    stationary (same : source = target)
  /-- Retain the failing original clearance field and the exact displacement reading. -/ | clearance (field :
    Field) (displacement :
    Coordinate)
      (displacement_eq : displacement = Gaussian.Norm.Basic.normSq (source - target))
      (failed : ¬ displacement < field.bound state)
  /-- Retain the exact transported clearance and the failed strict reserve comparison. -/ | reserve (displacement :
    Coordinate)
      (displacement_eq : displacement = Gaussian.Norm.Basic.normSq (source - target))
      (small : Gaussian.Norm.Basic.normSq (source - target) < state.clearance.bound)
      (carried : Coordinate)
      (carried_eq : carried = (SquareRootContinuation.transportedOwner state
        small).clearance.bound)
      (failed : ¬ reserve < carried)

constructive_injectivity Failure

/-- Assemble only the accepted ambient-Rouché branch.  The four transported
side calculations are shared by the new state's boundary and ambient fields.
No initial isolation, Newton search, midpoint reset or shrinking runs here. -/
def carriedState {source target : Gaussian} {ambient :
  Box}
    (state : State source ambient) (sourceNonzero : source ≠ 0)
    (small : Gaussian.Norm.Basic.normSq (source - target) < state.clearance.bound)
    (leftSmall : Gaussian.Norm.Basic.normSq (source - target) < state.ambientLeftClearance.bound)
    (rightSmall : Gaussian.Norm.Basic.normSq (source - target) < state.ambientRightClearance.bound)
    (bottomSmall : Gaussian.Norm.Basic.normSq (source - target) < state.ambientBottomClearance.bound)
    (topSmall : Gaussian.Norm.Basic.normSq (source - target) < state.ambientTopClearance.bound) :
      State target ambient :=
  let representative := ownerOfState sourceNonzero state
  let left := Clearance.ExactQuadraticOwnerClearance.ambientLeftAfterMove representative leftSmall
  let right := Clearance.ExactQuadraticOwnerClearance.ambientRightAfterMove representative rightSmall
  let bottom := Clearance.ExactQuadraticOwnerClearance.ambientBottomAfterMove representative bottomSmall
  let top := Clearance.ExactQuadraticOwnerClearance.ambientTopAfterMove representative topSmall
  { box := state.box
    refinesAmbient := state.refinesAmbient
    proper := state.proper
    clearance := Clearance.Box.Boundary.Lines.boundaryOfLines
      (left.restrict state.refinesAmbient) (right.restrict state.refinesAmbient)
      (bottom.restrict state.refinesAmbient) (top.restrict state.refinesAmbient)
    rawWindingFour := (SquareRootContinuation.transportedOwner state small).rawWindingFour
    ambientLeftClearance := left
    ambientRightClearance := right
    ambientBottomClearance := bottom
    ambientTopClearance := top }

/-- The owner assembled from the certified carried state equals the original reserved-transport fast branch. -/
theorem carriedState_owner_eq_reservedTransport {source target :
  Gaussian} {ambient :
  Box}
    (state : State source ambient) (sourceNonzero : source ≠ 0)
      (targetNonzero : target ≠ 0)
    (different : source ≠ target)
    (small : Gaussian.Norm.Basic.normSq (source - target) < state.clearance.bound)
    (leftSmall : Gaussian.Norm.Basic.normSq (source - target) < state.ambientLeftClearance.bound)
    (rightSmall : Gaussian.Norm.Basic.normSq (source - target) < state.ambientRightClearance.bound)
    (bottomSmall : Gaussian.Norm.Basic.normSq (source - target) < state.ambientBottomClearance.bound)
    (topSmall : Gaussian.Norm.Basic.normSq (source - target) < state.ambientTopClearance.bound)
    (reserve : Coordinate)
    (reserveSmall : reserve < (SquareRootContinuation.transportedOwner state
      small).clearance.bound) :
    ownerOfState targetNonzero
        (carriedState state sourceNonzero small leftSmall rightSmall
          bottomSmall topSmall) =
      reservedTransport (ownerOfState sourceNonzero state) targetNonzero small reserve := by
  unfold reservedTransport
  rw [dite_eq_right different]
  change Gaussian.Norm.Basic.normSq (source - target) <
    (ownerOfState sourceNonzero state).track.initial.ambientLeftClearance.bound at leftSmall
  change Gaussian.Norm.Basic.normSq (source - target) <
    (ownerOfState sourceNonzero state).track.initial.ambientRightClearance.bound at rightSmall
  change Gaussian.Norm.Basic.normSq (source - target) <
    (ownerOfState sourceNonzero state).track.initial.ambientBottomClearance.bound at bottomSmall
  change Gaussian.Norm.Basic.normSq (source - target) <
    (ownerOfState sourceNonzero state).track.initial.ambientTopClearance.bound at topSmall
  change reserve < (SquareRootContinuation.transportedOwner
    (ownerOfState sourceNonzero state).track.initial small).clearance.bound at reserveSmall
  rw [dite_eq_left leftSmall, dite_eq_left rightSmall, dite_eq_left bottomSmall, dite_eq_left topSmall,
    dite_eq_left reserveSmall]
  rfl

set_option genInjectivity false in
/-- Displacement readback and five clearance inequalities for a checked ambient transport. -/
structure CheckedClearanceLaws {source : Gaussian} {ambient : Box} (state : State source ambient)
    (target : Gaussian) (displacement : Coordinate) : Prop where
  /-- The retained displacement equals the squared Gaussian difference of the original parameters. -/
  displacement_eq : displacement = Gaussian.Norm.Basic.normSq (source - target)
  /-- The source-to-target displacement is smaller than the original boundary bound. -/
  small : Gaussian.Norm.Basic.normSq (source - target) < state.clearance.bound
  /-- The retained displacement is smaller than the original left ambient-line bound. -/
  leftSmall : displacement < state.ambientLeftClearance.bound
  /-- The retained displacement is smaller than the original right ambient-line bound. -/
  rightSmall : displacement < state.ambientRightClearance.bound
  /-- The retained displacement is smaller than the original bottom ambient-line bound. -/
  bottomSmall : displacement < state.ambientBottomClearance.bound
  /-- The retained displacement is smaller than the original top ambient-line bound. -/
  topSmall : displacement < state.ambientTopClearance.bound

set_option genInjectivity false in
/-- Parameter nondegeneracy, reserve clearance and output-identity laws for a checked ambient transport. -/
structure CheckedTransportLaws {source : Gaussian} {ambient : Box} (state : State source ambient)
    (target : Gaussian) (reserve : Coordinate)
    (small : Gaussian.Norm.Basic.normSq (source - target) < state.clearance.bound)
    (carried : Coordinate) (value : Owner target) : Prop where
  /-- The retained source parameter is nonzero. -/
  sourceNonzero : source ≠ 0
  /-- The retained target parameter is nonzero. -/
  targetNonzero : target ≠ 0
  /-- The source and target parameters are distinct. -/
  different : source ≠ target
  /-- The retained transported clearance equals the original transport computation. -/
  carried_eq : carried = (SquareRootContinuation.transportedOwner state small).clearance.bound
  /-- The requested reserve is strictly below the retained transported clearance. -/
  reserveSmall : reserve < carried
  /-- The reconstructed owner equals the original reserved transport from the same restored state. -/
  value_eq : value = reservedTransport (ownerOfState sourceNonzero state) targetNonzero small reserve

set_option genInjectivity false in
/-- The exact successful ambient transport with all retained checks and owner identity.

The certificate binds the displacement, five original bounds, transported reserve and output to the same original state
and target. -/
structure Checked {source : Gaussian} {ambient :
  Box}
    (state : State source ambient) (target :
      Gaussian) (reserve :
      Coordinate) where
  /-- The actual squared source-to-target displacement used by the comparisons. -/
  displacement : Coordinate
  /-- The retained clearance of the original transported state. -/
  carried : Coordinate
  /-- The actual reconstructed owner at the original target parameter. -/
  value : Owner target
  /-- Displacement readback and five clearance inequalities. -/
  clearanceLaws : CheckedClearanceLaws state target displacement
  /-- Parameter nondegeneracy, reserve clearance and output-identity laws. -/
  transportLaws : CheckedTransportLaws state target reserve clearanceLaws.small carried value

constructive_injectivity Checked

namespace Checked

variable {source : Gaussian} {ambient : Box} {state : State source ambient} {target : Gaussian}
  {reserve : Coordinate}

/-- The retained source parameter is nonzero. -/
theorem sourceNonzero (result : Checked state target reserve) : source ≠ 0 :=
  result.transportLaws.sourceNonzero

/-- The retained target parameter is nonzero. -/
theorem targetNonzero (result : Checked state target reserve) : target ≠ 0 :=
  result.transportLaws.targetNonzero

/-- The source and target parameters are distinct. -/
theorem different (result : Checked state target reserve) : source ≠ target :=
  result.transportLaws.different

/-- The retained displacement equals the squared Gaussian difference of the original parameters. -/
theorem displacement_eq (result : Checked state target reserve) :
    result.displacement = Gaussian.Norm.Basic.normSq (source - target) :=
  result.clearanceLaws.displacement_eq

/-- The source-to-target displacement is smaller than the original boundary bound. -/
theorem small (result : Checked state target reserve) :
    Gaussian.Norm.Basic.normSq (source - target) < state.clearance.bound :=
  result.clearanceLaws.small

/-- The retained displacement is smaller than the original left ambient-line bound. -/
theorem leftSmall (result : Checked state target reserve) :
    result.displacement < state.ambientLeftClearance.bound :=
  result.clearanceLaws.leftSmall

/-- The retained displacement is smaller than the original right ambient-line bound. -/
theorem rightSmall (result : Checked state target reserve) :
    result.displacement < state.ambientRightClearance.bound :=
  result.clearanceLaws.rightSmall

/-- The retained displacement is smaller than the original bottom ambient-line bound. -/
theorem bottomSmall (result : Checked state target reserve) :
    result.displacement < state.ambientBottomClearance.bound :=
  result.clearanceLaws.bottomSmall

/-- The retained displacement is smaller than the original top ambient-line bound. -/
theorem topSmall (result : Checked state target reserve) :
    result.displacement < state.ambientTopClearance.bound :=
  result.clearanceLaws.topSmall

/-- The retained transported clearance equals the original transport computation. -/
theorem carried_eq (result : Checked state target reserve) :
    result.carried = (SquareRootContinuation.transportedOwner state result.small).clearance.bound :=
  result.transportLaws.carried_eq

/-- The requested reserve is strictly below the retained transported clearance. -/
theorem reserveSmall (result : Checked state target reserve) : reserve < result.carried :=
  result.transportLaws.reserveSmall

/-- The reconstructed owner equals the original reserved transport from the same restored state. -/
theorem value_eq (result : Checked state target reserve) :
    result.value = reservedTransport (ownerOfState result.sourceNonzero state) result.targetNonzero
      result.small reserve :=
  result.transportLaws.value_eq

end Checked

/-- Check the actual fast-branch comparisons before constructing its result.
Failure certifies just this reconstruction attempt.  In particular, a
stationary request needs the original owner's history, and a missed reserve
does not claim that the original total transport constructor fails. -/
def check {source : Gaussian} {ambient :
  Box}
    (state : State source ambient) (target :
      Gaussian) (reserve :
      Coordinate) :
    Except (Failure state target reserve)
      (Checked state target reserve) :=
  if sourceZero : source = 0 then .error (.sourceZero sourceZero)
  else
    if targetZero : target = 0 then .error (.targetZero targetZero)
    else
      if same : source = target then .error (.stationary same)
      else
        let displacement := Gaussian.Norm.Basic.normSq (source - target)
        if small : displacement < state.clearance.bound then
          if leftSmall : displacement < state.ambientLeftClearance.bound then
            if rightSmall : displacement < state.ambientRightClearance.bound then
              if bottomSmall : displacement < state.ambientBottomClearance.bound then
                if topSmall : displacement < state.ambientTopClearance.bound then
                  let carried := (SquareRootContinuation.transportedOwner state
                    small).clearance.bound
                  if reserveSmall : reserve < carried then
                    let value := ownerOfState targetZero
                      (carriedState state sourceZero small leftSmall
                        rightSmall bottomSmall topSmall)
                    .ok
                      { displacement := displacement
                        carried := carried
                        value := value
                        clearanceLaws :=
                          { displacement_eq := rfl
                            small := small
                            leftSmall := leftSmall
                            rightSmall := rightSmall
                            bottomSmall := bottomSmall
                            topSmall := topSmall }
                        transportLaws :=
                          { sourceNonzero := sourceZero
                            targetNonzero := targetZero
                            different := same
                            carried_eq := rfl
                            reserveSmall := reserveSmall
                            value_eq :=
                              carriedState_owner_eq_reservedTransport state
                                sourceZero targetZero
                                same small leftSmall rightSmall bottomSmall topSmall reserve reserveSmall } }
                  else .error (.reserve displacement rfl small carried rfl reserveSmall)
                else .error (.clearance .top displacement rfl topSmall)
              else .error (.clearance .bottom displacement rfl bottomSmall)
            else .error (.clearance .right displacement rfl rightSmall)
          else .error (.clearance .left displacement rfl leftSmall)
        else .error (.clearance .boundary displacement rfl small)

/-- A successful check on the restored state supplies the original owner's small-displacement certificate. -/
theorem Checked.originalSmall {source target : Gaussian} (original :
  Owner source)
    (restored : PreparedRootStateReplay.Checked source original.ambient
      (PreparedRootStateReplay.capture original.track.initial))
    {reserve : Coordinate} (result :
      Checked restored.state target reserve) :
    Gaussian.Norm.Basic.normSq (source - target) < original.track.initial.clearance.bound := by
  rw [← restored.eq_original original.track.initial]
  exact result.small

/-- The loader need not reconstruct the incoming refinement history or ask
for a separate small-move certificate: success already supplies that proof. -/
theorem Checked.eq_original {source target : Gaussian} (original :
  Owner source)
    (restored : PreparedRootStateReplay.Checked source original.ambient
      (PreparedRootStateReplay.capture original.track.initial))
    {reserve : Coordinate} (result :
      Checked restored.state target reserve) :
    result.value = reservedTransport original result.targetNonzero
      (result.originalSmall original restored) reserve := by
  rw [result.value_eq]
  exact reservedTransport_from_restored_state original result.different
    result.targetNonzero
    restored result.small (result.originalSmall original restored) reserve

end Purelib.RootIsolation.SquareRoot.Replay.PreparedOwnerTransportReplay
