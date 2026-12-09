module

public import Purelib.RootIsolation.Power.Unit.Identity
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy
public import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Track
import Purelib.RootIsolation.Progressive.Chamber.Path.Basic
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport
import Purelib.Data.Fin.Bijection.Basic

open Purelib.RootIsolation.Progressive.Power.Unit

/-!
# Unit phases selected by the original positive power circuit

The original exact identity owner fixes the start index. The actual positive
circuit permutation selects its successor. Original box separation proves
that successor excludes one, and the same retained elimination constructs
its nonidentity phase track without choosing another owner family.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Circuit

open Purelib
open Purelib.Data
open Purelib.RootIsolation
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)

/-- One retained identity owner and its original nonidentity successor under the certified positive power circuit.

Both original owners belong to the same canonical unit isolation. The
retained successor equation uses the actual power-circuit permutation at
that original degree, rather than a separately selected finite cycle.
-/
@[expose] def Phase (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) : Type :=
  (identity : Unit.Identity degree atLeastTwo) ×
    { selected : Unit.Nonidentity degree (Unit.owners degree atLeastTwo) //
      selected.1 =
        (Circuit.Monodromy.permutation degree atLeastTwo).forward identity.index }

namespace Phase

variable {degree : Nat.Positive.RootDegree} {atLeastTwo : 2 ≤ degree.value}

open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation

/-- Select the identity's actual circuit successor with its same retained unit isolation and elimination. -/
def ofDegree (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) : Phase degree atLeastTwo := by
  let identity := Unit.Identity.ofDegree degree atLeastTwo
  let permutation := Circuit.Monodromy.permutation degree atLeastTwo
  let index := permutation.forward identity.index
  have different : index ≠ identity.index := by
    have noReturn :=
      (Circuit.Monodromy.permutation_isSingleCycle degree atLeastTwo).no_early_return
        identity.index 1 (by decide) (Nat.lt_of_lt_of_le (by decide : 1 < 2) atLeastTwo)
    exact noReturn
  have excludes : ¬((Unit.owners degree atLeastTwo).owner index).box.Contains 1 := by
    intro inside
    exact ((Unit.owners degree atLeastTwo).pairwiseSeparated identity.index index
      (fun same => different same.symm)).points_ne identity.inside inside rfl
  let selected := Unit.Nonidentity.ofIndex degree atLeastTwo (Unit.owners degree atLeastTwo) identity.1 index excludes
  exact ⟨identity, selected, rfl⟩

section

open Purelib.RootIsolation.Progressive.Power.Unit.Circuit
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)

/-- The actual saved loop permutation and its same successor phase retain their original scalar identities. -/
@[expose] def LoopPreparation (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (identity : Unit.Identity degree atLeastTwo) (startFrame : ChamberFrame)
    (start_eq : startFrame =
      (Unit.Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo)
    (loop : ChamberPath startFrame startFrame) : Type :=
  (permutation : {value : Fin.Bijection degree.value degree.value // value =
    Fin.Bijection.reindex
      ((congrArg ChamberFrame.degree start_eq).trans (Monodromy.frame_degree degree atLeastTwo)) loop.monodromy}) ×
  (_family : {actual : Owner.Family.Basic.OwnerFamily (rootPolynomial 1 degree) degree.value //
    actual = Unit.owners degree atLeastTwo}) ×
    {phase : Phase degree atLeastTwo // phase.1 = identity ∧
      phase.2.val.1 = permutation.val.forward identity.index}

/-- Save the original loop permutation once together with its actual selected successor phase.

The original successor selection and retained elimination are unchanged.
The same permutation value is returned beside the phase so subsequent
queries read its action without preparing the loop monodromy again.
-/
def prepareLoop (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (identity : Unit.Identity degree atLeastTwo) (startFrame : ChamberFrame)
    (start_eq : startFrame =
      (Unit.Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo)
    (loop : ChamberPath startFrame startFrame)
    (loop_agrees : Fin.Bijection.Same
      (Fin.Bijection.reindex
        ((congrArg ChamberFrame.degree start_eq).trans (Monodromy.frame_degree degree atLeastTwo)) loop.monodromy)
      (Monodromy.permutation degree atLeastTwo)) :
    LoopPreparation degree atLeastTwo identity startFrame start_eq loop := by
  let permutation := Fin.Bijection.reindex
    ((congrArg ChamberFrame.degree start_eq).trans (Monodromy.frame_degree degree atLeastTwo)) loop.monodromy
  let index := permutation.forward identity.index
  have index_eq : index = (Monodromy.permutation degree atLeastTwo).forward identity.index :=
    loop_agrees identity.index
  have different : index ≠ identity.index := by
    intro same
    have noReturn :=
      (Monodromy.permutation_isSingleCycle degree atLeastTwo).no_early_return
        identity.index 1 (by decide) (Nat.lt_of_lt_of_le (by decide : 1 < 2) atLeastTwo)
    exact noReturn (index_eq.symm.trans same)
  have excludes : ¬((Unit.owners degree atLeastTwo).owner index).box.Contains 1 := by
    intro inside
    exact ((Unit.owners degree atLeastTwo).pairwiseSeparated identity.index index
      (fun same => different same.symm)).points_ne identity.inside inside rfl
  let family := Unit.owners degree atLeastTwo
  let selected := Unit.Nonidentity.ofIndex degree atLeastTwo family identity.1 index excludes
  exact ⟨⟨permutation, rfl⟩, ⟨family, rfl⟩, ⟨⟨identity, selected, index_eq⟩, rfl, rfl⟩⟩

/-- Prepare the original successor phase from an actual saved start frame, circuit loop and identity owner.

The frame and loop are executable value arguments. Pointwise agreement of
the actual loop transport with the original circuit retains its selected
successor without equating the distinct cached matching functions. The actual monodromy
selects the same canonical successor, whose original nonidentity track uses
the supplied identity's retained elimination.
-/
def ofLoop (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (identity : Unit.Identity degree atLeastTwo) (startFrame : ChamberFrame)
    (start_eq : startFrame =
      (Unit.Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo)
    (loop : ChamberPath startFrame startFrame)
    (loop_agrees : Fin.Bijection.Same
      (Fin.Bijection.reindex
        ((congrArg ChamberFrame.degree start_eq).trans (Monodromy.frame_degree degree atLeastTwo)) loop.monodromy)
      (Monodromy.permutation degree atLeastTwo)) : Phase degree atLeastTwo :=
  (prepareLoop degree atLeastTwo identity startFrame start_eq loop loop_agrees).2.2.val

/-- The saved-loop constructor retains the supplied original identity value exactly. -/
theorem ofLoop_identity (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (identity : Unit.Identity degree atLeastTwo) (startFrame : ChamberFrame)
    (start_eq : startFrame =
      (Unit.Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo)
    (loop : ChamberPath startFrame startFrame)
    (loop_agrees : Fin.Bijection.Same
      (Fin.Bijection.reindex
        ((congrArg ChamberFrame.degree start_eq).trans (Monodromy.frame_degree degree atLeastTwo)) loop.monodromy)
      (Monodromy.permutation degree atLeastTwo)) :
    (ofLoop degree atLeastTwo identity startFrame start_eq loop loop_agrees).1 = identity := by
  rfl

/-- The selected index is the saved loop's actual forward action at the retained start-frame degree. -/
theorem ofLoop_selected_index (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value)
    (identity : Unit.Identity degree atLeastTwo) (startFrame : ChamberFrame)
    (start_eq : startFrame =
      (Unit.Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo)
    (loop : ChamberPath startFrame startFrame)
    (loop_agrees : Fin.Bijection.Same
      (Fin.Bijection.reindex
        ((congrArg ChamberFrame.degree start_eq).trans (Monodromy.frame_degree degree atLeastTwo)) loop.monodromy)
      (Monodromy.permutation degree atLeastTwo)) :
    (ofLoop degree atLeastTwo identity startFrame start_eq loop loop_agrees).2.val.1 =
      (Fin.Bijection.reindex
        ((congrArg ChamberFrame.degree start_eq).trans (Monodromy.frame_degree degree atLeastTwo))
        loop.monodromy).forward identity.index := by
  rfl

end

/-- Read the same original nonidentity unit-root phase selected by this retained circuit preparation. -/
@[expose] def selected (prepared : Phase degree atLeastTwo) : Unit.Nonidentity degree (Unit.owners degree atLeastTwo) :=
  prepared.2.val

/-- The selected original unit-root index is the retained positive circuit's successor of the same identity owner. -/
theorem selected_index (prepared : Phase degree atLeastTwo) :
    prepared.selected.1 =
      (Circuit.Monodromy.permutation degree atLeastTwo).forward prepared.1.index :=
  prepared.2.property

/-- Read the robust unit-root program at the actual original circuit successor of this same identity owner.

The circuit's retained forward map selects the original degree index.
The identity preparation supplies the same complete elimination to the
original robust Newton owner, whose parameter is the exact circuit start one.
-/
@[expose] def returnedTrack (prepared : Phase degree atLeastTwo) :=
  Progressive.Power.Unit.Frame.track (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
    (by decide : Gaussian.Norm.Basic.normSq (1 : Gaussian.Basic.Canonical) = 1) degree atLeastTwo prepared.1.1
    ((Circuit.Monodromy.permutation degree atLeastTwo).forward prepared.1.index)

/-- The retained returned-root program starts in the actual circuit frame's same transported successor owner box. -/
theorem returnedTrack_initial_box (prepared : Phase degree atLeastTwo) :
    prepared.returnedTrack.initial.box =
      (((Unit.Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo).owner
        (Fin.cast (Circuit.Monodromy.frame_degree degree atLeastTwo).symm
          ((Circuit.Monodromy.permutation degree atLeastTwo).forward prepared.1.index))).box :=
  (Progressive.Power.Unit.Frame.track_initial_box _ _ degree atLeastTwo prepared.1.1 _).trans
    (Circuit.Monodromy.frame_owner_box degree atLeastTwo _).symm

/-- The retained returned-root box is the actual owner reached by the original positive chamber loop.

The original identity degree index is transported to the same circuit
frame. Its actual monodromy forward map supplies the final frame index;
the original reindex equation identifies that same returned root box.
-/
theorem returnedTrack_loop_owner_box (prepared : Phase degree atLeastTwo) :
    prepared.returnedTrack.initial.box =
      (((Unit.Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo).owner
        ((Progressive.Power.Unit.Circuit.Loop.unitCircuitLoop degree atLeastTwo).monodromy.forward
          (Fin.cast (Circuit.Monodromy.frame_degree degree atLeastTwo).symm
            prepared.1.index))).box := by
  rw [prepared.returnedTrack_initial_box]
  apply congrArg (fun index =>
    (((Unit.Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo).owner index).box)
  exact Fin.Bijection.reindex_forward_original (Circuit.Monodromy.frame_degree degree atLeastTwo)
    (Progressive.Power.Unit.Circuit.Loop.unitCircuitLoop degree atLeastTwo).monodromy prepared.1.index

/-- The selected original circuit phase agrees with the robust root program at its actual returned owner index.

Both programs compare to the same complete original isolation track.
The retained circuit-successor equation identifies their original indices;
the identity's same elimination and original source refinement pay the
robust comparison without replacing either root occurrence.
-/
def returnedTrack_equivalent (prepared : Phase degree atLeastTwo) :
    NamedEquivalent prepared.selected.value.name (CoherentRoot.named prepared.returnedTrack).name := by
  have original := Unit.Nonidentity.isolationEquivalent (atLeastTwo := atLeastTwo) prepared.selected
  rw [prepared.selected_index] at original
  exact original.trans
    (Progressive.Power.Unit.Frame.track_equivalent_isolation
      (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
      (by decide : Gaussian.Norm.Basic.normSq (1 : Gaussian.Basic.Canonical) = 1)
      degree atLeastTwo prepared.1.1 _).symm

end Phase

end Purelib.RootIsolation.Power.Unit.Circuit
