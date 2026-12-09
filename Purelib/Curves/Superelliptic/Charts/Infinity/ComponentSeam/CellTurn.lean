module

public import Purelib.Curves.Superelliptic.Charts.Infinity.ComponentSeam
public import Purelib.Curves.Superelliptic.Topology.Cells.Ramification
import Purelib.Curves.Superelliptic.Charts.Infinity.Deck.Fibres
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Topology.Cells
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Bijection.Iteration

/-!
# The retained polygon turn at the infinity component anchor

The same-loop owner correspondence transports the closing turn from the
saved polygon edges to the original affine phase action. The cap seam's
ordinary contact identifies the starting affine sheet in that action.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence.ComponentAnchorOrdinary

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection (iterateForward)

variable {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}
  {cells : curve.toCurve.CellPreparation}
  {anchored : {value : Anchored curve sheet // value.val.loop = cells.components.loop}}
  {start : Nat}

/-- The original matching carries a polygon turn to one affine phase step.

The two actions use the very same component loop. The saved unit labelling
reads the phase index of the supplied original polygon sheet.
-/
private theorem phase_step (owner : Fin sheets) :
    let original := anchored.val.val
    let action := original.coordinates.phasePermutation_of_loop original.loop original.unitOwners
      original.nonzero original.affineOwners
    original.matching.forward ((cells.vertexTurn 0).forward owner) =
      action.forward (original.matching.forward owner) := by
  let original := anchored.val.val
  let action := original.coordinates.phasePermutation_of_loop original.loop original.unitOwners
    original.nonzero original.affineOwners
  let labels := unitLabels original.phase
  let index := labels.backward owner
  have labelRead : labels.forward index = owner := labels.forward_backward owner
  have step := ofComponents_link cells.components anchored index
  refine (congrArg original.matching.forward (cells.vertexTurn_infinity owner)).trans ?_
  exact (congrArg (fun label => original.matching.forward (cells.components.action.forward label))
    labelRead).symm.trans
      (step.trans (congrArg (fun label => action.forward (original.matching.forward label)) labelRead))

/-- The same matching transports every iterate of the two retained actions. -/
private theorem phase_iterate (steps : Nat) (owner : Fin sheets) :
    let original := anchored.val.val
    let action := original.coordinates.phasePermutation_of_loop original.loop original.unitOwners
      original.nonzero original.affineOwners
    original.matching.forward (iterateForward (cells.vertexTurn 0) steps owner) =
      iterateForward action steps (original.matching.forward owner) := by
  let original := anchored.val.val
  let action := original.coordinates.phasePermutation_of_loop original.loop original.unitOwners
    original.nonzero original.affineOwners
  induction steps with
  | zero => rfl
  | succ steps previous =>
    exact (phase_step (cells := cells) (anchored := anchored)
      (iterateForward (cells.vertexTurn 0) steps owner)).trans (congrArg action.forward previous)

/-- The retained closing turns give the affine phase iterates starting at the actual ordinary sheet.

The initial polygon label is the original identity-phase owner. The contact's
stored label law places its ordinary overlap at the image of that same owner.
-/
public theorem cellTurn_iterate (contact : ComponentAnchorOrdinary cells.components anchored start)
    (steps : Nat) :
    let original := anchored.val.val
    let zero : Fin sheets := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩
    let ordinary := contact.2.2.2.1.val
    let action := original.coordinates.phasePermutation_of_loop original.loop original.unitOwners
      original.nonzero original.affineOwners
    original.matching.forward
      (iterateForward (cells.vertexTurn 0) steps ((unitLabels original.phase).forward zero)) =
        iterateForward action steps ordinary.ordinarySheet := by
  let original := anchored.val.val
  let zero : Fin sheets := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩
  let action := original.coordinates.phasePermutation_of_loop original.loop original.unitOwners
    original.nonzero original.affineOwners
  let owner := (unitLabels original.phase).forward zero
  have ordinaryRead : contact.2.2.2.1.val.ordinarySheet = original.matching.forward owner :=
    contact.2.2.2.2.property
  exact (phase_iterate (cells := cells) (anchored := anchored) steps owner).trans
    (congrArg (iterateForward action steps) ordinaryRead.symm)

/-- The attached ordinary sheet first returns under this affine phase action at the infinity base power.

The coprime closing link returns on the original sheet labels. The same
matching identifies the return of the contact's actual ordinary sheet and
excludes all shorter positive returns by forward injectivity.
-/
public theorem cellTurn_firstReturn (contact : ComponentAnchorOrdinary cells.components anchored start) :
    let original := anchored.val.val
    let ordinary := contact.2.2.2.1.val
    let action := original.coordinates.phasePermutation_of_loop original.loop original.unitOwners
      original.nonzero original.affineOwners
    iterateForward action curve.toCurve.infinityBasePower ordinary.ordinarySheet = ordinary.ordinarySheet ∧
      ∀ steps, 0 < steps → steps < curve.toCurve.infinityBasePower →
        iterateForward action steps ordinary.ordinarySheet ≠ ordinary.ordinarySheet := by
  let original := anchored.val.val
  let zero : Fin sheets := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) curve.sheetsAtLeastTwo⟩
  let owner := (unitLabels original.phase).forward zero
  have ordinaryRead : contact.2.2.2.1.val.ordinarySheet = original.matching.forward owner :=
    contact.2.2.2.2.property
  have same : Bijection.Same curve.infinityLink (cells.vertexTurn 0) := fun label =>
    (curve.infinityLink_forward label).trans
      ((cells.components.action_forward label).symm.trans (cells.vertexTurn_infinity label).symm)
  have cycle := curve.infinityLink_isSingleCycle.of_same same
  have count := curve.infinityBasePower_eq
  have returned : iterateForward (cells.vertexTurn 0) curve.toCurve.infinityBasePower owner = owner :=
    (congrArg (fun steps => iterateForward (cells.vertexTurn 0) steps owner) count).trans
      (cycle.return_at_count owner)
  have read := cellTurn_iterate (cells := cells) (anchored := anchored) contact curve.toCurve.infinityBasePower
  refine ⟨read.symm.trans ((congrArg original.matching.forward returned).trans ordinaryRead.symm), ?_⟩
  intro steps positive smaller early
  have stepRead := cellTurn_iterate (cells := cells) (anchored := anchored) contact steps
  exact cycle.no_early_return owner steps positive (smaller.trans_eq count)
    (original.matching.forward_injective (stepRead.trans (early.trans ordinaryRead)))

end Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence.ComponentAnchorOrdinary
