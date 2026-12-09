module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Readings
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selection.Unit
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming.TargetSelection

/-!
# The original signed bottom-right target position

The selected native root identifies a position in the retained component.
The original target table and incoming permutation recover the actual
signed point that has this position and its exact inverse cache.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial.BottomRightSelection

open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.RootIsolation.Power.Localization (ownerIndex)
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}
  {payments : SourcePayments saved initial requested} {sheet : Fin sheets}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {cache : Prepared.SourceOutputs.ToEnd lower} {index : Fin curve.rootDegree.value}
  {normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index}
  {samplerStart bankStart : Nat}

/-- Read the actual bounded signed source of the selected bottom-right target. -/
@[expose] public def source
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart) :
    Fin saved.sources.positions.length :=
  selection.row.val.source selection.width.val selection.width.property

/-- Recover the original initial label of the signed point at the selected target position.

The same bottom-right source is used for the inverse target-table
lookup and the inverse physical incoming prefix.
-/
@[expose] public def targetInitialSheet
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length) : Fin sheets :=
  let witness := anchorSelectionWitness payments sheet lower cache index normalization samplerStart bankStart selection
  let position : Position prepared.components.decomposition := ⟨component, witness.nativePosition component⟩
  (payments.incoming.values selection.source).backward
    (targetTableSheet payments payments.endpoints selection.source position)

/-- Read the original stored incoming payment for the selected bottom-right target point. -/
@[expose] public def targetPayment
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length) :=
  atIncoming payments payments.incoming (selection.targetInitialSheet component) selection.source

set_option cleanup.letToHave false in
/-- The inverse lookup recovers the exact stored target's original component and local root position. -/
public theorem target_position
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length) :
    let witness := anchorSelectionWitness payments sheet lower cache index normalization
      samplerStart bankStart selection
    (selection.targetPayment component).values.endpoints.val.2.position.val =
      (⟨component, witness.nativePosition component⟩ : Position prepared.components.decomposition) := by
  let witness := anchorSelectionWitness payments sheet lower cache index normalization samplerStart bankStart selection
  let position : Position prepared.components.decomposition := ⟨component, witness.nativePosition component⟩
  let source := selection.source
  let localSheet := targetTableSheet payments payments.endpoints source position
  let original := payments.incoming.values source
  have located := atIncoming_target_position payments payments.endpoints payments.incoming source
    (selection.targetInitialSheet component)
  have read : original.forward (selection.targetInitialSheet component) = localSheet :=
    original.forward_backward localSheet
  exact located.1.trans
    ((congrArg (targetTablePosition payments payments.endpoints source) read).trans
      (targetTablePosition_tableSheet payments payments.endpoints source position))

/-- The chosen target header and the actual signed point read the same stored cyclic successor. -/
public theorem target_header
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length) :
    HEq (anchorSelectionTarget payments sheet lower cache index normalization samplerStart bankStart selection)
      (ComponentPoint.cacheHeader (selection.targetPayment component).values.endpoints.val.2) :=
  (heq_of_eq (anchorSelectionTarget_eq payments sheet lower cache index normalization
    samplerStart bankStart selection)).trans (selection.targetPayment component).property.2.symm

/-- A supplied initial sheet is the recovered one exactly when its actual target is the selected native position. -/
public theorem targetInitialSheet_eq_iff
    (selection : BottomRightSelection payments sheet lower cache index normalization samplerStart bankStart)
    (component : Fin prepared.components.components.length) (first : Fin sheets) :
    let witness := anchorSelectionWitness payments sheet lower cache index normalization
      samplerStart bankStart selection
    let entry := (atIncoming payments payments.incoming first selection.source).values.endpoints.val.2
    let position : Position prepared.components.decomposition := ⟨component, witness.nativePosition component⟩
    selection.targetInitialSheet component = first ↔ entry.position.val = position := by
  let witness := anchorSelectionWitness payments sheet lower cache index normalization samplerStart bankStart selection
  let position : Position prepared.components.decomposition := ⟨component, witness.nativePosition component⟩
  let source := selection.source
  let incoming := payments.incoming.values source
  constructor
  · intro same
    subst first
    exact selection.target_position component
  · intro same
    let localSheet : Fin sheets := incoming.forward first
    let sheetAt : Position prepared.components.decomposition → Fin sheets :=
      targetTableSheet payments payments.endpoints source
    have read := atIncoming_target_position payments payments.endpoints payments.incoming source first
    have targets : targetTablePosition payments payments.endpoints source localSheet = position :=
      Eq.trans read.1.symm same
    have recovered : sheetAt position = localSheet :=
      Eq.trans (congrArg sheetAt targets.symm)
        (targetTableSheet_tablePosition payments payments.endpoints source localSheet)
    have original : selection.targetInitialSheet component = incoming.backward (sheetAt position) := rfl
    exact Eq.trans original
      (Eq.trans (congrArg incoming.backward recovered) (incoming.backward_forward first))

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
