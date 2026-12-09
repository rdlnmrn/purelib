module

public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing
import Purelib.Curves.Superelliptic.Infinity.Orbit
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# The q word of the retained perimeter

The original q actions follow the saved incoming physical sheets.
The endpoint tables join their native indices from the first anchor
to the actual returned sheet.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open BoundaryPreparation.FrameSources
open SourceComponentSampling (BranchPayments)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

open SourceOccurrences (ReciprocalReflection)
namespace SourcePayments

/-- The saved incoming action selects the same original stored source word. -/
private theorem atIncoming_lookup (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) (sheet : Fin sheets) :
    atIncoming payments payments.incoming sheet source =
      ((payments.get source).2.get ((payments.incoming.values source).forward sheet)) := by
  rfl

/-- Every actual q action carries its stored physical index to the next entry of the same spine.

Adjacent entries use the retained physical endpoint join. The final
entry uses the original closing sheet word at its actual returned sheet.
Both equalities concern complete table positions before reading their
local indices; no component-count or phase-action premise is used.
-/
private theorem indexSpine_transition (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (index : Fin saved.sources.keys.length) :
    (payments.qMatching index
      ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet)).forward
        (indexSpine payments sheet index.castSucc) = indexSpine payments sheet index.succ := by
  let source := ReciprocalReflection.sourceAt index
  let node := atIncoming payments payments.incoming sheet source
  let action : Fin payments.bank.degree.val.value → Fin payments.bank.degree.val.value :=
    (payments.qMatching index ((payments.incoming.values source).forward sheet)).forward
  have actionRead : action = node.qMatching.forward :=
    congrArg (fun vertex => (SourceVertexPayments.qMatching vertex).forward)
      (atIncoming_lookup payments source sheet).symm
  have stepRead : action node.qSourceIndex = node.qTargetIndex :=
    (congrFun actionRead node.qSourceIndex).trans (qMatching_atIncoming payments index sheet).1
  have targetRead := (qMatching_atIncoming payments index sheet).2.2
  have currentRead : indexSpine payments sheet index.castSucc = node.qSourceIndex :=
    indexSpine_at payments sheet index
  have advanced : action (indexSpine payments sheet index.castSucc) = node.qTargetIndex :=
    (congrArg action currentRead).trans stepRead
  by_cases below : index.val + 1 < saved.sources.keys.length
  · let next : Fin saved.sources.keys.length := ⟨index.val + 1, below⟩
    have later : source.val + 1 < saved.sources.positions.length :=
      below.trans_eq saved.sources.positions_length.symm
    have nextRead : (⟨source.val + 1, later⟩ : Fin saved.sources.positions.length) =
        ReciprocalReflection.sourceAt next := by
      apply Fin.ext
      rfl
    have corner := table_positions_adjacent payments payments.endpoints payments.incoming payments.sheetWords
      source later sheet
    have joined := corner.trans (congrArg
      (fun source : Fin saved.sources.positions.length => sourceTablePosition payments payments.endpoints source
        ((payments.incoming.values source).forward sheet)) nextRead)
    have sourceRead := (qMatching_atIncoming payments next sheet).2.1
    have indices : node.qTargetIndex =
        (atIncoming payments payments.incoming sheet (ReciprocalReflection.sourceAt next)).qSourceIndex := by
      apply Fin.ext
      exact targetRead.trans ((congrArg
        (fun position : Position prepared.components.decomposition => position.2.val) joined).trans sourceRead.symm)
    have nextIndex : index.succ = next.castSucc := Fin.ext rfl
    have spineRead : indexSpine payments sheet index.succ =
        (atIncoming payments payments.incoming sheet (ReciprocalReflection.sourceAt next)).qSourceIndex :=
      (congrArg (indexSpine payments sheet) nextIndex).trans (indexSpine_at payments sheet next)
    have targetIndex : node.qTargetIndex = indexSpine payments sheet index.succ :=
      indices.trans spineRead.symm
    have completed : action (indexSpine payments sheet index.castSucc) =
        indexSpine payments sheet index.succ := advanced.trans targetIndex
    exact completed
  · have lastKey : index.val + 1 = saved.sources.keys.length :=
      Nat.le_antisymm (Nat.succ_le_of_lt index.isLt) (Nat.le_of_not_gt below)
    have lastValue : source.val = saved.sources.positions.length - 1 :=
      (Nat.add_sub_cancel index.val 1).symm.trans
        (congrArg (fun size : Nat => size - 1) (lastKey.trans saved.sources.positions_length.symm))
    have lastRead : source = lastSource (saved := saved) := Fin.ext lastValue
    have corner := (congrArg
      (fun source : Fin saved.sources.positions.length => targetTablePosition payments payments.endpoints source
        ((payments.incoming.values source).forward sheet)) lastRead).trans
          (table_positions_closing payments payments.endpoints payments.incoming payments.sheetWords sheet)
    have indices : node.qTargetIndex =
        anchorIndex payments ((FrameSources.Prefixes.returned payments.coarse).forward sheet) := by
      apply Fin.ext
      exact targetRead.trans
        ((congrArg (fun position : Position prepared.components.decomposition => position.2.val) corner).trans
          (anchorIndex_val payments ((FrameSources.Prefixes.returned payments.coarse).forward sheet)).symm)
    have finalIndex : index.succ = Fin.last saved.sources.keys.length := Fin.ext lastKey
    have spineRead : indexSpine payments sheet index.succ =
        anchorIndex payments ((FrameSources.Prefixes.returned payments.coarse).forward sheet) :=
      (congrArg (indexSpine payments sheet) finalIndex).trans (indexSpine_last payments sheet)
    have targetIndex : node.qTargetIndex = indexSpine payments sheet index.succ :=
      indices.trans spineRead.symm
    have completed : action (indexSpine payments sheet index.castSucc) =
        indexSpine payments sheet index.succ := advanced.trans targetIndex
    exact completed

/-- The original signed q prefix reaches the stored physical target index at its last native occurrence.

Its ordered action uses the actual incoming sheet at each source. The
endpoint is the last included source's saved target, including a closing
target when the prefix is the whole word.
-/
public theorem qMatching_prefix_target (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (through : Fin saved.sources.keys.length) :
    let prefixIndex := fun index : Fin (through.val + 1) => Fin.castLE (Nat.succ_le_of_lt through.isLt) index
    (Fin.Bijection.along id (List.ofFn fun index =>
      payments.qMatching (prefixIndex index)
        ((payments.incoming.values (ReciprocalReflection.sourceAt (prefixIndex index))).forward sheet))).forward
          (anchorIndex payments sheet) =
      (atIncoming payments payments.incoming sheet (ReciprocalReflection.sourceAt through)).qTargetIndex := by
  let within := Nat.succ_le_of_lt through.isLt
  let prefixIndex := fun index : Fin (through.val + 1) => Fin.castLE within index
  let step := fun index : Fin saved.sources.keys.length =>
    payments.qMatching index ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet)
  let spine := fun index : Fin (through.val + 1 + 1) =>
    indexSpine payments sheet (Fin.castLE (Nat.succ_le_succ within) index)
  have transition (index : Fin (through.val + 1)) :
      (step (prefixIndex index)).forward (spine index.castSucc) = spine index.succ :=
    indexSpine_transition payments sheet (prefixIndex index)
  have forward := Fin.Bijection.along_ofFn_forward (fun index => step (prefixIndex index)) spine transition
  have start : spine 0 = anchorIndex payments sheet := indexSpine_first payments sheet
  let source := ReciprocalReflection.sourceAt through
  let node := atIncoming payments payments.incoming sheet source
  have matchingRead : (step through).forward = node.qMatching.forward :=
    congrArg (fun vertex => (SourceVertexPayments.qMatching vertex).forward)
      (atIncoming_lookup payments source sheet).symm
  have reached : (step through).forward (indexSpine payments sheet through.castSucc) = node.qTargetIndex :=
    (congrArg (step through).forward (indexSpine_at payments sheet through)).trans
      ((congrFun matchingRead node.qSourceIndex).trans (qMatching_atIncoming payments through sheet).1)
  have finish : spine (Fin.last (through.val + 1)) = node.qTargetIndex :=
    (indexSpine_transition payments sheet through).symm.trans reached
  exact (congrArg (Fin.Bijection.along id (List.ofFn fun index => step (prefixIndex index))).forward start).symm.trans
    (forward.trans finish)

/-- The complete saved q word sends the original anchor index to the actual returned physical anchor.

The finite word follows the original signed-source order and the same
incoming physical sheets. Its transition equations are the retained
NativeTransport readings joined through the actual endpoint tables.
-/
public theorem qMatching_returned (payments : SourcePayments saved initial requested) (sheet : Fin sheets) :
    (Fin.Bijection.along id (List.ofFn fun index : Fin saved.sources.keys.length =>
      payments.qMatching index
        ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet))).forward
          (anchorIndex payments sheet) =
      anchorIndex payments ((FrameSources.Prefixes.returned payments.coarse).forward sheet) := by
  let step := fun index : Fin saved.sources.keys.length => payments.qMatching index
    ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet)
  have composed := Fin.Bijection.along_ofFn_forward step (indexSpine payments sheet)
    (indexSpine_transition payments sheet)
  exact (congrArg (Fin.Bijection.along id (List.ofFn step)).forward (indexSpine_first payments sheet)).symm.trans
    (composed.trans (indexSpine_last payments sheet))

end SourcePayments

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
