module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.QMatching
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
public import Purelib.Curves.Superelliptic.Infinity.Orbit
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming.EndpointPositions
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Native index spine of the retained q word

The same ordered incoming sheets select the original q indices. The
first and last entries are the corresponding original table anchors.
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

/-- Read one physical sheet's complete actual q endpoint action without another transport preparation. -/
@[expose] public def qMatching (payments : SourcePayments saved initial requested)
    (index : Fin saved.sources.keys.length) (sheet : Fin sheets) :
    Fin.Bijection payments.bank.degree.val.value payments.bank.degree.val.value :=
  ((payments.get (ReciprocalReflection.sourceAt index)).2.get sheet).qMatching

/-- The saved incoming physical sheet carries its original q action between the same endpoint-table positions.

The NativeTransport gives the exact source-to-target index equation.
Both local-index readings come from the complete retained Point headers
and the original source and signed target tables, preserving the physical
sheet maps and every actual endpoint position.
-/
public theorem qMatching_atIncoming (payments : SourcePayments saved initial requested)
    (index : Fin saved.sources.keys.length) (sheet : Fin sheets) :
    let source := ReciprocalReflection.sourceAt index
    let node := atIncoming payments payments.incoming sheet source
    node.qMatching.forward node.qSourceIndex = node.qTargetIndex ∧
      node.qSourceIndex.val =
        (sourceTablePosition payments payments.endpoints source
          ((payments.incoming.values source).forward sheet)).2.val ∧
      node.qTargetIndex.val =
        (targetTablePosition payments payments.endpoints source
          ((payments.incoming.values source).forward sheet)).2.val := by
  let source := ReciprocalReflection.sourceAt index
  let node := atIncoming payments payments.incoming sheet source
  refine ⟨node.qMatching_forward, ?_, ?_⟩
  · exact node.qSourceIndex_val.trans
      (congrArg (fun position : Position prepared.components.decomposition => position.2.val)
        (atIncoming_source_position payments payments.endpoints payments.incoming source sheet).1)
  · exact node.qTargetIndex_val.trans
      (congrArg (fun position : Position prepared.components.decomposition => position.2.val)
        (atIncoming_target_position payments payments.endpoints payments.incoming source sheet).1)

/-- Read the local index of the same actual first-table anchor in the retained bank degree. -/
public def anchorIndex (payments : SourcePayments saved initial requested) (sheet : Fin sheets) :
    Fin payments.bank.degree.val.value :=
  let position := anchorPosition payments sheet
  ⟨position.2.val, position.2.isLt.trans_eq
    ((prepared.components.component_length position.1).trans payments.bank.degree.property.symm)⟩

/-- The anchor index reads the local coordinate of the same retained first-table position. -/
public theorem anchorIndex_val (payments : SourcePayments saved initial requested) (sheet : Fin sheets) :
    (anchorIndex payments sheet).val = (anchorPosition payments sheet).2.val := by
  rfl

/-- Read the original incoming q indices and the actual returned anchor as one finite spine.

Every nonterminal entry comes from the same stored physical source Point.
The final entry reads the first table at the original returned sheet.
This bounded view constructs no root, transport, table or new sheet map.
-/
public def indexSpine (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (index : Fin (saved.sources.keys.length + 1)) : Fin payments.bank.degree.val.value :=
  if below : index.val < saved.sources.keys.length then
    (atIncoming payments payments.incoming sheet
      (ReciprocalReflection.sourceAt ⟨index.val, below⟩)).qSourceIndex
  else
    anchorIndex payments ((FrameSources.Prefixes.returned payments.coarse).forward sheet)

/-- A nonterminal spine entry is the original source Point's same stored q index. -/
public theorem indexSpine_at (payments : SourcePayments saved initial requested) (sheet : Fin sheets)
    (index : Fin saved.sources.keys.length) :
    indexSpine payments sheet index.castSucc =
      (atIncoming payments payments.incoming sheet (ReciprocalReflection.sourceAt index)).qSourceIndex := by
  unfold indexSpine
  exact dite_eq_left index.isLt

/-- The last spine entry is the actual returned sheet's original anchor index. -/
public theorem indexSpine_last (payments : SourcePayments saved initial requested) (sheet : Fin sheets) :
    indexSpine payments sheet (Fin.last saved.sources.keys.length) =
      anchorIndex payments ((FrameSources.Prefixes.returned payments.coarse).forward sheet) := by
  unfold indexSpine
  exact dite_eq_right (Nat.lt_irrefl saved.sources.keys.length)

/-- The first spine entry reads the same original incoming anchor position. -/
public theorem indexSpine_first (payments : SourcePayments saved initial requested) (sheet : Fin sheets) :
    indexSpine payments sheet 0 = anchorIndex payments sheet := by
  let index : Fin saved.sources.keys.length := ⟨0, saved.sources.keys_positive⟩
  have first : ReciprocalReflection.sourceAt index = firstSource (saved := saved) := by
    apply Fin.ext
    rfl
  have pointRead := congrArg
    (fun source : Fin saved.sources.positions.length => sourceTablePosition payments payments.endpoints source
      ((payments.incoming.values source).forward sheet)) first
  have sourceRead := (qMatching_atIncoming payments index sheet).2.1
  have spineRead : indexSpine payments sheet 0 =
      (atIncoming payments payments.incoming sheet (ReciprocalReflection.sourceAt index)).qSourceIndex :=
    indexSpine_at payments sheet index
  apply Fin.ext
  exact (congrArg Fin.val spineRead).trans
    (sourceRead.trans (congrArg
      (fun position : Position prepared.components.decomposition => position.2.val) pointRead))

end SourcePayments

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
