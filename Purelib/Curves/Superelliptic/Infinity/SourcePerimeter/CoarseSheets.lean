module

public import Purelib.Curves.Superelliptic.Infinity.Orbit
import Purelib.Curves.Superelliptic.Infinity.Radial.Comparison
public import Purelib.Curves.Superelliptic.Infinity.Radial
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine
public import Purelib.Curves.Superelliptic.Topology.Cells.Components
public import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing

/-! # Original coarse sheet labels at the retained first physical perimeter table -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- The original coarse sheet matching at the first physical perimeter table.

The forward map reads the original owner at the position selected for the
incoming physical sheet. The inverse starts from the supplied cached
coarse lookup and uses the original first table and incoming inverse.
-/
public def coarseMatching (payments : SourcePayments saved initial requested)
    (positions : prepared.components.decomposition.Positions) : Fin.Bijection sheets sheets where
  forward sheet := prepared.components.decomposition.read (payments.anchorPosition sheet)
  backward label := payments.anchorSheet (positions.get label)
  backward_forward sheet := by
    let position := payments.anchorPosition sheet
    have lookup : positions.get (prepared.components.decomposition.read position) = position :=
      prepared.components.decomposition.read_injective (positions.read_get _)
    exact (congrArg payments.anchorSheet lookup).trans (payments.anchorSheet_position sheet)
  forward_backward label :=
    (congrArg prepared.components.decomposition.read (payments.anchorPosition_sheet (positions.get label))).trans
      (positions.read_get label)

/-- The coarse sheet corresponding to an incoming physical sheet keeps its exact original first-table position. -/
public theorem coarseMatching_position (payments : SourcePayments saved initial requested)
    (positions : prepared.components.decomposition.Positions) (sheet : Fin sheets) :
    positions.get ((payments.coarseMatching positions).forward sheet) = payments.anchorPosition sheet := by
  change positions.get (prepared.components.decomposition.read (payments.anchorPosition sheet)) =
    payments.anchorPosition sheet
  exact prepared.components.decomposition.read_injective (positions.read_get _)

/-- Use the actual retained coarse cell lookup when both constructions share the same original components. -/
public def matchingOfCells (payments : SourcePayments saved initial requested)
    (cells : curve.CellPreparation) (same : cells.components = prepared.components) : Fin.Bijection sheets sheets :=
  payments.coarseMatching (Eq.mp (congrArg (fun bank : Components curve => bank.decomposition.Positions) same)
    cells.positions)

/-- Equal original component and local index identify the complete retained position. -/
private theorem position_eq {first last : Position prepared.components.decomposition}
    (component : first.1 = last.1) (index : first.2.val = last.2.val) : first = last := by
  rcases first with ⟨first, source⟩
  rcases last with ⟨last, target⟩
  change first = last at component
  cases component
  exact congrArg (fun pos => (⟨first, pos⟩ : Position prepared.components.decomposition)) (Fin.ext index)

/-- Conjugacy with the inverse coarse closing action reduces to the ordered local index at the paid table.

The existing physical closing word and coarse action already preserve the
same component via the first-table matching. The remaining comparison
therefore concerns the local indices inside that exact original component.
-/
public theorem coarseMatching_returned_iff (payments : SourcePayments saved initial requested)
    (positions : prepared.components.decomposition.Positions) (sheet : Fin sheets) :
    let matching := payments.coarseMatching positions
    let returned := payments.coarse.returned.forward sheet
    let expected := prepared.components.action.backward (matching.forward sheet)
    matching.forward returned = expected ↔
      (payments.anchorPosition returned).2.val = (positions.get expected).2.val := by
  let matching := payments.coarseMatching positions
  let returned := payments.coarse.returned.forward sheet
  let expected := prepared.components.action.backward (matching.forward sheet)
  have read := payments.coarseMatching_position positions returned
  constructor
  · intro same
    exact (congrArg (fun position : Position prepared.components.decomposition => position.2.val) read.symm).trans
      (congrArg (fun label => (positions.get label).2.val) same)
  · intro index
    have component : (payments.anchorPosition returned).1 = (positions.get expected).1 :=
      (returned_component payments sheet).trans
        ((congrArg (fun position : Position prepared.components.decomposition => position.1)
          (payments.coarseMatching_position positions sheet).symm).trans
            (positions.component_backward (matching.forward sheet)).symm)
    have equal := read.trans (position_eq component index)
    exact (positions.read_get (matching.forward returned)).symm.trans
      ((congrArg prepared.components.decomposition.read equal).trans (positions.read_get expected))

/-- With one parameter sheet the actual paid return has the original inverse coarse closing action. -/
public theorem coarseMatching_returned_of_basePower_one (payments : SourcePayments saved initial requested)
    (positions : prepared.components.decomposition.Positions) (sheet : Fin sheets)
    (one : curve.infinityBasePower = 1) :
    let matching := payments.coarseMatching positions
    matching.forward (payments.coarse.returned.forward sheet) =
      prepared.components.action.backward (matching.forward sheet) := by
  let matching := payments.coarseMatching positions
  let actual := payments.anchorPosition (payments.coarse.returned.forward sheet)
  let target := positions.get (prepared.components.action.backward (matching.forward sheet))
  have zero (position : Position prepared.components.decomposition) : position.2.val = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      (position.2.isLt.trans_eq ((prepared.components.component_length position.1).trans one)))
  exact (payments.coarseMatching_returned_iff positions sheet).mpr ((zero actual).trans (zero target).symm)

/-- The inverse coarse closing action reduces to one fold of the actual reflected occurrences.

The same physical matching and first table are used on both sides. The
entire ordered target word provides the remaining local index, including
its last signed occurrence and the original physical closing join.
-/
public theorem coarseMatching_reflected_iff (payments : SourcePayments saved initial requested)
    (radial : Radial payments) (positions : prepared.components.decomposition.Positions) (sheet : Fin sheets) :
    let matching := payments.coarseMatching positions
    let expected := prepared.components.action.backward (matching.forward sheet)
    matching.forward (payments.coarse.returned.forward sheet) = expected ↔
      ((Fin.Bijection.along id (List.ofFn radial.perimeter.targetMatching)).forward
        (anchorIndex payments sheet)).val = (positions.get expected).2.val := by
  let returned := payments.coarse.returned.forward sheet
  have transfer : ((Fin.Bijection.along id (List.ofFn radial.perimeter.targetMatching)).forward
      (anchorIndex payments sheet)).val = (payments.anchorPosition returned).2.val :=
    (congrArg Fin.val (Radial.matching_returned payments radial sheet)).trans (anchorIndex_val payments returned)
  let original := payments.coarseMatching_returned_iff positions sheet
  exact ⟨fun closed => transfer.trans (original.mp closed), fun phase => original.mpr (transfer.symm.trans phase)⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
