module

public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Children
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides.Refinement
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append
import Purelib.Data.List.Prefix.Take
import Purelib.Data.Nat.Subtraction

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Branches
open Purelib.Riemann.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Occurrence.Subdivision

/-- A bounded fine prefix ends inside the actual descendant block of its original occurrence. -/
private theorem take_descendant_blocks (keys : List PreparedBoxBoundary.Edge) (extra : Nat)
    (source : Fin keys.length) (child : Fin (2 ^ extra)) :
    let descendants := PreparedBoxBoundary.descendants extra
    (keys.flatMap descendants).take (source.val * 2 ^ extra + child.val) =
      ((keys.take source.val).flatMap descendants) ++
        (descendants (keys[source.val]'source.isLt)).take child.val := by
  let descendants := PreparedBoxBoundary.descendants extra
  let prior := (keys.take source.val).flatMap descendants
  let current := descendants (keys[source.val]'source.isLt)
  let later := (keys.drop (source.val + 1)).flatMap descendants
  let count := source.val * 2 ^ extra + child.val
  have prefixLength : prior.length = source.val * 2 ^ extra :=
    (Flatten.flatMap_length_of_constant (keys.take source.val) descendants (2 ^ extra)
      (fun key _ => PreparedBoxBoundary.descendants_length extra key)).trans
      (congrArg (fun length => length * 2 ^ extra)
        (Prefix.Take.length_take_of_le (Nat.le_of_lt source.isLt)))
  have split : keys.flatMap descendants = prior ++ (current ++ later) :=
    (congrArg (List.flatMap descendants)
      (Prefix.Take.take_getElem_drop keys source.val source.isLt).symm).trans
      ((Flatten.flatMap_append descendants _ _).trans
        (congrArg (List.append prior) (Flatten.flatMap_cons descendants _ _)))
  have includes : prior.length ≤ count :=
    prefixLength.symm ▸ Nat.le_add_right (source.val * 2 ^ extra) child.val
  have remaining : count - prior.length = child.val :=
    (congrArg (fun length => count - length) prefixLength).trans
      (Nat.add_sub_cancel_left (source.val * 2 ^ extra) child.val)
  have within : child.val ≤ current.length :=
    (Nat.le_of_lt child.isLt).trans_eq (PreparedBoxBoundary.descendants_length extra _).symm
  have currentPrefix : (current ++ later).take child.val = current.take child.val := by
    rw [Append.take_append_direct, Nat.sub_eq_zero_of_le within, List.take_zero, List.append_nil]
  exact (congrArg (fun word => word.take count) split).trans
    ((Append.take_append_direct prior (current ++ later) count).trans
      (congrArg₂ List.append (List.take_of_length_le includes)
        ((congrArg (fun width => (current ++ later).take width) remaining).trans currentPrefix)))

variable {sheets depth extra : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edgeBank : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edgeBank}
  {coarse : Refinement cells depth} {fine : Refinement cells (depth + extra)}
  {exteriors : Exteriors coarse} {fineExteriors : Exteriors fine}

/-- Every complete preceding coarse signed key has the same action as its actual fine descendant block. -/
private theorem prior_blocks_matching (refines : RefinesSides coarse fine)
    (face : Fin faces.regulars.length) (keys : List PreparedBoxBoundary.Edge)
    (covered : ∀ key ∈ keys, key ∈ PreparedBoxBoundary.boundaryEdges depth (faces.regularAt face).cell.box)
    (label : Fin degree.value) :
    (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (fine.moves face).entries)
      (keys.flatMap (PreparedBoxBoundary.descendants extra))).forward label =
    (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (coarse.moves face).entries)
      keys).forward label := by
  let descendants := PreparedBoxBoundary.descendants extra
  let fineStep := fun key : PreparedBoxBoundary.Edge => EdgeBank.lookup key.1 key.2 (fine.moves face).entries
  let coarseStep := fun key : PreparedBoxBoundary.Edge => EdgeBank.lookup key.1 key.2 (coarse.moves face).entries
  change (Fin.Bijection.along fineStep (keys.flatMap descendants)).forward label =
    (Fin.Bijection.along coarseStep keys).forward label
  induction keys generalizing label with
  | nil => rfl
  | cons first rest retained =>
      have member := covered first List.mem_cons_self
      have whole :
          (Fin.Bijection.along fineStep (descendants first)).forward label = (coarseStep first).forward label :=
        (congrArg (fun relative =>
          (Fin.Bijection.along fineStep (PreparedBoxBoundary.descendants relative first)).forward label)
          (Nat.Subtraction.add_sub_cancel_left depth extra).symm).trans
          (refines.boundary_matching face member label)
      change (Fin.Bijection.along fineStep (descendants first ++ rest.flatMap descendants)).forward label =
        (Fin.Bijection.along coarseStep rest).forward ((coarseStep first).forward label)
      exact (Fin.Bijection.along_append fineStep (descendants first) (rest.flatMap descendants) label).trans
        ((retained (fun key present => covered key (List.mem_cons_of_mem first present)) _).trans
          (congrArg (Fin.Bijection.along coarseStep rest).forward whole))

variable {occurrence : exteriors.Occurrence} {sheet : Fin degree.value}
  {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}

/-- The actual signed fine-side prefix reaches the subdivision's retained incoming child label.

The complete earlier blocks preserve the original coarse-side action.
The remaining fine prefix is confined to the same bounded occurrence's
stored subdivision and starts at its supplied original incoming sheet.
-/
public theorem incoming_side_prefix (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (refines : RefinesSides coarse fine) (side : GridSide)
    (source : Fin (side.edges depth (faces.regularAt occurrence.face).cell.box).length)
    (child : Fin (2 ^ extra)) (cornerLabel : Fin degree.value)
    (sourceKey : (side.edges depth (faces.regularAt occurrence.face).cell.box)[source.val]'source.isLt =
      occurrence.key)
    (coarseIncoming : (Fin.Bijection.along
      (fun key => EdgeBank.lookup key.1 key.2 (coarse.moves occurrence.face).entries)
      ((side.edges depth (faces.regularAt occurrence.face).cell.box).take source.val)).forward cornerLabel = sheet) :
    (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (fine.moves occurrence.face).entries)
      ((side.edges (depth + extra) (faces.regularAt occurrence.face).cell.box).take
        (source.val * 2 ^ extra + child.val))).forward cornerLabel =
      prepared.incoming (Fin.cast prepared.edges_length.symm child) := by
  let box := (faces.regularAt occurrence.face).cell.box
  let keys := side.edges depth box
  let descendants := PreparedBoxBoundary.descendants extra
  let prior := (keys.take source.val).flatMap descendants
  let withinBlock := prepared.keys.take child.val
  let fineStep := fun key : PreparedBoxBoundary.Edge =>
    EdgeBank.lookup key.1 key.2 (fine.moves occurrence.face).entries
  have countRead :
      (side.edges (depth + extra) box).take (source.val * 2 ^ extra + child.val) = prior ++ withinBlock := by
    have split := take_descendant_blocks keys extra source child
    have sameBlock := (congrArg descendants sourceKey).trans prepared.keys_eq.symm
    exact (congrArg (fun word => word.take (source.val * 2 ^ extra + child.val))
      (side.edges_descendants depth extra box (faces.regularAt occurrence.face).cell.box_proper)).trans
      (split.trans (congrArg (List.append prior) (congrArg (fun word => word.take child.val) sameBlock)))
  have priorRead := (prior_blocks_matching refines occurrence.face (keys.take source.val)
    (fun key present => side.edges_mem_boundary depth box (List.mem_of_mem_take present)) cornerLabel).trans
      coarseIncoming
  exact (congrArg (fun word => (Fin.Bijection.along fineStep word).forward cornerLabel) countRead).trans
    ((Fin.Bijection.along_append fineStep prior withinBlock cornerLabel).trans
      ((congrArg (Fin.Bijection.along fineStep withinBlock).forward priorRead).trans
        (prepared.incoming_eq (Fin.cast prepared.edges_length.symm child)).symm))

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Occurrence.Subdivision

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
