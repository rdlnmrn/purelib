module

public import Purelib.Curves.Superelliptic.Branches.Holes
public import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Curves.Superelliptic.Branches.Punctures.Neighbors

/-! # Original inward hole sources for the ascending right side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Roots.Power.Grid (EdgeBank FrameBank)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {sheets chosenDepth : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : RootDegree}
  {frames : FrameBank bank.grid degree} {edges : EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- Select the same retained inward occurrence opposite one ascending right-side child of the original hole.

The exact inward index skips the left and top blocks and reads the right
block in reverse order. Its signed key is the original child's opposite,
and its retained ordinary face is the cached east neighbor of the hole.
-/
public def rightSource (boundary : exteriors.HoleBoundary neighbors hole)
    (child : Fin (2 ^ chosenDepth)) :
    let box := (faces.holes[hole.val]'hole.isLt).cell.box
    let keys := GridSide.right.edges chosenDepth box
    {source : Fin boundary.keys.length //
      (boundary.occurrence source).key.swap = keys[child.val]'(child.isLt.trans_eq
        (GridSide.right.edges_length chosenDepth box).symm) ∧
      (boundary.occurrence source).face = ((neighbors.get hole).get .right).val} := by
  let original := faces.holes[hole.val]'hole.isLt
  let box := original.cell.box
  let depth := chosenDepth
  let width := 2 ^ depth
  let keys := GridSide.right.edges depth box
  let down := PreparedBoxBoundary.reverseEdges keys
  let left := PreparedBoxBoundary.reverseEdges (GridSide.left.edges depth box)
  let top := PreparedBoxBoundary.reverseEdges (GridSide.top.edges depth box)
  let before := left ++ top
  let after := PreparedBoxBoundary.reverseEdges (GridSide.bottom.edges depth box)
  let reflected := child.rev
  let address := 2 * width + reflected.val
  have shape : boundary.keys = before ++ (down ++ after) := by
    refine boundary.keys_eq.trans ?_
    change PreparedBoxBoundary.reverseEdges (GridSide.bottom.edges depth box ++
      (keys ++ (GridSide.top.edges depth box ++ GridSide.left.edges depth box))) = _
    rewrite [PreparedBoxBoundary.reverseEdges_append, PreparedBoxBoundary.reverseEdges_append,
      PreparedBoxBoundary.reverseEdges_append]
    exact Append.append_assoc before down after
  have beforeLength : before.length = 2 * width :=
    (Append.length_append left top).trans ((congrArg₂ Nat.add
      ((PreparedBoxBoundary.reverseEdges_length _).trans (GridSide.left.edges_length depth box))
      ((PreparedBoxBoundary.reverseEdges_length _).trans (GridSide.top.edges_length depth box))).trans
        ((Nat.succ_mul 1 width).trans (congrArg (· + width) (Nat.one_mul width))).symm)
  have downBound : reflected.val < down.length := reflected.isLt.trans_eq
    ((PreparedBoxBoundary.reverseEdges_length keys).trans (GridSide.right.edges_length depth box)).symm
  have tailBound : reflected.val < (down ++ after).length :=
    downBound.trans_le ((Nat.le_add_right down.length after.length).trans_eq (Append.length_append _ _).symm)
  have atSum : address = before.length + reflected.val := congrArg (· + reflected.val) beforeLength.symm
  have joinedBound : before.length + reflected.val < (before ++ (down ++ after)).length :=
    (Nat.add_lt_add_left tailBound _).trans_eq (Append.length_append _ _).symm
  have bound : address < boundary.keys.length :=
    (atSum.symm ▸ joinedBound).trans_eq (congrArg List.length shape).symm
  let source : Fin boundary.keys.length := ⟨address, bound⟩
  have inward : (boundary.occurrence source).key = down[reflected.val]'downBound :=
    (boundary.key_eq source).trans ((getElem_congr shape atSum bound).trans
      ((Append.getElem_append_right before (down ++ after) reflected.val tailBound joinedBound).trans
        (Append.getElem_append_left down after reflected.val downBound tailBound)))
  have extent : keys.length = width := GridSide.right.edges_length depth box
  have reflectedBound : reflected.val < keys.length := reflected.isLt.trans_eq extent.symm
  have reversedBound : reflected.val < keys.reverse.length := reflectedBound.trans_eq (Reverse.length_reverse _).symm
  have originalBound : child.val < keys.length := child.isLt.trans_eq extent.symm
  have reversal : keys.length - (reflected.val + 1) = child.val :=
    (congrArg (· - (reflected.val + 1)) extent).trans (congrArg Fin.val (Fin.rev_rev child))
  have originalIndex : keys.length - (reflected.val + 1) < keys.length := reversal.symm ▸ originalBound
  have reversedRead := (Reverse.getElem_reverse keys reflected.val reflectedBound reversedBound originalIndex).trans
    (getElem_congr (Eq.refl keys) reversal originalIndex)
  have swapRead := (Map.getElem_map Prod.swap keys.reverse reflected.val reversedBound downBound).trans
    (congrArg Prod.swap reversedRead)
  let key := keys[child.val]'originalBound
  have keyRead : (boundary.occurrence source).key.swap = key :=
    (congrArg Prod.swap (inward.trans swapRead)).trans (Prod.swap_swap key)
  have side : GridSide.edgeSide key = .right :=
    GridSide.right.edgeSide_eq depth box original.cell.box_proper (List.getElem_mem originalBound)
  refine ⟨source, keyRead, ?_⟩
  exact (boundary.face_eq source).trans (congrArg (fun selected => ((neighbors.get hole).get selected).val)
    ((congrArg (fun word : PreparedBoxBoundary.Edge => GridSide.edgeSide word.swap)
      (boundary.key_eq source).symm).trans ((congrArg GridSide.edgeSide keyRead).trans side)))

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
