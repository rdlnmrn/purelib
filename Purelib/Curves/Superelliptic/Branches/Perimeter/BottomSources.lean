module

public import Purelib.Curves.Superelliptic.Branches.Perimeter
import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath.Bottom
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
public import Purelib.Geometry.Rational.Affine
import Purelib.Data.List.Append
import Purelib.Data.List.Prefix.Take

/-! # Original fine signed sources along the positive bottom leg of a branch corridor -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid.Walks
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Select the original exterior occurrence of a child in the retained positive bottom leg.

The supplied actual leg word belongs to the original prepared branch path.
The scalar offset skips precisely the preceding bottom entries. Only its
proof uses the perimeter key equality; the original occurrence is read at
its actual ordinal, without searching the mesh by its coordinates.
-/
public def bottomSource (attached : FrameAttachment fineRealized caps)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch)
    (keys : List PreparedBoxBoundary.Edge)
    (keys_eq : keys = path.1.reverse.refinedKeys (prepared.cells.depth + fine.1))
    (offset : Nat) (offset_eq : offset = (2 ^ (prepared.cells.depth + fine.1)) *
      domains.val.bank.grid.xIntervals.length - keys.length)
    (child : Fin keys.length) :
    {source : Fin attached.2.1.positions.length //
      (attached.2.2.get source).key = keys[child.val]'child.isLt} := by
  let sources := attached.2.1
  let depth := prepared.cells.depth + fine.1
  let address := offset + child.val
  have native : keys = (domains.val.prepareBranchFramePath branch).1.reverse.refinedKeys depth :=
    keys_eq.trans (congrArg (fun walk : domains.val.BranchFramePath branch => walk.1.reverse.refinedKeys depth) path_eq)
  have justified : ∃ bound : address < sources.keys.length,
      sources.keys[address]'bound = keys[child.val]'child.isLt := by
    obtain ⟨after, split⟩ := domains.val.prepareBranchFramePath_bottom_positions branch depth
    have frameRead : sources.keys = domains.val.exterior.refinedKeys depth := sources.keys_walk
    have order : sources.keys = sources.keys.take offset ++ (keys ++ after) := by
      have prefixRead := congrArg₂ (fun entries count : _ => entries.take count) frameRead
        (offset_eq.trans (congrArg (fun edges => (2 ^ depth) * domains.val.bank.grid.xIntervals.length - edges.length)
        native))
      exact (frameRead.trans split).trans (congrArg₂ List.append prefixRead.symm
        (congrArg (fun entries => entries ++ after) native.symm))
    have enough : offset ≤ sources.keys.length :=
      offset_eq.symm ▸ (Nat.sub_le _ _).trans
        ((sources.locateBottomRight.prefix_length_le (2 ^ depth) rfl).trans_eq sources.positions_length)
    have prefixCount : (sources.keys.take offset).length = offset :=
      Prefix.Take.length_take_of_le enough
    have childBound : child.val < (keys ++ after).length :=
      child.isLt.trans_le ((Nat.le_add_right keys.length after.length).trans_eq (Append.length_append _ _).symm)
    have orderedBound : (sources.keys.take offset).length + child.val <
        (sources.keys.take offset ++ (keys ++ after)).length :=
      (Nat.add_lt_add_left childBound _).trans_eq (Append.length_append _ _).symm
    have sameIndex : address = (sources.keys.take offset).length + child.val :=
      congrArg (fun count => count + child.val) prefixCount.symm
    have keyBound : address < sources.keys.length :=
      (sameIndex.symm ▸ orderedBound).trans_eq (congrArg List.length order).symm
    refine ⟨keyBound, ?_⟩
    exact (getElem_congr order sameIndex keyBound).trans
      ((Append.getElem_append_right (sources.keys.take offset) (keys ++ after) child.val childBound orderedBound).trans
        (Append.getElem_append_left keys after child.val child.isLt childBound))
  have bound : address < sources.keys.length := justified.elim (fun paid _ => paid)
  let source : Fin sources.positions.length := ⟨address, bound.trans_eq sources.positions_length.symm⟩
  have read : sources.keys[address]'bound = keys[child.val]'child.isLt := justified.elim (fun _ exactKey => exactKey)
  exact ⟨source, (attached.2.2.key_eq source).trans read⟩

/-- Read the exact original native ordinal of the bounded branch-leg source. -/
public theorem bottomSource_address (attached : FrameAttachment fineRealized caps)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch)
    (keys : List PreparedBoxBoundary.Edge)
    (keys_eq : keys = path.1.reverse.refinedKeys (prepared.cells.depth + fine.1))
    (offset : Nat) (offset_eq : offset = (2 ^ (prepared.cells.depth + fine.1)) *
      domains.val.bank.grid.xIntervals.length - keys.length) (child : Fin keys.length) :
    (attached.bottomSource branch path path_eq keys keys_eq offset offset_eq child).val.val = offset + child.val :=
  (rfl)

/-- The selected original source uses the branch leg child's own ordered affine clock. -/
public theorem bottomSource_point (attached : FrameAttachment fineRealized caps)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch)
    (keys : List PreparedBoxBoundary.Edge)
    (keys_eq : keys = path.1.reverse.refinedKeys (prepared.cells.depth + fine.1))
    (offset : Nat) (offset_eq : offset = (2 ^ (prepared.cells.depth + fine.1)) *
      domains.val.bank.grid.xIntervals.length - keys.length)
    (child : Fin keys.length) (time : Rational) :
    let selected := attached.bottomSource branch path path_eq keys keys_eq offset offset_eq child
    let key := keys[child.val]'child.isLt
    (attached.2.2.get selected.val).point time = Affine.line key.1 (key.2 - key.1) time := by
  let selected := attached.bottomSource branch path path_eq keys keys_eq offset offset_eq child
  let occurrence := attached.2.2.get selected.val
  exact (occurrence.point_eq time).trans
    (congrArg (fun key : PreparedBoxBoundary.Edge => Affine.line key.1 (key.2 - key.1) time) selected.property)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
