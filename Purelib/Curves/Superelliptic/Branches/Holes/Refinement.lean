module

public import Purelib.Curves.Superelliptic.Branches.Holes
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision.Boundary
import Purelib.Data.List.Flatten.Index
import Purelib.Data.Fin.Product.Code

/-! The same original hole has an exact inward word at every retained
refinement depth. Product positions retain the original coarse occurrence
and native descendant, without another coordinate or exterior lookup. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Data.Fin.Product

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {coarseDepth extra : Nat} {coarse : Refinement cells coarseDepth}
  {fine : Refinement cells (coarseDepth + extra)}
  {coarseExteriors : Exteriors coarse} {fineExteriors : Exteriors fine}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- The actual finer inward hole word expands the same original coarse occurrences in complete native order. -/
public theorem keys_refinement
    (original : coarseExteriors.HoleBoundary neighbors hole)
    (refined : fineExteriors.HoleBoundary neighbors hole) :
    refined.keys = original.keys.flatMap (PreparedBoxBoundary.descendants extra) :=
  refined.keys_eq.trans
    ((PreparedBoxBoundary.reverseBoundaryEdges_descendants coarseDepth extra
      (faces.holes[hole.val]'hole.isLt).cell.box (faces.holes[hole.val]'hole.isLt).cell.box_proper).trans
        (congrArg (fun keys => keys.flatMap (PreparedBoxBoundary.descendants extra)) original.keys_eq.symm))

/-- The finer hole word counts every native descendant of every original inward occurrence once. -/
public theorem keys_length_refinement
    (original : coarseExteriors.HoleBoundary neighbors hole)
    (refined : fineExteriors.HoleBoundary neighbors hole) :
    refined.keys.length = original.keys.length * 2 ^ extra :=
  (congrArg List.length (keys_refinement original refined)).trans
    (List.Flatten.flatMap_length_of_constant original.keys (PreparedBoxBoundary.descendants extra)
      (2 ^ extra) (fun edge _member => PreparedBoxBoundary.descendants_length extra edge))

/-- Select the same finer inward occurrence by its original coarse position and native descendant number. -/
public def refinementPosition
    (original : coarseExteriors.HoleBoundary neighbors hole)
    (refined : fineExteriors.HoleBoundary neighbors hole)
    (position : Fin original.keys.length) (native : Fin (2 ^ extra)) : Fin refined.keys.length :=
  Fin.cast ((Nat.mul_comm (2 ^ extra) original.keys.length).trans
    (keys_length_refinement original refined).symm) (Code.encode position native)

/-- The original product position is the exact row-major coordinate in the finer retained word. -/
public theorem refinementPosition_val
    (original : coarseExteriors.HoleBoundary neighbors hole)
    (refined : fineExteriors.HoleBoundary neighbors hole)
    (position : Fin original.keys.length) (native : Fin (2 ^ extra)) :
    (refinementPosition original refined position native).val =
      (2 ^ extra) * position.val + native.val := by
  unfold refinementPosition
  rfl

/-- The bounded product position reads its identical original coarse key and native descendant key. -/
public theorem refinementPosition_key
    (original : coarseExteriors.HoleBoundary neighbors hole)
    (refined : fineExteriors.HoleBoundary neighbors hole)
    (position : Fin original.keys.length) (native : Fin (2 ^ extra)) :
    refined.keys[(refinementPosition original refined position native).val]'
        (refinementPosition original refined position native).isLt =
      (PreparedBoxBoundary.descendants extra (original.keys[position.val]'position.isLt))[native.val]'
        (Nat.lt_of_lt_of_eq native.isLt (PreparedBoxBoundary.descendants_length extra _).symm) := by
  let fiber := PreparedBoxBoundary.descendants extra
  have lengths : ∀ edge ∈ original.keys, (fiber edge).length = 2 ^ extra :=
    fun edge _member => PreparedBoxBoundary.descendants_length extra edge
  have bounded := List.Flatten.flatMap_index_lt original.keys fiber (2 ^ extra) lengths position native
  have reading := List.Flatten.getElem_flatMap_uniform original.keys fiber (2 ^ extra) lengths
    position.val position.isLt native.val native.isLt bounded
  have indexRead : (refinementPosition original refined position native).val =
      position.val * (2 ^ extra) + native.val :=
    (refinementPosition_val original refined position native).trans
      (congrArg (fun value => value + native.val) (Nat.mul_comm (2 ^ extra) position.val))
  exact (getElem_congr (keys_refinement original refined) indexRead
    (refinementPosition original refined position native).isLt).trans reading

/-- Equal finer product positions retain both identical original coarse and native coordinates. -/
public theorem refinementPosition_injective
    (original : coarseExteriors.HoleBoundary neighbors hole)
    (refined : fineExteriors.HoleBoundary neighbors hole)
    {first last : Fin original.keys.length} {left right : Fin (2 ^ extra)}
    (same : refinementPosition original refined first left = refinementPosition original refined last right) :
    first = last ∧ left = right := by
  have codes : Code.encode first left = Code.encode last right := by
    apply Fin.ext
    exact congrArg (fun index : Fin refined.keys.length => index.val) same
  exact ⟨(Code.first_encode (Nat.two_pow_pos extra) first left).symm.trans
    ((congrArg (Code.first (Nat.two_pow_pos extra)) codes).trans
      (Code.first_encode (Nat.two_pow_pos extra) last right)),
    (Code.second_encode (Nat.two_pow_pos extra) first left).symm.trans
      ((congrArg (Code.second (Nat.two_pow_pos extra)) codes).trans
        (Code.second_encode (Nat.two_pow_pos extra) last right))⟩

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
