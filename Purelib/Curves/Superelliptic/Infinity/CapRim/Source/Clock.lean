module

public import Purelib.Curves.Superelliptic.Infinity.CapRim.Source
public import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Interpolation.Words
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.RefinementChildrenClockWord.Readback

/-! # Coarse clock readings of the original installed rim edge -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Geometry.Rectangle.Partition
open PreparedBoxBoundary (boundaryEdges_axis descendant_clockPoints)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart}

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

set_option cleanup.letToHave false in
/-- A capped rim edge starts and ends at the exact original paid source clocks.

The original retained coarse occurrence bank supplies both affine
points. The fine source keeps its actual signed occurrence and original
coordinates at both ends.
-/
public theorem rimChildSource_clockPoints
    (grid : BoundaryGrid retained neighborhoods higher movementStart)
    (attached : FrameAttachment fineRealized caps)
    (fineSource : Fin attached.2.1.positions.length)
    (paid : {child : Fin grid.sources.positions.length × Fin (2 ^ fine.1) //
      attached.2.1.positions.length = 2 ^ fine.1 * grid.sources.positions.length ∧
        2 ^ fine.1 * child.1.val + child.2.val = fineSource.val})
    (expanded : attached.2.1.keys = grid.sources.keys.flatMap (PreparedBoxBoundary.descendants fine.1))
    (intervals : List Subdivision.ParameterEdge)
    (intervalsRead : intervals = Subdivision.dyadicEdges fine.1 .first .last) :
    let child := paid.val
    let width := (congrArg List.length intervalsRead).trans (Subdivision.dyadicEdges_length fine.1 .first .last)
    let interval := intervals.get (Fin.cast width.symm child.2)
    let coarse := grid.occurrences.get child.1
    let native := attached.2.2.get fineSource
    native.key = (coarse.point interval.left.parameter, coarse.point interval.right.parameter) := by
  intros child width interval coarse native
  let coarseIndex := Fin.cast grid.sources.positions_length child.1
  let fineIndex := Fin.cast attached.2.1.positions_length fineSource
  have firstKey : coarse.key = grid.sources.keys.get coarseIndex := grid.occurrences.key_eq child.1
  have lastKey : native.key = attached.2.1.keys.get fineIndex := attached.2.2.key_eq fineSource
  have ordered : 2 ^ fine.1 * coarseIndex.val + child.2.val = fineIndex.val :=
    paid.property.2
  let isAxis (edge : Canonical × Canonical) :=
    edge.1.im = edge.2.im ∨ edge.1.re = edge.2.re
  have axis : isAxis coarse.key :=
    boundaryEdges_axis _ _ coarse.boundary_member
  have keyAxis : isAxis (grid.sources.keys.get coarseIndex) :=
    Eq.mp (congrArg isAxis firstKey) axis
  have endpoints := descendant_clockPoints fine.1 grid.sources.keys attached.2.1.keys expanded
    coarseIndex child.2 fineIndex ordered keyAxis intervals intervalsRead
  let clockPoints (edge : Canonical × Canonical) :=
    (line edge.1 (edge.2 - edge.1) interval.left.parameter, line edge.1 (edge.2 - edge.1) interval.right.parameter)
  exact lastKey.trans (endpoints.trans
    ((congrArg clockPoints firstKey).symm.trans (congrArg₂ Prod.mk (coarse.point_eq interval.left.parameter).symm
      (coarse.point_eq interval.right.parameter).symm)))

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
