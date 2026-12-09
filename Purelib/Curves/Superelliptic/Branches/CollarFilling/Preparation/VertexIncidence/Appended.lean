module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels
import Purelib.Data.Fin.Family.Prefix
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
open Purelib.Polynomial.Dense.Gaussian

/-! # Original vertex labels of a retained branch cap -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Boundary
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Geometry.Rational.Polygon.Collar
open ParameterPath.SpatialRefinement (FineWords)
open Purelib.Topology.Surface.Sewing.SewingTree
open Purelib.Topology.Surface.Sewing.PolygonSewing.PolygonStokes (BoundarySplit)

namespace Collar.SeparatedBalancedPreparation

open LiftedMeshes.VertexPreparation.Collars (LabelRow)

namespace PreparedCapAt

/-- Each original appended cap label starts the closing side of its own first annular fan face.

The face is the original entry of the retained mapped cap bank. Its
inner corner is carried through the stored lift at the exact bounded
family coordinate for this cap.
-/
theorem appended_label_starts_face
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
    {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : CellMeshes.Refinement cells}
    {exteriors : CellMeshes.Refinement.Exteriors refined}
    {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
    {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
    {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
    {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
    {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {cycle : lifted.Cycle base} {start : Nat}
    {square : Purelib.Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}
    {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
    {polygon : Polygon path} {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    {blockSize_eq : collar.count = blockSizes block.val}
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin collar.count) :
    let first : Fin (cap.interior + 1) := ⟨0, Nat.succ_pos cap.interior⟩
    let face := cap.annularIndex index first.castSucc
    ((cap.indexed.faces face).edge 2).start =
      Fin.cast (congrArg (Nat.add fineVertices.count) blockTotal_eq.symm)
        (Fin.natAdd fineVertices.count
          (Fin.Family.encode blockCount blockSizes ⟨block, Fin.cast blockSize_eq index⟩)) := by
  intro first face
  let rows := cap.subdivisionTail.fillingTail.rows
  have face_read := (rows.mesh_encoded_face index first.castSucc).trans
    (CyclicOuterRefinement.row_face_read (rows.row index) first.castSucc)
  have front : first.castSucc.val < cap.interior + 1 := first.isLt
  have third := congrArg Stokes.OrientedTriangle.third (face_read.trans (dite_eq_left front))
  have mapped := congrArg (fun triangle => (triangle.edge (2 : Fin 3)).start)
    (cap.indexed_annular_face index first.castSucc)
  have label_read := cap.inner_label index
  let result := cap.subdivisionTail.fillingTail.closureTail.labelledResult
  let castLocal := Fin.cast (congrArg (Nat.add fineVertices.count) blockSize_eq)
  let castTotal := Fin.cast (congrArg (Nat.add fineVertices.count) blockTotal_eq.symm)
  have input : castLocal (Fin.natAdd fineVertices.count index) =
      Fin.natAdd fineVertices.count (Fin.cast blockSize_eq index) := Fin.ext rfl
  have lift_read := (result.2.1.1.property (Fin.natAdd fineVertices.count index)).trans
    ((congrArg (fun i => castTotal (Fin.Family.lift fineVertices.count blockCount blockSizes block i)) input).trans
      (congrArg castTotal (Fin.Family.lift_inner fineVertices.count blockCount blockSizes block
        (Fin.cast blockSize_eq index))))
  exact mapped.trans ((congrArg cap.labels third).trans (label_read.trans lift_read))

end PreparedCapAt

end Collar.SeparatedBalancedPreparation

end ParameterPath.Polygon

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
