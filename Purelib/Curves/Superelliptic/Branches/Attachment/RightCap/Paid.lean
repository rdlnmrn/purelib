module

import Purelib.Curves.Superelliptic.Branches.Attachment.RightCap
public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.Holes.RightLift.Readings
public import Purelib.Curves.Superelliptic.Branches.Holes.RightLift
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # The cap coface at a child of the actual sheet-paid vertical passage -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveBoundary (TriangleEdgeOwner)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors (HoleBoundary)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}

/-- Read the original cap coface opposite the native lift paid by the incoming coarse grid sheet.

The same supplied bottom grid sheet determines the retained east-cell
lift. Its reflected child stores the inward sheet in its original local
start vertex. That sheet selects the same saved cap triangle and both
ordered corners of the upward occurrence.
-/
public def preparePaidRightCapHost
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count)
    (sheet : Fin sheets) (child : Fin (2 ^ (prepared.cells.depth + fine.1))) :
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let face := ((saved.1.get hole).get .right).val
    let word := boundary.rightLift sheet
    let index := Fin.cast (boundary.rightLift_size sheet).symm child.rev
    let native := word.edges[index.val]'index.isLt
    let add := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineRealized.vertices.count) caps.counts.total)
    (edge : {value : OrientedEdge (fineRealized.vertices.count + caps.counts.total) //
      value = (add (VertexSewing.OrientedEdge.map (fineRealized.identified.cellMap face) native)).reverse}) ×
    {host : TriangleEdgeOwner (rowTriangles fineRealized caps family) edge.val //
      ((rowTriangles fineRealized caps family)[host.position.val]'host.position.isLt).edge host.first = edge.val} := by
  let hole := Fin.cast caps.counts.count_eq family
  let boundary := caps.boundaries.get hole
  let face := ((saved.1.get hole).get .right).val
  let word := boundary.rightLift sheet
  let index := Fin.cast (boundary.rightLift_size sheet).symm child.rev
  let native := word.edges[index.val]'index.isLt
  let inward := ((fine.2.val.mesh face).vertices.sheet native.start)
  let add := VertexSewing.OrientedEdge.map (Fin.castAdd (n := fineRealized.vertices.count) caps.counts.total)
  let cap := prepareRightCapHost fineRealized caps family child inward
  have occurrence := boundary.rightLift_occurrenceEdge fineRealized.identified sheet child
  have edge := cap.1.property.trans (congrArg (fun item => (add item).reverse) occurrence.symm)
  exact ⟨⟨cap.1.val, edge⟩, cap.2⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
