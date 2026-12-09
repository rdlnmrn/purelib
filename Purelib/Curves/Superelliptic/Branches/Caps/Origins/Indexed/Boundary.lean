module

public import Purelib.Curves.Superelliptic.Branches.Caps.Origins.Indexed.Faces
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # Reading the original indexed cap and its opposite fine hole boundary -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

namespace IndexedOriginRows

variable {caps : Caps saved fine fineRealized} {origins : PlacedOrigins caps}

set_option cleanup.letToHave false in
/-- At the native hole, the cap's retained certificate reads the exact opposite seam. -/
private theorem boundaryAtHole (rows : IndexedOriginRows caps origins) (hole : Fin prepared.faces.holes.length) :
    Stokes.EdgeReordering (rows.dataAtHole hole).2.triangulation.boundary
      (((Exteriors.HoleBoundary.indexedEdges (caps.boundaries.get hole) fineRealized.identified).map
        (VertexSewing.OrientedEdge.map (Fin.castAdd (caps.counts.total + caps.counts.count)))).reverse.map
          Stokes.OrientedEdge.reverse) :=
  (DependentVector.get rows hole).property.1

set_option cleanup.letToHave false in
/-- Each actual indexed cap has the same complete opposite of its saved fine hole word. -/
public theorem boundary_reordering (rows : IndexedOriginRows caps origins) (family : Fin caps.counts.count) :
    Stokes.EdgeReordering (rows.indexed family).triangulation.boundary
      (((Exteriors.HoleBoundary.indexedEdges
        (caps.boundaries.get (Fin.cast caps.counts.count_eq family)) fineRealized.identified).map
          (VertexSewing.OrientedEdge.map (Fin.castAdd (caps.counts.total + caps.counts.count)))).reverse.map
            Stokes.OrientedEdge.reverse) :=
  let hole := Fin.cast caps.counts.count_eq family
  let word := Exteriors.HoleBoundary.indexedEdges (caps.boundaries.get hole) fineRealized.identified
  let opposite := (word.map
    (VertexSewing.OrientedEdge.map (Fin.castAdd (caps.counts.total + caps.counts.count)))).reverse.map
      Stokes.OrientedEdge.reverse
  Eq.mpr (congrArg (fun boundary => Stokes.EdgeReordering boundary opposite)
    (rows.indexed_boundary_readback family)) (rows.boundaryAtHole hole)

end IndexedOriginRows

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
