module

import Purelib.Curves.Superelliptic.Branches.Caps.Origins.Indexed.Boundary
public import Purelib.Curves.Superelliptic.Branches.Caps.Origins.Indexed.Faces
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Curves.Superelliptic.Branches.Collars.Labels

/-! # Attaching the original indexed cap family after installing its branch origins -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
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
  {neighbors : prepared.faces.NeighborBank} {sides : fineRealized.sewn.2.Sides neighbors}

/-- The original finer source attaches the indexed origin rows and retains the same residual frame. -/
@[expose] public def Attachment (rows : IndexedOriginRows caps origins)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (boundary : assembly.BoundaryPreparation sides) : Type :=
  let total := caps.counts.total + caps.counts.count
  let includeOld := Fin.castAdd (n := fineRealized.vertices.count) total
  let selected := List.ofFn fun family : Fin caps.counts.count =>
    Exteriors.HoleBoundary.indexedEdges
      (caps.boundaries.get (Fin.cast caps.counts.count_eq family)) fineRealized.identified
  {attached : BoundaryCaps.Attachment.FamilyPreparation assembly.triangulation includeOld selected
      [boundary.frameEdges] caps.counts.count rows.triangles //
    attached.attachment.indexed.triangulation.boundary =
      boundary.frameEdges.map (VertexSewing.OrientedEdge.map includeOld)}

set_option cleanup.letToHave false in
/-- Attach the supplied indexed cap rows using the original ordered ordinary boundary preparation.

The saved ordinary permutation supplies the same hole words and frame.
Every indexed cap closes its own opposite word under the enlarged common
label inclusion. The original finite family constructor retains the
same ordinary incidence and the already indexed cap meshes.
-/
public def attach (rows : IndexedOriginRows caps origins)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (boundary : assembly.BoundaryPreparation sides) : rows.Attachment assembly boundary := by
  let count := caps.counts.count
  let total := caps.counts.total + count
  let holes := fun hole : Fin prepared.faces.holes.length =>
    Exteriors.HoleBoundary.indexedEdges (caps.boundaries.get hole) fineRealized.identified
  let frame := fun _ : Unit => boundary.frameEdges
  let source := assembly.triangulation
  let triangles := rows.triangles
  let indexed := rows.indexed
  have order := boundary.boundary_reordering caps.boundaries
  let capOrder := rows.boundary_reordering
  let attached := BoundaryCaps.Attachment.prepareFamily assembly.count source total count caps.counts.count_eq
    triangles indexed holes frame order capOrder boundary.frameEdges_noReversePair
  exact ⟨attached, BoundaryCaps.Attachment.prepareFamily_boundary assembly.count source total count
    caps.counts.count_eq triangles indexed holes frame order capOrder boundary.frameEdges_noReversePair⟩

end IndexedOriginRows

set_option cleanup.letToHave false in
/-- Index the previously placed origin caps once and attach them to the actual saved finer ordinary source.

The original signed frame and each old annular face are retained
through the same indexed cap bank. The caller keeps that bank for
subsequent face and branch-origin readbacks.
-/
public def attachOriginRows (caps : Caps saved fine fineRealized) (origins : PlacedOrigins caps)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    {neighbors : prepared.faces.NeighborBank} {sides : fineRealized.sewn.2.Sides neighbors}
    (boundary : assembly.BoundaryPreparation sides) :
    (rows : IndexedOriginRows caps origins) × rows.Attachment assembly boundary :=
  let rows := caps.indexOriginRows origins
  ⟨rows, rows.attach assembly boundary⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
