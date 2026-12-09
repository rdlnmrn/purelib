module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! The retained ordinary incidence and all original saved caps form one
attachment at the same finer common vertex bank. Face lengths are cached
separately from inner-vertex sizes. The original source face lookup feeds
one new mapped vector; the final family then materializes one complete
source-and-cap vector without another cap aggregate or cancellation search. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Mesh
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}

/-- Read one supplied saved cap's original triangle list at its retained family index. -/
@[expose] def rowTriangles
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count) :
    List (Stokes.OrientedTriangle (fineRealized.vertices.count + caps.counts.total)) :=
  let hole := Fin.cast caps.counts.count_eq family
  let row := saved.2.2.get hole
  PreparedCapAt.triangles
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) (caps.get hole)

/-- Read the same supplied cap's Indexed value over its actual saved triangle list. -/
@[expose] def rowIndexed
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count) :
    BoundaryCaps.Indexed (rowTriangles fineRealized caps family) :=
  let hole := Fin.cast caps.counts.count_eq family
  let row := saved.2.2.get hole
  PreparedCapAt.indexed
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) (caps.get hole)

/-- The same supplied cap has the original opposite finer-hole boundary reordering. -/
private theorem rowBoundaryOrdering
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) (family : Fin caps.counts.count) :
    Stokes.EdgeReordering (rowIndexed fineRealized caps family).triangulation.boundary
      (((Exteriors.HoleBoundary.indexedEdges
        (caps.boundaries.get (Fin.cast caps.counts.count_eq family)) fineRealized.identified).map
          (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total))).reverse.map
            Stokes.OrientedEdge.reverse) :=
  let hole := Fin.cast caps.counts.count_eq family
  let row := saved.2.2.get hole
  PreparedCapAt.boundary_reordering
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar)
    (caps.get hole) (caps.boundaries.get hole)

/-- Close every original saved cap on the same retained finer ordinary incidence.

The supplied incidence and boundary preparation are actual retained values.
Their complete hole words and same residual frame word determine the
attachment. Every cap is the stored original Indexed value. The same
face-size table, reader and total remain beside the complete attachment,
independently of the original inner-vertex sizes.
-/
def attach (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    {neighbors : prepared.faces.NeighborBank} {sides : fineRealized.sewn.2.Sides neighbors}
    (boundary : assembly.BoundaryPreparation sides) :
    BoundaryCaps.Attachment.FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      (List.ofFn fun family : Fin caps.counts.count =>
        Exteriors.HoleBoundary.indexedEdges
          (caps.boundaries.get (Fin.cast caps.counts.count_eq family)) fineRealized.identified)
      [boundary.frameEdges] caps.counts.count (rowTriangles fineRealized caps) := by
  let counts := caps.counts
  let count := counts.count
  let vertexTotal := counts.total
  let vertexCount := fineRealized.vertices.count
  let triangles := fun family : Fin count => rowTriangles fineRealized caps family
  let indexed := fun family : Fin count => rowIndexed fineRealized caps family
  let holeRead := fun hole : Fin prepared.faces.holes.length =>
    Exteriors.HoleBoundary.indexedEdges (caps.boundaries.get hole) fineRealized.identified
  let readFrame := fun _ : Unit => boundary.frameEdges
  let sourceCount := assembly.count
  let source := assembly.triangulation
  exact BoundaryCaps.Attachment.prepareFamily (original := vertexCount) sourceCount source
    vertexTotal count counts.count_eq triangles indexed holeRead readFrame
    (boundary.boundary_reordering caps.boundaries)
    (rowBoundaryOrdering fineRealized caps) boundary.frameEdges_noReversePair

/-- The actual attached triangulation leaves exactly the residual frame of this supplied incidence. -/
theorem attach_boundary
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    {neighbors : prepared.faces.NeighborBank} {sides : fineRealized.sewn.2.Sides neighbors}
    (boundary : assembly.BoundaryPreparation sides) :
    (attach fineRealized caps assembly boundary).attachment.indexed.triangulation.boundary =
      boundary.frameEdges.map (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)) :=
  BoundaryCaps.Attachment.prepareFamily_boundary assembly.count assembly.triangulation
    caps.counts.total caps.counts.count caps.counts.count_eq
    (rowTriangles fineRealized caps) (rowIndexed fineRealized caps)
    (fun hole => Exteriors.HoleBoundary.indexedEdges (caps.boundaries.get hole) fineRealized.identified)
    (fun _ => boundary.frameEdges)
    (boundary.boundary_reordering caps.boundaries)
    (rowBoundaryOrdering fineRealized caps) boundary.frameEdges_noReversePair

/-- The actual ordinary incidence, side classification, frame boundary and attached cap family. -/
@[expose] def AttachmentPreparation
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) : Type _ :=
  (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes) ×
  (sidePreparation : fineRealized.SidePreparation) ×
  ((boundary : assembly.BoundaryPreparation sidePreparation.sides) ×
    BoundaryCaps.Attachment.FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      (List.ofFn fun family : Fin caps.counts.count =>
        Exteriors.HoleBoundary.indexedEdges
          (caps.boundaries.get (Fin.cast caps.counts.count_eq family)) fineRealized.identified)
      [boundary.frameEdges] caps.counts.count (rowTriangles fineRealized caps))

namespace AttachmentPreparation

variable {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The retained ordinary mesh incidence assembly. -/
@[expose] def assembly (attached : AttachmentPreparation fineRealized caps) :
    Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes :=
  attached.1

/-- The retained ordinary side classification against the branch frame. -/
@[expose] def sidePreparation (attached : AttachmentPreparation fineRealized caps) :
    fineRealized.SidePreparation :=
  attached.2.1

/-- The retained ordinary boundary preparation on the classified sides. -/
@[expose] def boundary (attached : AttachmentPreparation fineRealized caps) :
    attached.1.BoundaryPreparation attached.2.1.sides :=
  attached.2.2.1

/-- The retained cap family attachment onto the ordinary triangulation. -/
@[expose] def family (attached : AttachmentPreparation fineRealized caps) :
    BoundaryCaps.Attachment.FamilyPreparation attached.1.triangulation (Fin.castAdd caps.counts.total)
      (List.ofFn fun family : Fin caps.counts.count =>
        Exteriors.HoleBoundary.indexedEdges
          (caps.boundaries.get (Fin.cast caps.counts.count_eq family)) fineRealized.identified)
      [attached.2.2.1.frameEdges] caps.counts.count (rowTriangles fineRealized caps) :=
  attached.2.2.2

end AttachmentPreparation

/-- Prepare the original ordinary incidence and its boundary once before closing the saved caps.

The retained original frame supplies the ordinary neighbor bank. Its same
side classification and boundary preparation remain beside the original
incidence and complete family preparation. The saved face counts and
attachment can then be decoded without repeating any assembly, boundary
classification, cancellation, cap, label or image preparation.
-/
def prepareAttachment
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) : AttachmentPreparation fineRealized caps :=
  let assembly := fineRealized.incidence
  let sidePreparation := fineRealized.prepareSides domains.val.frame
  let boundary := assembly.prepareBoundary sidePreparation.sides
  let attached := attach fineRealized caps assembly boundary
  ⟨assembly, sidePreparation, boundary, attached⟩

/-- Recover the exact residual frame of the same prepared cap attachment. -/
theorem prepareAttachment_boundary
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps saved fine fineRealized) :
    let attached := prepareAttachment fineRealized caps
    attached.family.attachment.indexed.triangulation.boundary =
      attached.boundary.frameEdges.map (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)) :=
  let assembly := fineRealized.incidence
  let sides := fineRealized.prepareSides domains.val.frame
  let boundary := assembly.prepareBoundary sides.sides
  attach_boundary fineRealized caps assembly boundary

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
