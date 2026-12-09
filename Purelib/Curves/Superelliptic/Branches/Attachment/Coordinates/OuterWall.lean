module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels.Shared
import Purelib.Curves.Superelliptic.Branches.Attachment.Coordinates.SourceEdges
public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Host
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges.Contact
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin.Product.Code

/-! # Opposite source sides of the same retained collar attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Product
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open ParameterPath.SpatialRefinement (FineWords)
open Collar.SeparatedBalancedPreparation

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

/-- Project the attached cap face's first side through its exact native face index. -/
private theorem project_outer_cap_face
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (capFamily : Fin caps.counts.count)
    (nativeFace : Fin (rowTriangles fineRealized caps capFamily).length) :
    let packedFace := Fin.cast (family.size_eq capFamily).symm nativeFace
    let capFace := FamilyPreparation.capIndex assembly.count caps.counts.count family capFamily packedFace
    (⟨capFace, 0, 1⟩ : SourceEdge family.attachment.triangles.length).project family.attachment.indexed.faces =
      ((rowIndexed fineRealized caps capFamily).faces nativeFace).edge 0 := by
  let packedFace := Fin.cast (family.size_eq capFamily).symm nativeFace
  have localRead : Fin.cast (family.size_eq capFamily) packedFace = nativeFace := Fin.ext rfl
  have attachedRead := (FamilyPreparation.cap_face assembly.count caps.counts.count family
    (rowIndexed fineRealized caps) capFamily packedFace).trans
      (congrArg (rowIndexed fineRealized caps capFamily).faces localRead)
  exact congrArg
    (fun triangle : Stokes.OrientedTriangle (fineRealized.vertices.count + caps.counts.total) =>
      triangle.edge 0) attachedRead

/-- The native cap edge reads its zero-to-one clocks at every source face. -/
private theorem outer_wall_clocks {count : Nat} (face : Fin count) (time : Fraction.Rational) :
    (⟨face, 0, 1⟩ : SourceEdge count).clocks time = (time, 0) :=
  rfl

set_option cleanup.letToHave false in
/-- The original attached cap outer side is opposite the attached ordinary source of its exact host.

The family encoder supplies both original face occurrences. The cap
uses corners zero and one, while the ordinary face retains its host's
ordered native corners and original bounded triangle position.
-/
theorem outer_wall_projection
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
    {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      selected remaining caps.counts.count (rowTriangles fineRealized caps)) :
  ∀ (capFamily : Fin caps.counts.count),
    let hole := Fin.cast caps.counts.count_eq capFamily
    let row := saved.2.2.get hole
    let G := row.geometry
    let polygon := G.polygon
    let collar := G.collar
    let cap := caps.get hole
    ∀ (index : Fin collar.count) (fan : Fin (cap.interior + 1)),
      let outer := cap.subdivisionTail
      let entry := BoundaryCurve.OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
        (cap.interior + 1) cap.stages.interior.property
        outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
      let spatial := outer.spatial
      let words := outer.words
      let fineWord := words.get (BoundaryCurve.row polygon entry.parent.index)
      let position := Fin.cast fineWord.hosts_count.symm
        (Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial))
      let boundary := saved.2.1.get hole
      let cell := (boundary.occurrence fineWord.source.position).face
      let host := fineWord.hosts.get position
      let nativeFace : Fin (rowTriangles fineRealized caps capFamily).length :=
        cap.annularIndex index fan.castSucc
      let packedFace := Fin.cast (family.size_eq capFamily).symm nativeFace
      let capFace := FamilyPreparation.capIndex assembly.count caps.counts.count family capFamily packedFace
      let source := Coordinates.sourceOfHost fine.2.val assembly cell host
      let ordinaryFace := FamilyPreparation.sourceIndex assembly.count caps.counts.count family source.source
      let capEdge : SourceEdge family.attachment.triangles.length := ⟨capFace, 0, 1⟩
      let ordinaryEdge : SourceEdge family.attachment.triangles.length := ⟨ordinaryFace, source.first, source.last⟩
      family.OppositeSources capEdge ordinaryEdge ∧
        ∀ time, capEdge.clocks time = (time, 0) := by
  intro capFamily hole row G polygon collar cap index fan _ entry spatial words
    fineWord position boundary cell host nativeFace packedFace capFace source ordinaryFace capEdge ordinaryEdge
  let faces := family.attachment.indexed.faces
  let slice := fun triangle : Stokes.OrientedTriangle (fineRealized.vertices.count + caps.counts.total) =>
    triangle.edge 0
  have capRead : capEdge.project faces = slice (cap.indexed.faces nativeFace) :=
    project_outer_cap_face fineRealized caps assembly family capFamily nativeFace
  have embedded : polygon.Embedded := by
    let property (separated : ParameterPath.Separation row.overlaps requested) : Prop :=
      ∀ candidate : ParameterPath.Polygon separated.path, candidate.Embedded
    have original : property G.separation := fun candidate => G.separation.embedded candidate
    exact (Eq.mp (congrArg property G.separation_eq) original) polygon
  let commonLabel := fineRealized.identified.cellMap cell
  let lift := fun vertex : Fin fineRealized.vertices.count => cap.labelLift (Fin.castAdd collar.count vertex)
  let embed : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  have shared (vertex : Fin fineRealized.vertices.count) : lift vertex = embed vertex :=
    cap.labelLift_shared vertex
  have sideRead : slice (cap.indexed.faces nativeFace) =
      ⟨lift (commonLabel host.edge.finish), lift (commonLabel host.edge.start)⟩ :=
    PreparedCapAt.fan_outer_side cap fine.2.property.1 embedded index fan
  have ordinaryRead : ordinaryEdge.project faces =
      ⟨embed (commonLabel host.edge.start), embed (commonLabel host.edge.finish)⟩ :=
    (project_source fineRealized caps assembly family source).trans
      (congrArg (VertexSewing.OrientedEdge.map embed)
        (Coordinates.sourceOfHost_project fine.2.val assembly cell host))
  have opposite : capEdge.project faces = (ordinaryEdge.project faces).reverse :=
    capRead.trans (sideRead.trans
      ((congrArg₂ Stokes.OrientedEdge.mk (shared (commonLabel host.edge.finish))
        (shared (commonLabel host.edge.start))).trans
          (congrArg Stokes.OrientedEdge.reverse ordinaryRead).symm))
  have clocks (time : Fraction.Rational) : capEdge.clocks time = (time, 0) :=
    outer_wall_clocks capFace time
  exact And.intro opposite clocks

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
