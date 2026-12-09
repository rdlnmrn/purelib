module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges.Side
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.RootIsolation.Power.MeshCoords.Sides
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
-- The same native exterior sign proof applies to the saved hole occurrence.
import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.SourceContacts.Native
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Opposite dual incidences at a saved branch-hole attachment -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.List
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh.DualWalks
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- Cross an actual saved hole occurrence at the supplied original incoming sheet.

The same complete inward word supplies the reversed side in the actual
retained cap boundary. The returned face belongs to that same mapped cap
row, and both bounded positions are embedded into the original attachment.
-/
public theorem holeDualStep (attached : AttachmentPreparation fineRealized caps)
    (coordinates : fine.2.val.Coordinates) (capFamily : Fin caps.counts.count)
    (position : Fin (caps.boundaries.get (Fin.cast caps.counts.count_eq capFamily)).keys.length)
    (location :
      let occurrence := (caps.boundaries.get (Fin.cast caps.counts.count_eq capFamily)).occurrence position
      Mesh.Coordinates.EntryLocation (coordinates.get occurrence.face) occurrence.entry.1)
    (sheet : Fin sheets) :
    let family := attached.family
    let occurrence := (caps.boundaries.get (Fin.cast caps.counts.count_eq capFamily)).occurrence position
    let ordinary := Coordinates.sourceOfSide coordinates attached.assembly occurrence.face
      location occurrence.entry.2 sheet
    let source := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family ordinary.source
    ∃ native : Fin (rowTriangles fineRealized caps capFamily).length,
      let index := FamilyPreparation.capIndex attached.assembly.count caps.counts.count family capFamily
        (Fin.cast (family.size_eq capFamily).symm native)
      Nonempty (DualWalk family.attachment.indexed.triangulation.faces source index) := by
  let family := attached.family
  let target := family.attachment.indexed.triangulation
  let indexed := rowIndexed fineRealized caps capFamily
  let hole := Fin.cast caps.counts.count_eq capFamily
  let boundary := caps.boundaries.get hole
  let occurrence := boundary.occurrence position
  let ordinary := Coordinates.sourceOfSide coordinates attached.assembly occurrence.face
    location occurrence.entry.2 sheet
  let source := FamilyPreparation.sourceIndex attached.assembly.count caps.counts.count family ordinary.source
  let row := saved.2.2.get hole
  let embed : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  let indexedEdge := fineRealized.identified.occurrenceEdge occurrence sheet
  let edge := VertexSewing.OrientedEdge.map embed indexedEdge
  have nativeProjected : ordinary.project attached.assembly.triangulation.faces = indexedEdge :=
    Coordinates.sourceOfSide_project coordinates attached.assembly occurrence.face location occurrence.entry.2 sheet
  have nativeRead := Coordinates.sourceOfSide_native coordinates attached.assembly occurrence.face location
    occurrence.entry.2 sheet (ContactAt.occurrence_forward coordinates occurrence)
  have nativeMember : indexedEdge ∈ (attached.assembly.triangulation.faces ordinary.source).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr
      ⟨(Mesh.Coordinates.sideCorners location.2.val false).1, nativeRead.symm.trans nativeProjected⟩
  have sourceRead : target.faces source =
      VertexSewing.OrientedTriangle.map embed (attached.assembly.triangulation.faces ordinary.source) :=
    (family.attachment.indexed.triangulation_faces source).trans
      (FamilyPreparation.source_face attached.assembly.count caps.counts.count family
        (rowIndexed fineRealized caps) ordinary.source)
  have sourceBoundary := (congrArg Stokes.OrientedTriangle.boundary sourceRead).trans
    (VertexSewing.OrientedTriangle.boundary_map embed (attached.assembly.triangulation.faces ordinary.source))
  have ordinaryMember : edge ∈ (target.faces source).boundary :=
    Eq.mpr (congrArg (fun edges => edge ∈ edges) sourceBoundary) (Map.mem_map_of_mem nativeMember)
  have member : indexedEdge ∈ boundary.indexedEdges fineRealized.identified :=
    (boundary.mem_indexedEdges fineRealized.identified indexedEdge).mpr ⟨position, sheet, rfl⟩
  have ordering := PreparedCapAt.boundary_reordering
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) (caps.get hole) boundary
  have capMember : edge.reverse ∈ indexed.triangulation.boundary :=
    (SewingProjection.EdgeReordering.mem_iff ordering edge.reverse).mpr
      (Map.mem_map_of_mem ((Reverse.mem_reverse _).mpr (Map.mem_map_of_mem member)))
  obtain ⟨native, side, sideRead⟩ := indexed.triangulation.boundary_edge_occurs edge.reverse capMember
  let packed := Fin.cast (family.size_eq capFamily).symm native
  let index := FamilyPreparation.capIndex attached.assembly.count caps.counts.count family capFamily packed
  have localRead : Fin.cast (family.size_eq capFamily) packed = native := Fin.ext rfl
  have capRead : target.faces index = indexed.triangulation.faces native :=
    (family.attachment.indexed.triangulation_faces index).trans
      ((FamilyPreparation.cap_face attached.assembly.count caps.counts.count family
        (rowIndexed fineRealized caps) capFamily packed).trans
        ((congrArg indexed.faces localRead).trans (indexed.triangulation_faces native).symm))
  have oppositeMember : edge.reverse ∈ (target.faces index).boundary :=
    (Stokes.OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side,
      (congrArg (fun face => face.edge side) capRead).trans sideRead⟩
  exact ⟨native, ⟨DualWalk.cons edge ordinaryMember oppositeMember (DualWalk.nil index)⟩⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
