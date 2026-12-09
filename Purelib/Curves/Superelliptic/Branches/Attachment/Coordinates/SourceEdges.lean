module

import Purelib.Curves.Superelliptic.Branches.Attachment.Coordinates
public import Purelib.Curves.Superelliptic.Branches.Attachment.Coordinates.Query
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.SourceEdges
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.SourceEdges
import Purelib.Data.Fin.Family

/-! Signed queries of the same ordinary and cap faces retained by the attachment. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open SewnPrimitiveFaces (corner corner_map)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

public section

namespace LiftedMeshes.VertexPreparation.Collars.Caps

section

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
  {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
  (caps : Caps saved fine fineRealized) (coordinates : fine.2.val.Coordinates)
  (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
  (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
    selected remaining caps.counts.count (rowTriangles fineRealized caps))

/-- A retained attached face query at the two clocks of its original ordered source corners.

The saved position selects the actual ordinary leaf or the actual cap
face. Both branches retain the corresponding original point query.
-/
abbrev SourceQuery (source : SourceEdge family.attachment.triangles.length)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 2 :=
  FaceQuery fineRealized caps coordinates assembly family source.source
    (source.clocks time).1 (source.clocks time).2 (source.clocks_unit unit).1 (source.clocks_unit unit).2

/-- Query the saved attached face at the specified signed edge position.

The original family preparation decodes the face once and selects the
already prepared ordinary coordinates or the already prepared cap.
-/
def prepareSource (source : SourceEdge family.attachment.triangles.length)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    SourceQuery fineRealized caps coordinates assembly family source time unit :=
  let clock := source.clocks time
  let inside := source.clocks_unit unit
  prepareFace fineRealized caps coordinates assembly family source.source clock.1 clock.2 inside.1 inside.2

namespace SourceQuery

variable {source : SourceEdge family.attachment.triangles.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}

/-- Read the original ordinary query when the saved decoder selects an ordinary face.

Transport the saved point query through its retained position. The
bounded ordinary face changes only the face index; its two ordered
corners and clocks stay identical to the attached input.
-/
def ordinary (query : SourceQuery fineRealized caps coordinates assembly family source time unit)
    {index : Fin assembly.count} (decoded : query.1.val = .inl index) :
    Coordinates.SourceQuery fine.2.val coordinates assembly ⟨index, source.first, source.last⟩ time unit :=
  let retained := Eq.mp (congrArg (fun position =>
    QueryAt fineRealized caps coordinates assembly family position
      (source.clocks time).1 (source.clocks time).2 (source.clocks_unit unit).1 (source.clocks_unit unit).2)
    decoded) query.2
  retained.down

/-- Reading the ordinary query directly unwraps the transported decoded face query. -/
theorem ordinary_eq (query : SourceQuery fineRealized caps coordinates assembly family source time unit)
    {index : Fin assembly.count} (decoded : query.1.val = .inl index) :
    ordinary fineRealized caps coordinates assembly family query decoded =
      (Eq.mp (congrArg (fun position =>
        QueryAt fineRealized caps coordinates assembly family position
          (source.clocks time).1 (source.clocks time).2 (source.clocks_unit unit).1 (source.clocks_unit unit).2)
        decoded) query.2).down := by
  rfl

/-- A source query at an embedded ordinary index retains that exact original decoded index. -/
theorem decode_source (query : SourceQuery fineRealized caps coordinates assembly family source time unit)
    (index : Fin assembly.count)
    (embedded : source.source = FamilyPreparation.sourceIndex assembly.count caps.counts.count family index) :
    query.1.val = .inl index :=
  let reindex := congrArg (FamilyPreparation.decode assembly.count caps.counts.count family) embedded
  (query.1.property.trans reindex).trans
    (FamilyPreparation.decode_sourceIndex assembly.count caps.counts.count family index)

/-- Project the attached ordered edge through its actual decoded ordinary or cap face.

The ordinary edge uses the original common vertex injection. The cap
edge directly reads its original native indexed triangle, whose labels
already belong to the attached vertex bank.
-/
theorem project (query : SourceQuery fineRealized caps coordinates assembly family source time unit) :
    source.project family.attachment.indexed.faces =
      Sum.elim
        (fun index : Fin assembly.count =>
          VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
            ((⟨index, source.first, source.last⟩ : SourceEdge assembly.count).project assembly.triangulation.faces))
        (fun position : Fin.Family.Coordinate caps.counts.count family.sizes =>
          (⟨Fin.cast (family.size_eq position.1) position.2, source.first, source.last⟩ :
            SourceEdge (rowTriangles fineRealized caps position.1).length).project
              (rowIndexed fineRealized caps position.1).faces) query.1.val := by
  have reading := face_query_eq fineRealized caps coordinates assembly family source.source
    (source.clocks time).1 (source.clocks time).2 (source.clocks_unit unit).1 (source.clocks_unit unit).2 query
  refine (congrArg (fun triangle =>
    (⟨corner triangle source.first, corner triangle source.last⟩ :
      Stokes.OrientedEdge (fineRealized.vertices.count + caps.counts.total))) reading).trans ?_
  cases query.1.val with
  | inl index =>
    exact congrArg₂ Stokes.OrientedEdge.mk
      (corner_map (Fin.castAdd caps.counts.total) (assembly.triangulation.faces index) source.first)
      (corner_map (Fin.castAdd caps.counts.total) (assembly.triangulation.faces index) source.last)
  | inr position => rfl

end SourceQuery

end

/-- Project an embedded ordinary source directly through the original common vertex injection. -/
theorem project_source
    {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
    {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {selected remaining : List (List (Stokes.OrientedEdge fineRealized.vertices.count))}
    (caps : Caps saved fine fineRealized)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence fineRealized.meshes)
    (family : FamilyPreparation assembly.triangulation (Fin.castAdd caps.counts.total)
      selected remaining caps.counts.count (rowTriangles fineRealized caps))
    (edge : SourceEdge assembly.count) :
    let embed : Fin assembly.count → Fin family.attachment.triangles.length :=
      FamilyPreparation.sourceIndex assembly.count caps.counts.count family
    let vertex : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
      Fin.castAdd caps.counts.total
    (⟨embed edge.source, edge.first, edge.last⟩ :
      SourceEdge family.attachment.triangles.length).project family.attachment.indexed.faces =
    VertexSewing.OrientedEdge.map vertex (edge.project assembly.triangulation.faces) :=
  family.attachSource_project (rowIndexed fineRealized caps) edge

end LiftedMeshes.VertexPreparation.Collars.Caps

end

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
