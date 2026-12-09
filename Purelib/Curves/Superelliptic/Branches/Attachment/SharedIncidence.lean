module

public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.VertexIncidence.Ambient
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Box.Basic

/-! # Source face incidence of shared vertices in the retained cap attachment -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (PreparedCapAt)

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

/-- The directed start of the same side is carried by vertex inclusion. -/
private theorem mapped_start {first last : Nat} (vertex : Fin first → Fin last)
    (triangle : Stokes.OrientedTriangle first) (side : Fin 3) :
    ((VertexSewing.OrientedTriangle.map vertex triangle).edge side).start = vertex (triangle.edge side).start := by
  unfold Stokes.OrientedTriangle.edge VertexSewing.OrientedTriangle.map
  split
  · rfl
  · split <;> rfl

/-- The finish of any directed triangle side starts a side of that same face. -/
private theorem finish_starts_side {width : Nat} (triangle : Stokes.OrientedTriangle width) (side : Fin 3) :
    ∃ next : Fin 3, (triangle.edge next).start = (triangle.edge side).finish := by
  let read := fun position : Fin 3 => (triangle.edge position).finish
  by_cases first : side.val = 0
  · have position : side = (0 : Fin 3) := Fin.ext first
    exact ⟨1, (congrArg read position).symm⟩
  · by_cases second : side.val = 1
    · have position : side = (1 : Fin 3) := Fin.ext second
      exact ⟨2, (congrArg read position).symm⟩
    · have bound := side.isLt
      have position : side = (2 : Fin 3) := Fin.ext (by omega0)
      exact ⟨0, (congrArg read position).symm⟩

/-- An original shared vertex seen in an actual attached face already starts an original source face side.

The original face decoder retains the same source face or cap row and
local face. In a cap row, the shared label belongs to the original fine
hole boundary, whose exact boundary partition puts it on an original
source face.
-/
theorem shared_attachment_corner_in_source (attached : AttachmentPreparation fineRealized caps)
    (face : Fin attached.family.attachment.triangles.length) (side : Fin 3)
    (ambient : Fin fineRealized.vertices.count)
    (same : ((attached.family.attachment.indexed.triangulation.faces face).edge side).start =
      Fin.castAdd caps.counts.total ambient) :
    ∃ hostFace : Fin attached.assembly.count, ∃ hostSide : Fin 3,
      ((attached.assembly.triangulation.faces hostFace).edge hostSide).start = ambient := by
  let assembly := attached.assembly
  let boundary := attached.boundary
  let family := attached.family
  let capped := family.attachment.indexed
  have read := (capped.triangulation_faces face).trans
    (FamilyPreparation.face_decode assembly.count caps.counts.count family (rowIndexed fineRealized caps) face)
  cases ownerRead : FamilyPreparation.decode assembly.count caps.counts.count family face with
  | inl hostFace =>
    rw [ownerRead] at read
    let sourceFace := assembly.triangulation.faces hostFace
    have point := congrArg (fun triangle => (triangle.edge side).start) read
    have included := (mapped_start (Fin.castAdd caps.counts.total) sourceFace side).symm.trans
      (point.symm.trans same)
    exact ⟨hostFace, side, Fin.ext (congrArg
      (fun value : Fin (fineRealized.vertices.count + caps.counts.total) => value.val) included)⟩
  | inr coordinate =>
    rw [ownerRead] at read
    let hole := Fin.cast caps.counts.count_eq coordinate.1
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let capFace := Fin.cast (family.size_eq coordinate.1) coordinate.2
    let indexed := rowIndexed fineRealized caps coordinate.1
    have readInCap := (indexed.triangulation_faces capFace).trans read.symm
    have point := congrArg (fun triangle => (triangle.edge side).start) readInCap
    let fineBoundary := caps.boundaries.get hole
    obtain ⟨edge, member, endpoint⟩ :=
      PreparedCapAt.shared_face_corner_on_holeBoundary (path := geometry.retainedPath)
        (polygon := geometry.polygon) (collar := geometry.collar)
        cap fineBoundary capFace side ambient (point.trans same)
    let holes := fun index : Fin prepared.faces.holes.length =>
      (caps.boundaries.get index).indexedEdges fineRealized.identified
    have holeKnown : holes hole ∈ List.ofFn holes := List.OfFn.Basic.mem_ofFn.mpr ⟨hole, rfl⟩
    have holeMember : edge ∈ caps.boundaries.indexedEdges fineRealized.identified :=
      Purelib.Data.List.mem_flatten_of_mem holeKnown member
    have onHost : edge ∈ assembly.triangulation.boundary :=
      (Stokes.EdgeReordering.mem_iff (boundary.boundary_reordering caps.boundaries) edge).mpr
        (List.Membership.mem_append.mpr (Or.inl holeMember))
    obtain ⟨hostFace, hostSide, originalSide⟩ := assembly.triangulation.boundary_edge_occurs edge onHost
    cases endpoint with
    | inl starts => exact ⟨hostFace, hostSide, (congrArg Stokes.OrientedEdge.start originalSide).trans starts⟩
    | inr finishes =>
      obtain ⟨next, nextRead⟩ := finish_starts_side (assembly.triangulation.faces hostFace) hostSide
      exact ⟨hostFace, next, nextRead.trans ((congrArg Stokes.OrientedEdge.finish originalSide).trans finishes)⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
