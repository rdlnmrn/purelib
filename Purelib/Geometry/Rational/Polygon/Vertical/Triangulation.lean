module

public import Purelib.Geometry.Rational.Polygon.Vertical.Band
public import Purelib.Geometry.Triangles.Containment.Decision
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Data.Fin.Check
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Geometry.Triangles.Crossing.Side
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Topology.Surface.Triangulation.Link.Preparation
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Affine triangles generated from occupied polygon chambers -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Deduplicate
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.Crossing
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Surface.Triangulation

variable {loops : List (List (Point Rational))}

/-- The shared endpoint cuts along the actual vertical side of a polygon chamber. -/
def Prepared.eventPoints (saved : Prepared loops) : List Canonical :=
  (saved.chambers.flatMap fun chamber => chamber.2.bands.flatMap Band.corners) ++
    (saved.edges.flatMap fun edge => [⟨edge.start.x, edge.start.y⟩, ⟨edge.finish.x, edge.finish.y⟩])

/-- The finite original triangle bank, in chamber, occupied band and boundary segment order. -/
def Prepared.triangles (saved : Prepared loops) (events : List Canonical) : List CoordinateTriangle :=
  saved.chambers.flatMap fun chamber => chamber.2.bands.flatMap (Band.triangles events)

/-- Union of the actual generated affine triangles is exactly the closed union of the occupied bands.

Both directions follow the original chamber, band and face list memberships
without replacing the geometry or the retained face vertices.
-/
theorem Prepared.triangles_cover (saved : Prepared loops) (events : List Canonical) (point : Point Rational) :
    saved.Contains point ↔ ∃ face ∈ saved.triangles events, faceContains face point := by
  constructor
  · rintro ⟨chamber, chamberMem, band, bandMem, member⟩
    obtain ⟨face, faceMem, inside⟩ := band.triangles_cover events point member
    exact ⟨face, Flatten.mem_flatMap.mpr ⟨chamber, chamberMem,
      Flatten.mem_flatMap.mpr ⟨band, bandMem, faceMem⟩⟩, inside⟩
  · rintro ⟨face, faceMem, member⟩
    obtain ⟨chamber, chamberMem, faceMem⟩ := Flatten.mem_flatMap.mp faceMem
    obtain ⟨band, bandMem, faceMem⟩ := Flatten.mem_flatMap.mp faceMem
    exact ⟨chamber, chamberMem, band, bandMem, band.triangles_inside events face faceMem point member⟩

/-- Deduplicating vertex coordinates keeps the original face corners in common exact lookup indices. -/
private def commonMesh (triangles : List CoordinateTriangle) :
    {mesh : CoordinateTriangulation triangles // mesh.vertices.Nodup} :=
  let vertices := deduplicateCandidates (CoordinateTriangulation.triangleVertices triangles)
  let members (index : Fin triangles.length) := by
    have corners := CoordinateTriangulation.triangleVertices_mem (List.getElem_mem index.isLt)
    exact ⟨(mem_deduplicateCandidates _ _).mpr corners.1,
      (mem_deduplicateCandidates _ _).mpr corners.2.1,
      (mem_deduplicateCandidates _ _).mpr corners.2.2⟩
  let faces := CoordinateTriangulation.indexedFacesOfVertices triangles vertices members
  let read := CoordinateTriangulation.indexedFacesOfVertices_coordinates triangles vertices members
  let first := fun index => (read index).1
  let second := fun index => (read index).2.1
  let third := fun index => (read index).2.2
  let mesh := CoordinateTriangulation.ofFaces triangles vertices faces first second third
  have retained := (CoordinateTriangulation.ofFaces_caches triangles vertices faces first second third).1
  ⟨mesh, retained.symm ▸ deduplicateCandidates_nodup (CoordinateTriangulation.triangleVertices triangles)⟩

/-- A coordinate triangle's oriented double area, evaluated at its exact original corners. -/
@[expose] def signedArea (triangle : CoordinateTriangle) : Rational :=
  side ⟨triangle.third.re, triangle.third.im⟩ ⟨triangle.first.re, triangle.first.im⟩
    ⟨triangle.second.re, triangle.second.im⟩

/-- The signed double area is the signed projection of the opposite vertex on the original first edge. -/
theorem signedArea_eq (triangle : CoordinateTriangle) :
    signedArea triangle =
      side (Chain.point triangle.third) (Chain.point triangle.first) (Chain.point triangle.second) := (rfl)

/-- Nonzero signed area gives distinct corners in the original coordinate triangulation. -/
private theorem distinctFaces {triangles : List CoordinateTriangle} (mesh : CoordinateTriangulation triangles)
    (positive : ∀ index : Fin triangles.length, 0 < signedArea (triangles[index.val]'index.isLt)) :
    Corner.DistinctFaces mesh.triangulation := by
  intro index
  have reads := mesh.face_coordinates index
  let face := triangles[index.val]'index.isLt
  have area := positive index
  change 0 < signedArea face at area
  have different (coordinateZero : signedArea face = 0) : False := (lt_irrefl _ (area.trans_eq coordinateZero))
  refine ⟨?_, ?_, ?_⟩
  · intro same
    have points := reads.1.symm.trans ((congrArg mesh.coordinate same).trans reads.2.1)
    change face.first = face.second at points
    apply different
    unfold signedArea
    rewrite [points]
    unfold side Point.Vector.displacement Point.Determinant.positionDeterminant
    ring1
  · intro same
    have points := reads.2.1.symm.trans ((congrArg mesh.coordinate same).trans reads.2.2)
    change face.second = face.third at points
    apply different
    unfold signedArea
    rewrite [points]
    unfold side Point.Vector.displacement Point.Determinant.positionDeterminant
    ring1
  · intro same
    have points := reads.2.2.symm.trans ((congrArg mesh.coordinate same).trans reads.1)
    change face.third = face.first at points
    apply different
    unfold signedArea
    rewrite [points]
    unfold side Point.Vector.displacement Point.Determinant.positionDeterminant
    ring1

set_option genInjectivity false in
/-- The original triangle candidate retains its common seam cuts, face cache and finite mesh.

Positive orientation is checked on exactly the generated faces. Incidence
cancellation and vertex-link preparation consume that same retained mesh.
-/
structure Triangles (saved : Prepared loops) where
  /-- The shared exact event points used by every incident chamber. -/
  events : List Canonical
  /-- The event set was generated from the original sweep and source occurrences. -/
  events_eq : events = saved.eventPoints
  /-- The generated coordinate faces in original chamber and band order. -/
  faces : List CoordinateTriangle
  /-- Every face is generated from the actual retained source and event inventory. -/
  faces_eq : faces = saved.triangles events
  /-- The compact indexed coordinate realization of the same original faces. -/
  mesh : CoordinateTriangulation faces
  /-- The realization retains a unique label for each original coordinate. -/
  unique : mesh.vertices.Nodup

constructive_injectivity Triangles

/-- Generate the same original chamber triangles and their compact shared-vertex mesh. -/
def Prepared.triangulate (saved : Prepared loops) : Triangles saved :=
  let events := saved.eventPoints
  let faces := saved.triangles events
  let mesh := commonMesh faces
  ⟨events, rfl, faces, rfl, mesh.val, mesh.property⟩

/-- The affine charts from the actual candidate cover precisely the original checked region. -/
theorem Triangles.covers {saved : Prepared loops} (triangles : Triangles saved) (point : Point Rational) :
    saved.Contains point ↔ ∃ face ∈ triangles.faces, faceContains face point := by
  rewrite [triangles.faces_eq]
  exact saved.triangles_cover triangles.events point

/-- A successful face query keeps its original face index and its original exact barycentric coordinates. -/
abbrev LocationWeights (faces : List CoordinateTriangle) (index : Fin faces.length) (point : Point Rational) :=
  let face := faces[index.val]'index.isLt
  LiesOnTriangle.Weights point (Chain.point face.first) (Chain.point face.second) (Chain.point face.third)

set_option genInjectivity false in
/-- An exact face query retains its indexed barycentric hit or excludes every original face. -/
inductive Location (faces : List CoordinateTriangle) (point : Point Rational) where
  /-- The first original face containing the query and its barycentric weights. -/
  | hit (index : Fin faces.length) (weights : LocationWeights faces index point)
  /-- The original face inventory contains no triangle with this query point. -/
  | outside (excluded : ∀ face ∈ faces, ¬ faceContains face point)

constructive_injectivity Location

/-- Scan actual coordinate triangles once, retaining exact barycentric weights in the first accepting face. -/
private def locateFace (point : Point Rational) : (faces : List CoordinateTriangle) → Location faces point
  | [] => .outside (fun _ impossible => nomatch impossible)
  | face :: rest =>
      match LiesOnTriangle.decideMembership point (Chain.point face.first) (Chain.point face.second)
          (Chain.point face.third) with
      | .inside weights => .hit 0 weights
      | .outside noHead =>
          match locateFace point rest with
          | .hit index weights => .hit index.succ weights
          | .outside noTail =>
              .outside (fun selected member =>
                match Membership.mem_cons.mp member with
                | .inl equal => equal ▸ noHead
                | .inr retained => noTail selected retained)

/-- Query the exact original generated faces, including their shared edges and pinched endpoints. -/
def Triangles.locate {saved : Prepared loops} (triangles : Triangles saved) (point : Point Rational) :
    Location triangles.faces point := locateFace point triangles.faces

/-- A returned coordinate witness places the query in the original checked chamber region. -/
theorem Triangles.inside {saved : Prepared loops} (triangles : Triangles saved)
    {point : Point Rational} (face : Fin triangles.faces.length)
    (weights : LocationWeights triangles.faces face point) : saved.Contains point :=
  (triangles.covers point).mpr ⟨triangles.faces[face.val]'face.isLt, List.getElem_mem face.isLt, weights.contains⟩

/-- A query with no original containing face is outside the original polygon chamber region. -/
theorem Triangles.outside {saved : Prepared loops} (triangles : Triangles saved) {point : Point Rational}
    (excluded : ∀ face ∈ triangles.faces, ¬ faceContains face point) : ¬ saved.Contains point := by
  intro member
  obtain ⟨face, retained, contains⟩ := (triangles.covers point).mp member
  exact excluded face retained contains

/-- Positive orientation of the retained finite face bank. -/
@[expose] def Triangles.Positive {saved : Prepared loops} (triangles : Triangles saved)
    (face : Fin triangles.faces.length) : Prop :=
  0 < signedArea (triangles.faces[face.val]'face.isLt)

/-- Decide the exact orientation of one original generated face. -/
instance {saved : Prepared loops} (triangles : Triangles saved) (face : Fin triangles.faces.length) :
    Decidable (triangles.Positive face) := by
  unfold Triangles.Positive
  infer_instance

set_option genInjectivity false in
/-- The oriented faces retain their original accepted gluing and checked manifold links. -/
structure Triangles.Surface {saved : Prepared loops} (triangles : Triangles saved) where
  /-- All original generated faces have positive oriented area. -/
  positive : ∀ face, triangles.Positive face
  /-- The original gluing supplied by the mesh's own edge cancellation. -/
  gluing : Gluing triangles.mesh.triangulation
  /-- The original link order cache on that same mesh. -/
  orders : Purelib.Data.Vector (LinkOrder triangles.mesh.triangulation) triangles.mesh.vertices.length
  /-- The original checked incidence and vertex links. -/
  manifold : Manifold gluing orders
  /-- The actual directed boundaries are read from those same original links. -/
  boundary : BoundaryComponents manifold

constructive_injectivity Triangles.Surface

set_option genInjectivity false in
/-- The original candidate with its positive planar manifold or its checked finite stopping reason. -/
inductive Triangles.Preparation {saved : Prepared loops} (triangles : Triangles saved) where
  /-- The actual original oriented triangulation passed both checks. -/
  | ready (surface : triangles.Surface)
  /-- This original face fails the orientation check. -/
  | orientation (face : Fin triangles.faces.length) (violation : ¬ triangles.Positive face)
  /-- The derived original link or incidence checker rejected this triangulation. -/
  | topology {gluing : Gluing triangles.mesh.triangulation} {orders}
      (attempt : Purelib.Topology.Surface.Triangulation.Manifold.Preparation gluing orders)
      (violation : ¬ attempt.Accepted)

constructive_injectivity Triangles.Preparation

/-- Check the original oriented triangles and derive the exhaustive link orders on the exact compact mesh. -/
def Triangles.prepare {saved : Prepared loops} (triangles : Triangles saved) : triangles.Preparation :=
  match Purelib.Data.Fin.Check.check triangles.Positive with
  | .invalid face violation => .orientation face violation
  | .valid positive =>
      let incidence := Gluing.ofTriangulation triangles.mesh.triangulation (distinctFaces triangles.mesh positive)
      let orders := Purelib.Data.Vector.Basic.vectorOfFn incidence.property.linkOrder
      match Manifold.prepareLinks incidence.property orders with
      | .surface manifold =>
          .ready ⟨positive, _, _, manifold, BoundaryComponents.ofManifold manifold⟩
      | .incidence attempt violation =>
          .topology (orders := orders) (.incidence attempt violation) (fun impossible => impossible)
      | .link checked vertex attempt violation =>
          .topology (.link checked vertex attempt violation) (fun impossible => impossible)

end Purelib.Geometry.Rational.Polygon.Vertical

end
