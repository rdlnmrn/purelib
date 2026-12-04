module

public import Purelib.Geometry.Space.Polytope.Preparation
public import Purelib.Geometry.Surfaces.Atlas.Coverage
public import Purelib.Geometry.Triangles.Radial
public import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Space.Face.Chart.Inverse
import Purelib.LinearAlgebra.Coordinates3.Vector.Displacement
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

/-!
# Located charts of the original polytope fan

Each original face uses the inverse of its retained spatial Gram form and
one square cell in radial triangle coordinates. Membership includes an exact
spatial image check. The original half-space boundary can thus be located
by finite rational operations, with shared edges resolved in face order.
-/

public section

namespace Purelib.Geometry.Space.Polytope

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces
open Purelib.Geometry.Triangles
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon

variable {vertexCount facetCount : Nat} {body : Description vertexCount facetCount}

namespace Description

/-- The actual ordered index word of the original generated fan triangles. -/
def faceWord (body : Description vertexCount facetCount) : List (Fin body.entries.length) :=
  List.ofFn id

/-- Every original bounded face is present in that same ordered word. -/
theorem mem_faceWord (body : Description vertexCount facetCount) (face : Fin body.entries.length) :
    face ∈ body.faceWord :=
  OfFn.Basic.mem_ofFn.mpr ⟨face, rfl⟩

/-- Apply the actual affine chart of the selected original spatial triangle. -/
def facePosition (body : Description vertexCount facetCount) (face : Fin body.entries.length)
    (point : Point Rational) : Vector3 Rational :=
  trianglePoint body.positions (body.entries[face.val]'face.isLt).2 point.x point.y

/-- The direct fan lookup gives the position in the same generated triangulation face. -/
theorem facePosition_triangle (body : Description vertexCount facetCount) (face : Fin body.entries.length)
    (point : Point Rational) :
    body.facePosition face point =
      trianglePoint body.positions (body.triangulation.faces face) point.x point.y :=
  congrArg (fun triangle => trianglePoint body.positions triangle point.x point.y)
    (body.triangulation_face face).symm

/-- The physical region of the selected original chart is its closed spatial triangle. -/
abbrev faceRegion (body : Description vertexCount facetCount) (face : Fin body.entries.length)
    (ambient : Vector3 Rational) : Prop :=
  TriangleContains body.positions (body.triangulation.faces face) ambient

/-- A located square parameter retains its original face and exact physical image. -/
abbrev FacePreimage (body : Description vertexCount facetCount) (face : Fin body.entries.length)
    (ambient : Vector3 Rational) :=
  Atlas.CellPreimage body.facePosition id (fun _ => Box.unit) (fun _ => Radial.map)
    body.faceWord face ambient

end Description

namespace Prepared

/-- Read the retained chart at the two actual edges of the supplied original triangle. -/
private def chartAt (saved : Prepared body) (face : Fin body.entries.length)
    (triangle : Stokes.OrientedTriangle vertexCount) (original : triangle = body.triangulation.faces face) :
    Face.Chart (Vector3.displacement (body.positions triangle.first) (body.positions triangle.second))
      (Vector3.displacement (body.positions triangle.first) (body.positions triangle.third)) := by
  cases original
  exact saved.charts.get face

/-- Recover coordinates at the supplied original triangle using its retained intrinsic metric. -/
private def coordinatesAt (saved : Prepared body) (face : Fin body.entries.length)
    (triangle : Stokes.OrientedTriangle vertexCount) (original : triangle = body.triangulation.faces face)
    (ambient : Vector3 Rational) : Point Rational :=
  (saved.chartAt face triangle original).inverseCoordinates
    (Vector3.displacement (body.positions triangle.first) ambient)

/-- Inverse coordinate readback uses the affine position of the same original triangle. -/
private theorem coordinatesAt_trianglePoint (saved : Prepared body) (face : Fin body.entries.length)
    (triangle : Stokes.OrientedTriangle vertexCount) (original : triangle = body.triangulation.faces face)
    (native : Point Rational) :
    saved.coordinatesAt face triangle original
      (trianglePoint body.positions triangle native.x native.y) = native := by
  let origin := body.positions triangle.first
  let displacement := Face.Chart.coordinates (Vector3.displacement origin (body.positions triangle.second))
    (Vector3.displacement origin (body.positions triangle.third)) native
  change (saved.chartAt face triangle original).inverseCoordinates
    (Vector3.displacement origin (Vector3.add origin displacement)) = native
  have addition : Vector3.displacement origin (Vector3.add origin displacement) = displacement := by
    apply Vector3.ext <;> unfold Vector3.displacement Vector3.add <;> ring1
  rewrite [addition]
  exact (saved.chartAt face triangle original).inverseCoordinates_coordinates native

/-- Read the chart coordinates of an actual spatial point using the saved positive Gram form. -/
def faceCoordinates (saved : Prepared body) (face : Fin body.entries.length)
    (ambient : Vector3 Rational) : Point Rational :=
  saved.coordinatesAt face (body.entries[face.val]'face.isLt).2 (body.triangulation_face face).symm ambient

/-- The retained spatial Gram inverse recovers the coordinates used by the original face chart. -/
theorem faceCoordinates_position (saved : Prepared body) (face : Fin body.entries.length)
    (native : Point Rational) :
    saved.faceCoordinates face (body.facePosition face native) = native :=
  saved.coordinatesAt_trianglePoint face _ _ native

/-- The exact native domain of each original affine spatial face chart. -/
@[expose] def faceDomain (native : Point Rational) : Prop :=
  0 ≤ native.x ∧ 0 ≤ native.y ∧ native.x + native.y ≤ 1

/-- Each original fan triangle is a chart with its actual affine position and saved Gram inverse.

The chart's source is the closed unit triangle. Its image uses the original
three spatial vertices, and both inverse laws concern the same chart.
-/
theorem faceChart (saved : Prepared body) (face : Fin body.entries.length) :
    Atlas.Chart (body.facePosition face) (saved.faceCoordinates face) faceDomain
      (body.faceRegion face) := by
  constructor
  · intro native inside
    exact ⟨native.x, native.y, inside.1, inside.2.1, inside.2.2, body.facePosition_triangle face native⟩
  · rintro ambient ⟨first, second, lowerFirst, lowerSecond, upper, original⟩
    have image := original.trans (body.facePosition_triangle face ⟨first, second⟩).symm
    rewrite [image, saved.faceCoordinates_position]
    exact ⟨lowerFirst, lowerSecond, upper⟩
  · intro native _
    exact saved.faceCoordinates_position face native
  · rintro ambient ⟨first, second, _lowerFirst, _lowerSecond, _upper, original⟩
    have image := original.trans (body.facePosition_triangle face ⟨first, second⟩).symm
    exact (congrArg (body.facePosition face)
      ((congrArg (saved.faceCoordinates face) image).trans
        (saved.faceCoordinates_position face ⟨first, second⟩))).trans image.symm

/-- The radial square cell computes a native preimage in the same retained face. -/
private def nativePreimage (body : Description vertexCount facetCount)
    (face : Fin body.entries.length) (native : Point Rational) (inside : faceDomain native) :
    Atlas.CellPreimage (fun _ point => point) id (fun _ => Box.unit) (fun _ => Radial.map)
      body.faceWord face native := by
  have covered := Radial.covers native ((Radial.contains_iff native).mpr inside)
  exact ⟨face, Radial.coordinates native, body.mem_faceWord face, rfl,
    ⟨covered.1, covered.2.1, covered.2.2.1, covered.2.2.2.1⟩,
    Radial.defined _, covered.2.2.2.2⟩

/-- Compute a bounded rational cell preimage in any specified original fan triangle. -/
def faceCoverage (saved : Prepared body) :
    Atlas.CellCoverage body.facePosition body.faceRegion id (fun _ => Box.unit)
      (fun _ => Radial.map) body.faceWord :=
  Atlas.Chart.cellCoverage saved.faceChart (nativePreimage body)

/-- A located square parameter gives the original point's metric chart coordinates.

Evaluate the radial map on the retained parameter to obtain the coordinate
input for the selected face's metric. The exact ambient image and the
face inverse law identify it with a separate inverse calculation.
-/
theorem facePreimage_coordinates (saved : Prepared body) {face : Fin body.entries.length}
    {ambient : Vector3 Rational} (located : body.FacePreimage face ambient) :
    Radial.map.eval located.2.val = saved.faceCoordinates face ambient :=
  (saved.faceCoordinates_position face _).symm.trans
    (congrArg (saved.faceCoordinates face) located.2.property.2.2.2.2)

/-- The whole closed square cell in every original face maps into its specified spatial triangle. -/
theorem faceImages (saved : Prepared body) :
    Atlas.CellImages body.facePosition body.faceRegion id (fun _ => Box.unit)
      (fun _ => Radial.map) body.faceWord :=
  Atlas.Chart.cellImages saved.faceChart (fun _ _ point inside =>
    ⟨Radial.defined point, (Radial.contains_iff _).mp
      (Radial.contains point inside.1 inside.2.1 inside.2.2.1 inside.2.2.2)⟩)

/-- Decide the three closed barycentric inequalities directly. -/
private instance faceDomainDecision (native : Point Rational) : Decidable (faceDomain native) := by
  unfold faceDomain
  infer_instance

/-- Try one original triangle using a single bank lookup and a single Gram inverse. -/
private def locateFace (saved : Prepared body) (ambient : Vector3 Rational) (face : Fin body.entries.length)
    (triangle : Stokes.OrientedTriangle vertexCount) (original : triangle = body.triangulation.faces face) :
    Option ((face : Fin body.entries.length) × body.FacePreimage face ambient) :=
  let origin := body.positions triangle.first
  let first := Vector3.displacement origin (body.positions triangle.second)
  let second := Vector3.displacement origin (body.positions triangle.third)
  let chart := saved.chartAt face triangle original
  let native := Face.Chart.inverseCoordinates (first := first) (second := second) chart
    (Vector3.displacement origin ambient)
  if inside : faceDomain native ∧ Vector3.add origin (Face.Chart.coordinates first second native) = ambient then
    let cell := nativePreimage body face native inside.1
    have sameImage : body.facePosition face native = ambient :=
      (body.facePosition_triangle face native).trans
        ((congrArg (fun source => trianglePoint body.positions source native.x native.y)
          original.symm).trans inside.2)
    some ⟨face, cell.1, cell.2.val, cell.2.property.1, cell.2.property.2.1,
      cell.2.property.2.2.1, cell.2.property.2.2.2.1,
      (congrArg (body.facePosition face) cell.2.property.2.2.2.2).trans sameImage⟩
  else none

/-- The original chart's domain and inverse laws make any actual containing triangle succeed. -/
private theorem locateFace_present (saved : Prepared body) (ambient : Vector3 Rational)
    (face : Fin body.entries.length) (triangle : Stokes.OrientedTriangle vertexCount)
    (original : triangle = body.triangulation.faces face) (inside : body.faceRegion face ambient) :
    (saved.locateFace ambient face triangle original).isSome := by
  obtain ⟨first, second, lowerFirst, lowerSecond, upper, image⟩ := inside
  let native := saved.coordinatesAt face triangle original ambient
  have sourceImage : ambient = trianglePoint body.positions triangle first second :=
    image.trans (congrArg (fun source => trianglePoint body.positions source first second) original.symm)
  have recovered : native = ⟨first, second⟩ :=
    (congrArg (saved.coordinatesAt face triangle original) sourceImage).trans
      (saved.coordinatesAt_trianglePoint face triangle original ⟨first, second⟩)
  have accepted : faceDomain native ∧ trianglePoint body.positions triangle native.x native.y = ambient :=
    recovered.symm ▸ ⟨⟨lowerFirst, lowerSecond, upper⟩, sourceImage.symm⟩
  unfold locateFace
  dsimp only
  exact congrArg Option.isSome (dite_eq_left accepted)

/-- A successful probe on a displayed source entry makes the same finite scan succeed. -/
private theorem findSome_present {Source Result : Type*} (probe : Source → Option Result)
    {entry : Source} {word : List Source} (member : entry ∈ word) (found : (probe entry).isSome) :
    (word.findSome? probe).isSome := by
  induction member with
  | head rest =>
      rewrite [List.findSome?_cons]
      cases result : probe entry with
      | none =>
          rewrite [result] at found
          exact Bool.noConfusion found
      | some value => rfl
  | tail first member remaining =>
      rewrite [List.findSome?_cons]
      cases result : probe first with
      | none => exact remaining
      | some value => rfl

/-- Locate a half-space boundary point in the first original fan triangle that contains it.

The exact coverage theorem supplies existence only. The scan computes the
rational inverse once per visited face and converts the first accepted
native coordinates to the radial square parameter of that original face.
-/
def locate (saved : Prepared body) (ambient : Vector3 Rational) (boundary : body.Boundary ambient) :
    (face : Fin body.entries.length) × body.FacePreimage face ambient := by
  let entries := body.entries
  let word := List.ofFn (fun face : Fin entries.length => face)
  let probe (face : Fin body.entries.length) :=
    saved.locateFace ambient face (entries[face.val]'face.isLt).2 (body.triangulation_face face).symm
  refine (word.findSome? probe).get ?_
  obtain ⟨face, contained⟩ := (saved.boundary_iff_triangle ambient).mp boundary
  exact findSome_present probe (body.mem_faceWord face) (saved.locateFace_present ambient face _ _ contained)

end Prepared

end Purelib.Geometry.Space.Polytope
