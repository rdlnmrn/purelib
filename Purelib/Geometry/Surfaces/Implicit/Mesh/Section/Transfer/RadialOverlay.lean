module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlapBoundary
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialSewnOverlap
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.BoundaryKnots.Triangulation
import Purelib.Data.Fin.Check

/-! # Closed common triangulations from the original centered overlap polygons -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (ZeroTriangle)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {polygons : List (OverlapBoundary.Polygon first last center)}

/-- The actual original polygon and the cyclic corner that supplied a physical boundary point. -/
public abbrev Occurrence (polygons : List (OverlapBoundary.Polygon first last center)) :=
  (index : Fin polygons.length) × Fin (polygons.get index).corners.length

/-- Retain the original polygon and original corner indices as each physical point is read. -/
public def boundary (polygons : List (OverlapBoundary.Polygon first last center)) (index : Fin polygons.length) :
    List (BoundaryKnots.Corner (Occurrence polygons)) :=
  List.ofFn fun corner => ⟨⟨index, corner⟩, (polygons.get index).corners.get corner⟩

/-- Gather the actual supplied physical corners, including those at segment and point contacts. -/
public def sharedCorners (polygons : List (OverlapBoundary.Polygon first last center)) :
    List (BoundaryKnots.Corner (Occurrence polygons)) :=
  (List.ofFn (boundary polygons)).flatten

/-- The actual shared knots checked on every original polygon contour. -/
public abbrev Refinements (polygons : List (OverlapBoundary.Polygon first last center))
    (bank : List (BoundaryKnots.Corner (Occurrence polygons))) :=
  DependentVector fun index => BoundaryKnots.Outcome bank (boundary polygons index)

/-- Refine all original directed boundaries against the same retained physical corner bank. -/
public def refine (polygons : List (OverlapBoundary.Polygon first last center))
    (bank : List (BoundaryKnots.Corner (Occurrence polygons))) : Refinements polygons bank :=
  DependentVector.ofFn fun index => BoundaryKnots.refine bank (boundary polygons index)

/-- A short contour is an exact point or segment proposal and contributes no faces. -/
public def usable {Payload : Type} {bank boundary : List (BoundaryKnots.Corner Payload)} :
    BoundaryKnots.Outcome bank boundary → Bool
  | .short _ => true
  | .stationary _ _ => false
  | .refined _ => true

/-- Check that every original overlap contour is either lower-dimensional or has checked directed sides. -/
public def verify {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    (saved : Refinements polygons bank) : Check (fun index => usable (saved.get index) = true) :=
  Check.check (fun index => usable (saved.get index) = true)

set_option genInjectivity false in
/-- One overlap triangle with the actual original refined contour and its retained triangulation. -/
public structure OverlapTriangle (polygons : List (OverlapBoundary.Polygon first last center))
    (bank : List (BoundaryKnots.Corner (Occurrence polygons))) where
  /-- The original paired polygon occurrence that supplies this face. -/
  polygon : Fin polygons.length
  /-- The checked physical boundary of the same paired polygon. -/
  contour : BoundaryKnots.Contour bank (boundary polygons polygon)
  /-- The actual compact or center-triangle in its original retained contour. -/
  triangle : contour.MeshTriangle

/-- Materialize the triangle faces using the actual directed knot intervals on each retained contour. -/
public def triangles {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    (saved : Refinements polygons bank) : List (OverlapTriangle polygons bank) :=
  (List.ofFn fun polygon =>
    match saved.get polygon with
    | .short _ => []
    | .stationary _ _ => []
    | .refined contour =>
      contour.triangulate.triangles.map fun triangle => ⟨polygon, contour, triangle⟩).flatten

/-- Read one proposed triangle in its actual cyclic order. -/
@[expose] public def OverlapTriangle.points {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    (face : OverlapTriangle polygons bank) : Fin 3 → Vector3 Rational :=
  face.triangle.points

/-- The centered inspection of one triangle in an already selected original cone. -/
public abbrev Projection {input : SectionInput box} {mesh : Prepared input equation}
    (face : OverlapBoundary.Face mesh center) (points : Fin 3 → Vector3 Rational) :=
  Except (TargetCone.CenterRefusal face.cone)
    ((cell : TargetCone.Cell face.cone) × TargetCone.TriangleInspection face.cone cell points)

/-- Inspect through the same cached original affine preparation, preserving every typed refusal. -/
public def inspectProjection {input : SectionInput box} {mesh : Prepared input equation}
    (face : OverlapBoundary.Face mesh center) (points : Fin 3 → Vector3 Rational) : Projection face points :=
  match face.prepared with
  | .error failure => .error failure
  | .ok cell => .ok ⟨cell, face.cone.inspectTriangle cell points⟩

/-- Read only an accepted original zero triangle from the selected cell inspection. -/
public def Projection.image {input : SectionInput box} {mesh : Prepared input equation}
    {face : OverlapBoundary.Face mesh center} {points : Fin 3 → Vector3 Rational} :
    Projection face points → Option (ZeroTriangle mesh.sections mesh.proper)
  | .error _ => none
  | .ok ⟨_, .outside ..⟩ => none
  | .ok ⟨_, .ray _⟩ => none
  | .ok ⟨_, .projected accepted⟩ => some accepted.targetImage

set_option genInjectivity false in
/-- The actual projections of one elementary triangle into the paired original faces. -/
public structure Reading {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    (face : OverlapTriangle polygons bank) where
  /-- The attempted projection of the original ordered corners into the first mesh. -/
  before : Projection (polygons.get face.polygon).before face.points
  /-- The attempted projection of those exact same corners into the second mesh. -/
  after : Projection (polygons.get face.polygon).after face.points
  /-- The two admitted images cached from these actual original inspections. -/
  images : Option (SewnOverlap.Pair first last)
  /-- The cache consumes the exact two retained inspection outcomes. -/
  images_eq : images = before.image.bind (fun left => after.image.map (fun right => (left, right)))

/-- Project the actual triangle into its selected original pair and cache the admitted images. -/
public def read {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    (face : OverlapTriangle polygons bank) : Reading face :=
  let polygon := polygons.get face.polygon
  let before := inspectProjection polygon.before face.points
  let after := inspectProjection polygon.after face.points
  ⟨before, after, before.image.bind (fun left => after.image.map (fun right => (left, right))), rfl⟩

/-- A successful placement reads the exact retained original cell and ray projection. -/
public abbrev Projection.Placed {input : SectionInput box} {mesh : Prepared input equation}
    (target : OverlapBoundary.Face mesh center) (points : Fin 3 → Vector3 Rational) :=
  (cached : TargetCone.Cell target.cone) × TargetCone.Projected target.cone cached points

/-- Discard only the refusal branch of the original projection. -/
private def Projection.placed? {input : SectionInput box} {mesh : Prepared input equation}
    {target : OverlapBoundary.Face mesh center} {points : Fin 3 → Vector3 Rational} :
    Projection target points → Option (Projection.Placed target points)
  | .ok ⟨cached, .projected saved⟩ => some ⟨cached, saved⟩
  | _ => none

/-- Reading the retained placements gives exactly the image already admitted by the overlay. -/
private theorem Projection.image_eq_map_placed {input : SectionInput box} {mesh : Prepared input equation}
    {target : OverlapBoundary.Face mesh center} {points : Fin 3 → Vector3 Rational}
    (attempt : Projection target points) : attempt.image = attempt.placed?.map (fun p => p.2.targetImage) := by
  cases attempt with
  | error _ => rfl
  | ok placed =>
    rcases placed with ⟨cached, result⟩
    cases result <;> rfl

/-- A successful placement is the actual input inspection's retained image. -/
public abbrev Projection.Placement {input : SectionInput box} {mesh : Prepared input equation}
    {target : OverlapBoundary.Face mesh center} {points : Fin 3 → Vector3 Rational}
    (attempt : Projection target points) :=
  { placed : Projection.Placed target points // attempt.image = some placed.2.targetImage }

/-- Recover the retained successful projection without inspecting its original source again. -/
public def Projection.placement {input : SectionInput box} {mesh : Prepared input equation}
    {target : OverlapBoundary.Face mesh center} {points : Fin 3 → Vector3 Rational}
    (attempt : Projection target points) (admitted : attempt.image.isSome = true) : attempt.Placement := by
  match found : attempt.placed? with
  | none =>
    have failed := attempt.image_eq_map_placed
    rw [found] at failed
    exact Bool.noConfusion ((congrArg Option.isSome failed).symm.trans admitted)
  | some placed =>
    exact ⟨placed, attempt.image_eq_map_placed.trans (congrArg (Option.map (fun p => p.2.targetImage)) found)⟩

/-- Read both original placements of this accepted overlay occurrence. -/
public def Reading.placements {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    {face : OverlapTriangle polygons bank} (saved : Reading face) (admitted : saved.images.isSome = true) :
    saved.before.Placement × saved.after.Placement := by
  rw [saved.images_eq] at admitted
  cases before : saved.before.image with
  | none => rw [before] at admitted; exact Bool.noConfusion admitted
  | some _ =>
    cases after : saved.after.image with
    | none => rw [before, after] at admitted; exact Bool.noConfusion admitted
    | some _ =>
      exact ⟨saved.before.placement (congrArg Option.isSome before),
        saved.after.placement (congrArg Option.isSome after)⟩

/-- Both recovered placements read back to the exact pair already retained by the overlay. -/
public theorem Reading.placements_images {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    {face : OverlapTriangle polygons bank} (saved : Reading face) (admitted : saved.images.isSome = true) :
    let placements := saved.placements admitted
    saved.images = some (placements.1.val.2.targetImage, placements.2.val.2.targetImage) := by
  let placements := saved.placements admitted
  exact saved.images_eq.trans (congrArg₂ (fun left right => left.bind (fun l => right.map (fun r => (l, r))))
    placements.1.property placements.2.property)

/-- The finite actual ordered projection bank of the proposed elementary overlap triangles. -/
public abbrev Readings {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    (faces : List (OverlapTriangle polygons bank)) :=
  DependentVector fun face : Fin faces.length => Reading (faces.get face)

/-- Inspect each original elementary triangle once in each of the two original meshes. -/
public def readAll {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    (faces : List (OverlapTriangle polygons bank)) : Readings faces :=
  DependentVector.ofFn fun face => read (faces.get face)

/-- Verify that the retained paired projection has both images for each original triangle. -/
public def verifyReadings {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    {faces : List (OverlapTriangle polygons bank)} (saved : Readings faces) :
    Check (fun face => (saved.get face).images.isSome = true) :=
  Check.check (fun face => (saved.get face).images.isSome = true)

/-- Read the actual cached projections of the original triangle faces after paired admission. -/
public def pairs {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    {faces : List (OverlapTriangle polygons bank)} (saved : Readings faces)
    (admitted : ∀ face, (saved.get face).images.isSome = true) (face : Fin faces.length) :
    SewnOverlap.Pair first last :=
  (saved.get face).images.get (admitted face)

/-- The accepted pair used for sewing is exactly the pair of retained radial placements. -/
public theorem pairs_eq_placements {bank : List (BoundaryKnots.Corner (Occurrence polygons))}
    {faces : List (OverlapTriangle polygons bank)} (saved : Readings faces)
    (admitted : ∀ face, (saved.get face).images.isSome = true) (face : Fin faces.length) :
    let placed := (saved.get face).placements (admitted face)
    pairs saved admitted face = (placed.1.val.2.targetImage, placed.2.val.2.targetImage) :=
  readPair (admitted face) ((saved.get face).placements_images (admitted face))
where
  /-- An accepted optional value reads the retained successful branch. -/
  readPair {Pair : Type} {value : Option Pair} {expected : Pair} (accepted : value.isSome = true)
      (original : value = some expected) : value.get accepted = expected := by
    cases original
    rfl

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
