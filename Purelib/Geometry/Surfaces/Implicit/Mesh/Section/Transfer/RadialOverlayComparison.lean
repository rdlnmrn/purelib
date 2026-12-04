module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlay
import Purelib.Data.Rat.Interval.Bisection

/-! # Compare independently prepared closed meshes through an exact centered overlay -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.Bisection (midpoint)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation (Gluing Incidence)
open Purelib.Polynomial.Multivariate (Sparse)
open SewnOverlap.Candidate (ComparisonKind)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}

set_option genInjectivity false in
/-- The original overlap polygons and their common physical boundary knots.

Both cone banks retain the original face indices. The polygon and
contour caches preserve the exact proposals inspected by this attempt.
-/
public structure Boundaries (first : Prepared firstInput equation) (last : Prepared lastInput equation)
    (center : Vector3 Rational) where
  /-- The actual finite centered cone bank of the first prepared mesh. -/
  before : TargetCones first center
  /-- The actual finite centered cone bank of the second prepared mesh. -/
  after : TargetCones last center
  /-- The ordered overlap proposals in the first physical mesh. -/
  polygons : List (OverlapBoundary.Polygon first last center)
  /-- The transport triangles use the exact proposal from both original cone banks. -/
  polygons_eq : polygons = OverlapBoundary.propose before after
  /-- The physical corner occurrences shared by every overlap polygon. -/
  corners : List (BoundaryKnots.Corner (Occurrence polygons))
  /-- The examined bank includes the actual point and segment contacts. -/
  corners_eq : corners = sharedCorners polygons
  /-- The actual original per-polygon refinement and refusals. -/
  refined : Refinements polygons corners
  /-- The contour checks use the same retained corner bank. -/
  refined_eq : refined = refine polygons corners

/-- Build the exact contour attempt from both successful original cone preparations. -/
private def inspectBoundaries (before : TargetCones first center) (after : TargetCones last center) :
    Boundaries first last center :=
  let polygons := OverlapBoundary.propose before after
  let corners := sharedCorners polygons
  ⟨before, after, polygons, rfl, corners, rfl, refine polygons corners, rfl⟩

set_option genInjectivity false in
/-- The actual paired projections of the elementary triangles from these retained boundaries. -/
public structure Images (saved : Boundaries first last center) where
  /-- The actual elementary source triangles in contour and side order. -/
  faces : List (OverlapTriangle saved.polygons saved.corners)
  /-- The faces come from the same exact original refinements. -/
  faces_eq : faces = triangles saved.refined
  /-- The actual inspected pair of original placements for every submitted triangle. -/
  readings : Readings faces
  /-- The cache uses those exact original triangle occurrences. -/
  readings_eq : readings = readAll faces

/-- Recover the two actual native placements of one retained global common triangle.

Both recovered values come from the already checked paired projections.
The equality certificates identify their literal original images in
both common-stage banks.
-/
public def Images.placementsAt {saved : Boundaries first last center} (images : Images saved)
    (admitted : ∀ face, (images.readings.get face).images.isSome = true)
    (candidate : SewnOverlap.Candidate (pairs images.readings admitted))
    {gluing : Gluing candidate.owner} (incidence : Incidence gluing)
    (child : Fin (Stage.start incidence candidate.index.keys.get).faceCount) :
    let face := Fin.cast (Stage.start_faceCount incidence candidate.index.keys.get) child
    let reading := images.readings.get face
    {retained : reading.before.Placement × reading.after.Placement //
      (candidate.firstImages incidence).get child = retained.1.val.2.targetImage ∧
        (candidate.lastImages incidence).get child = retained.2.val.2.targetImage} := by
  intro face reading
  let retained := reading.placements (admitted face)
  have aligned := pairs_eq_placements images.readings admitted face
  exact ⟨retained, (candidate.firstImages_get incidence child).trans (congrArg Prod.fst aligned),
    (candidate.lastImages_get incidence child).trans (congrArg Prod.snd aligned)⟩

/-- Inspect the retained elementary triangles in both original meshes. -/
private def inspectImages (saved : Boundaries first last center) : Images saved :=
  let faces := triangles saved.refined
  ⟨faces, rfl, readAll faces, rfl⟩

variable {firstProposal : MeshProposal first.flat.source} {lastProposal : MeshProposal last.flat.source}
  {firstMesh : SectionMesh firstProposal} {lastMesh : SectionMesh lastProposal}

set_option genInjectivity false in
/-- The checked centered comparison or an original obstruction at an exact stage.

The contour and projection failures keep the complete finite attempts
with their actual original data. A sewn attempt keeps both independently
checked target reports and the same source candidate.
-/
public inductive Outcome (firstMesh : SectionMesh firstProposal) (lastMesh : SectionMesh lastProposal)
    (center : Vector3 Rational) (kind : ComparisonKind) where
  /-- An original first cone has a vanishing rational normalizer. -/
  | firstCone (failure : TargetCones.Refusal first center)
  /-- The first cone bank passed, and one original second cone is singular. -/
  | lastCone (before : TargetCones first center) (failure : TargetCones.Refusal last center)
  /-- One proposed polygon retained an exact failed contour test. -/
  | contour (saved : Boundaries first last center) (index : Fin saved.polygons.length)
      (failed : ¬ usable (saved.refined.get index) = true)
  /-- One original triangle occurrence retained a failed paired projection. -/
  | projection (saved : Boundaries first last center) (complete : ∀ index, usable (saved.refined.get index) = true)
      (images : Images saved) (face : Fin images.faces.length)
      (failed : ¬ (images.readings.get face).images.isSome = true)
  /-- The original paired images reached the full closedness and coverage checker. -/
  | sewn (saved : Boundaries first last center) (complete : ∀ index, usable (saved.refined.get index) = true)
      (images : Images saved) (admitted : ∀ face, (images.readings.get face).images.isSome = true)
      (candidate : SewnOverlap.Candidate (pairs images.readings admitted))
      (report : candidate.Comparison firstMesh lastMesh kind)

/-- Read the shared Euler count from a successful comparison of both original meshes. -/
public def Outcome.count {kind : ComparisonKind} (attempt : Outcome firstMesh lastMesh center kind) :
    Option {value : Int // value = firstMesh.euler ∧ value = lastMesh.euler} :=
  match attempt with
  | .firstCone _ => none
  | .lastCone _ _ => none
  | .contour _ _ _ => none
  | .projection _ _ _ _ _ => none
  | .sewn _ _ _ _ _ report => report.count

/-- Clip the original first faces and check one closed common overlay against both independent meshes.

Successful reports give equality of the Euler characteristics of the
original closed preparations. The default mode checks pointwise coverage
of both original meshes. The topology mode checks their compact regions
and seam tilings to establish Euler agreement.
The exact rational center defaults to the box midpoint. Singularities, failed contours and failed placements
retain their original occurrences.
-/
public def compare (firstMesh : SectionMesh firstProposal) (lastMesh : SectionMesh lastProposal)
    (kind : ComparisonKind := .coverage)
    (center : Vector3 Rational := ⟨midpoint (box.axis 0), midpoint (box.axis 1), midpoint (box.axis 2)⟩) :
    Outcome firstMesh lastMesh center kind :=
  match TargetCones.inspect first center with
  | .error failure => .firstCone failure
  | .ok before =>
    match TargetCones.inspect last center with
    | .error failure => .lastCone before failure
    | .ok after =>
      let saved := inspectBoundaries before after
      match verify saved.refined with
      | .invalid index failed => .contour saved index failed
      | .valid complete =>
        let images := inspectImages saved
        match verifyReadings images.readings with
        | .invalid face failed => .projection saved complete images face failed
        | .valid admitted =>
          let candidate := SewnOverlap.Candidate.build (pairs images.readings admitted)
          .sewn saved complete images admitted candidate (candidate.compare firstMesh lastMesh kind)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
