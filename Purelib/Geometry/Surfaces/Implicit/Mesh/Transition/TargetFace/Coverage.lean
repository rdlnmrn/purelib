module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace
public import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.SeparatingEdges
public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts.RectangleCover
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Geometry.Triangles.BoxRefinement.StrictOverlap
import Purelib.Tactic.Ring

/-! # Checked coverage of an original right section face by its retained target triangles -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.BoxRefinement.RectangleCover (TriangleScan)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open AffineCut (Coordinates CoordinateInspection sum_cyclic trianglePosition)
open SectionVolume (ZeroTriangle)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {index : Fin right.flat.faceCount}

/-- The exact cyclic vertices of the indicated original right section face. -/
@[expose] public def rightFaceCorners (right : Prepared input equation) (index : Fin right.flat.faceCount)
    (corner : Fin 3) : Vector3 Rational :=
  (right.flat.source index corner).position right.ambient.proposal.positions

/-- The original right-face barycentric rows of the three actual spatial child corners. -/
public abbrev TargetFaceRows (right : Prepared input equation) (index : Fin right.flat.faceCount)
    (corners : Fin 3 → Vector3 Rational) :=
  ∀ slot : Fin 3, Coordinates (rightFaceCorners right index) (corners slot)

namespace TargetFace.Inspection

variable {proper : box.Proper} {saved : ZeroTriangle right.sections proper} {face : TargetFace right saved}

/-- Read the already checked corner rows in the specified exact equal global right face. -/
public def rowsIn (inspection : Inspection face) (same : face.index = index)
    (located : ∀ slot, CoordinateInspection.Located (inspection.corners.get slot)) :
    TargetFaceRows right index saved.corner := by
  intro slot
  let row := (inspection.corners.get slot).get (located slot)
  change Coordinates (rightFaceCorners right face.index) (saved.corner slot) at row
  exact same ▸ row


/-- Changing the exact original face index leaves every retained coordinate unchanged. -/
public theorem rowsIn_weight (inspection : Inspection face) (same : face.index = index)
    (located : ∀ slot, CoordinateInspection.Located (inspection.corners.get slot))
    (slot coordinate : Fin 3) :
    ((inspection.rowsIn same located) slot).val.val coordinate =
      ((inspection.corners.get slot).get (located slot)).val.val coordinate := by
  cases same
  rfl

end TargetFace.Inspection

namespace TargetFaceRows

variable {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
  {rows : ∀ child, TargetFaceRows right index (children child)}

/-- A normalized right-face parameter uses the second and third exact barycentric weights. -/
@[expose] public def parameter (weights : Fin 3 → Rational) : Canonical := ⟨weights 1, weights 2⟩

/-- The original parameter triangle for a right face in its own ordered barycentric coordinates. -/
@[expose] public def reference : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩

/-- Read a child in the original right-face chart, preserving its exact ordered corner rows. -/
public def triangle {corners : Fin 3 → Vector3 Rational}
    (row : TargetFaceRows right index corners) : CoordinateTriangle :=
  let chartCorner := fun slot => parameter (row slot).val.val
  ⟨chartCorner 0, chartCorner 1, chartCorner 2⟩

/-- The planar reference triangle contains every normalized nonnegative right-face parameter. -/
public theorem reference_contains (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (normalized : sumFin weights = 1) : FaceContains reference (point (parameter weights)) := by
  have total : weights 0 + weights 1 + weights 2 = 1 := (sum_cyclic weights 0).symm.trans normalized
  refine LiesOnTriangle.ofWeights _ _ _ _ (weights 0) (weights 1) (weights 2)
    (nonnegative 0) (nonnegative 1) (nonnegative 2) total ?_
  apply Point.ext <;> dsimp only [Affine.affineCombinationThree, reference, parameter, point] <;> ring1

set_option genInjectivity false in
/-- The checked cover and strict-interior separation of the actual right-face children.

Both finite scans retain their original indexed occurrences. A compatible
boundary incidence or a common topological subdivision requires its own
evidence.
-/
public structure Coverage (rows : ∀ child, TargetFaceRows right index (children child)) where
  /-- The original right-face chart cut by the actual child supporting lines. -/
  cover : TriangleScan (fun child => triangle (rows child)) reference
  /-- Each retained cut triangle has a checked containing child occurrence. -/
  covered : ∀ atom, (cover.placements.get atom).Complete
  /-- The actual original child pairs with their checked directed geometric separators. -/
  pairs : SeparationScan (fun child => triangle (rows child))
  /-- All ordered distinct pairs met the exact separation tests. -/
  separated : ∀ first last, ((pairs.get first).get last).Complete

set_option genInjectivity false in
/-- Verify the right-face chart against a bank of original admitted target children. -/
public inductive Outcome (rows : ∀ child, TargetFaceRows right index (children child)) where
  /-- The exact chart was covered and every distinct child pair was separated. -/
  | covered (ready : Coverage rows)
  /-- The indicated original cut atom retained no complete source placement. -/
  | placement (cover : TriangleScan (fun child => triangle (rows child)) reference)
      (atom : Fin cover.work.leaves.length) (missing : ¬ (cover.placements.get atom).Complete)
  /-- Coverage passed, but the original ordered pair has unresolved separation tests. -/
  | separation (cover : TriangleScan (fun child => triangle (rows child)) reference)
      (covered : ∀ atom, (cover.placements.get atom).Complete)
      (pairs : SeparationScan (fun child => triangle (rows child)))
      (first last : Fin count) (missing : ¬ ((pairs.get first).get last).Complete)

/-- Check the actual right-face child triangles using exact line cuts and ordered-pair separation. -/
public def inspect (rows : ∀ child, TargetFaceRows right index (children child)) : Outcome rows :=
  let faces := fun child => triangle (rows child)
  let cover := TriangleScan.inspect faces reference
  match cover.verify with
  | .unresolved atom missing => .placement cover atom missing
  | .covered complete =>
    let pairs := SeparationScan.build faces
    match pairs.verify with
    | .unresolved first last missing => .separation cover complete pairs first last missing
    | .complete separated => .covered ⟨cover, complete, pairs, separated⟩

namespace Coverage

/-- A strict parameter point in a retained child identifies that child among all closed occurrences. -/
public theorem strictIndex_eq (saved : Coverage rows) (first last : Fin count)
    (strict : FaceInterior (triangle (rows first))) (inside : FaceContains (triangle (rows last)) strict.point) :
    first = last :=
  saved.pairs.separated saved.separated first last strict inside

/-- Recover the actual spatial child and its barycentric weights at every closed right-face point. -/
public def locate (saved : Coverage rows) (weights : Fin 3 → Rational) (nonnegative : ∀ slot, 0 ≤ weights slot)
    (normalized : sumFin weights = 1) :
    (child : Fin count) × Coordinates (children child) (right.linearPosition index weights) := by
  let found := saved.cover.locate saved.covered (parameter weights) (reference_contains weights nonnegative normalized)
  let presented := StrictOverlap.memberWeights found.property
  let localWeights : Fin 3 → Rational :=
    Fin.cases presented.firstWeight (Fin.cases presented.secondWeight (fun _ => presented.thirdWeight))
  have localNonnegative (slot : Fin 3) : 0 ≤ localWeights slot := by
    rcases (by decide +kernel : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2) slot with rfl | rfl | rfl
    · exact presented.firstNonnegative
    · exact presented.secondNonnegative
    · exact presented.thirdNonnegative
  have localNormalized : sumFin localWeights = 1 := (sum_cyclic localWeights 0).trans presented.normalized
  let childPosition := trianglePosition (children found.val) localWeights
  let localCoordinates : Coordinates (children found.val) childPosition :=
    ⟨⟨localWeights, localNonnegative, localNormalized⟩, rfl⟩
  let composed := Coordinates.compose (rows found.val) localCoordinates
  have first : composed.val.val 1 = weights 1 := by
    rw [Coordinates.compose_weight, sum_cyclic _ 0]
    exact congrArg Point.x presented.readback
  have second : composed.val.val 2 = weights 2 := by
    rw [Coordinates.compose_weight, sum_cyclic _ 0]
    exact congrArg Point.y presented.readback
  have same (slot : Fin 3) : composed.val.val slot = weights slot := by
    rcases (by decide +kernel : ∀ slot : Fin 3, slot = 0 ∨ slot = 1 ∨ slot = 2) slot with rfl | rfl | rfl
    · have exactTotal : composed.val.val 0 + composed.val.val 1 + composed.val.val 2 = 1 :=
        (sum_cyclic composed.val.val 0).symm.trans composed.val.property.2
      have asked : weights 0 + weights 1 + weights 2 = 1 := (sum_cyclic weights 0).symm.trans normalized
      rw [first, second] at exactTotal
      calc
        _ = (composed.val.val 0 + weights 1 + weights 2) - weights 1 - weights 2 := by ring1
        _ = (weights 0 + weights 1 + weights 2) - weights 1 - weights 2 := by rw [exactTotal, asked]
        _ = _ := by ring1
    · exact first
    · exact second
  have agrees (read : Vector3 Rational → Rational) :=
    sumFin_congr (fun slot => congrArg (fun value => value * read (rightFaceCorners right index slot)) (same slot))
  have readback : trianglePosition (rightFaceCorners right index) composed.val.val =
      right.linearPosition index weights := by
    rw [right.linearPosition_coordinates]
    exact Vector3.ext (agrees Vector3.t) (agrees Vector3.r) (agrees Vector3.s)
  exact ⟨found.val, ⟨localCoordinates.val, composed.property.symm.trans readback⟩⟩

end Coverage
end TargetFaceRows
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
