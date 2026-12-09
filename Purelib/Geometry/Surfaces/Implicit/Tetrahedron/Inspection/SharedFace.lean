module

public import Purelib.Geometry.Space.Tetrahedron.CommonFace
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Approximation

/-!
# Crossing agreement on a common tetrahedral face

The geometric face witness forces both representations of a shared point
onto the matched vertices. Uniqueness of the barycentric coordinates in
the first tetrahedron then identifies the two original crossing fibers.
-/

namespace Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt.Admitted

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint_re)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric CommonFace)
open Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection (VertexReadings MixedAttempt)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {first last : Box} {firstIndex lastIndex : Fin 6}
  {firstReadings : VertexReadings equation first firstIndex} {lastReadings : VertexReadings equation last lastIndex}
  {firstAttempt : MixedAttempt firstReadings} {lastAttempt : MixedAttempt lastReadings}

/-- A checked common point has the same weights in both original orders. -/
private theorem shared_weights (proper : first.Proper)
    (face : CommonFace (first.tetrahedronVertices firstIndex) (last.tetrahedronVertices lastIndex))
    {left right : Barycentric}
    (common : left.position (first.tetrahedronVertices firstIndex) =
      right.position (last.tetrahedronVertices lastIndex)) (index : Fin 4) :
    left.weight index = right.weight (face.order.forward index) :=
  let same := common.trans (face.reindexLast_position common).symm
  (first.tetrahedron_weight_unique_of_position_eq proper firstIndex same index).trans
    (face.reindexLast_weight right index)

/-- Two admitted tetrahedra agree on the physical crossing and every finite sample of its clock.

The condition is equality of the actual spatial points. The retained
geometric face data derive weight agreement, and the cached evaluations
of the same polynomial derive sign agreement on their common support.
-/
public theorem sharedFace_agrees (firstReady : Admitted firstAttempt) (lastReady : Admitted lastAttempt)
    (proper : first.Proper)
    (face : CommonFace (first.tetrahedronVertices firstIndex) (last.tetrahedronVertices lastIndex))
    {left right : Barycentric}
    (common : left.position (first.tetrahedronVertices firstIndex) =
      right.position (last.tetrahedronVertices lastIndex))
    (leftMixed : left.Mixed firstReadings.label) (rightMixed : right.Mixed lastReadings.label) :
    let leftFiber := left.fiber firstReadings.label leftMixed
    let rightFiber := right.fiber lastReadings.label rightMixed
    leftFiber.first.position (first.tetrahedronVertices firstIndex) =
      rightFiber.first.position (last.tetrahedronVertices lastIndex) ∧
    leftFiber.last.position (first.tetrahedronVertices firstIndex) =
      rightFiber.last.position (last.tetrahedronVertices lastIndex) ∧
    ∀ depth : Nat, (firstReady.faceSigns.clockApproximation left leftMixed).sample depth =
      (lastReady.faceSigns.clockApproximation right rightMixed).sample depth := by
  have weights := shared_weights proper face common
  have vertex (index : Fin 4) (active : left.weight index ≠ 0) :=
    face.active_vertex_eq common index active
  have labels (index : Fin 4) (active : left.weight index ≠ 0) :=
    firstReadings.label_eq_of_vertex_eq lastReadings index (face.order.forward index) (vertex index active)
  have positions := Barycentric.fiber_position_agrees face.order weights labels leftMixed rightMixed
    (first.tetrahedronVertices firstIndex) (last.tetrahedronVertices lastIndex) vertex
  exact ⟨positions.1, positions.2,
    firstReady.faceSigns.sharedClock_sample lastReady.faceSigns face.order weights labels leftMixed rightMixed vertex⟩

/-- Both incident tetrahedra give exactly the same spatial lower sample on the common original fiber.

The matching clock is the original certified facet clock. The same two
physical endpoints then give the same rational point at every finite depth.
-/
public theorem sharedFace_lowerSample (firstReady : Admitted firstAttempt) (lastReady : Admitted lastAttempt)
    (proper : first.Proper)
    (face : CommonFace (first.tetrahedronVertices firstIndex) (last.tetrahedronVertices lastIndex))
    {left right : Barycentric}
    (common : left.position (first.tetrahedronVertices firstIndex) =
      right.position (last.tetrahedronVertices lastIndex))
    (leftMixed : left.Mixed firstReadings.label) (rightMixed : right.Mixed lastReadings.label) (depth : Nat) :
    (firstReady.lowerSample left leftMixed depth).position (first.tetrahedronVertices firstIndex) =
      (lastReady.lowerSample right rightMixed depth).position (last.tetrahedronVertices lastIndex) := by
  have agreement := firstReady.sharedFace_agrees lastReady proper face common leftMixed rightMixed
  dsimp only at agreement
  have clock := congrArg Canonical.re (agreement.2.2 depth)
  rw [FaceSigns.clockApproximation_sample, FaceSigns.clockApproximation_sample, realPoint_re, realPoint_re] at clock
  rw [firstReady.lowerSample_position, lastReady.lowerSample_position]
  rw [agreement.1, agreement.2.1, clock]

/-- Both admitted representations of a common point have the same physical linear projection.

The matched support gives the same two spatial fiber endpoints and
the same two affine vertex readings. Consequently both global
tetrahedra use the same affine zero clock.
-/
public theorem sharedFace_linearPosition (firstReady : Admitted firstAttempt) (lastReady : Admitted lastAttempt)
    (proper : first.Proper)
    (face : CommonFace (first.tetrahedronVertices firstIndex) (last.tetrahedronVertices lastIndex))
    {left right : Barycentric}
    (common : left.position (first.tetrahedronVertices firstIndex) =
      right.position (last.tetrahedronVertices lastIndex))
    (leftMixed : left.Mixed firstReadings.label) (rightMixed : right.Mixed lastReadings.label) :
    let firstProjected := firstReady.faceSigns.linearPointFromReadings left leftMixed
      firstReadings.value firstReadings.value_eq
    let lastProjected := lastReady.faceSigns.linearPointFromReadings right rightMixed
      lastReadings.value lastReadings.value_eq
    firstProjected.val.position (first.tetrahedronVertices firstIndex) =
      lastProjected.val.position (last.tetrahedronVertices lastIndex) := by
  let leftFiber := left.fiber firstReadings.label leftMixed
  let rightFiber := right.fiber lastReadings.label rightMixed
  have weights := shared_weights proper face common
  have vertex (index : Fin 4) (active : left.weight index ≠ 0) :=
    face.active_vertex_eq common index active
  have labels (index : Fin 4) (active : left.weight index ≠ 0) :=
    firstReadings.label_eq_of_vertex_eq lastReadings index (face.order.forward index) (vertex index active)
  have values (index : Fin 4) (active : left.weight index ≠ 0) :
      firstReadings.value index = lastReadings.value (face.order.forward index) :=
    (firstReadings.value_eq index).trans
      ((congrArg (spatialEval equation) (vertex index active)).trans
        (lastReadings.value_eq (face.order.forward index)).symm)
  have readings := Barycentric.fiber_affine_agrees face.order weights labels leftMixed rightMixed
    firstReadings.value lastReadings.value values
  have sameClock : leftFiber.affineZero firstReadings.value = rightFiber.affineZero lastReadings.value := by
    change -(leftFiber.first.affine firstReadings.value) /
      (leftFiber.last.affine firstReadings.value - leftFiber.first.affine firstReadings.value) = _
    rw [readings.1, readings.2]
    rfl
  have positions := Barycentric.fiber_position_agrees face.order weights labels leftMixed rightMixed
    (first.tetrahedronVertices firstIndex) (last.tetrahedronVertices lastIndex) vertex
  dsimp only
  rw [FaceSigns.linearPointFromReadings_position, FaceSigns.linearPointFromReadings_position,
    positions.1, positions.2, sameClock]

end Purelib.Geometry.Surfaces.Implicit.TetrahedronInspection.MixedAttempt.Admitted
