module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Clip.Bank
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Incidence.Completeness
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.SegmentZero.Monotone
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Box.Partition.Tetrahedra
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Coordinates
import Purelib.Tactic.Ring

/-! # Exact seam agreement of original face cover rows on a common monotone segment -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AxisFaceCover.Hit

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Bounds.Abs (abs_of_nonnegative abs_pos_direct)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (Coordinates)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (SegmentSlopes)

variable {box : Box} {rightInput : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared rightInput equation} {leftQuery rightQuery : Vector3 Rational}
  {axis : Fin 3} {leftCount rightCount : Nat}
  {leftCandidates : Fin leftCount → Fin right.flat.faceCount}
  {rightCandidates : Fin rightCount → Fin right.flat.faceCount}
  {first last : Fin 3 → Rational} {domain : Interval}
  {split : SegmentSplit rightInput.partition first last domain}

/-- Use the retained original face and convex weights to read the original sampled tetrahedron. -/
private def lift (hit : Hit leftQuery right axis leftCandidates) : FaceLift right hit.face hit.weights.val :=
  right.liftFace hit.face hit.weights.val hit.weights.property.1 hit.weights.property.2

/-- The original target face reads the same weights and exact point as the retained hit. -/
public def coordinates (hit : Hit leftQuery right axis leftCandidates) :
    Coordinates (rightFaceCorners right hit.face) hit.position :=
  ⟨hit.weights, (right.linearPosition_coordinates hit.face hit.weights.val).symm⟩

/-- Two hits on one checked positively monotone sampled segment agree exactly in ambient space.

The two source presentations can belong to different source faces
and candidate banks. Both target hits use their actual sampled
tetrahedra, then the exact retained segment walk pays any difference
between their original clocks. The conclusion retains no choice of
target face across an original seam.
-/
public theorem agreesOn (initial : Hit leftQuery right axis leftCandidates)
    (final : Hit rightQuery right axis rightCandidates) (slopes : SegmentSlopes right.sections split right.proper)
    (positive : ∀ piece, 0 < slopes.get piece) {earlier later : Rational}
    (inEarlier : domain.Contains earlier) (inLater : domain.Contains later)
    (readsEarlier : ∀ coordinate, spatialCoordinate initial.position coordinate =
      Box.segmentPoint first last earlier coordinate)
    (readsLater : ∀ coordinate, spatialCoordinate final.position coordinate =
      Box.segmentPoint first last later coordinate) : initial.position = final.position := by
  let a := initial.lift.linearLocation
  let b := final.lift.linearLocation
  let foundEarlier := Tetrahedra.Location.ofEqualCoordinates
    (⟨a.leaf, a.tetrahedron⟩ : Tetrahedra.Location rightInput.partition
      (spatialCoordinate initial.position)) readsEarlier
  let foundLater := Tetrahedra.Location.ofEqualCoordinates
    (⟨b.leaf, b.tetrahedron⟩ : Tetrahedra.Location rightInput.partition
      (spatialCoordinate final.position)) readsLater
  have zeroEarlier : right.sections.affineValue foundEarlier = 0 := initial.lift.linearLocation_zero
  have zeroLater : right.sections.affineValue foundLater = 0 := final.lift.linearLocation_zero
  have paid := slopes.abs_displacement_ge right.checkedFaces inEarlier inLater foundEarlier foundLater
  rw [zeroEarlier, zeroLater, sub_self, abs_of_nonnegative (Basic.le_refl 0)] at paid
  have clockEq : later = earlier := by
    by_cases equal : later = earlier
    · exact equal
    · have nonzero : later - earlier ≠ 0 := by
        intro zero
        apply equal
        calc
          later = (later - earlier) + earlier := by ring1
          _ = earlier := by rw [zero, zero_add]
      exact ((Arithmetic.mul_pos_direct (abs_pos_direct nonzero) (slopes.floor_pos positive)).2 paid).elim
  have read (coordinate : Fin 3) :
      spatialCoordinate initial.position coordinate = spatialCoordinate final.position coordinate :=
    (readsEarlier coordinate).trans ((congrArg (fun clock => Box.segmentPoint first last clock coordinate)
      clockEq.symm).trans (readsLater coordinate).symm)
  exact Vector3.ext (read 0) (read 1) (read 2)

/-- Distinct original target faces identify the actual common vertex or mate on a checked monotone seam. -/
public theorem compatibleOn {proposal : MeshProposal right.flat.source} (mesh : SectionMesh proposal)
    (initial : Hit leftQuery right axis leftCandidates) (final : Hit rightQuery right axis rightCandidates)
    (distinct : initial.face ≠ final.face) (firstSupport : FaceSupport initial.weights.val)
    (lastSupport : FaceSupport final.weights.val) (slopes : SegmentSlopes right.sections split right.proper)
    (positive : ∀ piece, 0 < slopes.get piece) {earlier later : Rational}
    (inEarlier : domain.Contains earlier) (inLater : domain.Contains later)
    (readsEarlier : ∀ coordinate, spatialCoordinate initial.position coordinate =
      Box.segmentPoint first last earlier coordinate)
    (readsLater : ∀ coordinate, spatialCoordinate final.position coordinate =
      Box.segmentPoint first last later coordinate) :
    firstSupport.Compatible mesh initial.face final.face lastSupport :=
  (FaceSupport.compatible_iff_point_eq mesh distinct initial.coordinates final.coordinates firstSupport
    lastSupport).mpr (initial.agreesOn final slopes positive inEarlier inLater readsEarlier readsLater)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AxisFaceCover.Hit
