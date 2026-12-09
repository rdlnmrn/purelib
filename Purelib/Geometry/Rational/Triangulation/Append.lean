module

public import Purelib.Geometry.Rational.Triangulation
public import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Data.Fin

/-!
# Exact contacts of two retained triangle blocks

The original face-block readbacks transport both existing intersection
certificates. Their actual cross contacts then certify the appended mesh
without constructing another face or coordinate bank.
-/

public section

namespace Purelib.Geometry.Rational.Triangulation

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin (addCases_split)
open Purelib.Topology.Polygon

variable {vertexCount firstCount lastCount : Nat}

/-- Transporting the original face-count equality keeps the same complete indexed contact certificate. -/
theorem FaceIntersections.cast_faces (coordinates : Fin vertexCount → Canonical)
    (same : firstCount = lastCount) (mesh : Stokes.Triangulation vertexCount firstCount)
    (intersections : FaceIntersections coordinates mesh) :
    FaceIntersections coordinates
      (Eq.ndrec (motive := fun count => Stokes.Triangulation vertexCount count) mesh same) := by
  cases same
  exact intersections

/-- An appended first-block face contains precisely the points of the same original bounded face. -/
theorem faceContains_append_left_iff (coordinates : Fin vertexCount → Canonical)
    (first : Stokes.Triangulation vertexCount firstCount) (last : Stokes.Triangulation vertexCount lastCount)
    (face : Fin firstCount) (point : Canonical) :
    FaceContains coordinates (Stokes.Triangulation.append firstCount lastCount first last)
        (Fin.castAdd lastCount face) point ↔ FaceContains coordinates first face point := by
  change Affine.Triangle.Contains _ _ _ _ ↔ Affine.Triangle.Contains _ _ _ _
  rewrite [Stokes.Triangulation.append_left]
  exact Iff.rfl

/-- An appended second-block face contains precisely the points of the same original bounded face. -/
theorem faceContains_append_right_iff (coordinates : Fin vertexCount → Canonical)
    (first : Stokes.Triangulation vertexCount firstCount) (last : Stokes.Triangulation vertexCount lastCount)
    (face : Fin lastCount) (point : Canonical) :
    FaceContains coordinates (Stokes.Triangulation.append firstCount lastCount first last)
        (Fin.natAdd firstCount face) point ↔ FaceContains coordinates last face point := by
  change Affine.Triangle.Contains _ _ _ _ ↔ Affine.Triangle.Contains _ _ _ _
  rewrite [Stokes.Triangulation.append_right]
  exact Iff.rfl

/-- Two original face-intersection certificates and their actual cross contacts certify the same appended mesh.

The first and second face positions retain their supplied block embeddings.
Within a block, the existing contact witness is transported through the
original face readback; between blocks, the supplied geometric contact
retains those same appended indices and coordinate readings.
-/
theorem FaceIntersections.append (coordinates : Fin vertexCount → Canonical)
    (first : Stokes.Triangulation vertexCount firstCount) (last : Stokes.Triangulation vertexCount lastCount)
    (firstContacts : FaceIntersections coordinates first) (lastContacts : FaceIntersections coordinates last)
    (cross : ∀ (firstFace : Fin firstCount) (lastFace : Fin lastCount) (point : Canonical),
      FaceContains coordinates first firstFace point → FaceContains coordinates last lastFace point →
        FaceContact coordinates (Stokes.Triangulation.append firstCount lastCount first last)
          (Fin.castAdd lastCount firstFace) (Fin.natAdd firstCount lastFace) point) :
    FaceIntersections coordinates (Stokes.Triangulation.append firstCount lastCount first last) := by
  intro firstFace lastFace point
  constructor
  · intro members
    rcases addCases_split firstFace with ⟨firstFace, rfl⟩ | ⟨firstFace, rfl⟩
    · rcases addCases_split lastFace with ⟨lastFace, rfl⟩ | ⟨lastFace, rfl⟩
      · have original := (firstContacts firstFace lastFace point).mp
          ⟨(faceContains_append_left_iff coordinates first last firstFace point).mp members.1,
            (faceContains_append_left_iff coordinates first last lastFace point).mp members.2⟩
        exact original.map_faces (Fin.castAdd lastCount)
          (Stokes.Triangulation.append_left firstCount lastCount first last)
      · exact cross firstFace lastFace point
          ((faceContains_append_left_iff coordinates first last firstFace point).mp members.1)
          ((faceContains_append_right_iff coordinates first last lastFace point).mp members.2)
    · rcases addCases_split lastFace with ⟨lastFace, rfl⟩ | ⟨lastFace, rfl⟩
      · exact (cross lastFace firstFace point
          ((faceContains_append_left_iff coordinates first last lastFace point).mp members.2)
          ((faceContains_append_right_iff coordinates first last firstFace point).mp members.1)).symm
      · have original := (lastContacts firstFace lastFace point).mp
          ⟨(faceContains_append_right_iff coordinates first last firstFace point).mp members.1,
            (faceContains_append_right_iff coordinates first last lastFace point).mp members.2⟩
        exact original.map_faces (Fin.natAdd firstCount)
          (Stokes.Triangulation.append_right firstCount lastCount first last)
  · exact FaceContact.members

end Purelib.Geometry.Rational.Triangulation
