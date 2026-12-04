module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Radial
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.TriangleProjectionRadialExistence
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.Search
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Cut

/-! # Locate an original target cone from an exact positive sampled ray root -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetCones

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.List.Search (find?_eq_none find?_eq_some_accepts_certificate find?_eq_some_mem_certificate)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (ZeroTriangle pointOnLine radialDirection)
open SectionVolume.RadialCenter (RayEndpoints RayRoot)
open TargetFace (spatialVector)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {center point : Vector3 Rational}
  {ends : RayEndpoints right.sections center (radialDirection center (spatialCoordinate point))}

/-- The positive clock reads the original spatial ray from the centre through this source point. -/
private theorem rayPosition (center point : Vector3 Rational) (clock : Rational) :
    spatialVector (pointOnLine (spatialCoordinate center) (radialDirection center (spatialCoordinate point)) clock) =
      center.add ((Vector3.displacement center point).scale clock) := by
  cases center
  cases point
  rfl

/-- Use one exact original affine zero as all three corners of the existing zero-triangle interface. -/
private def rootImage (root : RayRoot ends right.proper) : ZeroTriangle right.sections right.proper :=
  let location := root.location
  ZeroTriangle.ofCorners right.sections right.proper location.2.index (fun _ => ⟨location.2, rfl⟩)
    (fun _ => root.zero)

/-- Every repeated image corner is exactly the retained positive root. -/
private theorem rootImage_corner (root : RayRoot ends right.proper) (corner : Fin 3) :
    (rootImage root).corner corner = center.add ((Vector3.displacement center point).scale root.clock) := by
  unfold rootImage
  let original := root.location
  have read (axis : Fin 3) := ZeroTriangle.ofCorners_points right.sections right.proper original.2.index
    (fun _ => ⟨original.2, rfl⟩) (fun _ => root.zero) corner axis
  exact (Vector3.ext (read 0) (read 1) (read 2)).trans (rayPosition center point root.clock)

/-- Every repeated image corner retains the original zero's owning tetrahedron. -/
private theorem rootImage_owner (root : RayRoot ends right.proper) :
    (rootImage root).targetLeaf = root.location.1 ∧ (rootImage root).target.val.index = root.location.2.index :=
  ZeroTriangle.ofCorners_owner right.sections right.proper root.location.2.index (fun _ => ⟨root.location.2, rfl⟩)
    (fun _ => root.zero)

/-- The barycenter of three copies of one original point is exactly that point. -/
private theorem repeatedCenter (position : Vector3 Rational) :
    trianglePosition (fun _ => position) (fun _ => 1 / 3) = position := by
  let weights := fun _ : Fin 3 => (1 : Rational) / 3
  have total : sumFin weights = 1 := by decide +kernel
  have read (coordinate : Vector3 Rational → Rational) :
      (sumFin fun slot => weights slot * coordinate position) = coordinate position := by
    rw [sumFin_mul_right, total, one_mul]
  exact Vector3.ext (read Vector3.t) (read Vector3.r) (read Vector3.s)

set_option genInjectivity false in
/-- A positive ray zero with its actual selected target face and a matching original cone.

The target face keeps its original convex weights. The root's original
zero location and repeated image identify the same original tetrahedron.
-/
public structure RootLocation (cones : TargetCones right center) (root : RayRoot ends right.proper) where
  /-- The repeated image of the one exact original target zero. -/
  image : ZeroTriangle right.sections right.proper
  /-- All three image corners are the same original positive ray root. -/
  imagePoint : ∀ slot, image.corner slot = center.add ((Vector3.displacement center point).scale root.clock)
  /-- The image retains the root's exact original leaf and tetrahedron. -/
  imageOwner : image.targetLeaf = root.location.1 ∧ image.target.val.index = root.location.2.index
  /-- The original right section face and its checked convex weights for this zero. -/
  face : TargetFace right image
  /-- The corresponding actual row in the complete target cone bank contains the source point. -/
  located : cones.Located point
  /-- The retained cone is the one belonging to the selected original section face. -/
  face_eq : located.val.1 = face.index

/-- Locate the exact positive ray root in its actual original target face and locate the source in that cone. -/
public def locateRoot (cones : TargetCones right center) (root : RayRoot ends right.proper) :
    RootLocation cones root := by
  let image := rootImage root
  let face := TargetFace.choose image
  let projected := center.add ((Vector3.displacement center point).scale root.clock)
  have corners := rootImage_corner root
  have readback : trianglePosition face.corners face.center.val = projected :=
    face.center_position.trans ((trianglePosition_congr (fun _ => 1 / 3) corners).trans (repeatedCenter projected))
  let sameFace (row : TargetCone right center) := decide (row.1 = face.index)
  match found : cones.rows.find? sameFace with
  | none =>
    exact False.elim (by
      obtain ⟨row, member, actual⟩ := cones.complete face.index
      exact Bool.noConfusion ((find?_eq_none.mp found row member).symm.trans (decide_eq_true actual)))
  | some row =>
    have member := find?_eq_some_mem_certificate found
    have correct : row.1 = face.index :=
      of_decide_eq_true (find?_eq_some_accepts_certificate (predicate := sameFace) found)
    have same (slot : Fin 3) : rightFaceCorners right row.1 slot = face.corners slot :=
      congrArg (fun index => rightFaceCorners right index slot) correct
    let weights : AffineCoordinates (rightFaceCorners right row.1) projected :=
      ⟨⟨face.center.val, face.center.property.2.1⟩,
        (trianglePosition_congr face.center.val same).trans readback⟩
    have projectedInside : row.2.Contains projected := fun facet =>
      (row.2.weight weights facet).symm ▸ face.center.property.1 facet
    have originalInside := (row.2.contains_scale_iff point root.clock (root.positive right.checkedFaces)).mp
      projectedInside
    exact ⟨image, corners, rootImage_owner root, face, ⟨row, member, originalInside⟩, correct⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetCones
