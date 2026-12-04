module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Radial
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Exact centered projection into a selected original target face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetCone

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (lt_of_not_ge_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
  (Coordinates centralPoint centralSlope centralSlope_trianglePosition_pos centralStep centralStep_pos
    level trianglePosition trianglePosition_congr)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (RadialCell RadialTriangle ZeroTriangle)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {center : Vector3 Rational}

set_option genInjectivity false in
/-- The cached original tetrahedron and local affine plane of a selected target section face.

The packed index reads the face's actual original leaf and tetrahedron.
The affine data can be shared by every source triangle clipped to this
same target cone.
-/
public structure Cell (target : TargetCone right center) where
  /-- The packed original leaf and tetrahedron. -/
  index : Index input.partition
  /-- The original occurrence is the one selected by the target face. -/
  index_eq : index = TargetCones.cell right target.1
  /-- The retained affine plane and strictly negative centre sample at that same occurrence. -/
  original : RadialCell right.sections center (divNat index) (modNat index)

set_option genInjectivity false in
/-- The selected original target face's affine extension is nonnegative at the proposed centre. -/
public structure CenterRefusal (target : TargetCone right center) where
  /-- The original packed leaf and tetrahedron of the selected target face. -/
  index : Index input.partition
  /-- The checked original occurrence belongs to this exact target face. -/
  index_eq : index = TargetCones.cell right target.1
  /-- The retained nonnegative affine reading. -/
  value : Rational
  /-- The same original tetrahedron computes the failed centre value. -/
  value_eq : value = right.sections.affineExtension (divNat index) (modNat index) (spatialCoordinate center)
  /-- The strict negative centre test fails at this actual reading. -/
  nonnegative : 0 ≤ value

/-- Prepare one selected cone's exact original affine cell, without scanning any other target face. -/
public def prepare (target : TargetCone right center) : Except (CenterRefusal target) (Cell target) :=
  let index := TargetCones.cell right target.1
  match RadialCell.inspect right.sections center (divNat index) (modNat index) with
  | .inr failed => .error ⟨index, rfl, failed.val, failed.property.1, failed.property.2⟩
  | .inl original => .ok ⟨index, rfl, original⟩

set_option genInjectivity false in
/-- All three original source corners have positive projected images in the same selected target cell.

The retained exact source cone signs belong to the supplied original
face occurrence. The actual radial corner placements determine the
zero triangle in its original sampled affine tetrahedron.
-/
public structure Projected (target : TargetCone right center) (cached : Cell target)
    (points : Fin 3 → Vector3 Rational) where
  /-- The three original source corners lie in the same selected target cone. -/
  inside : ∀ corner, target.2.Contains (points corner)
  /-- The actual retained positive placements, in the same original corner order. -/
  projected : RadialTriangle cached.original (fun corner => spatialCoordinate (points corner))

namespace Projected

variable {target : TargetCone right center} {cached : Cell target} {points : Fin 3 → Vector3 Rational}

/-- Read the exact sampled zero triangle of these same three retained corner placements. -/
public def targetImage (saved : Projected target cached points) : ZeroTriangle right.sections right.proper :=
  saved.projected.targetImage right.proper

/-- The image retains the cached original leaf and tetrahedron of the chosen target face. -/
public theorem targetImage_owner (saved : Projected target cached points) :
    saved.targetImage.targetLeaf = divNat cached.index ∧ saved.targetImage.target.val.index = modNat cached.index :=
  saved.projected.targetImage_owner right.proper

/-- Every projected target corner still belongs to the same original normalized cone. -/
public theorem targetImage_inside (saved : Projected target cached points) (corner : Fin 3) :
    target.2.Contains (saved.targetImage.corner corner) := by
  let retained := saved.projected corner
  have original : (⟨spatialCoordinate (points corner) 0, spatialCoordinate (points corner) 1,
      spatialCoordinate (points corner) 2⟩ : Vector3 Rational) = points corner := by
    cases points corner
    rfl
  unfold targetImage
  rw [saved.projected.targetImage_corner, centralPoint,
    ← cached.original.step_read (spatialCoordinate (points corner)) retained.step, original]
  exact (target.2.contains_scale_iff (points corner) retained.step.val retained.step_pos).mpr (saved.inside corner)

/-- Reassembling the original three spatial coordinates preserves the source corner. -/
private theorem point_read (point : Vector3 Rational) :
    (⟨spatialCoordinate point 0, spatialCoordinate point 1, spatialCoordinate point 2⟩ : Vector3 Rational) =
      point := by
  cases point
  rfl

/-- A convex point of the submitted triangle projects to the same retained image, on its original ray.

The new weights use the original three positive affine slopes. Their
exact physical readback belongs to the already accepted target image.
-/
public def coordinates (saved : Projected target cached points) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    Coordinates saved.targetImage.corner
      (centralPoint cached.original.plane center (trianglePosition points weights)) :=
  let original := saved.projected.coordinates right.proper weights nonnegative total
  ⟨original.val, original.property.trans
    (congrArg (centralPoint cached.original.plane center)
      (trianglePosition_congr weights (fun slot => point_read (points slot))))⟩

/-- The projection of every original convex point uses a strictly positive ray step. -/
public theorem coordinates_step_pos (saved : Projected target cached points) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    0 < centralStep cached.original.plane center (trianglePosition points weights) := by
  apply centralStep_pos
  · exact cached.original.centerValue_eq ▸ cached.original.below
  · apply centralSlope_trianglePosition_pos _ _ _ _ nonnegative total
    intro slot
    exact point_read (points slot) ▸ (saved.projected slot).slopePositive

/-- The original affine slope is positive at each actual submitted corner. -/
public theorem raySlope_pos (saved : Projected target cached points) (slot : Fin 3) :
    0 < centralSlope cached.original.plane center (points slot) :=
  point_read (points slot) ▸ (saved.projected slot).slopePositive

/-- The saved radial coordinates use the original three affine slopes at their exact corner occurrences. -/
public theorem coordinates_weight (saved : Projected target cached points) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) (slot : Fin 3) :
    let slopes := fun corner => centralSlope cached.original.plane center (points corner)
    (saved.coordinates weights nonnegative total).val.val slot =
      weights slot * slopes slot / sumFin (fun corner => weights corner * slopes corner) := by
  have read := saved.projected.coordinates_weight right.proper weights nonnegative total slot
  refine read.trans ?_
  let slope := centralSlope cached.original.plane center
  exact congrArg₂ (· / ·)
    (congrArg (fun point => weights slot * slope point) (point_read (points slot)))
    (sumFin_congr fun corner => congrArg (fun point => weights corner * slope point) (point_read (points corner)))

/-- Compose the same exact centered coordinates with the checked original face rows. -/
public def faceCoordinates (saved : Projected target cached points) {face : Fin right.flat.faceCount}
    (rows : TargetFaceRows right face saved.targetImage.corner) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    Coordinates (rightFaceCorners right face)
      (centralPoint cached.original.plane center (trianglePosition points weights)) :=
  Coordinates.compose rows (saved.coordinates weights nonnegative total)

/-- The composed original face weight interpolates the checked original image vertices. -/
public theorem faceCoordinates_weight (saved : Projected target cached points) {face : Fin right.flat.faceCount}
    (rows : TargetFaceRows right face saved.targetImage.corner) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) (coordinate : Fin 3) :
    (saved.faceCoordinates rows weights nonnegative total).val.val coordinate =
      sumFin (fun slot => (saved.coordinates weights nonnegative total).val.val slot *
        (rows slot).val.val coordinate) :=
  Coordinates.compose_weight rows (saved.coordinates weights nonnegative total) coordinate

end Projected

/-- Project a triangle already checked against this selected cone, reusing the cached original cell. -/
public def project (target : TargetCone right center) (cached : Cell target) (points : Fin 3 → Vector3 Rational)
    (inside : ∀ corner, target.2.Contains (points corner)) :
    Except (RadialTriangle.Refusal cached.original (fun corner => spatialCoordinate (points corner)))
      (Projected target cached points) :=
  match RadialTriangle.inspect cached.original right.proper (fun corner => spatialCoordinate (points corner)) with
  | .error failed => .error failed
  | .ok projected => .ok ⟨inside, projected⟩

set_option genInjectivity false in
/-- A selected-face projection or the exact original corner that prevents it. -/
public inductive TriangleInspection (target : TargetCone right center) (cached : Cell target)
    (points : Fin 3 → Vector3 Rational) where
  /-- One actual source corner has a negative original cone facet reading. -/
  | outside (corner facet : Fin 3) (negative : level (target.2.planes facet) (points corner) < 0)
  /-- The actual ray of an original corner failed in the selected original cell. -/
  | ray (failure : RadialTriangle.Refusal cached.original (fun corner => spatialCoordinate (points corner)))
  /-- All original corner rays reached the same target cell. -/
  | projected (placed : Projected target cached points)

/-- Check three source corners against one already prepared cone and project through the same original tetrahedron. -/
public def inspectTriangle (target : TargetCone right center) (cached : Cell target)
    (points : Fin 3 → Vector3 Rational) : TriangleInspection target cached points :=
  match Check.check (fun corner => target.2.Contains (points corner)) with
  | .invalid corner outside =>
    match Check.check (fun facet => 0 ≤ level (target.2.planes facet) (points corner)) with
    | .invalid facet failed => .outside corner facet (lt_of_not_ge_direct failed)
    | .valid inside => False.elim (outside inside)
  | .valid inside =>
    match target.project cached points inside with
    | .error failed => .ray failed
    | .ok placed => .projected placed

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetCone
