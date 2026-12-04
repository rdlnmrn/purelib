module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLift
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialFaceDifferential
import Purelib.Geometry.Surfaces.Triangulation.AffineCut
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces
import Purelib.Geometry.Triangles.AffineCut.Levels
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact pullback of inward lines to the original common overlay triangle -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_left sumFin_mul_right)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
  (centralSlope centralSlope_trianglePosition centralSlope_trianglePosition_pos sum_cyclic)
open Purelib.Geometry.Triangles
open BoxRefinement (edgeSide edgeSide_eq_level)
open Crossing.Chain (point)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open FaceLift (ConvexWeights)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {target : OverlapBoundary.Face mesh center} {index : Fin mesh.flat.faceCount}

/-- The unnormalized inward level at each actual common corner, with its original ray slope. -/
private def nativeLineLevel (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (line : Canonical × Canonical)
    (slot : Fin 3) : Rational :=
  let row := (rows slot).val.val
  let slope := centralSlope placed.1.original.plane center (points slot)
  slope * AffineCut.level line.1 line.2 ⟨row 1, row 2⟩

/-- The inward native line transported into the common triangle's actual barycentric coordinate plane.

Every coefficient is computed at an original target-face row and retains
its original positive ray slope. The line has the correct sign also when
the pulled-back affine reading is constant on the common triangle.
-/
public def pullNativeLine (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (line : Canonical × Canonical) :
    Canonical × Canonical :=
  let values := placed.nativeLineLevel rows line
  AffineCut.lineOfAffine (values 0) (values 1 - values 0) (values 2 - values 0)

/-- The actual native chart's weighted ray normalizer is strictly positive at a common convex tag. -/
public theorem coordinateMass_pos (placed : Placed target points) (tag : ConvexWeights) :
    0 < sumFin (fun slot => tag.val slot * centralSlope placed.1.original.plane center (points slot)) :=
  (centralSlope_trianglePosition_pos _ _ _ _ tag.property.1 tag.property.2 placed.2.raySlope_pos).trans_eq
    (centralSlope_trianglePosition placed.1.original.plane center points tag.val tag.property.2)

/-- Clearing the positive normalizer in one original native coordinate preserves the actual overlay rows. -/
public theorem nativeCoordinate_mul_mass (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (tag : ConvexWeights) (coordinate : Fin 3) :
    let factors := fun slot => centralSlope placed.1.original.plane center (points slot)
    let mass := sumFin (fun slot => tag.val slot * factors slot)
    (placed.2.faceCoordinates rows tag.val tag.property.1 tag.property.2).val.val coordinate * mass =
      sumFin (fun slot => (tag.val slot * factors slot) * (rows slot).val.val coordinate) := by
  intro factors mass
  rw [placed.2.faceCoordinates_weight rows tag.val tag.property.1 tag.property.2 coordinate, ← sumFin_mul_right]
  apply sumFin_congr
  intro slot
  rw [placed.2.coordinates_weight tag.val tag.property.1 tag.property.2 slot]
  change (tag.val slot * factors slot / mass * (rows slot).val.val coordinate) * mass = _
  calc
    _ = (tag.val slot * factors slot / mass * mass) * (rows slot).val.val coordinate := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (placed.coordinateMass_pos tag).ne']

/-- The native inward level times the actual strictly positive projective mass is the common affine form. -/
private theorem nativeLine_mul_mass (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (line : Canonical × Canonical)
    (tag : ConvexWeights) :
    let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
    let mass := sumFin (fun slot => tag.val slot * slopes slot)
    let native := (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩
    0 < mass ∧ AffineCut.level line.1 line.2 ⟨native.x, native.y⟩ * mass =
      sumFin (fun slot => tag.val slot * placed.nativeLineLevel rows line slot) := by
  intro slopes mass native
  refine ⟨placed.coordinateMass_pos tag, ?_⟩
  let x := line.2.re - line.1.re
  let y := line.2.im - line.1.im
  let constant := y * line.1.re - x * line.1.im
  let weighted := fun slot => tag.val slot * slopes slot
  have nativeEq := placed.2.coordinateMap_eval rows tag.val tag.property.1 tag.property.2
  have first : native.x * mass =
      sumFin (fun slot => weighted slot * (rows slot).val.val 1) :=
    (congrArg (fun value : Point Rational => value.x * mass) nativeEq).trans
      (placed.nativeCoordinate_mul_mass rows tag 1)
  have last : native.y * mass =
      sumFin (fun slot => weighted slot * (rows slot).val.val 2) :=
    (congrArg (fun value : Point Rational => value.y * mass) nativeEq).trans
      (placed.nativeCoordinate_mul_mass rows tag 2)
  calc
    _ = constant * mass + (-y) * (native.x * mass) + x * (native.y * mass) := by
      rw [AffineCut.level_eq]
      change (x * (native.y - line.1.im) - y * (native.x - line.1.re)) * mass = _
      dsimp only [constant]
      ring1
    _ = _ := by
      rw [first, last]
      change constant * sumFin weighted + _ + _ = _
      rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add, ← sumFin_add]
      apply sumFin_congr
      intro slot
      dsimp only [nativeLineLevel]
      rw [AffineCut.level_eq]
      dsimp only [weighted, constant, slopes, x, y]
      ring1

/-- The actual two inward readings differ by multiplication by positive rational factors on the common triangle.

The original normalizer stays explicit, including when the common line
representation introduces its positive factor for a constant reading.
-/
public theorem pullNativeLine_scaled (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (line : Canonical × Canonical)
    (tag : ConvexWeights) :
    let native := (placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩
    ∃ factor, 0 < factor ∧
      edgeSide (placed.pullNativeLine rows line) ⟨tag.val 1, tag.val 2⟩ = edgeSide line native * factor := by
  intro native
  let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
  let mass := sumFin (fun slot => tag.val slot * slopes slot)
  let values := placed.nativeLineLevel rows line
  obtain ⟨positive, weighted⟩ := placed.nativeLine_mul_mass rows line tag
  obtain ⟨factor, factorPositive, reads⟩ :=
    AffineCut.level_lineOfAffine (values 0) (values 1 - values 0) (values 2 - values 0)
      ⟨tag.val 1, tag.val 2⟩ (tag.property.1 2)
  have total := tag.property.2
  rw [sum_cyclic _ 0] at total
  change tag.val 0 + tag.val 1 + tag.val 2 = 1 at total
  have tagZero : 1 - tag.val 1 - tag.val 2 = tag.val 0 := by
    calc
      _ = (tag.val 0 + tag.val 1 + tag.val 2) - tag.val 1 - tag.val 2 :=
        congrArg (fun sum => sum - tag.val 1 - tag.val 2) total.symm
      _ = _ := by ring1
  have affine :
      values 0 + (values 1 - values 0) * tag.val 1 + (values 2 - values 0) * tag.val 2 =
        sumFin (fun slot => tag.val slot * values slot) := by
    rw [sum_cyclic _ 0]
    change _ = tag.val 0 * values 0 + tag.val 1 * values 1 + tag.val 2 * values 2
    calc
      _ = (1 - tag.val 1 - tag.val 2) * values 0 + tag.val 1 * values 1 + tag.val 2 * values 2 := by ring1
      _ = _ := by rw [tagZero]
  refine ⟨mass * factor, Arithmetic.mul_pos_direct positive factorPositive, ?_⟩
  change edgeSide (placed.pullNativeLine rows line) (point ⟨tag.val 1, tag.val 2⟩) =
    edgeSide line (point ⟨native.x, native.y⟩) * (mass * factor)
  rw [edgeSide_eq_level, edgeSide_eq_level]
  dsimp only [pullNativeLine]
  rw [reads, affine, ← weighted]
  ring1

/-- Closed native halfspace membership is exact on a common convex tag. -/
public theorem pullNativeLine_nonneg_iff (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (line : Canonical × Canonical)
    (tag : ConvexWeights) :
    0 ≤ edgeSide (placed.pullNativeLine rows line) ⟨tag.val 1, tag.val 2⟩ ↔
      0 ≤ edgeSide line ((placed.2.coordinateMap rows).eval ⟨tag.val 1, tag.val 2⟩) := by
  obtain ⟨factor, positive, reads⟩ := placed.pullNativeLine_scaled rows line tag
  rw [reads]
  constructor
  · intro bounded
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := factor) _ positive
    exact (show 0 * factor = 0 by ring1).trans_le bounded
  · exact fun bounded => Arithmetic.mul_nonneg_direct bounded positive.le

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed
