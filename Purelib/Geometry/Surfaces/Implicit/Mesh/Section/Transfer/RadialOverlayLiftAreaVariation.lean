module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftArea
public import Purelib.Data.Rat.Interval.Arithmetic.Width
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area
import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area.Refinement
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Data.Rat.Interval.Arithmetic.Positive
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Central.Differential
import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Tactic.Ring

/-! # Local determinant variation on the actual common clip leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_zero sumFin_congr sumFin_mul_left sumFin_mul_right sumFin_swap)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct abs_add_le_direct abs_neg_direct)
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic
  (constant hull hull_contains_left hull_contains_right powNonnegative powNonnegative_contains
    dividePositive dividePositive_contains)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Integration.Energy.AffineTriangle (coordinateTriangleArea)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (centralSlope scaledWeightMass_eq)
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip coordinateCorner areaSum_flatten_ofFn)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (triangleDoubleSignedArea)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open FaceLift (ConvexWeights)
open Projection (Placed)

variable {lines : List (Canonical × Canonical)}

/-- A local convex tag interpolates the three original common corner tags of this exact clip leaf. -/
public def clipTag (clip : HalfspaceClip lines referenceTriangle) (child : Fin clip.work.leaves.length)
    (localTag : ConvexWeights) : ConvexWeights := by
  let corners := clipCornerTag clip child
  let weights := fun slot => sumFin (fun corner => localTag.val corner * (corners corner).val slot)
  refine ⟨weights, fun slot => ?_, ?_⟩
  · change 0 ≤ sumFin (fun corner => localTag.val corner * (corners corner).val slot)
    exact (sumFin_zero (n := 3)).symm.trans_le
      (sumFin_le (fun corner => Arithmetic.mul_nonneg_direct
        (localTag.property.1 corner) ((corners corner).property.1 slot)))
  · change sumFin (fun slot => sumFin (fun corner => localTag.val corner * (corners corner).val slot)) = 1
    rw [sumFin_swap]
    exact (sumFin_congr (fun corner => by
      rw [sumFin_mul_left, (corners corner).property.2]
      exact Fraction.Field.mul_one_direct _)).trans localTag.property.2

/-- The common tag reads the exact convex interpolation of the retained leaf corners. -/
public theorem clipTag_read (clip : HalfspaceClip lines referenceTriangle) (child : Fin clip.work.leaves.length)
    (localTag : ConvexWeights) :
    let common := clipTag clip child localTag
    let corner := fun slot => coordinateCorner (clip.work.leaves.get child) slot
    (⟨common.val 1, common.val 2⟩ : Point Rational) =
      ⟨sumFin (fun slot => localTag.val slot * (corner slot).re),
        sumFin (fun slot => localTag.val slot * (corner slot).im)⟩ := by
  intro common corner
  apply Point.ext
  · change sumFin (fun slot => localTag.val slot * (clipCornerTag clip child slot).val 1) = _
    exact sumFin_congr fun slot => congrArg (fun value : Point Rational => localTag.val slot * value.x)
      (clipCornerTag_read clip child slot)
  · change sumFin (fun slot => localTag.val slot * (clipCornerTag clip child slot).val 2) = _
    exact sumFin_congr fun slot => congrArg (fun value : Point Rational => localTag.val slot * value.y)
      (clipCornerTag_read clip child slot)

/-- A common leaf area in the cyclic order of its retained corners. -/
public def clipDoubleArea (clip : HalfspaceClip lines referenceTriangle) (child : Fin clip.work.leaves.length) :
    Rational :=
  let corner := fun slot => point (coordinateCorner (clip.work.leaves.get child) slot)
  triangleDoubleSignedArea (corner 0) (corner 1) (corner 2)

/-- The actual clipped leaf keeps the nonnegative orientation of its common reference triangle. -/
public theorem clipDoubleArea_nonneg (clip : HalfspaceClip lines referenceTriangle)
    (child : Fin clip.work.leaves.length) : 0 ≤ clipDoubleArea clip child := by
  let face := clip.work.leaves.get child
  obtain ⟨factor, factorNonnegative, read⟩ := (clipRefinement clip).factor face (List.get_mem _ child)
  have reference : coordinateTriangleArea referenceTriangle.first referenceTriangle.second referenceTriangle.third =
      (1 / 2 : Rational) := (clipRefinement clip).area.symm.trans (clipSplitArea clip)
  have positive : 0 ≤ coordinateTriangleArea face.first face.second face.third := by
    rw [read, reference]
    exact Arithmetic.mul_nonneg_direct factorNonnegative (by decide +kernel)
  have doubled : clipDoubleArea clip child = 2 * coordinateTriangleArea face.first face.second face.third := by
    have left : clipDoubleArea clip child = triangleDoubleSignedArea
        (point face.first) (point face.second) (point face.third) := rfl
    rw [left]
    dsimp only [triangleDoubleSignedArea, positionDeterminant, point, coordinateTriangleArea]
    rw [Fraction.Field.div_eq_mul_inv_direct]
    have symFactor : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide +kernel
    calc
      _ = ((face.second.re - face.first.re) * (face.third.im - face.first.im) -
          (face.second.im - face.first.im) * (face.third.re - face.first.re)) := by ring1
      _ = _ := by
        rw [show (2 : Rational) *
          (((face.second.re - face.first.re) * (face.third.im - face.first.im) -
            (face.second.im - face.first.im) * (face.third.re - face.first.re)) * (2 : Rational)⁻¹) =
          ((face.second.re - face.first.re) * (face.third.im - face.first.im) -
            (face.second.im - face.first.im) * (face.third.re - face.first.re)) * (2 * (2 : Rational)⁻¹) by ring1]
        rw [symFactor, _root_.mul_one]
  rw [doubled]
  exact Arithmetic.mul_nonneg_direct (by decide +kernel) positive

namespace Projection.Placed

variable {clip : HalfspaceClip lines referenceTriangle}

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {index : Fin mesh.flat.faceCount}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational} {target : OverlapBoundary.Face mesh center}

/-- The actual weighted native ray normalizer at the indicated common tag. -/
private def tagMass (placed : Placed target points) (tag : ConvexWeights) : Rational :=
  sumFin (fun slot => tag.val slot * centralSlope placed.1.original.plane center (points slot))

/-- The original row determinant times the product of original ray slopes. -/
private def jacobianNumerator (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) : Rational :=
  let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
  rows.determinant * (slopes 0 * slopes 1 * slopes 2)

/-- The local common tag normalizer is a convex combination of the actual vertex normalizers. -/
private theorem tagMass_clipTag (placed : Placed target points) (child : Fin clip.work.leaves.length)
    (localTag : ConvexWeights) :
    placed.tagMass (clipTag clip child localTag) =
      sumFin (fun vertex => localTag.val vertex * placed.tagMass (clipCornerTag clip child vertex)) := by
  let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
  let term := fun slot vertex => localTag.val vertex * (clipCornerTag clip child vertex).val slot
  unfold tagMass
  change sumFin (fun slot => sumFin (term slot) * slopes slot) = _
  calc
    _ = sumFin (fun slot => sumFin (fun vertex => (term slot vertex) * slopes slot)) :=
      sumFin_congr (fun slot => (sumFin_mul_right (term slot) (slopes slot)).symm)
    _ = sumFin (fun vertex => sumFin (fun slot => (term slot vertex) * slopes slot)) := sumFin_swap _
    _ = _ := sumFin_congr fun vertex => by
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun slot => by dsimp only [term]; ring1)

/-- The smallest interval hull of the three original corner masses, with its exact positive floor. -/
private def massHull (placed : Placed target points) (child : Fin clip.work.leaves.length) :
    {band : Bounds // 0 < band.lower} :=
  let mass := fun vertex => placed.tagMass (clipCornerTag clip child vertex)
  ⟨hull (constant (mass 0)) (hull (constant (mass 1)) (constant (mass 2))),
    Basic.lt_min (placed.coordinateMass_pos _) (Basic.lt_min (placed.coordinateMass_pos _)
      (placed.coordinateMass_pos _))⟩

/-- Each exact retained corner normalizer lies in the local hull. -/
private theorem massHull_contains_corner (placed : Placed target points) (child : Fin clip.work.leaves.length)
    (vertex : Fin 3) :
    (placed.massHull child).val.Contains (placed.tagMass (clipCornerTag clip child vertex)) := by
  let c := fun slot => constant (placed.tagMass (clipCornerTag clip child slot))
  change (hull (c 0) (hull (c 1) (c 2))).Contains _
  have slots : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases slots vertex with rfl | rfl | rfl
  · exact hull_contains_left _ _ ⟨le_rfl, le_rfl⟩
  · exact hull_contains_right _ _ (hull_contains_left _ _ ⟨le_rfl, le_rfl⟩)
  · exact hull_contains_right _ _ (hull_contains_right _ _ ⟨le_rfl, le_rfl⟩)

/-- The local convex interpolation preserves the same original mass hull. -/
private theorem massHull_contains_tag (placed : Placed target points) (child : Fin clip.work.leaves.length)
    (localTag : ConvexWeights) :
    (placed.massHull child).val.Contains (placed.tagMass (clipTag clip child localTag)) := by
  let band := (placed.massHull child).val
  let mass := fun slot => placed.tagMass (clipCornerTag clip child slot)
  rw [placed.tagMass_clipTag child localTag]
  constructor
  · calc
      band.lower = sumFin (fun slot => localTag.val slot * band.lower) := by
        rw [sumFin_mul_right, localTag.property.2]
        exact (Fraction.Field.one_mul _).symm
      _ ≤ _ := sumFin_le fun slot => Arithmetic.mul_le_mul_of_nonneg_left_direct
        (placed.massHull_contains_corner child slot).1 (localTag.property.1 slot)
  · calc
      _ ≤ sumFin (fun slot => localTag.val slot * band.upper) :=
        sumFin_le fun slot => Arithmetic.mul_le_mul_of_nonneg_left_direct
          (placed.massHull_contains_corner child slot).2 (localTag.property.1 slot)
      _ = band.upper := by
        rw [sumFin_mul_right, localTag.property.2]
        exact Fraction.Field.one_mul _

/-- Cubed endpoints enclose both the product of the three actual corner masses and each local mass cube. -/
private def determinantDenominator (placed : Placed target points) (child : Fin clip.work.leaves.length) :
    {band : Bounds // 0 < band.lower} :=
  let masses := placed.massHull child
  ⟨powNonnegative masses.val masses.property.le 3, Arithmetic.pow_pos_direct masses.property 3⟩

/-- All three original vertex masses multiply to a positive denominator in the same cube interval. -/
private theorem determinantDenominator_contains_product (placed : Placed target points)
    (child : Fin clip.work.leaves.length) :
    let mass := fun vertex => placed.tagMass (clipCornerTag clip child vertex)
    (placed.determinantDenominator child).val.Contains (mass 0 * mass 1 * mass 2) := by
  intro mass
  let range := (placed.massHull child).val
  have ll := (placed.massHull child).property.le
  have m0 := placed.massHull_contains_corner child 0
  have m1 := placed.massHull_contains_corner child 1
  have m2 := placed.massHull_contains_corner child 2
  have nonnegative (slot : Fin 3) : 0 ≤ mass slot := (placed.coordinateMass_pos _).le
  have uu := ll.trans range.valid
  constructor
  · calc
      range.lower ^ 3 = range.lower * range.lower * range.lower := by ring1
      _ ≤ _ := Arithmetic.mul_le_mul_direct
        (Arithmetic.mul_le_mul_direct m0.1 m1.1 ll (nonnegative 0)) m2.1 ll
        (Arithmetic.mul_nonneg_direct (nonnegative 0) (nonnegative 1))
  · calc
      _ ≤ range.upper * range.upper * range.upper := Arithmetic.mul_le_mul_direct
        (Arithmetic.mul_le_mul_direct m0.2 m1.2 (nonnegative 1) uu) m2.2 (nonnegative 2)
        (Arithmetic.mul_nonneg_direct uu uu)
      _ = range.upper ^ 3 := by ring1

/-- The signed native Jacobian range common to the exact clip area factor and any local tagged differential. -/
public def clipJacobianRange (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (child : Fin clip.work.leaves.length) : Bounds :=
  let denom := placed.determinantDenominator child
  dividePositive (constant (placed.jacobianNumerator rows)) denom.val denom.property

/-- Read twice the signed area of the three retained common corners in the indicated original native chart. -/
public def nativeLeafDoubleArea (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (child : Fin clip.work.leaves.length) : Rational :=
  let corner := fun slot => point (coordinateCorner (clip.work.leaves.get child) slot)
  let native := (placed.2.coordinateMap rows).eval
  triangleDoubleSignedArea (native (corner 0)) (native (corner 1)) (native (corner 2))

/-- Send a selected common triangle to the native chart at its actual original cyclic vertices. -/
private def nativeFace (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (triangle : CoordinateTriangle) :
    CoordinateTriangle :=
  let native := (placed.2.coordinateMap rows).eval
  CoordinateFan.triangle (native (point triangle.first)) (native (point triangle.second))
    (native (point triangle.third))

/-- The original selected common leaves mapped to this native chart in their original leaf order. -/
public def nativeSelectedFaces (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (clip : HalfspaceClip lines referenceTriangle) :
    List CoordinateTriangle :=
  (List.ofFn fun leaf => (clip.selectedLeafFaces leaf).map (placed.nativeFace rows)).flatten

/-- The native face list reads the same signed native areas of the same selected common leaf occurrences. -/
public theorem nativeSelectedFaces_area (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (clip : HalfspaceClip lines referenceTriangle) :
    CoordinateFan.areaSum (placed.nativeSelectedFaces rows clip) =
      sumFin (fun leaf => if (clip.cells.get leaf).whole then placed.nativeLeafDoubleArea rows leaf / 2 else 0) := by
  unfold nativeSelectedFaces
  rw [areaSum_flatten_ofFn]
  apply sumFin_congr
  intro leaf
  rw [clip.selectedLeafFaces_eq]
  by_cases whole : (clip.cells.get leaf).whole = true
  · rw [ite_eq_left whole, ite_eq_left whole]
    let face := clip.work.leaves.get leaf
    let native := (placed.2.coordinateMap rows).eval
    let triangle := CoordinateFan.triangle (native (point face.first)) (native (point face.second))
      (native (point face.third))
    change coordinateTriangleArea triangle.first triangle.second triangle.third + 0 = _
    rw [CoordinateFan.triangle_area]
    have first : coordinateCorner face 0 = face.first := rfl
    have second : coordinateCorner face 1 = face.second := rfl
    have third : coordinateCorner face 2 = face.third := rfl
    unfold nativeLeafDoubleArea
    dsimp only
    rw [first, second, third]
    ring1
  · rw [ite_eq_right whole, ite_eq_right whole]
    rfl

/-- The formal native differential on the actual common interpolation in this clip leaf. -/
@[expose] public def clipJacobian (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) : Rational :=
  let tag := clipTag clip child localTag
  expressions.determinant.eval (environment (⟨tag.val 1, tag.val 2⟩ : Point Rational))

/-- A positively oriented native placement retains nonnegative exact areas for every common clip leaf. -/
public theorem nativeLeafDoubleArea_nonneg (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (oriented : 0 ≤ rows.determinant)
    (child : Fin clip.work.leaves.length) : 0 ≤ placed.nativeLeafDoubleArea rows child := by
  let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
  let mass := fun vertex => placed.tagMass (clipCornerTag clip child vertex)
  have slopePositive (slot : Fin 3) : 0 < slopes slot := placed.2.raySlope_pos slot
  have massPositive (vertex : Fin 3) : 0 < mass vertex :=
    placed.coordinateMass_pos (clipCornerTag clip child vertex)
  have first : 0 ≤ rows.determinant * (slopes 0 * slopes 1 * slopes 2) :=
    Arithmetic.mul_nonneg_direct oriented
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (slopePositive 0).le (slopePositive 1).le)
        (slopePositive 2).le)
  have second : 0 < mass 0 * mass 1 * mass 2 :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (massPositive 0) (massPositive 1)) (massPositive 2)
  have read : placed.nativeLeafDoubleArea rows child =
      (rows.determinant * (slopes 0 * slopes 1 * slopes 2) / (mass 0 * mass 1 * mass 2)) *
        clipDoubleArea clip child := placed.nativeClipDoubleArea rows clip child
  rw [read]
  exact Arithmetic.mul_nonneg_direct (Field.div_nonneg_direct first second.le) (clipDoubleArea_nonneg clip child)

/-- The exact formal differential at the changed tag stays in the original vertex mass range. -/
public theorem clipJacobian_contains (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    (placed.clipJacobianRange rows child).Contains (placed.clipJacobian rows expressions child localTag) := by
  let tag := clipTag clip child localTag
  let slopes := fun slot => centralSlope placed.1.original.plane center (points slot)
  have determinant := placed.2.coordinateMap_determinant rows expressions tag.val tag.property.1 tag.property.2
  have mass := scaledWeightMass_eq tag.val slopes tag.property.2
  have read : placed.clipJacobian rows expressions child localTag =
      placed.jacobianNumerator rows / (placed.tagMass tag) ^ 3 := by
    unfold clipJacobian
    dsimp only at determinant
    rw [determinant, mass]
    unfold jacobianNumerator tagMass
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rw [read]
  exact dividePositive_contains (placed.determinantDenominator child).property ⟨le_rfl, le_rfl⟩
    (powNonnegative_contains (placed.massHull child).property.le 3 (placed.massHull_contains_tag child localTag))

/-- Replacing exact native triangle area by a differential at a common tag has a paid local error.

Both signed multipliers use the exact same original ray normalizers and
original row determinant. The width vanishes when the three vertex masses
agree. The remaining scalar weight is the absolute area of the same leaf.
-/
public theorem nativeLeafDoubleArea_jacobianGap_le (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    Fraction.abs (placed.nativeLeafDoubleArea rows child -
      placed.clipJacobian rows expressions child localTag * clipDoubleArea clip child) ≤
      (placed.clipJacobianRange rows child).width * Fraction.abs (clipDoubleArea clip child) := by
  let mass := fun vertex => placed.tagMass (clipCornerTag clip child vertex)
  let factor := placed.jacobianNumerator rows / (mass 0 * mass 1 * mass 2)
  have area : placed.nativeLeafDoubleArea rows child = factor * clipDoubleArea clip child :=
    placed.nativeClipDoubleArea rows clip child
  have first : (placed.clipJacobianRange rows child).Contains factor :=
    dividePositive_contains (placed.determinantDenominator child).property ⟨le_rfl, le_rfl⟩
      (placed.determinantDenominator_contains_product child)
  rw [area, show factor * clipDoubleArea clip child -
    placed.clipJacobian rows expressions child localTag * clipDoubleArea clip child =
      (factor - placed.clipJacobian rows expressions child localTag) * clipDoubleArea clip child by ring1,
    abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Bounds.abs_sub_le_width first (placed.clipJacobian_contains rows expressions child localTag))
    (Arithmetic.abs_nonneg_direct _)

end Projection.Placed

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {before : OverlapBoundary.Face first center} {after : OverlapBoundary.Face last center}
  {clip : HalfspaceClip lines referenceTriangle}

/-- The same shared leaf and common tag pay the difference of the two original signed area transports.

The two retained native triangles use their original independent map
expressions and positive projective masses. The error is in twice-area
units, on the single exact common leaf.
-/
public theorem pairedLeafDoubleArea_jacobianGap_le (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    let area := clipDoubleArea clip child
    let firstJac := firstPlaced.clipJacobian firstRows firstExpressions child localTag
    let lastJac := lastPlaced.clipJacobian lastRows lastExpressions child localTag
    Fraction.abs ((lastPlaced.nativeLeafDoubleArea lastRows child - firstPlaced.nativeLeafDoubleArea firstRows child) -
      (lastJac - firstJac) * area) ≤
        ((firstPlaced.clipJacobianRange firstRows child).width +
          (lastPlaced.clipJacobianRange lastRows child).width) * Fraction.abs area := by
  intro area firstJac lastJac
  let firstError := firstPlaced.nativeLeafDoubleArea firstRows child - firstJac * area
  let lastError := lastPlaced.nativeLeafDoubleArea lastRows child - lastJac * area
  have difference :
      (lastPlaced.nativeLeafDoubleArea lastRows child - firstPlaced.nativeLeafDoubleArea firstRows child) -
        (lastJac - firstJac) * area = lastError + -firstError := by
    dsimp only [lastError, firstError]
    ring1
  rw [difference]
  apply (abs_add_le_direct lastError (-firstError)).trans
  rw [abs_neg_direct]
  have right := lastPlaced.nativeLeafDoubleArea_jacobianGap_le lastRows lastExpressions child localTag
  have left := firstPlaced.nativeLeafDoubleArea_jacobianGap_le firstRows firstExpressions child localTag
  exact (Arithmetic.add_le_add_direct right left).trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
