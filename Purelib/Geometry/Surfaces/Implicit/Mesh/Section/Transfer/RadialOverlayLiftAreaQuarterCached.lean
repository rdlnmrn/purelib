module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaQuarterGap
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Retag both cached original signed quarters on their actual common leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights)
open Projection (Placed)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {before : OverlapBoundary.Face first center} {after : OverlapBoundary.Face last center}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {quarter : QuarterPeriod.Quadrature}
  {lines : List (Canonical × Canonical)} {clip : HalfspaceClip lines referenceTriangle}

namespace Projection.Placed

variable {meshInput : SectionInput box} {mesh : Prepared meshInput equation} {index : Fin mesh.flat.faceCount}
  {target : OverlapBoundary.Face mesh center} {spatial extra : Nat}

/-- Multiply one actual original cached signed quarter by its original native image leaf area. -/
public def cachedLeafQuarter (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (reading : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (row column : Fin ((reading.faces.get index).2.cells.length)) : Rational :=
  (placed.nativeLeafDoubleArea rows child / 2) * (((reading.faces.get index).2.samples.get row).get column).quarterRead

/-- Read the cached original signed quarter and the exact area of that same native image leaf. -/
public theorem cachedLeafQuarter_eq (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (reading : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (row column : Fin ((reading.faces.get index).2.cells.length)) :
    placed.cachedLeafQuarter rows reading child row column =
      (placed.nativeLeafDoubleArea rows child / 2) *
        (((reading.faces.get index).2.samples.get row).get column).quarterRead :=
  (rfl)

/-- Pay the original cached-to-retagged quarter in physical area units from the same native crossing. -/
private def motionOfSample (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (reading : CurvatureReading mesh spatial extra quarter)
    (row column : Fin ((reading.faces.get index).2.cells.length))
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights)
    (oriented : 0 ≤ rows.determinant)
    (sample : placed.NativeSampleAt rows reading (clipTag clip child localTag))
    (original : sample = placed.nativeCrossingAt rows (reading.faceJet index).1
      (clipTag clip child localTag) extra) :
    let area := placed.nativeLeafDoubleArea rows child
    let cached := (((reading.faces.get index).2.samples.get row).get column).quarterRead
    {bound : Rational //
      Fraction.abs (placed.nativeLeafQuarter rows reading child localTag - area * cached) ≤ bound} := by
  intro area cached
  let tag := clipTag clip child localTag
  let motion := placed.quarterRetagBoundOfSample rows reading row column tag sample original
  have nonnegative : 0 ≤ area := placed.nativeLeafDoubleArea_nonneg rows oriented child
  refine ⟨area * motion.val, ?_⟩
  rw [placed.nativeLeafQuarter_eq, abs_of_nonnegative nonnegative]
  change Fraction.abs (area * placed.quarterAt rows reading tag - area * cached) ≤ _
  rw [show area * placed.quarterAt rows reading tag - area * cached =
      area * (placed.quarterAt rows reading tag - cached) by ring1, abs_mul_direct area _,
    abs_of_nonnegative nonnegative]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct motion.property nonnegative

end Projection.Placed

/-- The actual cached native quarter masses on the same common leaf differ by a computed rational allowance.

Both curvature values retain their original row and column. The
orientation check makes each signed native area equal to its magnitude.
The evaluated motion and common-frame bounds consume the same
two native crossings. The result is in ordinary signed area units.
-/
public def pairedCachedLeafQuarterGap (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (firstRow firstColumn : Fin ((firstReading.faces.get firstIndex).2.cells.length))
    (lastRow lastColumn : Fin ((lastReading.faces.get lastIndex).2.cells.length))
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights)
    (firstOriented : 0 ≤ firstRows.determinant) (lastOriented : 0 ≤ lastRows.determinant) :
    {bound : Rational // Fraction.abs (lastPlaced.cachedLeafQuarter lastRows lastReading child lastRow lastColumn -
        firstPlaced.cachedLeafQuarter firstRows firstReading child firstRow firstColumn) ≤ bound} := by
  let firstDouble := firstPlaced.nativeLeafDoubleArea firstRows child
  let lastDouble := lastPlaced.nativeLeafDoubleArea lastRows child
  let firstObserved := (((firstReading.faces.get firstIndex).2.samples.get firstRow).get firstColumn).quarterRead
  let lastObserved := (((lastReading.faces.get lastIndex).2.samples.get lastRow).get lastColumn).quarterRead
  let firstCached := firstDouble * firstObserved
  let lastCached := lastDouble * lastObserved
  let firstNative := firstPlaced.nativeLeafQuarter firstRows firstReading child localTag
  let lastNative := lastPlaced.nativeLeafQuarter lastRows lastReading child localTag
  let tag := clipTag clip child localTag
  let firstSample := firstPlaced.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra
  let lastSample := lastPlaced.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra
  let firstMotion := firstPlaced.motionOfSample firstRows firstReading firstRow firstColumn
    child localTag firstOriented firstSample rfl
  let lastMotion := lastPlaced.motionOfSample lastRows lastReading lastRow lastColumn
    child localTag lastOriented lastSample rfl
  let native := pairedNativeLeafQuarterGapOfSamples firstPlaced lastPlaced firstRows lastRows firstExpressions
    lastExpressions firstReading lastReading child localTag firstSample lastSample rfl rfl
  let total := lastMotion.val + native.val + firstMotion.val
  refine ⟨total / 2, ?_⟩
  have lastPaid : Fraction.abs (lastCached - lastNative) ≤ lastMotion.val :=
    (abs_sub_comm_direct _ _).le.trans lastMotion.property
  have twicePaid : Fraction.abs (lastCached - firstCached) ≤ total := by
    have split : lastCached - firstCached =
        ((lastCached - lastNative) + (lastNative - firstNative)) + (firstNative - firstCached) := by ring1
    rw [split]
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct
      ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct lastPaid native.property)) firstMotion.property)
  have scaled : lastPlaced.cachedLeafQuarter lastRows lastReading child lastRow lastColumn -
      firstPlaced.cachedLeafQuarter firstRows firstReading child firstRow firstColumn =
        (lastCached - firstCached) * (2 : Rational)⁻¹ := by
    unfold Projection.Placed.cachedLeafQuarter
    change (lastDouble / 2) * lastObserved - (firstDouble / 2) * firstObserved = _
    rw [Fraction.Field.div_eq_mul_inv_direct lastDouble, Fraction.Field.div_eq_mul_inv_direct firstDouble]
    dsimp only [firstCached, lastCached]
    ring1
  have half : (0 : Rational) ≤ (2 : Rational)⁻¹ := by decide +kernel
  rw [scaled, abs_mul_direct, abs_of_nonnegative half, Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct twicePaid half

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
