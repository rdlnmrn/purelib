module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaQuarter
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Calibration
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftTangent
-- Identify the stored Jacobian and tangent values with the same original common-coordinate matrix.
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaVariation
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
-- The comparison uses the original retained crossing and period returned by quarterAt.
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLift
public import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Calibrate an original overlay density in a coordinate-independent normal reference -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Bounds.Abs (abs_mul_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights pullbackTangent_zero pullbackTangent_one)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {index : Fin mesh.flat.faceCount}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational} {target : OverlapBoundary.Face mesh center}
  {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}
  {lines : List (Canonical × Canonical)} {clip : HalfspaceClip lines referenceTriangle}

/-- Read the ambient normal reference for the same original native curvature tag, with its finite calibration fee.

The two outputs use one retained crossing and the original gradient,
Hessian and clock directions. The reference uses quadrance and the
actual native frame scale, with no distinguished nonzero coordinate.
-/
@[expose] public def normalQuarterAt (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureReading mesh spatial extra quarter) (tag : ConvexWeights) :
    {normal : Rational × Rational // Fraction.abs (placed.quarterAt rows original tag - normal.1) ≤ normal.2} := by
  let native := original.faceJet index
  let lift := placed.liftAt rows native.1 tag
  let crossing := placed.nativeCrossingAt rows native.1 tag extra
  let sufficient : lift.interiorDepth ≤ lift.interiorDepth + extra := Nat.le_add_right _ _
  let time := crossing.bracket.interval.lower
  let gradient := PolynomialJet.gradient native.2.1 2 crossing.point
  let hessian := native.2.2.hessian 2 crossing.point
  let first := lift.chartTangent 0 time
  let second := lift.chartTangent 1 time
  let clock := lift.clockDirection
  let area := Transversal.frameAreaScale gradient clock first second
  let reference := Transversal.normalQuarter quarter gradient hessian
  let fee := Transversal.normalQuarterAllowance quarter gradient clock first second hessian
  have interior := crossing.clock_interior sufficient
  have regular := crossing.gradient_dot_clockDirection_pos native.2.1 sufficient
  have frame := lift.chartFrame_ne_zero time interior.1 interior.2
  have read : placed.quarterAt rows original tag =
      Cell.taggedReading quarter.cells (Transversal.periodDensity gradient clock first second hessian) := by
    unfold quarterAt
    exact Cell.taggedReading_congr _ (fun cell _ =>
      (crossing.preparePeriodDensity native.2.2 sufficient).property cell.start)
  exact ⟨⟨area * reference, fee⟩, read ▸
    Transversal.frameQuarter_sub_normalQuarter_le quarter gradient clock first second hessian regular.ne' frame⟩

/-- The original native crossing and frame determine both cached normal readbacks. -/
public theorem normalQuarterAt_eq (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureReading mesh spatial extra quarter) (tag : ConvexWeights) :
    let native := original.faceJet index
    let lift := placed.liftAt rows native.1 tag
    let crossing := placed.nativeCrossingAt rows native.1 tag extra
    let time := crossing.bracket.interval.lower
    let gradient := PolynomialJet.gradient native.2.1 2 crossing.point
    let hessian := native.2.2.hessian 2 crossing.point
    let first := lift.chartTangent 0 time
    let second := lift.chartTangent 1 time
    let clock := lift.clockDirection
    (placed.normalQuarterAt rows original tag).val =
      (Transversal.frameAreaScale gradient clock first second * Transversal.normalQuarter quarter gradient hessian,
        Transversal.normalQuarterAllowance quarter gradient clock first second hessian) := (rfl)

/-- Pull the calibrated ambient normal reading and its fee back along this same original coordinate map. -/
@[expose] public def clipNormalQuarter (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (original : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    {normal : Rational × Rational // Fraction.abs
      (placed.clipQuarterDensity rows expressions original child localTag - normal.1) ≤ normal.2} := by
  let tag := clipTag clip child localTag
  let normal := placed.normalQuarterAt rows original tag
  let area := Fraction.abs (placed.clipJacobian rows expressions child localTag)
  refine ⟨⟨area * normal.val.1, area * normal.val.2⟩, ?_⟩
  rw [placed.clipQuarterDensity_eq]
  change Fraction.abs (area * placed.quarterAt rows original tag - area * normal.val.1) ≤ area * normal.val.2
  rw [show area * placed.quarterAt rows original tag - area * normal.val.1 =
      area * (placed.quarterAt rows original tag - normal.val.1) by ring1, abs_mul_direct,
    abs_of_nonnegative (Arithmetic.abs_nonneg_direct _)]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct normal.property (Arithmetic.abs_nonneg_direct _)

/-- Read the transported normal density using only the actual common frame and original ambient jet.

The chart transition determinant and the original transversal volume
become the cross product of the actual two pulled corrected tangents.
The same gradient supplies the normal projection and the signed
curvature density.
-/
public theorem clipNormalQuarter_eq_correctedCross (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (original : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    let tag := clipTag clip child localTag
    let native := original.faceJet index
    let crossing := placed.nativeCrossingAt rows native.1 tag extra
    let gradient := PolynomialJet.gradient native.2.1 2 crossing.point
    let hessian := native.2.2.hessian 2 crossing.point
    let first := placed.nativeTangentAt rows expressions original tag 0
    let last := placed.nativeTangentAt rows expressions original tag 1
    (placed.clipNormalQuarter rows expressions original child localTag).val.1 =
      (Fraction.abs ((first.cross last).dot gradient) / gradient.quadrance) *
        Transversal.normalQuarter quarter gradient hessian := by
  intro tag native crossing gradient hessian first last
  let location : Point Rational := ⟨tag.val 1, tag.val 2⟩
  let domain := placed.2.coordinateMap_defined rows tag.val tag.property.1 tag.property.2
  let matrix := Matrix2.RationalFunctions.eval (environment location) expressions.jacobian
  let lift := placed.liftAt rows native.1 tag
  let time := crossing.bracket.interval.lower
  let clock := lift.clockDirection
  let x := lift.chartTangent 0 time
  let y := lift.chartTangent 1 time
  have coordinate : placed.clipJacobian rows expressions child localTag = matrix.determinant :=
    expressions.determinant_eval _ domain
  have regular : gradient.dot clock ≠ 0 :=
    (crossing.gradient_dot_clockDirection_pos native.2.1 (Nat.le_add_right _ _)).ne'
  have first_eq : first = Transversal.tangent gradient clock ((x.scale matrix.a).add (y.scale matrix.c)) := by
    exact congrArg (Transversal.tangent gradient clock)
      (pullbackTangent_zero matrix (fun column => lift.chartTangent column time))
  have last_eq : last = Transversal.tangent gradient clock ((x.scale matrix.b).add (y.scale matrix.d)) := by
    exact congrArg (Transversal.tangent gradient clock)
      (pullbackTangent_one matrix (fun column => lift.chartTangent column time))
  change Fraction.abs (placed.clipJacobian rows expressions child localTag) *
      (placed.normalQuarterAt rows original tag).val.1 = _
  rw [coordinate, normalQuarterAt_eq]
  change Fraction.abs matrix.determinant *
      (Transversal.frameAreaScale gradient clock x y * Transversal.normalQuarter quarter gradient hessian) = _
  rw [← _root_.mul_assoc, ← Transversal.frameAreaScale_map, Transversal.frameAreaScale_eq_correctedCross
      _ _ _ _ regular, first_eq, last_eq]

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed


namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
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

/-- Compare the two finite pullbacks using the same coordinate-independent normal reference.

Each calibration keeps its own sampled implicit point, frame, and
signed curvature. The remaining normal difference concerns these
two actual sampled values.
-/
public theorem pairedClipQuarter_sub_normal_le (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    let firstDensity := firstPlaced.clipQuarterDensity firstRows firstExpressions firstReading child localTag
    let lastDensity := lastPlaced.clipQuarterDensity lastRows lastExpressions lastReading child localTag
    let before := firstPlaced.clipNormalQuarter firstRows firstExpressions firstReading child localTag
    let after := lastPlaced.clipNormalQuarter lastRows lastExpressions lastReading child localTag
    Fraction.abs ((lastDensity - firstDensity) - (after.val.1 - before.val.1)) ≤ after.val.2 + before.val.2 := by
  intro firstDensity lastDensity before after
  let right := lastDensity - after.val.1
  let left := firstDensity - before.val.1
  have split : lastDensity - firstDensity - (after.val.1 - before.val.1) = right + -left := by
    dsimp only [right, left]
    ring1
  rw [split]
  apply (abs_add_le_direct right (-left)).trans
  rw [abs_neg_direct]
  exact Arithmetic.add_le_add_direct after.property before.property

/-- Pay the full finite calibration of the paired native leaf measures on their exact common leaf.

The two native measures use their actual native triangle areas and
signed curvature samples. The shared area weights the two calibrated
normal readings. The error counts each original Jacobian variation
and each original period calibration once.
-/
public theorem pairedNativeLeafQuarter_sub_normal_le (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    let area := Fraction.abs (clipDoubleArea clip child)
    let tag := clipTag clip child localTag
    let firstNative := firstPlaced.nativeLeafQuarter firstRows firstReading child localTag
    let lastNative := lastPlaced.nativeLeafQuarter lastRows lastReading child localTag
    let before := firstPlaced.clipNormalQuarter firstRows firstExpressions firstReading child localTag
    let after := lastPlaced.clipNormalQuarter lastRows lastExpressions lastReading child localTag
    let lastAreaError := (lastPlaced.clipJacobianRange lastRows child).width *
      Fraction.abs (lastPlaced.quarterAt lastRows lastReading tag)
    let firstAreaError := (firstPlaced.clipJacobianRange firstRows child).width *
      Fraction.abs (firstPlaced.quarterAt firstRows firstReading tag)
    Fraction.abs ((lastNative - firstNative) - area * (after.val.1 - before.val.1)) ≤
      area * (lastAreaError + firstAreaError + (after.val.2 + before.val.2)) := by
  intro area tag firstNative lastNative before after lastAreaError firstAreaError
  let firstDensity := firstPlaced.clipQuarterDensity firstRows firstExpressions firstReading child localTag
  let lastDensity := lastPlaced.clipQuarterDensity lastRows lastExpressions lastReading child localTag
  let areaGap := lastNative - firstNative - area * (lastDensity - firstDensity)
  let densityGap := lastDensity - firstDensity - (after.val.1 - before.val.1)
  have split : lastNative - firstNative - area * (after.val.1 - before.val.1) =
      areaGap + area * densityGap := by
    dsimp only [areaGap, densityGap]
    ring1
  have areaPaid : Fraction.abs areaGap ≤ area * (lastAreaError + firstAreaError) :=
    pairedNativeLeafQuarter_sub_clipQuarter_le firstPlaced lastPlaced firstRows lastRows
      firstExpressions lastExpressions firstReading lastReading child localTag
  have normalPaid : Fraction.abs densityGap ≤ after.val.2 + before.val.2 :=
    pairedClipQuarter_sub_normal_le firstPlaced lastPlaced firstRows lastRows
      firstExpressions lastExpressions firstReading lastReading child localTag
  have positive : 0 ≤ area := Arithmetic.abs_nonneg_direct _
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_of_nonnegative positive]
  exact (Arithmetic.add_le_add_direct areaPaid
    (Arithmetic.mul_le_mul_of_nonneg_left_direct normalPaid positive)).trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
