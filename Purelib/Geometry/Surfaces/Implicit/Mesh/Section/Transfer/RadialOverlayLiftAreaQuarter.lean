module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaVariation
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed quarter curvature on the same common-overlay leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_sub_comm_direct)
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

variable {lines : List (Canonical × Canonical)} {clip : HalfspaceClip lines referenceTriangle}

/-- The retained absolute value is nonexpanding for a rational input difference. -/
private theorem abs_magnitude_sub_le (left right : Rational) :
    Fraction.abs (Fraction.abs left - Fraction.abs right) ≤ Fraction.abs (left - right) := by
  have upper (a b : Rational) : Fraction.abs a - Fraction.abs b ≤ Fraction.abs (a - b) := by
    apply Arithmetic.sub_le_iff_le_add_direct.mpr
    have split : a = (a - b) + b := by ring1
    calc
      Fraction.abs a = Fraction.abs ((a - b) + b) := congrArg Fraction.abs split
      _ ≤ _ := abs_add_le_direct _ _
  apply Basic.max_le (upper left right)
  rw [show -(Fraction.abs left - Fraction.abs right) =
      Fraction.abs right - Fraction.abs left by ring1, abs_sub_comm_direct left right]
  exact upper right left

namespace Projection.Placed

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {index : Fin mesh.flat.faceCount}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational} {target : OverlapBoundary.Face mesh center}
  {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Weight the actual original signed quarter reading by the native leaf's twice-area magnitude. -/
public def nativeLeafQuarter (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) : Rational :=
  Fraction.abs (placed.nativeLeafDoubleArea rows child) *
    placed.quarterAt rows original (clipTag clip child localTag)

/-- The exact native twice-area magnitude multiplies the unchanged retagged quarter reading. -/
public theorem nativeLeafQuarter_eq (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (original : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    placed.nativeLeafQuarter rows original child localTag =
      Fraction.abs (placed.nativeLeafDoubleArea rows child) *
        placed.quarterAt rows original (clipTag clip child localTag) := (rfl)

/-- The differential pullback of the same original quarter reading at the same retained common leaf tag. -/
public def clipQuarterDensity (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (original : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) : Rational :=
  Fraction.abs (placed.clipJacobian rows expressions child localTag) *
    placed.quarterAt rows original (clipTag clip child localTag)

/-- The pulled-back quarter uses the exact Jacobian magnitude at the supplied common tag. -/
public theorem clipQuarterDensity_eq (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (original : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    placed.clipQuarterDensity rows expressions original child localTag =
      Fraction.abs (placed.clipJacobian rows expressions child localTag) *
        placed.quarterAt rows original (clipTag clip child localTag) := (rfl)

/-- The Jacobian width pays the difference between exact native area and the retagged differential.

Both terms evaluate the original native curvature at the same common tag.
The curvature keeps its original sign. Only the chart's area multiplier
uses a magnitude, so opposite native orientations are allowed.
-/
public theorem nativeLeafQuarter_sub_clipQuarter_le (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (original : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    let area := Fraction.abs (clipDoubleArea clip child)
    let sample := placed.quarterAt rows original (clipTag clip child localTag)
    Fraction.abs (placed.nativeLeafQuarter rows original child localTag -
      area * placed.clipQuarterDensity rows expressions original child localTag) ≤
      area * ((placed.clipJacobianRange rows child).width * Fraction.abs sample) := by
  intro area sample
  let native := placed.nativeLeafDoubleArea rows child
  let jacobian := placed.clipJacobian rows expressions child localTag
  let signedArea := clipDoubleArea clip child
  have difference : placed.nativeLeafQuarter rows original child localTag -
      area * placed.clipQuarterDensity rows expressions original child localTag =
      (Fraction.abs native - Fraction.abs (jacobian * signedArea)) * sample := by
    unfold nativeLeafQuarter clipQuarterDensity
    change Fraction.abs native * sample - Fraction.abs signedArea * (Fraction.abs jacobian * sample) =
      (Fraction.abs native - Fraction.abs (jacobian * signedArea)) * sample
    rw [abs_mul_direct]
    ring1
  rw [difference, abs_mul_direct]
  have paid := (abs_magnitude_sub_le native (jacobian * signedArea)).trans
    (placed.nativeLeafDoubleArea_jacobianGap_le rows expressions child localTag)
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Arithmetic.abs_nonneg_direct sample)).trans_eq
    (by dsimp only [area]; ring1)

end Projection.Placed

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {before : OverlapBoundary.Face first center} {after : OverlapBoundary.Face last center}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Compare both original weighted quarters against their differential gap at the same common tag.

The error pays both actual Jacobian widths times their own curvature
magnitudes. The result leaves the paired pullback difference intact for
a separate comparison of the two original jets.
-/
public theorem pairedNativeLeafQuarter_sub_clipQuarter_le (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    let area := Fraction.abs (clipDoubleArea clip child)
    let firstTag := clipTag clip child localTag
    let firstNative := firstPlaced.nativeLeafQuarter firstRows firstReading child localTag
    let lastNative := lastPlaced.nativeLeafQuarter lastRows lastReading child localTag
    let firstDensity := firstPlaced.clipQuarterDensity firstRows firstExpressions firstReading child localTag
    let lastDensity := lastPlaced.clipQuarterDensity lastRows lastExpressions lastReading child localTag
    Fraction.abs ((lastNative - firstNative) - area * (lastDensity - firstDensity)) ≤
      area * ((lastPlaced.clipJacobianRange lastRows child).width *
          Fraction.abs (lastPlaced.quarterAt lastRows lastReading firstTag) +
        (firstPlaced.clipJacobianRange firstRows child).width *
          Fraction.abs (firstPlaced.quarterAt firstRows firstReading firstTag)) := by
  intro area firstTag firstNative lastNative firstDensity lastDensity
  have split : lastNative - firstNative - area * (lastDensity - firstDensity) =
      (lastNative - area * lastDensity) + -(firstNative - area * firstDensity) := by ring1
  rw [split]
  apply (abs_add_le_direct _ _).trans
  rw [abs_neg_direct]
  have left := firstPlaced.nativeLeafQuarter_sub_clipQuarter_le firstRows firstExpressions firstReading child localTag
  have right := lastPlaced.nativeLeafQuarter_sub_clipQuarter_le lastRows lastExpressions lastReading child localTag
  exact (Arithmetic.add_le_add_direct right left).trans_eq (by ring1)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
