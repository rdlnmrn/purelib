module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftDifferential
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Pullback
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions

/-! # Checked paired tangent and Jacobian of an actual original overlay tag -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights pullbackTangent)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {target : OverlapBoundary.Face mesh center} {index : Fin mesh.flat.faceCount}
  {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}

/-- Read one actual corrected native direction in the common triangle's parameter basis. -/
@[expose] public def nativeTangentAt (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (original : CurvatureReading mesh spatial extra quarter) (tag : ConvexWeights) (direction : Fin 2) :
    Vector3 Rational :=
  let retained := original.faceJet index
  let native := placed.liftAt rows retained.1 tag
  let sample := placed.nativeCrossingAt rows retained.1 tag extra
  let gradient := PolynomialJet.gradient retained.2.1 2 sample.point
  let matrix := Matrix2.RationalFunctions.eval (environment (⟨tag.val 1, tag.val 2⟩ : Point Rational))
    expressions.jacobian
  Transversal.tangent gradient native.clockDirection
    (pullbackTangent matrix (fun column => native.chartTangent column sample.bracket.interval.lower) direction)

/-- Read the actual signed horizontal Jacobian of the original native chart on the common triangle. -/
public def nativeHorizontalAt (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (original : CurvatureReading mesh spatial extra quarter) (tag : ConvexWeights) : Rational :=
  let retained := original.faceJet index
  let native := placed.liftAt rows retained.1 tag
  let sample := placed.nativeCrossingAt rows retained.1 tag extra
  let gradient := PolynomialJet.gradient retained.2.1 2 sample.point
  let matrix := Matrix2.RationalFunctions.eval (environment (⟨tag.val 1, tag.val 2⟩ : Point Rational))
    expressions.jacobian
  let basis := pullbackTangent matrix (fun column => native.chartTangent column sample.bracket.interval.lower)
  GaussMap.projectionScale gradient native.clockDirection (basis 0) (basis 1)

/-- The paired allowance preserves both actual original native frames and their signed horizontal Jacobian.

The point certificates start from the actual two original affine seeds.
The supplied derivative expressions describe their positive-ray
coordinate maps. The two native gradient projections keep their own
original admitted clocks and use the same overlay tag.
-/
public def nativeFrameComparisonAt {otherInput : SectionInput box} {other : Prepared otherInput equation}
    {otherTarget : OverlapBoundary.Face other center} {otherIndex : Fin other.flat.faceCount}
    {otherSpatial otherExtra : Nat} {otherQuarter : QuarterPeriod.Quadrature}
    (before : Placed target points) (after : Placed otherTarget points)
    (firstRows : TargetFaceRows mesh index before.2.targetImage.corner)
    (lastRows : TargetFaceRows other otherIndex after.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (before.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (after.2.coordinateMap lastRows))
    (firstReading : CurvatureReading mesh spatial extra quarter)
    (lastReading : CurvatureReading other otherSpatial otherExtra otherQuarter)
    (tag : ConvexWeights) :
    { allowance : (Fin 2 → Fin 3 → Bounds) × Bounds //
      (∀ column axis, (allowance.1 column axis).Contains
        (spatialCoordinate ((after.nativeTangentAt lastRows lastExpressions lastReading tag column).sub
          (before.nativeTangentAt firstRows firstExpressions firstReading tag column)) axis)) ∧
      allowance.2.Contains (after.nativeHorizontalAt lastRows lastExpressions lastReading tag -
        before.nativeHorizontalAt firstRows firstExpressions firstReading tag) } := by
  let first := firstReading.faceJet index
  let last := lastReading.faceJet otherIndex
  let liftBefore := before.liftAt firstRows first.1 tag
  let liftAfter := after.liftAt lastRows last.1 tag
  let left := before.nativeCrossingAt firstRows first.1 tag extra
  let right := after.nativeCrossingAt lastRows last.1 tag otherExtra
  let firstCell := before.liftAt_cell firstRows first.1 tag
  let lastCell := after.liftAt_cell lastRows last.1 tag
  let firstRanges : DerivativeRanges equation (input.partition.leaves.get (divNat liftBefore.cell)) :=
    firstCell.symm ▸ first.2.1
  let lastRanges : DerivativeRanges equation (otherInput.partition.leaves.get (divNat liftAfter.cell)) :=
    lastCell.symm ▸ last.2.1
  let pair := left.affinePair right
  let point := (⟨tag.val 1, tag.val 2⟩ : Point Rational)
  let firstMatrix := Matrix2.RationalFunctions.eval (environment point) firstExpressions.jacobian
  let lastMatrix := Matrix2.RationalFunctions.eval (environment point) lastExpressions.jacobian
  have positiveBefore :=
    left.gradient_dot_clockDirection_pos firstRanges (Nat.le_add_right liftBefore.interiorDepth extra)
  have positiveAfter :=
    right.gradient_dot_clockDirection_pos lastRanges (Nat.le_add_right liftAfter.interiorDepth otherExtra)
  have beforeJet : PolynomialJet.gradient firstRanges 2 left.point = PolynomialJet.gradient first.2.1 2 left.point := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have afterJet : PolynomialJet.gradient lastRanges 2 right.point = PolynomialJet.gradient last.2.1 2 right.point := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  refine ⟨⟨pair.pulledTangentDifference firstRanges lastRanges firstMatrix lastMatrix,
    pair.pulledHorizontalDifference firstRanges lastRanges firstMatrix lastMatrix⟩, ?_, ?_⟩
  · intro column axis
    have paid := pair.pulledTangentDifference_contains firstRanges lastRanges firstMatrix lastMatrix column
      positiveBefore.ne' positiveAfter.ne' axis
    dsimp only at paid
    rw [beforeJet, afterJet] at paid
    exact paid
  · have paid := pair.pulledHorizontalDifference_contains firstRanges lastRanges firstMatrix lastMatrix
      positiveBefore.ne' positiveAfter.ne'
    dsimp only at paid
    rw [beforeJet, afterJet] at paid
    exact paid

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed
