module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftTangent
-- Relate the computed directions to the original public tangent reading.
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.AffineOffset.Comparison
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal.Paired
import Purelib.LinearAlgebra.Coordinates3.Vector.Rational

/-! # Paired area coefficients in the original common parameter frame -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights pullbackTangent)
open FaceLift.CrossingSample (AffinePair)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {beforeTarget : OverlapBoundary.Face first center} {afterTarget : OverlapBoundary.Face last center}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {firstQuarter lastQuarter : QuarterPeriod.Quadrature}

/-- Read and compare the corrected area coefficients from two retained original crossings.

Each coefficient uses its own gradient quadrance and its corrected
common-parameter directions. The supplied ambient pair encloses the
signed gradient and tangent changes at those same crossings.
-/
public def frameAreaComparisonOfCrossings (before : Placed beforeTarget points) (after : Placed afterTarget points)
    (firstRows : TargetFaceRows first firstIndex before.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex after.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (before.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (after.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra firstQuarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra lastQuarter) (tag : ConvexWeights)
    (firstSample : type_of% (before.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra))
    (lastSample : type_of% (after.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra))
    (firstOriginal : firstSample =
      before.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra)
    (lastOriginal : lastSample =
      after.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra)
    (pair : AffinePair firstSample lastSample) :
    let firstJet := firstReading.faceJet firstIndex
    let lastJet := lastReading.faceJet lastIndex
    let firstGradient := PolynomialJet.gradient firstJet.2.1 2 firstSample.point
    let lastGradient := PolynomialJet.gradient lastJet.2.1 2 lastSample.point
    let firstX := before.nativeTangentAt firstRows firstExpressions firstReading tag 0
    let firstY := before.nativeTangentAt firstRows firstExpressions firstReading tag 1
    let lastX := after.nativeTangentAt lastRows lastExpressions lastReading tag 0
    let lastY := after.nativeTangentAt lastRows lastExpressions lastReading tag 1
    { areas : (Rational × Rational) × Rational //
      areas.1.1 = Fraction.abs ((firstX.cross firstY).dot firstGradient) / firstGradient.quadrance ∧
      areas.1.2 = Fraction.abs ((lastX.cross lastY).dot lastGradient) / lastGradient.quadrance ∧
      Fraction.abs (areas.1.2 - areas.1.1) ≤ areas.2 } := by
  let firstJet := firstReading.faceJet firstIndex
  let lastJet := lastReading.faceJet lastIndex
  let firstLift := before.liftAt firstRows firstJet.1 tag
  let lastLift := after.liftAt lastRows lastJet.1 tag
  let firstRanges : DerivativeRanges equation (firstInput.partition.leaves.get (divNat firstLift.cell)) :=
    (before.liftAt_cell firstRows firstJet.1 tag).symm ▸ firstJet.2.1
  let lastRanges : DerivativeRanges equation (lastInput.partition.leaves.get (divNat lastLift.cell)) :=
    (after.liftAt_cell lastRows lastJet.1 tag).symm ▸ lastJet.2.1
  let firstGradient := PolynomialJet.gradient firstJet.2.1 2 firstSample.point
  let lastGradient := PolynomialJet.gradient lastJet.2.1 2 lastSample.point
  let position : Point Rational := ⟨tag.val 1, tag.val 2⟩
  let firstMatrix := Matrix2.RationalFunctions.eval (environment position) firstExpressions.jacobian
  let lastMatrix := Matrix2.RationalFunctions.eval (environment position) lastExpressions.jacobian
  let firstBasis := pullbackTangent firstMatrix
    (fun column => firstLift.chartTangent column firstSample.bracket.interval.lower)
  let lastBasis := pullbackTangent lastMatrix
    (fun column => lastLift.chartTangent column lastSample.bracket.interval.lower)
  let firstDirections := fun column => Transversal.tangent firstGradient firstLift.clockDirection (firstBasis column)
  let lastDirections := fun column => Transversal.tangent lastGradient lastLift.clockDirection (lastBasis column)
  let firstX := firstDirections 0
  let firstY := firstDirections 1
  let lastX := lastDirections 0
  let lastY := lastDirections 1
  let firstArea := Fraction.abs ((firstX.cross firstY).dot firstGradient) / firstGradient.quadrance
  let lastArea := Fraction.abs ((lastX.cross lastY).dot lastGradient) / lastGradient.quadrance
  let gradients := fun axis => pair.polynomialChange (equation.coordinateDerivative axis)
  let tangents := pair.pulledTangentDifference firstRanges lastRanges firstMatrix lastMatrix
  let areas := (Transversal.signedFrameAreaDifference firstGradient lastGradient firstX firstY lastY
    gradients (tangents 0) (tangents 1)).magnitude
  refine ⟨⟨⟨firstArea, lastArea⟩, areas⟩, ?_, ?_, ?_⟩
  · dsimp only [firstArea, firstX, firstY, firstDirections, firstBasis, firstGradient, firstJet]
    rw [firstOriginal]
    rfl
  · dsimp only [lastArea, lastX, lastY, lastDirections, lastBasis, lastGradient, lastJet]
    rw [lastOriginal]
    rfl
  · have firstGradientRead : PolynomialJet.gradient firstRanges 2 firstSample.point = firstGradient := by
      change _ = PolynomialJet.gradient firstJet.2.1 2 firstSample.point
      rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
    have lastGradientRead : PolynomialJet.gradient lastRanges 2 lastSample.point = lastGradient := by
      change _ = PolynomialJet.gradient lastJet.2.1 2 lastSample.point
      rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
    have firstClock := firstSample.gradient_dot_clockDirection_pos firstRanges
      (Nat.le_add_right firstLift.interiorDepth firstExtra)
    have lastClock := lastSample.gradient_dot_clockDirection_pos lastRanges
      (Nat.le_add_right lastLift.interiorDepth lastExtra)
    have firstQuadrance : 0 < firstGradient.quadrance := Vector3.Rational.quadrance_pos _ (fun zero =>
      firstClock.ne' (by rw [firstGradientRead, zero]; exact Vector3.dot_zero_left _))
    have lastQuadrance : 0 < lastGradient.quadrance := Vector3.Rational.quadrance_pos _ (fun zero =>
      lastClock.ne' (by rw [lastGradientRead, zero]; exact Vector3.dot_zero_left _))
    have gradientPaid (axis : Fin 3) :
        (gradients axis).Contains (spatialCoordinate (lastGradient.sub firstGradient) axis) := by
      have paid := pair.polynomialChange_contains (equation.coordinateDerivative axis)
      change (gradients axis).Contains (spatialCoordinate
        ((PolynomialJet.gradient lastJet.2.1 2 lastSample.point).sub
          (PolynomialJet.gradient firstJet.2.1 2 firstSample.point)) axis)
      rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
      have axes : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
      rcases axes axis with rfl | rfl | rfl <;> exact paid
    have tangentPaid (column : Fin 2) (axis : Fin 3) : (tangents column axis).Contains
        (spatialCoordinate ((lastDirections column).sub (firstDirections column)) axis) := by
      have paid := pair.pulledTangentDifference_contains firstRanges lastRanges firstMatrix lastMatrix column
        firstClock.ne' lastClock.ne' axis
      dsimp only at paid
      rw [firstGradientRead, lastGradientRead] at paid
      exact paid
    have areaPaid := Transversal.correctedFrameArea_gap_le firstGradient lastGradient firstX lastX firstY lastY
      gradients (tangents 0) (tangents 1) firstQuadrance lastQuadrance gradientPaid (tangentPaid 0) (tangentPaid 1)
    exact areaPaid

/-- Bound the change of the original corrected cross-product area coefficients at one common tag.

The two actual derivative banks read the original gradient samples. The
ambient pair pays their signed changes, and the native frame comparison
pays both corrected tangent changes. The original positive clock pairings
make the exact gradient quadrances positive. -/
public def nativeFrameAreaComparisonAt (before : Placed beforeTarget points) (after : Placed afterTarget points)
    (firstRows : TargetFaceRows first firstIndex before.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex after.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (before.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (after.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra firstQuarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra lastQuarter) (tag : ConvexWeights) :
    let firstJet := firstReading.faceJet firstIndex
    let lastJet := lastReading.faceJet lastIndex
    let beforeSample := before.nativeCrossingAt firstRows firstJet.1 tag firstExtra
    let afterSample := after.nativeCrossingAt lastRows lastJet.1 tag lastExtra
    let beforeGradient := PolynomialJet.gradient firstJet.2.1 2 beforeSample.point
    let afterGradient := PolynomialJet.gradient lastJet.2.1 2 afterSample.point
    let beforeFirst := before.nativeTangentAt firstRows firstExpressions firstReading tag 0
    let beforeSecond := before.nativeTangentAt firstRows firstExpressions firstReading tag 1
    let afterFirst := after.nativeTangentAt lastRows lastExpressions lastReading tag 0
    let afterSecond := after.nativeTangentAt lastRows lastExpressions lastReading tag 1
    { allowance : Rational // Fraction.abs
      (Fraction.abs ((afterFirst.cross afterSecond).dot afterGradient) / afterGradient.quadrance -
        Fraction.abs ((beforeFirst.cross beforeSecond).dot beforeGradient) / beforeGradient.quadrance) ≤ allowance } :=
  by
    intro firstJet lastJet beforeSample afterSample beforeGradient afterGradient
      beforeFirst beforeSecond afterFirst afterSecond
    let areas := before.frameAreaComparisonOfCrossings after firstRows lastRows firstExpressions lastExpressions
      firstReading lastReading tag beforeSample afterSample rfl rfl (beforeSample.affinePair afterSample)
    refine ⟨areas.val.2, ?_⟩
    have paid := areas.property.2.2
    rw [areas.property.1, areas.property.2.1] at paid
    exact paid

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed
