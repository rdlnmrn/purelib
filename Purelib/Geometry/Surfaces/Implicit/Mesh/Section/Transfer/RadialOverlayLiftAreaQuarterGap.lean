module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaQuarterNormal
-- The original clipped-calibration constructor supplies the retained fee readback.
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Transversal.Calibration.Comparison
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialDensity
-- Identifying the retained sample readings uses the original lift and tangent producers.
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLift
import Purelib.LinearAlgebra.Coordinates3.Vector.Rational
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftCellsSpatial
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.AffineOffsetComparisonNormalQuarter
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed curvature variation of an actual common-overlay leaf -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Fin (divNat)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles.BoxRefinement (HalfspaceClip)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights)
open FaceLift.CrossingSample (AffinePair)
open Transversal (WeightedInput)
open Projection (Placed)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {before : OverlapBoundary.Face first center} {after : OverlapBoundary.Face last center}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {quarter : QuarterPeriod.Quadrature}
  {lines : List (Canonical × Canonical)} {clip : HalfspaceClip lines referenceTriangle}

namespace Projection.Placed

variable {sampleInput : SectionInput box} {sampleMesh : Prepared sampleInput equation}
  {sampleIndex : Fin sampleMesh.flat.faceCount} {sampleTarget : OverlapBoundary.Face sampleMesh center}
  {sampleSpatial sampleExtra : Nat}

/-- The original native crossing type at the selected common tag. -/
public abbrev NativeSampleAt (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter) (tag : ConvexWeights) :=
  type_of% (placed.nativeCrossingAt rows (reading.faceJet sampleIndex).1 tag sampleExtra)

/-- Evaluate the original quarter quadrature from the supplied retained native crossing. -/
private def quarterReadingOfSample (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter) (tag : ConvexWeights)
    (sample : placed.NativeSampleAt rows reading tag) : Rational :=
  let native := reading.faceJet sampleIndex
  let period := sample.preparePeriodDensity native.2.2 (Nat.le_add_right _ _)
  Cell.taggedReading quarter.cells period.val

/-- The shared quarter evaluation reads the same value as the original native entry. -/
private theorem quarterReadingOfSample_original (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter) (tag : ConvexWeights)
    (sample : placed.NativeSampleAt rows reading tag)
    (original : sample = placed.nativeCrossingAt rows (reading.faceJet sampleIndex).1 tag sampleExtra) :
    placed.quarterReadingOfSample rows reading tag sample = placed.quarterAt rows reading tag := by
  rw [original]
  rfl

/-- Read the original jet, uncorrected chart directions and transversal at this retained crossing. -/
private def nativeInputOfSample (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter) (tag : ConvexWeights)
    (sample : placed.NativeSampleAt rows reading tag) : WeightedInput :=
  let native := reading.faceJet sampleIndex
  sample.weightedPeriodInput (seed := native.1) native.2.2 (placed.liftAt_cell rows native.1 tag) 1 0

/-- The original interior clock keeps the sampled derivative and frame nonzero. -/
private theorem nativeInputOfSample_regular (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter) (tag : ConvexWeights)
    (sample : placed.NativeSampleAt rows reading tag) :
    let value := placed.nativeInputOfSample rows reading tag sample
    value.gradient.dot value.transversal ≠ 0 ∧
      Vector3.determinant value.first value.second value.transversal ≠ 0 := by
  let native := reading.faceJet sampleIndex
  let lift := placed.liftAt rows native.1 tag
  let ranges : DerivativeRanges equation (sampleInput.partition.leaves.get (divNat lift.cell)) :=
    (placed.liftAt_cell rows native.1 tag).symm ▸ native.2.1
  have same : PolynomialJet.gradient ranges 2 sample.point = PolynomialJet.gradient native.2.1 2 sample.point := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have pivot := sample.gradient_dot_clockDirection_pos ranges (Nat.le_add_right _ _)
  have interior := sample.clock_interior (Nat.le_add_right _ _)
  unfold nativeInputOfSample
  rw [sample.weightedPeriodInput_eq]
  exact ⟨(same ▸ pivot).ne', lift.chartFrame_ne_zero _ interior.1 interior.2⟩

/-- The same actual crossing inputs recover the retained quarter reading at every original auxiliary tag. -/
private theorem nativeInputOfSample_read (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter) (tag : ConvexWeights)
    (sample : placed.NativeSampleAt rows reading tag) :
    placed.quarterReadingOfSample rows reading tag sample =
      Cell.taggedReading quarter.cells (placed.nativeInputOfSample rows reading tag sample).readPeriod := by
  unfold quarterReadingOfSample
  apply Cell.taggedReading_congr
  intro cell _
  unfold nativeInputOfSample WeightedInput.readPeriod
  rw [sample.weightedPeriodInput_eq]
  exact (sample.preparePeriodDensity (reading.faceJet sampleIndex).2.2 (Nat.le_add_right _ _)).property cell.start

/-- Read the corrected common area times the ambient normal quarter from this shared crossing. -/
private theorem clipNormalQuarter_ofSample (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights)
    (sample : placed.NativeSampleAt rows reading (clipTag clip child localTag))
    (original : sample = placed.nativeCrossingAt rows (reading.faceJet sampleIndex).1
      (clipTag clip child localTag) sampleExtra) :
    let value := placed.nativeInputOfSample rows reading (clipTag clip child localTag) sample
    (placed.clipNormalQuarter rows expressions reading child localTag).val.1 =
      (Fraction.abs (placed.clipJacobian rows expressions child localTag) *
        Transversal.frameAreaScale value.gradient value.transversal value.first value.second) *
          Transversal.normalQuarter quarter value.gradient value.hessian := by
  rw [original]
  unfold nativeInputOfSample
  rw [FaceLift.CrossingSample.weightedPeriodInput_eq]
  change Fraction.abs (placed.clipJacobian rows expressions child localTag) *
    (placed.normalQuarterAt rows reading (clipTag clip child localTag)).val.1 = _
  rw [placed.normalQuarterAt_eq]
  ring1

/-- Read the signed native-to-normal period defect using the already retained common crossing. -/
private def clipNormalDefectOfSample (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (expressions : RationalMap.Expressions (placed.2.coordinateMap rows))
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights)
    (sample : placed.NativeSampleAt rows reading (clipTag clip child localTag))
    (original : sample = placed.nativeCrossingAt rows (reading.faceJet sampleIndex).1
      (clipTag clip child localTag) sampleExtra) :
    {defect : Rational // placed.clipQuarterDensity rows expressions reading child localTag -
      (placed.clipNormalQuarter rows expressions reading child localTag).val.1 = defect} := by
  let tag := clipTag clip child localTag
  let value := placed.nativeInputOfSample rows reading tag sample
  let jacobian := Fraction.abs (placed.clipJacobian rows expressions child localTag)
  have regular := placed.nativeInputOfSample_regular rows reading tag sample
  let defect := Transversal.evaluatedNormalQuarterDefect quarter value.gradient value.transversal
    value.first value.second value.hessian regular.1 regular.2
  refine ⟨jacobian * defect.val, ?_⟩
  let normal := Transversal.normalQuarter quarter value.gradient value.hessian
  let area := Transversal.frameAreaScale value.gradient value.transversal value.first value.second
  rw [placed.clipNormalQuarter_ofSample rows expressions reading child localTag sample original,
    placed.clipQuarterDensity_eq]
  rw [← placed.quarterReadingOfSample_original rows reading tag sample original,
    placed.nativeInputOfSample_read rows reading tag sample]
  change jacobian * Cell.taggedReading quarter.cells value.readPeriod - (jacobian * area) * normal = _
  rw [show jacobian * Cell.taggedReading quarter.cells value.readPeriod - (jacobian * area) * normal =
    jacobian * (Cell.taggedReading quarter.cells value.readPeriod - area * normal) by ring1]
  exact congrArg (fun correction => jacobian * correction) defect.property

/-- Compare the two normal references using the supplied original paired sample data. -/
private def normalReferenceComparisonOfSamples (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter) (tag : ConvexWeights)
    (firstSample : firstPlaced.NativeSampleAt firstRows firstReading tag)
    (lastSample : lastPlaced.NativeSampleAt lastRows lastReading tag)
    (pair : AffinePair firstSample lastSample) :
    let firstJet := firstReading.faceJet firstIndex
    let lastJet := lastReading.faceJet lastIndex
    {bound : Rational // Fraction.abs
      (Transversal.normalQuarter quarter (PolynomialJet.gradient lastJet.2.1 2 lastSample.point)
        (lastJet.2.2.hessian 2 lastSample.point) -
      Transversal.normalQuarter quarter (PolynomialJet.gradient firstJet.2.1 2 firstSample.point)
        (firstJet.2.2.hessian 2 firstSample.point)) ≤ bound} := by
  intro firstJet lastJet
  let firstLift := firstPlaced.liftAt firstRows firstJet.1 tag
  let lastLift := lastPlaced.liftAt lastRows lastJet.1 tag
  let firstJets : Σ ranges : DerivativeRanges equation (firstInput.partition.leaves.get (divNat firstLift.cell)),
      PolynomialJet ranges := (firstPlaced.liftAt_cell firstRows firstJet.1 tag).symm ▸ firstJet.2
  let lastJets : Σ ranges : DerivativeRanges equation (lastInput.partition.leaves.get (divNat lastLift.cell)),
      PolynomialJet ranges := (lastPlaced.liftAt_cell lastRows lastJet.1 tag).symm ▸ lastJet.2
  let saved := pair.normalQuarterVariation quarter firstJets.2 lastJets.2
    (Nat.le_add_right firstLift.interiorDepth firstExtra) (Nat.le_add_right lastLift.interiorDepth lastExtra)
  refine ⟨saved.val, ?_⟩
  have firstGradient : PolynomialJet.gradient firstJets.1 2 firstSample.point =
      PolynomialJet.gradient firstJet.2.1 2 firstSample.point := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have lastGradient : PolynomialJet.gradient lastJets.1 2 lastSample.point =
      PolynomialJet.gradient lastJet.2.1 2 lastSample.point := by
    rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have firstHessian : firstJets.2.hessian 2 firstSample.point = firstJet.2.2.hessian 2 firstSample.point := by
    rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original]
  have lastHessian : lastJets.2.hessian 2 lastSample.point = lastJet.2.2.hessian 2 lastSample.point := by
    rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original]
  have firstRead := congrArg₂ (Transversal.normalQuarter quarter) firstGradient firstHessian
  have lastRead := congrArg₂ (Transversal.normalQuarter quarter) lastGradient lastHessian
  refine (show _ = _ from congrArg Fraction.abs
    (congrArg₂ (fun a b : Rational => a - b) lastRead.symm firstRead.symm)).trans_le ?_
  exact saved.property

/-- Compare the two normal quarter references using the actual paired spatial crossing samples. -/
public def nativeNormalReferenceComparisonAt (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter) (tag : ConvexWeights) :
    let firstJet := firstReading.faceJet firstIndex
    let lastJet := lastReading.faceJet lastIndex
    let firstSample := firstPlaced.nativeCrossingAt firstRows firstJet.1 tag firstExtra
    let lastSample := lastPlaced.nativeCrossingAt lastRows lastJet.1 tag lastExtra
    {bound : Rational // Fraction.abs
      (Transversal.normalQuarter quarter (PolynomialJet.gradient lastJet.2.1 2 lastSample.point)
        (lastJet.2.2.hessian 2 lastSample.point) -
      Transversal.normalQuarter quarter (PolynomialJet.gradient firstJet.2.1 2 firstSample.point)
        (firstJet.2.2.hessian 2 firstSample.point)) ≤ bound} :=
  let firstSample := firstPlaced.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra
  let lastSample := lastPlaced.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra
  normalReferenceComparisonOfSamples firstPlaced lastPlaced firstRows lastRows firstReading lastReading tag
    firstSample lastSample (firstSample.affinePair lastSample)

/-- Compare one cached original quarter with its actual retagged sample using both evaluated frames.

Both samples retain the original face and jet. The finite motion bound
uses the actual determinant and Gaussian changes at these two tags,
with one reference reading at the larger actual positive determinant. The retagged crossing is supplied.
-/
public def quarterRetagBoundOfSample (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter)
    (row column : Fin ((reading.faces.get sampleIndex).2.cells.length)) (tag : ConvexWeights)
    (crossing : placed.NativeSampleAt rows reading tag)
    (originalCrossing : crossing = placed.nativeCrossingAt rows (reading.faceJet sampleIndex).1 tag sampleExtra) :
    {bound : Rational // Fraction.abs (placed.quarterAt rows reading tag -
      (((reading.faces.get sampleIndex).2.samples.get row).get column).quarterRead) ≤ bound} := by
  let face := reading.faces.get sampleIndex
  let old := (face.2.samples.get row).get column
  let early := old.periodInput 0
  let late := placed.nativeInputOfSample rows reading tag crossing
  have firstRegular := (old.periodInput_regular 0).2
  have lastRegular := (placed.nativeInputOfSample_regular rows reading tag crossing).2
  let payment := early.compareQuarter late quarter firstRegular lastRegular
  have original : old.quarterRead = Cell.taggedReading quarter.cells early.readPeriod := by
    rw [old.quarterRead_eq]
    apply Cell.taggedReading_congr
    intro cell _
    dsimp only [early, Transversal.WeightedInput.readPeriod]
    rw [old.periodInput_eq, old.crossing.weightedPeriodInput_eq]
    exact old.period_eq cell.start
  have current : placed.quarterAt rows reading tag = Cell.taggedReading quarter.cells late.readPeriod := by
    rw [← placed.quarterReadingOfSample_original rows reading tag crossing originalCrossing]
    exact placed.nativeInputOfSample_read rows reading tag crossing
  refine ⟨payment.val, ?_⟩
  change Fraction.abs (placed.quarterAt rows reading tag - old.quarterRead) ≤ _
  rw [current, original]
  exact payment.property

/-- Compare a cached original quarter and the selected retagged crossing. -/
public def quarterRetagBound (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter)
    (row column : Fin ((reading.faces.get sampleIndex).2.cells.length)) (tag : ConvexWeights) :
    {bound : Rational // Fraction.abs (placed.quarterAt rows reading tag -
      (((reading.faces.get sampleIndex).2.samples.get row).get column).quarterRead) ≤ bound} :=
  let crossing := placed.nativeCrossingAt rows (reading.faceJet sampleIndex).1 tag sampleExtra
  placed.quarterRetagBoundOfSample rows reading row column tag crossing rfl

end Projection.Placed

/-- Read the corrected area and ambient normal variation from one retained pair of original crossings. -/
private def pairedClipNormalQuarterGapOfSamples (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights)
    (firstSample : firstPlaced.NativeSampleAt firstRows firstReading (clipTag clip child localTag))
    (lastSample : lastPlaced.NativeSampleAt lastRows lastReading (clipTag clip child localTag))
    (firstOriginal : firstSample =
      firstPlaced.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1
        (clipTag clip child localTag) firstExtra)
    (lastOriginal : lastSample =
      lastPlaced.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 (clipTag clip child localTag) lastExtra) :
    {bound : Rational // Fraction.abs
      ((lastPlaced.clipNormalQuarter lastRows lastExpressions lastReading child localTag).val.1 -
        (firstPlaced.clipNormalQuarter firstRows firstExpressions firstReading child localTag).val.1) ≤ bound} := by
  let tag := clipTag clip child localTag
  let firstInput := firstPlaced.nativeInputOfSample firstRows firstReading tag firstSample
  let lastInput := lastPlaced.nativeInputOfSample lastRows lastReading tag lastSample
  have firstRegular := (firstPlaced.nativeInputOfSample_regular firstRows firstReading tag firstSample).1
  have lastRegular := (lastPlaced.nativeInputOfSample_regular lastRows lastReading tag lastSample).1
  have firstPositive : 0 < firstInput.gradient.quadrance := Vector3.Rational.quadrance_pos _
    (fun zero => firstRegular (by dsimp only [firstInput] at zero; rw [zero]; exact Vector3.dot_zero_left _))
  have lastPositive : 0 < lastInput.gradient.quadrance := Vector3.Rational.quadrance_pos _
    (fun zero => lastRegular (by dsimp only [lastInput] at zero; rw [zero]; exact Vector3.dot_zero_left _))
  let comparison := firstInput.comparePulledNormalQuarter lastInput quarter
    (firstPlaced.clipJacobian firstRows firstExpressions child localTag)
    (lastPlaced.clipJacobian lastRows lastExpressions child localTag) firstPositive lastPositive
  refine ⟨comparison.val, ?_⟩
  rw [firstPlaced.clipNormalQuarter_ofSample firstRows firstExpressions firstReading child localTag
    firstSample firstOriginal, lastPlaced.clipNormalQuarter_ofSample lastRows lastExpressions lastReading
      child localTag lastSample lastOriginal]
  exact comparison.property

/-- Bound both calibrated curvature densities at the same retained common clip tag.

The ambient part uses the evaluated Gaussian scalars and normalized
gradient quadrances. The area part uses the evaluated corrected frames
in the common coordinates.
-/
public def pairedClipNormalQuarterGap (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    {bound : Rational // Fraction.abs
      ((lastPlaced.clipNormalQuarter lastRows lastExpressions lastReading child localTag).val.1 -
        (firstPlaced.clipNormalQuarter firstRows firstExpressions firstReading child localTag).val.1) ≤ bound} :=
  let tag := clipTag clip child localTag
  let firstSample := firstPlaced.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra
  let lastSample := lastPlaced.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra
  pairedClipNormalQuarterGapOfSamples firstPlaced lastPlaced firstRows lastRows firstExpressions lastExpressions
    firstReading lastReading child localTag firstSample lastSample rfl rfl

/-- Evaluate the original quarter quadrature from a supplied weighted input using fast balanced quadrature. -/
private def quarterReadingOfInput (input : WeightedInput) (quarter : QuarterPeriod.Quadrature) : Rational :=
  gaussian input.gradient input.hessian *
    quarter.densityFast (Transversal.gram input.gradient input.transversal input.first input.second).determinant

/-- Fast quarter evaluation from the shared weighted input equals the original tagged quadrature. -/
private theorem quarterReadingOfInput_eq
    {sampleInput : SectionInput box} {sampleMesh : Prepared sampleInput equation}
    {sampleIndex : Fin sampleMesh.flat.faceCount} {sampleTarget : OverlapBoundary.Face sampleMesh center}
    {sampleSpatial sampleExtra : Nat}
    (placed : Placed sampleTarget points)
    (rows : TargetFaceRows sampleMesh sampleIndex placed.2.targetImage.corner)
    (reading : CurvatureReading sampleMesh sampleSpatial sampleExtra quarter) (tag : ConvexWeights)
    (sample : placed.NativeSampleAt rows reading tag) :
    quarterReadingOfInput (placed.nativeInputOfSample rows reading tag sample) quarter =
      placed.quarterReadingOfSample rows reading tag sample := by
  unfold quarterReadingOfInput
  rw [quarter.densityFast_eq, placed.nativeInputOfSample_read rows reading tag sample]
  exact (Transversal.frameQuarter_eq quarter _ _ _ _ _
    (placed.nativeInputOfSample_regular rows reading tag sample).2).symm

/-- Pay the actual difference of signed native quarter masses from two supplied original crossings.

The common leaf magnitude weights the Jacobian, finite period and
ambient/frame variations. The two signed clock defects are subtracted
before taking the magnitude. Values are in twice-area quarter units.
-/
public def pairedNativeLeafQuarterGapOfSamples (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights)
    (firstSample : firstPlaced.NativeSampleAt firstRows firstReading (clipTag clip child localTag))
    (lastSample : lastPlaced.NativeSampleAt lastRows lastReading (clipTag clip child localTag))
    (firstOriginal : firstSample = firstPlaced.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1
      (clipTag clip child localTag) firstExtra)
    (lastOriginal : lastSample = lastPlaced.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1
      (clipTag clip child localTag) lastExtra) :
    {bound : Rational // Fraction.abs (lastPlaced.nativeLeafQuarter lastRows lastReading child localTag -
        firstPlaced.nativeLeafQuarter firstRows firstReading child localTag) ≤ bound} := by
  let area := Fraction.abs (clipDoubleArea clip child)
  let tag := clipTag clip child localTag
  let firstWeighted := firstPlaced.nativeInputOfSample firstRows firstReading tag firstSample
  let lastWeighted := lastPlaced.nativeInputOfSample lastRows lastReading tag lastSample
  have firstRegular := firstPlaced.nativeInputOfSample_regular firstRows firstReading tag firstSample
  have lastRegular := lastPlaced.nativeInputOfSample_regular lastRows lastReading tag lastSample
  let firstJac := firstPlaced.clipJacobian firstRows firstExpressions child localTag
  let lastJac := lastPlaced.clipJacobian lastRows lastExpressions child localTag
  let firstQuarter := quarterReadingOfInput firstWeighted quarter
  let lastQuarter := quarterReadingOfInput lastWeighted quarter
  let firstDefectVal := Transversal.evaluatedNormalQuarterDefect quarter firstWeighted.gradient
    firstWeighted.transversal firstWeighted.first firstWeighted.second firstWeighted.hessian
    firstRegular.1 firstRegular.2
  let lastDefectVal := Transversal.evaluatedNormalQuarterDefect quarter lastWeighted.gradient
    lastWeighted.transversal lastWeighted.first lastWeighted.second lastWeighted.hessian
    lastRegular.1 lastRegular.2
  let firstDefect := Fraction.abs firstJac * firstDefectVal.val
  let lastDefect := Fraction.abs lastJac * lastDefectVal.val
  have firstPositive : 0 < firstWeighted.gradient.quadrance := Vector3.Rational.quadrance_pos _
    (fun zero => firstRegular.1 (by dsimp only [firstWeighted] at zero; rw [zero]; exact Vector3.dot_zero_left _))
  have lastPositive : 0 < lastWeighted.gradient.quadrance := Vector3.Rational.quadrance_pos _
    (fun zero => lastRegular.1 (by dsimp only [lastWeighted] at zero; rw [zero]; exact Vector3.dot_zero_left _))
  let variations := firstWeighted.comparePulledNormalQuarter lastWeighted quarter firstJac lastJac
    firstPositive lastPositive
  let beforeError := (firstPlaced.clipJacobianRange firstRows child).width * Fraction.abs firstQuarter
  let afterError := (lastPlaced.clipJacobianRange lastRows child).width * Fraction.abs lastQuarter
  let periodFee := Fraction.abs (lastDefect - firstDefect)
  refine ⟨area * (afterError + beforeError + periodFee + variations.val), ?_⟩
  let firstNative := firstPlaced.nativeLeafQuarter firstRows firstReading child localTag
  let lastNative := lastPlaced.nativeLeafQuarter lastRows lastReading child localTag
  let firstNormal := firstPlaced.clipNormalQuarter firstRows firstExpressions firstReading child localTag
  let lastNormal := lastPlaced.clipNormalQuarter lastRows lastExpressions lastReading child localTag
  change Fraction.abs (lastNative - firstNative) ≤ _
  let reference := area * (lastNormal.val.1 - firstNormal.val.1)
  have split : lastNative - firstNative = (lastNative - firstNative - reference) + reference := by ring1
  let firstDensity := firstPlaced.clipQuarterDensity firstRows firstExpressions firstReading child localTag
  let lastDensity := lastPlaced.clipQuarterDensity lastRows lastExpressions lastReading child localTag
  have firstDefectProp : firstDensity - firstNormal.val.1 = firstDefect := by
    have h := (firstPlaced.clipNormalDefectOfSample firstRows firstExpressions firstReading child localTag
      firstSample firstOriginal).property
    exact h
  have lastDefectProp : lastDensity - lastNormal.val.1 = lastDefect := by
    have h := (lastPlaced.clipNormalDefectOfSample lastRows lastExpressions lastReading child localTag
      lastSample lastOriginal).property
    exact h
  have periods : Fraction.abs ((lastDensity - firstDensity) - (lastNormal.val.1 - firstNormal.val.1)) ≤ periodFee := by
    have balance : (lastDensity - firstDensity) - (lastNormal.val.1 - firstNormal.val.1) =
        (lastDensity - lastNormal.val.1) - (firstDensity - firstNormal.val.1) := by ring1
    rw [balance, lastDefectProp, firstDefectProp]
  have jacobian : Fraction.abs (lastNative - firstNative - area * (lastDensity - firstDensity)) ≤
      area * (afterError + beforeError) := by
    dsimp only [afterError, beforeError, lastQuarter, firstQuarter]
    rw [quarterReadingOfInput_eq, quarterReadingOfInput_eq,
      lastPlaced.quarterReadingOfSample_original lastRows lastReading tag lastSample lastOriginal,
      firstPlaced.quarterReadingOfSample_original firstRows firstReading tag firstSample firstOriginal]
    exact pairedNativeLeafQuarter_sub_clipQuarter_le firstPlaced lastPlaced firstRows lastRows
      firstExpressions lastExpressions firstReading lastReading child localTag
  have normalProp : Fraction.abs (lastNormal.val.1 - firstNormal.val.1) ≤ variations.val := by
    rw [firstPlaced.clipNormalQuarter_ofSample firstRows firstExpressions firstReading child localTag
      firstSample firstOriginal, lastPlaced.clipNormalQuarter_ofSample lastRows lastExpressions lastReading
        child localTag lastSample lastOriginal]
    exact variations.property
  have calibrated : Fraction.abs (lastNative - firstNative - reference) ≤
      area * (afterError + beforeError + periodFee) := by
    have balance : lastNative - firstNative - reference =
        (lastNative - firstNative - area * (lastDensity - firstDensity)) +
          area * ((lastDensity - firstDensity) - (lastNormal.val.1 - firstNormal.val.1)) := by
      unfold reference
      ring1
    rw [balance]
    apply (abs_add_le_direct _ _).trans
    have nonnegative : 0 ≤ area := Arithmetic.abs_nonneg_direct _
    rw [abs_mul_direct area _, abs_of_nonnegative nonnegative]
    have combined := Arithmetic.add_le_add_direct jacobian
      (Arithmetic.mul_le_mul_of_nonneg_left_direct periods nonnegative)
    exact combined.trans_eq (by ring1)
  have density : Fraction.abs reference ≤ area * variations.val := by
    unfold reference
    have positive : 0 ≤ area := Arithmetic.abs_nonneg_direct _
    rw [abs_mul_direct, abs_of_nonnegative positive]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct normalProp positive
  rw [split]
  exact (abs_add_le_direct _ _).trans
    ((Arithmetic.add_le_add_direct calibrated density).trans_eq (by ring1))

/-- Construct the two original crossings once and pay their signed native leaf difference. -/
public def pairedNativeLeafQuarterGap (firstPlaced : Placed before points)
    (lastPlaced : Placed after points)
    (firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner)
    (firstExpressions : RationalMap.Expressions (firstPlaced.2.coordinateMap firstRows))
    (lastExpressions : RationalMap.Expressions (lastPlaced.2.coordinateMap lastRows))
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights) :
    {bound : Rational // Fraction.abs (lastPlaced.nativeLeafQuarter lastRows lastReading child localTag -
        firstPlaced.nativeLeafQuarter firstRows firstReading child localTag) ≤ bound} :=
  let tag := clipTag clip child localTag
  let firstSample := firstPlaced.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra
  let lastSample := lastPlaced.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra
  pairedNativeLeafQuarterGapOfSamples firstPlaced lastPlaced firstRows lastRows firstExpressions lastExpressions
    firstReading lastReading child localTag firstSample lastSample rfl rfl

namespace Projection.Placed

variable {meshInput : SectionInput box} {mesh : Prepared meshInput equation} {index : Fin mesh.flat.faceCount}
  {target : OverlapBoundary.Face mesh center} {spatial extra : Nat}

/-- Compare original cached density with the retagged density using the same native twice-area weight. -/
public theorem nativeLeafQuarter_sub_cached_le (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner)
    (reading : CurvatureReading mesh spatial extra quarter)
    (child : Fin clip.work.leaves.length) (localTag : ConvexWeights)
    (row column : Fin ((reading.faces.get index).2.cells.length))
    (inside : placed.nativeCellContains rows (reading.faces.get index).2 row column (clipTag clip child localTag))
    (refined : 0 < extra) (deep : spatial ≤ extra) :
    let face := reading.faces.get index
    let weight := Fraction.abs (placed.nativeLeafDoubleArea rows child)
    let cached := ((face.2.samples.get row).get column).quarterRead
    Fraction.abs (placed.nativeLeafQuarter rows reading child localTag - weight * cached) ≤
      weight * (face.1.quarterMotionRate face.2.jet * (1 / 2 : Rational) ^ spatial) := by
  intro face weight cached
  let tag := clipTag clip child localTag
  let moved := placed.quarterAt rows reading tag
  have read : placed.nativeLeafQuarter rows reading child localTag = weight * moved :=
    placed.nativeLeafQuarter_eq rows reading child localTag
  rw [read, show weight * moved - weight * cached = weight * (moved - cached) by ring1, abs_mul_direct]
  have positive : 0 ≤ weight := Arithmetic.abs_nonneg_direct _
  rw [abs_of_nonnegative positive]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (placed.quarterAt_cellGap_le rows reading tag row column inside refined deep) positive

end Projection.Placed

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
