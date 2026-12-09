module

import Purelib.Data.Rat.Fraction.Field

import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Path.Primitive
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Integration.Partition.Affine.Normalization
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.RationalFunctions.Curve.Logarithm.Angular.Primitive

/-!
# Retained angular source covers and canonical output comparisons

Original complex-word projections, physical cover controllers and
independent canonical scanner outputs retain their exact construction
operands and completed comparison values.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

open Purelib
open Purelib.Data
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational.Plane
open Purelib.Riemann.Periods

variable {curve : RationalCurve} {start stop : Rational} {first : BranchAt curve}
  {targets : List (BranchAt curve)}

section CoverOutputs

variable {prepared : Turning.Prepared curve start stop}
    {word : Oriented prepared.differential first targets}
    {positions : List (Fin targets.length)} {positionsOriginal : positions = word.positions}
    {partials : Data.Vector (DensePolynomial Rational) 2}
    {partialsOriginal : partials = prepared.edge.derivatives}
    {raw : RationalPolynomial} {rawOriginal : raw = prepared.turningExpression partials 1}
    {defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0}
    {singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]}
    {firstOriginal : first.time = start} {lastOriginal : (terminal word).time = stop}
    {factor : Rational} {factorOriginal : factor = (stop - start)⁻¹} {spanNonzero : stop - start ≠ 0}
    {parameter tangent : Fin targets.length → Rational → Rational}
    {parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start)}
    {tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re}
    {inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1}
    {tangentBound displacementBound remainderBound : Fin targets.length → Rational}
    {tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index}
    {displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2}
    {remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4}
    {path : PrimitivePath (BranchAt.output first) (BranchAt.output (terminal word))}
    {pathOriginal : path = primitiveTo word (terminal word) rfl} {integral : PrimitivePath.Integral path}
    {sourceGeometric referenceGeometric projected : GeometricApproximation}
    {sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs}
    {sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name}
    {comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal}
    {projectionOriginal : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj)}

    {interval : Interval.Bounds} {cover : Turn.Path.Cover prepared.edge interval}
    {leaves : List (Turn.Path.Cover.Leaf prepared.edge)}
    {physical : Fin leaves.length → Partition.Interval} {floor upper numeratorFactor : Rational}
    {bank : Turning.Prepared.CoverSources prepared interval cover leaves physical raw floor upper numeratorFactor}
    {referenceGeometricOriginal : referenceGeometric = bank.whole.program.geometric}
    {sourceMeaning :
  Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name bank.output.name}
    (sourceMeaningOriginal : sourceMeaning = imaginary_whole_outputs_ofObservations prepared word
  positions positionsOriginal partials partialsOriginal raw rawOriginal
  floor upper ((stop - start) ^ 2 * numeratorFactor) bank.whole defined singletons
  firstOriginal lastOriginal factor factorOriginal spanNonzero parameter tangent parameterOriginal tangentOriginal
  inside tangentBound displacementBound remainderBound tangent_le displacement remainder
  path pathOriginal integral sourceGeometric referenceGeometric projected sourceOriginal sourceComparison
  comparisonOriginal projectionOriginal bank.output bank.output_original referenceGeometricOriginal)
    {initial : interval.lower = start} {terminal : interval.upper = stop} {proper : start < stop}
    {reciprocal : Rational} {reciprocalOriginal : reciprocal = (stop - start)⁻¹}
    {normalized : List Partition.Interval} {countOriginal : normalized.length = leaves.length}
    {normalizedOriginal : ∀ index : Fin normalized.length, normalized[index.val]'index.isLt =
  Partition.Affine.normalize ⟨start, stop⟩ reciprocal reciprocalOriginal (physical (Fin.cast countOriginal index))}
    {coverWord : List RefinementProgram} {coverWordOriginal : coverWord = bank.word}
    {leafOutput : CoherentNamed} {leafOutputOriginal : leafOutput = RefinementProgram.outputSum coverWord}
    {leafGeometric : GeometricApproximation}
    {leafGeometricOriginal : leafGeometric = RefinementProgram.geometricSum coverWord}
    {coverComparison : Equivalence.NamedEquivalent bank.output.name leafOutput.name}
    (coverComparisonOriginal : coverComparison = bank.output_equivalent_ofObservations
  partials partialsOriginal rawOriginal initial terminal proper defined reciprocal reciprocalOriginal
  normalized countOriginal normalizedOriginal coverWord coverWordOriginal leafOutput leafOutputOriginal
  referenceGeometric leafGeometric referenceGeometricOriginal leafGeometricOriginal
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0)))

include sourceMeaningOriginal coverComparisonOriginal in
/-- Adopt the same original complex-word projection and its genuine exhaustive physical-cover comparison.

The signed source word retains its original path, Integral, maps, C1
bounds, source folds and completed controller. The retained cover supplies
the same whole affine source and output together with ordered leaf heads
and both whole geometries. Exact constructor equations certify both paid
controllers; only those completed values are composed, in their original
order, without preparing a source, head, fold, scan or comparison again.
-/
def imaginary_cover_outputs_ofObservations :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name leafOutput.name := by
  let retainedSource := Eq.ndrec (motive := fun _ :
      Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name bank.output.name =>
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name bank.output.name)
    sourceMeaning sourceMeaningOriginal
  let retainedCover := Eq.ndrec (motive := fun _ :
      Equivalence.NamedEquivalent bank.output.name leafOutput.name =>
    Equivalence.NamedEquivalent bank.output.name leafOutput.name) coverComparison coverComparisonOriginal
  exact ⟨retainedSource.1, retainedSource.2.trans retainedCover⟩

include sourceMeaningOriginal coverComparisonOriginal in
/-- The complete adopted pair is the original left-associated source-to-cover value on the same paid controllers. -/
theorem imaginary_cover_outputs_ofObservations_original :
    imaginary_cover_outputs_ofObservations sourceMeaningOriginal coverComparisonOriginal =
      (sourceMeaning.1, sourceMeaning.2.trans coverComparison) := by
  cases sourceMeaningOriginal
  cases coverComparisonOriginal
  rfl

section CanonicalOutputs

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic renaming CoefficientPolynomial → ScalarPolynomial
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Chain
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Approximation.Gaussian.Coherent
open Line.Radial (CellPrograms)
open Line.Radial.Diamond (Source)
open Line.Radial.Diamond.Source
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {stageCount : Nat}
    {stageCurves : Fin stageCount → Fin 2 → RationalCurve}
    {stageIntervals : Fin stageCount → Fin 2 → Interval.Bounds}
    {stagePreparations : ∀ occurrence side,
  Prepared (stageCurves occurrence side) (stageIntervals occurrence side).lower (stageIntervals occurrence side).upper}
    {stageImaginary : Fin stageCount → Bool}
    {stagePartials : Fin stageCount → Fin 2 → VectorData CoordinatePolynomial 2}
    {stagePartials_original : ∀ occurrence side,
  stagePartials occurrence side = (stagePreparations occurrence side).edge.derivatives}
    {stagePivots stageTransverses stagePivotDerivatives stageTransverseDerivatives : Fin stageCount → Fin 2 →
  CoordinatePolynomial}
    {stagePivots_original : ∀ occurrence side, stagePivots occurrence side =
  if stageImaginary occurrence then (stagePreparations occurrence side).edge.imagPart else
    (stagePreparations occurrence side).edge.realPart}
    {stageTransverses_original : ∀ occurrence side, stageTransverses occurrence side =
  if stageImaginary occurrence then -(stagePreparations occurrence side).edge.realPart else
    (stagePreparations occurrence side).edge.imagPart}
    {stagePivotDerivatives_original : ∀ occurrence side,
  stagePivotDerivatives occurrence side = Dense.Derivative.derivative (stagePivots occurrence side)}
    {stageTransverseDerivatives_original : ∀ occurrence side,
  stageTransverseDerivatives occurrence side = Dense.Derivative.derivative (stageTransverses occurrence side)}
    {stageRadii stageFactors : Fin stageCount → Rational}
    {stageFactors_original : ∀ occurrence, stageFactors occurrence = 1 / (2 * stageRadii occurrence)}
    {stageCells : ∀ occurrence,
  Turn.Path.HalfPlane (stagePreparations occurrence 0).edge (stageIntervals occurrence 0)}
    {stageSourcePivots_original : ∀ occurrence, stagePivots occurrence 0 = (stageCells occurrence).pivot}
    {stageSourceTransverses_original : ∀ occurrence, stageTransverses occurrence 0 = (stageCells
  occurrence).transverse}
    {stageFirstPoints stageLastPoints : Fin stageCount → Canonical}
    {stageFirstPoints_original : ∀ occurrence,
  stageFirstPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).lower}
    {stageLastPoints_original : ∀ occurrence,
  stageLastPoints occurrence = (stageCurves occurrence 0).point (stageIntervals occurrence 0).upper}
    {stageDefined : ∀ occurrence time,
  (stageIntervals occurrence 0).Contains time → (stageCurves occurrence 0).denominatorAt time ≠ 0}
    {stageChords_original : ∀ occurrence, stageCurves occurrence 1 =
  Line.segment (stageFirstPoints occurrence) (stageLastPoints occurrence)}
    {stageChordIntervals_original : ∀ occurrence,
  stageIntervals occurrence 1 = (⟨0, 1, Data.Rat.Fraction.Order.Arithmetic.instZeroLEOneClass.zero_le_one⟩ :
      Interval.Bounds)}
    {stageValues : ∀ occurrence side, Quotient.Values (stageTransverses occurrence side) (stagePivots occurrence
  side)
  (stageTransverseDerivatives occurrence side) (stagePivotDerivatives occurrence side) (stageIntervals occurrence side)}
    {stageFloors : Fin stageCount → Fin 2 → Rational}
    {stageSourceFloors_original : ∀ occurrence, stageFloors occurrence 0 =
  (stageCells occurrence).pivotCertificate.squaredFloor}
    {stageChordFloors_original : ∀ occurrence, stageFloors occurrence 1 =
  min ((if stageImaginary occurrence then (stageFirstPoints occurrence).im else (stageFirstPoints occurrence).re) ^ 2)
    ((if stageImaginary occurrence then (stageLastPoints occurrence).im else (stageLastPoints occurrence).re) ^ 2)}
    {stageRadiusBounds : ∀ occurrence,
  Turn.Path.HalfPlane.ratioRadius (stageValues occurrence 0).numeratorBounds (stageFloors occurrence 0) ≤ stageRadii
    occurrence}
    {stagePrograms : Fin stageCount → Fin 2 → RefinementProgram}
    {stageCommon : Fin stageCount → RefinementProgram}
    {stageSourceHeads stageTargetHeads : Fin stageCount → CoherentNamed}
    {stageSourceGeometric stageTargetGeometric : Fin stageCount → GeometricApproximation}
    {stageSourceHeads_original : ∀ occurrence, stageSourceHeads occurrence = (stagePrograms occurrence 0).output}
    {stageTargetHeads_original : ∀ occurrence, stageTargetHeads occurrence = (stagePrograms occurrence 1).output}
    {stageSourceGeometric_original : ∀ occurrence,
  stageSourceGeometric occurrence = (stagePrograms occurrence 0).geometric}
    {stageTargetGeometric_original : ∀ occurrence,
  stageTargetGeometric occurrence = (stagePrograms occurrence 1).geometric}
    {stageRaw : Fin stageCount → RationalPolynomial}
    {stageRawOriginal : ∀ index, stageRaw index = (stagePreparations index 0).turningExpression (stagePartials
  index 0) 1}
    {stageLower stageUpper stageNumeratorBound : Fin stageCount → Rational}
    {stageSources : ∀ index, RefinementProgram.AffineSource (stageRaw index)
  ⟨(stageIntervals index 0).lower, (stageIntervals index 0).upper⟩ (stageLower index) (stageUpper index)
    (stageNumeratorBound index)}
    {stageSourceProgramsOriginal : ∀ index, stagePrograms index 0 = (stageSources index).program}
    {stageChords : ∀ index, Prepared (stageCurves index 1) 0 1}
    {stageChordPivots : Fin stageCount → CoordinatePolynomial}
    {stageChordPivotsOriginal : ∀ index, stageChordPivots index =
  if (stageCells index).axis then (stageChords index).edge.imagPart else (stageChords index).edge.realPart}
    {stageChordMinimum stageChordCeiling : Fin stageCount → Rational}
    {stageChordMinimumOriginal : ∀ index, stageChordMinimum index =
  min ((if (stageCells index).axis then (stageFirstPoints index).im else (stageFirstPoints index).re) ^ 2)
    ((if (stageCells index).axis then (stageLastPoints index).im else (stageLastPoints index).re) ^ 2)}
    {stageChordCeilingOriginal : ∀ index,
  stageChordCeiling index = (stageFirstPoints index).normSq + (stageLastPoints index).normSq}
    {stageChordExpressions : Fin stageCount → RationalPolynomial}
    {stageChordExpressionsOriginal : ∀ index,
  stageChordExpressions index = Line.turningExpression (stageFirstPoints index) (stageLastPoints index) 1 0 1}
    {stageChordNumeratorBound : Fin stageCount → Rational}
    {stageChordNumeratorBoundOriginal : ∀ index, stageChordNumeratorBound index =
  ((1 - 0) * ((stageFirstPoints index).re * (stageLastPoints index).im -
    (stageFirstPoints index).im * (stageLastPoints index).re)) ^ 2}
    {stageChordReciprocal : Fin stageCount → Rational}
    {stageChordReciprocalOriginal : ∀ index, stageChordReciprocal index = (stageChordCeiling index)⁻¹}
    {stageChordScaled stageChordResidual : Fin stageCount → ScalarPolynomial}
    {stageChordScaledOriginal : ∀ index,
  stageChordScaled index = Basic.scale (stageChordReciprocal index) (stageChordExpressions index).numerator}
    {stageChordResidualOriginal : ∀ index, stageChordResidual index =
  Reciprocal.residual (stageChordExpressions index).denominator (stageChordReciprocal index)}
    {stageChordBlock : Fin stageCount → Nat}
    {stageChordBlockOriginal : ∀ index, stageChordBlock index = Contraction.block (stageChordMinimum index)
  (stageChordCeiling index)}
    {stageChordConstructorOriginal : ∀ index,
      segmentProgramOriginal (stagePreparations index 0) (stageCells index)
        ⟨⟨stageFirstPoints index, stageLastPoints index, stageCurves index 1, stageChords index,
            stageChordPivots index, stageChordMinimum index⟩,
          ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
            stageChords_original index, stageChordPivotsOriginal index, stageChordMinimumOriginal index⟩⟩
        ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
          stageChordExpressionsOriginal index, stageChordNumeratorBound index, stageChordNumeratorBoundOriginal index⟩
        ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
          ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
            stageChordBlockOriginal index⟩⟩
        (stagePrograms index 1)}
    {stageCommonLower stageCommonUpper stageCommonBound : Fin stageCount → Rational}
    {stageCommonSources : ∀ index, RefinementProgram.AffineSource Circle.kernel
  ⟨-stageRadii index, stageRadii index⟩ (stageCommonLower index) (stageCommonUpper index) (stageCommonBound index)}
    {stageCommonOriginal : ∀ index, stageCommon index = (stageCommonSources index).program.scale (⟨1 / 2, 0⟩ :
  Canonical)}
    {stageVertex : Type}
    {stagePoint : stageVertex → Canonical}
    {stageStarts stageFinishes : Fin stageCount → stageVertex}
    {stagePointFirstOriginal : ∀ index, stageFirstPoints index = stagePoint (stageStarts index)}
    {stagePointLastOriginal : ∀ index, stageLastPoints index = stagePoint (stageFinishes index)}
    {stageRadialCurves : VectorData RationalCurve stageCount}
    {stageRadialCurvesOriginal : ∀ index,
  stageRadialCurves index = Line.segment (stagePoint (stageStarts index)) (stagePoint (stageFinishes index))}
    {stageRadialWhole : DependentVector fun index : Fin stageCount => Prepared (stageRadialCurves index) 0 1}
    {stageRadialScans : DependentVector fun index : Fin stageCount =>
  Turn.Path.Winding.Comparison (stageRadialWhole.get index).edge 1}
    {stageRadialPartitions : DependentVector fun index : Fin stageCount =>
  AxisPartition 0 1 (Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))}
    {stageRadialBanks : DependentVector fun index : Fin stageCount =>
  Line.Radial.CellPrograms (stageRadialCurves index) (stagePoint (stageStarts index)) (stagePoint (stageFinishes
    index)) 1
    (stageRadialPartitions.get index)}
    {stageRadialPhysical : DependentVector fun index : Fin stageCount =>
  DependentVector fun cell : Fin (stageRadialPartitions.get index).count =>
    Prepared (stageRadialCurves index) (Line.Radial.cellAt (stageRadialPartitions.get index) cell).lower
      (Line.Radial.cellAt (stageRadialPartitions.get index) cell).upper}
    {stageRadialPhysicalOriginal : ∀ index cell, (stageRadialPhysical.get index).get cell =
  Line.Radial.CellPrograms.physical (stageRadialBanks.get index) cell}
    {stageRadialPrograms : DependentVector fun index : Fin stageCount =>
  VectorData RefinementProgram (stageRadialPartitions.get index).count}
    {stageRadialProgramsOriginal : ∀ index cell, (stageRadialPrograms.get index) cell =
  Line.Radial.CellPrograms.program (stageRadialBanks.get index) cell}
    {stageChordPrograms : VectorData RefinementProgram stageCount}
    {stageChordProgramsOriginal : ∀ index, stageChordPrograms index = stagePrograms index 1}
    {stageWord : List (Fin stageCount)}
    {stageChordOutput stageRadialOutput : CoherentNamed}
    {stageSourceOutputOriginal : leafOutput = RefinementProgram.outputSum
  (stageWord.map (fun index => stagePrograms index 0))}
    {stageChordOutputOriginal : stageChordOutput = RefinementProgram.outputSum
  (stageWord.map (fun index => stagePrograms index 1))}
    {stageRadialOccurrences : List (Source.Primitive.CellOccurrence stageRadialPartitions)}
    {stageRadialInventory : stageRadialOccurrences =
  Source.Primitive.wordCells stageRadialPartitions stageWord}
    {stageRadialOutputOriginal : stageRadialOutput = RefinementProgram.outputSum
  (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
    {stageChordHeads : VectorData CoherentNamed stageCount}
    {stageChordHeadsOriginal : ∀ index, stageChordHeads index = (stageChordPrograms index).output}
    {stageRadialHeads : DependentVector fun index : Fin stageCount =>
  VectorData CoherentNamed (stageRadialPartitions.get index).count}
    {stageRadialHeadsOriginal : ∀ index cell,
  (stageRadialHeads.get index) cell = ((stageRadialPrograms.get index) cell).output}
    {stageRadialRows : VectorData (List RefinementProgram) stageCount}
    {stageRadialRowsOriginal : ∀ index, stageRadialRows index =
  List.ofFn (fun cell => (stageRadialPrograms.get index) cell)}
    {stageChordGeometric stageRadialGeometric : GeometricApproximation}
    {stageChordGeometricOriginal : stageChordGeometric =
  RefinementProgram.geometricSum (stageWord.map stageChordPrograms)}
    {stageRadialGeometricOriginal : stageRadialGeometric = RefinementProgram.geometricSum
  (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
    {stageRadialComparison : RefinementProgram.OutputSumComparison (stageWord.map stageChordPrograms)
      (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2))}
    {stageRadialComparisonOriginal : stageRadialComparison =
      let stageSegments : Fin stageCount → SegmentOccurrence := fun index =>
        ⟨⟨stageCurves index, stageIntervals index, stagePreparations index, stageImaginary index,
            stagePartials index, stagePartials_original index, stagePivots index, stageTransverses index,
            stagePivotDerivatives index, stageTransverseDerivatives index⟩,
          ⟨⟨stageRadii index, stageFactors index, stageValues index, stageFloors index⟩,
            ⟨stagePivots_original index, stageTransverses_original index, stagePivotDerivatives_original index,
              stageTransverseDerivatives_original index, stageFactors_original index, stageRadiusBounds index⟩⟩,
          ⟨⟨stageCells index, stageFirstPoints index, stageLastPoints index⟩,
            ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
              stageChords_original index, stageChordIntervals_original index, stageChordFloors_original index⟩⟩,
          ⟨stagePrograms index, stageCommon index, stageSourceHeads index, stageTargetHeads index,
            stageSourceHeads_original index, stageTargetHeads_original index⟩⟩
      let stageSourceBundles : ∀ index, SegmentOccurrenceSourceBundle (stageSegments index).charts
          (stageSegments index).laws (stageSegments index).endpoints (stageSegments index).programs := fun index =>
        ⟨⟨stageRaw index, stageRawOriginal index, stageLower index, stageUpper index, stageNumeratorBound index,
            stageSources index, stageSourceProgramsOriginal index⟩,
          ⟨stageChords index, stageChordPivots index, stageChordPivotsOriginal index, stageChordMinimum index,
            stageChordMinimumOriginal index,
            ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
              stageChordExpressionsOriginal index, stageChordNumeratorBound index,
              stageChordNumeratorBoundOriginal index⟩,
            ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
              ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
                stageChordBlockOriginal index⟩⟩,
            stageChordConstructorOriginal index⟩,
          ⟨stageCommonLower index, stageCommonUpper index, stageCommonBound index, stageCommonSources index,
            stageCommonOriginal index⟩⟩
      let stageVertices : RadialWordVertices (Vertex := stageVertex) stageSegments :=
        ⟨⟨stagePoint, stageStarts, stageFinishes, stageRadialCurves, stageRadialWhole, stageChordPrograms⟩,
          ⟨stagePointFirstOriginal, stagePointLastOriginal, stageRadialCurvesOriginal, stageChordProgramsOriginal⟩⟩
      let stageRadialBank : RadialCellBank stagePoint stageStarts stageFinishes stageRadialCurves :=
        ⟨stageRadialPartitions, stageRadialBanks, stageRadialPhysical, stageRadialPhysicalOriginal,
          stageRadialPrograms, stageRadialProgramsOriginal⟩
      partition_word_compare stageRadialCurves
        (fun index => Line.Radial.cuts (stagePoint (stageStarts index)) (stagePoint (stageFinishes index)))
        stageRadialPartitions (fun index => Line.Radial.cellAt (stageRadialPartitions.get index)) (fun _ _ => rfl)
        stageRadialWhole stageRadialPhysical stageChordPrograms stageRadialPrograms 1
        (canonicalChordAdmissions stageSegments stageSourceBundles stageVertices)
        (canonicalCellAdmissions stageRadialBank) stageRadialRows stageRadialRowsOriginal stageWord
        stageRadialOccurrences (stageRadialInventory.trans (Source.Primitive.wordCells_eq _ _))
        stageChordHeads stageChordHeadsOriginal stageRadialHeads stageRadialHeadsOriginal
        stageChordOutput stageRadialOutput stageChordGeometric stageRadialGeometric
        (canonicalChordOutputOriginal stageSegments stageVertices stageRadialBank
          ⟨stageWord, leafOutput, stageChordOutput, stageRadialOutput, stageSourceOutputOriginal,
            stageChordOutputOriginal, stageRadialOccurrences, stageRadialInventory, stageRadialOutputOriginal⟩)
        stageRadialOutputOriginal stageChordGeometricOriginal stageRadialGeometricOriginal}
    {stageSourceComparison : RefinementProgram.OutputSumComparison
  (stageWord.map (fun index => stagePrograms index 0)) (stageWord.map (fun index => stagePrograms index 1))}
    {stageSourceGeometric : GeometricApproximation}
    {stageSourceGeometricOriginal : stageSourceGeometric = RefinementProgram.geometricSum
  (stageWord.map (fun index => stagePrograms index 0))}
    {stageSourceChordGeometricOriginal : stageChordGeometric = RefinementProgram.geometricSum
  (stageWord.map (fun index => stagePrograms index 1))}
    (stageSourceComparisonOriginal : stageSourceComparison =
      segment_word_compare_ofSourcesAndWholeObservations
        (fun index =>
          ⟨⟨stageCurves index, stageIntervals index, stagePreparations index, stageImaginary index,
              stagePartials index, stagePartials_original index, stagePivots index, stageTransverses index,
              stagePivotDerivatives index, stageTransverseDerivatives index⟩,
            ⟨⟨stageRadii index, stageFactors index, stageValues index, stageFloors index⟩,
              ⟨stagePivots_original index, stageTransverses_original index, stagePivotDerivatives_original index,
                stageTransverseDerivatives_original index, stageFactors_original index, stageRadiusBounds index⟩⟩,
            ⟨⟨stageCells index, stageFirstPoints index, stageLastPoints index⟩,
              ⟨stageFirstPoints_original index, stageLastPoints_original index, stageDefined index,
                stageChords_original index, stageChordIntervals_original index, stageChordFloors_original index⟩⟩,
            ⟨stagePrograms index, stageCommon index, stageSourceHeads index, stageTargetHeads index,
              stageSourceHeads_original index, stageTargetHeads_original index⟩⟩)
        (fun index => ⟨stageSourcePivots_original index, stageSourceTransverses_original index,
          stageSourceFloors_original index⟩)
        (fun index =>
          ⟨⟨stageRaw index, stageRawOriginal index, stageLower index, stageUpper index, stageNumeratorBound index,
              stageSources index, stageSourceProgramsOriginal index⟩,
            ⟨stageChords index, stageChordPivots index, stageChordPivotsOriginal index, stageChordMinimum index,
              stageChordMinimumOriginal index,
              ⟨stageChordCeiling index, stageChordCeilingOriginal index, stageChordExpressions index,
                stageChordExpressionsOriginal index, stageChordNumeratorBound index,
                stageChordNumeratorBoundOriginal index⟩,
              ⟨⟨stageChordReciprocal index, stageChordScaled index, stageChordResidual index, stageChordBlock index⟩,
                ⟨stageChordReciprocalOriginal index, stageChordScaledOriginal index, stageChordResidualOriginal index,
                  stageChordBlockOriginal index⟩⟩,
              stageChordConstructorOriginal index⟩,
            ⟨stageCommonLower index, stageCommonUpper index, stageCommonBound index, stageCommonSources index,
              stageCommonOriginal index⟩⟩)
        stageWord leafOutput stageChordOutput stageSourceOutputOriginal stageChordOutputOriginal
        stageSourceGeometric stageChordGeometric stageSourceGeometricOriginal
        stageSourceChordGeometricOriginal)
    {stageSourceFields : stageSourceComparison.first = leafOutput ∧
  stageSourceComparison.last = stageChordOutput}
    {stageSourceController : Equivalence.NamedEquivalent leafOutput.name stageChordOutput.name}
    (stageSourceControllerOriginal : stageSourceController = stageSourceComparison.onOutputs
  leafOutput stageChordOutput stageSourceFields.1 stageSourceFields.2)
    {stageRadialFields : stageRadialComparison.first = stageChordOutput ∧
  stageRadialComparison.last = stageRadialOutput}
    {stageRadialController : Equivalence.NamedEquivalent stageChordOutput.name stageRadialOutput.name}
    (stageRadialControllerOriginal : stageRadialController = stageRadialComparison.onOutputs
  stageChordOutput stageRadialOutput stageRadialFields.1 stageRadialFields.2)

    {canonicalChords : Turning.Prepared.CoverSources.Chords bank}
    {canonicalWhole : Turn.Path.Winding.Comparison prepared.edge 1}
    {canonicalIntervalOriginal : canonicalWhole.interval = interval}
    {canonicalCoverOriginal : cover = Eq.ndrec (motive := fun span => Turn.Path.Cover prepared.edge span)
  canonicalWhole.traversal.cover canonicalIntervalOriginal}
    {canonicalDomain : ∀ index : Fin leaves.length, ∀ time,
  (leaves[index.val]'index.isLt).1.Contains time → curve.denominatorAt time ≠ 0}
    {canonicalFirstPoint canonicalLastPoint : Canonical}
    {canonicalFirstPointOriginal : canonicalFirstPoint = canonicalChords.points 0}
    {canonicalLastPointOriginal : canonicalLastPoint = canonicalChords.points (Fin.last
  canonicalChords.word.length)}
    {canonicalFirstDefined : curve.denominatorAt canonicalWhole.interval.lower ≠ 0}
    {canonicalLastDefined : curve.denominatorAt canonicalWhole.interval.upper ≠ 0}
    {canonicalPartitions : DependentVector fun index : Fin leaves.length =>
  AxisPartition 0 1 (Line.Radial.cuts (canonicalChords.first index) (canonicalChords.last index))}
    {canonicalRadial : DependentVector fun index : Fin leaves.length =>
  CellPrograms (canonicalChords.curves index) (canonicalChords.first index) (canonicalChords.last index) 1
    (canonicalPartitions.get index)}
    {canonicalMatrices canonicalRestricted : DependentVector fun index : Fin leaves.length =>
  VectorData (Matrix2 Rational) (canonicalPartitions.get index).count}
    {canonicalMinimum : DependentVector fun index : Fin leaves.length => VectorData Rational
  (canonicalPartitions.get index).count}
    {canonicalMatrixOriginal : ∀ index, canonicalMatrices.get index = CellPrograms.matrices (canonicalRadial.get
  index)}
    {canonicalRestrictedOriginal : ∀ index,
  canonicalRestricted.get index = CellPrograms.restrictions (canonicalRadial.get index)}
    {canonicalMinimumOriginal : ∀ index, canonicalMinimum.get index = CellPrograms.minima (canonicalRadial.get
  index)}
    {canonicalPhysicalRows : DependentVector fun index : Fin leaves.length =>
  DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
    Prepared (canonicalChords.curves index) (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower
      (Line.Radial.cellAt (canonicalPartitions.get index) cell).upper}
    {canonicalPhysicalOriginal : ∀ index,
  canonicalPhysicalRows.get index = CellPrograms.physicals (canonicalRadial.get index)}
    {canonicalProjectedRows : DependentVector fun index : Fin leaves.length =>
  DependentVector fun cell : Fin (canonicalPartitions.get index).count =>
    Prepared (Line.Radial.project (canonicalChords.curves index) ((canonicalMatrices.get index) cell))
      (Line.Radial.cellAt (canonicalPartitions.get index) cell).lower (Line.Radial.cellAt (canonicalPartitions.get
        index) cell).upper}
    {canonicalPrograms : DependentVector fun index : Fin leaves.length =>
  VectorData RefinementProgram (canonicalPartitions.get index).count}
    {canonicalProgramsOriginal : ∀ index, canonicalPrograms.get index = CellPrograms.programs
  (canonicalRadial.get index)}
    {canonicalWord : List (Fin leaves.length)}
    {canonicalWordOriginal : canonicalWord = canonicalChords.positions}
    {canonicalSource : Source 1}
    {canonicalPeriod : CertifiedProgram.Program periodOperations}
    {canonicalPeriodOriginal : canonicalPeriod = canonicalSource.periodProgram}
    {canonicalOccurrences : List (Primitive.CellOccurrence (point := fun point : Canonical => point)
  (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions)}
    {canonicalOccurrencesOriginal : canonicalOccurrences = Primitive.wordCells (point := fun point : Canonical =>
  point)
  (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions canonicalWord}
    {canonicalGeometricOriginal : stageRadialGeometric = RefinementProgram.geometricSum
  (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
    {canonicalInitial : Endpoint.Prefix canonicalSource canonicalWhole.traversal.initial.direction}
    {canonicalTerminal : Endpoint.Prefix canonicalSource canonicalWhole.traversal.terminal.direction}
    {canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold : CoherentNamed
  × GeometricApproximation}
    {canonicalFirstRawOriginal : canonicalFirstRaw.2 = RefinementProgram.geometricSum
  ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource canonicalInitial.program))}
    {canonicalLastRawOriginal : canonicalLastRaw.2 = RefinementProgram.geometricSum
  ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
    canonicalTerminal.program))}
    {canonicalPeriodGeometricOriginal : canonicalPeriodFold.2 = RefinementProgram.geometricSum
  canonicalSource.word}
    {canonicalFirstFoldOriginal : canonicalFirstFold = Endpoint.ofFolds canonicalInitial.quadrant
  canonicalInitial.time canonicalFirstRaw canonicalPeriodFold}
    {canonicalLastFoldOriginal : canonicalLastFold = Endpoint.ofFolds canonicalTerminal.quadrant
  canonicalTerminal.time canonicalLastRaw canonicalPeriodFold}
    {canonicalHeads : Primitive.CellOccurrence (point := fun point : Canonical => point)
  (starts := canonicalChords.first) (finishes := canonicalChords.last) canonicalPartitions → CoherentNamed}
    {canonicalHeadsOriginal : ∀ occurrence, canonicalHeads occurrence = ((canonicalPrograms.get occurrence.1)
  occurrence.2).output}
    {canonicalQuarters : VectorData CoherentNamed 4}
    {canonicalQuartersOriginal : ∀ index, canonicalQuarters index = (canonicalSource.programs index).output}
    {canonicalInitialOutput canonicalTerminalOutput : CoherentNamed}
    {canonicalInitialOutputOriginal : canonicalInitialOutput = canonicalInitial.program.output}
    {canonicalTerminalOutputOriginal : canonicalTerminalOutput = canonicalTerminal.program.output}
    {canonicalSourceOutputOriginal : stageRadialOutput = RefinementProgram.outputSum
  (canonicalOccurrences.map (fun occurrence => (canonicalPrograms.get occurrence.1) occurrence.2))}
    {canonicalFirstRawOutput : canonicalFirstRaw.1 = RefinementProgram.outputSum
  ((Endpoint.occurrences canonicalInitial.quadrant).map (Endpoint.program canonicalSource canonicalInitial.program))}
    {canonicalLastRawOutput : canonicalLastRaw.1 = RefinementProgram.outputSum
  ((Endpoint.occurrences canonicalTerminal.quadrant).map (Endpoint.program canonicalSource
    canonicalTerminal.program))}
    {canonicalPeriodOutputOriginal : canonicalPeriodFold.1 = RefinementProgram.outputSum canonicalSource.word}
    {canonicalController : NamedEquivalent stageRadialOutput.name
      (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (Primitive.wordCrossings canonicalChords.comparisons canonicalWord : Canonical)) canonicalPeriodFold.1)).name}
    {canonicalControllerOriginal : canonicalController =
      let canonicalRadialBank : Chords.ChordsRadialBank canonicalChords :=
        ⟨⟨canonicalPartitions, canonicalRadial, canonicalMatrices, canonicalRestricted, canonicalMinimum,
            canonicalMatrixOriginal, canonicalRestrictedOriginal, canonicalMinimumOriginal⟩,
          ⟨canonicalPhysicalRows, canonicalPhysicalOriginal, canonicalProjectedRows, canonicalPrograms,
            canonicalProgramsOriginal⟩⟩
      Primitive.word_output_equivalent_of_prefixes
        canonicalSource canonicalPeriod canonicalPeriodOriginal
        (fun point : Canonical => point) canonicalChords.first canonicalChords.last canonicalChords.curves
        canonicalChords.curves_original canonicalChords.preparations canonicalChords.comparisons
        canonicalPartitions canonicalMatrices canonicalRestricted canonicalMinimum
        (Chords.saved_matrices canonicalChords canonicalRadialBank)
        (Chords.saved_restricted canonicalChords canonicalRadialBank)
        (Chords.saved_minimum canonicalChords canonicalRadialBank)
        canonicalPhysicalRows canonicalProjectedRows canonicalPrograms
        (Chords.saved_admitted canonicalChords canonicalRadialBank)
        (Chords.saved_path canonicalChords canonicalFirstPoint canonicalLastPoint canonicalFirstPointOriginal
          canonicalLastPointOriginal canonicalWord canonicalWordOriginal)
        canonicalOccurrences canonicalOccurrencesOriginal stageRadialGeometric canonicalGeometricOriginal
        canonicalWhole.traversal.initial.direction canonicalWhole.traversal.terminal.direction
        canonicalInitial canonicalTerminal
        (Chords.first_nonzero canonicalChords canonicalWhole canonicalIntervalOriginal canonicalFirstPoint
          canonicalFirstPointOriginal canonicalFirstDefined)
        (Chords.last_nonzero canonicalChords canonicalWhole canonicalIntervalOriginal canonicalLastPoint
          canonicalLastPointOriginal canonicalLastDefined)
        (Chords.first_phase canonicalChords canonicalWhole canonicalIntervalOriginal canonicalFirstPoint
          canonicalFirstPointOriginal canonicalFirstDefined)
        (Chords.last_phase canonicalChords canonicalWhole canonicalIntervalOriginal canonicalLastPoint
          canonicalLastPointOriginal canonicalLastDefined)
        canonicalFirstRaw canonicalLastRaw canonicalPeriodFold canonicalFirstFold canonicalLastFold
        canonicalFirstRawOriginal canonicalLastRawOriginal canonicalPeriodGeometricOriginal
        canonicalFirstFoldOriginal canonicalLastFoldOriginal canonicalHeads canonicalHeadsOriginal
        canonicalQuarters canonicalQuartersOriginal canonicalInitialOutput canonicalTerminalOutput
        canonicalInitialOutputOriginal canonicalTerminalOutputOriginal stageRadialOutput
        canonicalSourceOutputOriginal canonicalFirstRawOutput canonicalLastRawOutput
        canonicalPeriodOutputOriginal}
    {canonicalReading : CoherentNamed}
    {canonicalReadingOriginal : canonicalReading =
  (CoherentNamed.add (Additive.subtractName canonicalLastFold.1 canonicalFirstFold.1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (canonicalWhole.traversal.crossings : Canonical)) canonicalPeriodFold.1))}
    {canonicalScanner : Equivalence.NamedEquivalent stageRadialOutput.name canonicalReading.name}
    (canonicalScannerOriginal : canonicalScanner = Eq.mp
      (congrArg (fun target : CoherentNamed => Equivalence.NamedEquivalent stageRadialOutput.name target.name)
        canonicalReadingOriginal.symm)
      (Chords.output_equivalent_ofPrefixComparison canonicalChords
        ⟨canonicalWhole, canonicalIntervalOriginal, canonicalCoverOriginal, canonicalDomain⟩
        ⟨canonicalFirstPoint, canonicalLastPoint, canonicalFirstPointOriginal, canonicalLastPointOriginal,
          canonicalFirstDefined, canonicalLastDefined⟩
        ⟨⟨canonicalPartitions, canonicalRadial, canonicalMatrices, canonicalRestricted, canonicalMinimum,
            canonicalMatrixOriginal, canonicalRestrictedOriginal, canonicalMinimumOriginal⟩,
          ⟨canonicalPhysicalRows, canonicalPhysicalOriginal, canonicalProjectedRows, canonicalPrograms,
            canonicalProgramsOriginal⟩⟩
        ⟨⟨⟨canonicalWord, canonicalSource, canonicalPeriod, canonicalOccurrences, stageRadialGeometric,
              canonicalInitial, canonicalTerminal⟩,
            ⟨canonicalWordOriginal, canonicalPeriodOriginal, canonicalOccurrencesOriginal,
              canonicalGeometricOriginal⟩⟩,
          ⟨⟨canonicalFirstRaw, canonicalLastRaw, canonicalPeriodFold, canonicalFirstFold, canonicalLastFold⟩,
            ⟨canonicalFirstRawOriginal, canonicalLastRawOriginal, canonicalPeriodGeometricOriginal,
              canonicalFirstFoldOriginal, canonicalLastFoldOriginal⟩⟩,
          ⟨⟨canonicalHeads, canonicalQuarters, canonicalInitialOutput, canonicalTerminalOutput⟩,
            ⟨canonicalHeadsOriginal, canonicalQuartersOriginal, canonicalInitialOutputOriginal,
              canonicalTerminalOutputOriginal⟩⟩,
          ⟨stageRadialOutput, canonicalSourceOutputOriginal, canonicalFirstRawOutput, canonicalLastRawOutput,
            canonicalPeriodOutputOriginal⟩,
          canonicalController, canonicalControllerOriginal⟩))

    {coveredPair :
  Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name leafOutput.name}
    (coveredPairOriginal : coveredPair =
  imaginary_cover_outputs_ofObservations sourceMeaningOriginal coverComparisonOriginal)
    {wholeProjected : Equivalence.NamedEquivalent
  (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name}
    (wholeProjectedOriginal : wholeProjected =
  (coveredPair.2.trans stageSourceController).trans stageRadialController)

include stageSourceComparisonOriginal stageRadialComparisonOriginal coveredPairOriginal
  stageSourceControllerOriginal stageRadialControllerOriginal canonicalScannerOriginal wholeProjectedOriginal in
/-- Adopt the complex word's completed geometric chain and its same independent scanner's canonical reader.

Exact original constructors certify the source projection, exhaustive
physical cover, chord primitive and radial partition controllers. The
same Chords constructor derives incidence, endpoint phases, nonzero
values and the independent whole-cover count. Both supplied completed
controllers remain native operands, preserving the original comparison
order and every retained head, whole geometry, Prefix and period cache.
-/
def imaginary_canonical_output_ofObservations :
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name canonicalReading.name := by
  let retained := Eq.ndrec (motive := fun _ : Equivalence.NamedEquivalent
      (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name =>
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name)
    wholeProjected wholeProjectedOriginal
  let retained := Eq.ndrec (motive := fun _ : RefinementProgram.OutputSumComparison
      (stageWord.map (fun index => stagePrograms index 0)) (stageWord.map (fun index => stagePrograms index 1)) =>
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name)
    retained stageSourceComparisonOriginal
  let retained := Eq.ndrec (motive := fun _ : RefinementProgram.OutputSumComparison
      (stageWord.map stageChordPrograms)
      (stageRadialOccurrences.map (fun occurrence => (stageRadialPrograms.get occurrence.1) occurrence.2)) =>
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name)
    retained stageRadialComparisonOriginal
  let retained := Eq.ndrec (motive := fun _ :
      Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
        Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name leafOutput.name =>
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name)
    retained coveredPairOriginal
  let retained := Eq.ndrec (motive := fun _ : Equivalence.NamedEquivalent
      leafOutput.name stageChordOutput.name =>
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name)
    retained stageSourceControllerOriginal
  let retained := Eq.ndrec (motive := fun _ : Equivalence.NamedEquivalent
      stageChordOutput.name stageRadialOutput.name =>
    Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name)
    retained stageRadialControllerOriginal
  let canonical := Eq.ndrec (motive := fun _ :
      Equivalence.NamedEquivalent stageRadialOutput.name canonicalReading.name =>
    Equivalence.NamedEquivalent stageRadialOutput.name canonicalReading.name)
    canonicalScanner canonicalScannerOriginal
  exact retained.trans canonical

/-- A constant-target equality transport preserves the exact supplied completed value. -/
private theorem comparison_transport {Index : Sort u} {first last : Index} {Value : Sort v}
    (actual : Value) (original : first = last) :
    Eq.ndrec (motive := fun _ : Index => Value) actual original = actual := by
  cases original
  rfl

include stageSourceComparisonOriginal stageRadialComparisonOriginal coveredPairOriginal
  stageSourceControllerOriginal stageRadialControllerOriginal canonicalScannerOriginal wholeProjectedOriginal in
/-- The adopted canonical controller equals the complete previous composition on the same two paid operands. -/
theorem imaginary_canonical_output_ofObservations_original :
    imaginary_canonical_output_ofObservations
      (sourceMeaning := sourceMeaning) (coverComparison := coverComparison) (coveredPair := coveredPair)
      (stageSourceComparison := stageSourceComparison) (stageRadialComparison := stageRadialComparison)
      (stageSourceController := stageSourceController) (stageRadialController := stageRadialController)
      (wholeProjected := wholeProjected) (canonicalScanner := canonicalScanner)
      (canonicalReading := canonicalReading) (canonicalReadingOriginal := canonicalReadingOriginal)
      (stageRadialFields := stageRadialFields)
      (stageSourceFields := stageSourceFields)
      (stageRadialInventory := stageRadialInventory)
      (stageChordProgramsOriginal := stageChordProgramsOriginal)
      (stageRadialProgramsOriginal := stageRadialProgramsOriginal)
      (stageRadialPhysicalOriginal := stageRadialPhysicalOriginal)
      (stageRadialBanks := stageRadialBanks)
      (stageRadialCurvesOriginal := stageRadialCurvesOriginal)
      (stagePointLastOriginal := stagePointLastOriginal)
      (stagePointFirstOriginal := stagePointFirstOriginal)
      (stageSourcePivots_original := stageSourcePivots_original)
      (stageSourceTransverses_original := stageSourceTransverses_original)
      (stageSourceFloors_original := stageSourceFloors_original)
      (sourceMeaningOriginal := sourceMeaningOriginal) (coverComparisonOriginal := coverComparisonOriginal)
      (stageSourceComparisonOriginal := stageSourceComparisonOriginal)
      (stageRadialComparisonOriginal := stageRadialComparisonOriginal)
      (stageSourceControllerOriginal := stageSourceControllerOriginal)
      (stageRadialControllerOriginal := stageRadialControllerOriginal)
      (canonicalScannerOriginal := canonicalScannerOriginal)
      (coveredPairOriginal := coveredPairOriginal) (wholeProjectedOriginal := wholeProjectedOriginal) =
        wholeProjected.trans canonicalScanner := by
  exact congrArg₂
    (fun (left : Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name stageRadialOutput.name)
      (right : Equivalence.NamedEquivalent stageRadialOutput.name canonicalReading.name) => left.trans right)
    ((comparison_transport _ stageRadialControllerOriginal).trans
      ((comparison_transport _ stageSourceControllerOriginal).trans
        ((comparison_transport _ coveredPairOriginal).trans
          ((comparison_transport _ stageRadialComparisonOriginal).trans
            ((comparison_transport _ stageSourceComparisonOriginal).trans
              (comparison_transport _ wholeProjectedOriginal))))))
    (comparison_transport _ canonicalScannerOriginal)

end CanonicalOutputs

end CoverOutputs

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

end
