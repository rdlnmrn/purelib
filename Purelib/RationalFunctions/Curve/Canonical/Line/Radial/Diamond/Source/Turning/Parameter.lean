module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Parameter
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Scale
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Curve.Turning

/-!
# Positive parameter transport of completed signed source readings

Both original source banks and their real image geometry derive the quarter
and prefix source relations. The same materialized comparisons transport
both supplied period and endpoint folds. Common scaling cancels through the
two actual completed quotients and independently paid denominators, keeping
the original signed winding rather than selecting an integer numerically.
-/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.TurnObservation

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Projective.Homography
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)

variable {sourceParameter targetParameter : Rational}
  {source : Source sourceParameter} {target : Source targetParameter}
  {sourceWord targetWord : List RefinementProgram}
  {sourceComparison : RefinementProgram.OutputSumComparison sourceWord source.word}
  {targetComparison : RefinementProgram.OutputSumComparison targetWord target.word}
  {sourceOutputs targetOutputs : VectorData CoherentNamed 4}
  {sourcePeriod targetPeriod : CoherentNamed × GeometricApproximation}
  {sourceDenominator : Division.Prepared sourceComparison.first}
  {targetDenominator : Division.Prepared targetComparison.first}

/-- The actual complete observation period reads its original ordered four supplied quarter heads. -/
private theorem period_heads {parameter : Rational} {bank : Source parameter} {turn : Lifted parameter}
    {word : List RefinementProgram} {comparison : RefinementProgram.OutputSumComparison word bank.word}
    {heads : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    {denominator : Division.Prepared comparison.first}
    (actual : TurnObservation bank turn comparison heads period denominator)
    (occurrences : List Quadrant) (original : occurrences = [0, 1, 2, 3]) :
    period.1 = Sum.sumList (occurrences.map heads) := by
  rewrite [actual.period_output_eq, comparison.target_eq, RefinementProgram.outputSum_eq_sumList, original]
  change Sum.sumList [(bank.programs 0).output, (bank.programs 1).output,
    (bank.programs 2).output, (bank.programs 3).output] = Sum.sumList [heads 0, heads 1, heads 2, heads 3]
  rewrite [actual.outputs_eq 0, actual.outputs_eq 1, actual.outputs_eq 2, actual.outputs_eq 3]
  rfl

/-- The original full-loop comparison identifies its actual physical output with the same stored canonical period. -/
private def physical_period {parameter : Rational} {bank : Source parameter} {turn : Lifted parameter}
    {word : List RefinementProgram} {comparison : RefinementProgram.OutputSumComparison word bank.word}
    {heads : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}
    {denominator : Division.Prepared comparison.first}
    (actual : TurnObservation bank turn comparison heads period denominator) :
    NamedEquivalent comparison.first.name period.1.name := by
  rewrite [actual.period_output_eq]
  exact comparison.equivalent

/-- One retained quarter-comparison bank transports both actual periods and the supplied ordered raw-prefix folds. -/
private def reading_from_heads
    (change : Pair.ParameterMap Rational sourceParameter targetParameter) (positive : 0 < change.factor)
    (turn : Lifted sourceParameter)
    (first : TurnObservation source turn sourceComparison sourceOutputs sourcePeriod sourceDenominator)
    (last : TurnObservation target (Lifted.transport change positive target.positive turn)
      targetComparison targetOutputs targetPeriod targetDenominator)
    (factor : Canonical) (factorOriginal : factor = ⟨change.factor, 0⟩)
    (coefficient : CoherentNamed) (coefficientOriginal : coefficient = CoherentNamed.Coherence.exact factor)
    (quarters : DependentVector (fun side : Quadrant => NamedEquivalent (targetOutputs side).name
      (CoherentNamed.mul coefficient (sourceOutputs side)).name))
    (arcMeaning : NamedEquivalent last.prefixOutput.name (CoherentNamed.mul coefficient first.prefixOutput).name)
    (quarterWord : List Quadrant) (quarterWordOriginal : quarterWord = [0, 1, 2, 3])
    (prefixWord : List (Option Quadrant)) (prefixWordOriginal : prefixWord = Endpoint.occurrences first.arc.quadrant) :
    NamedEquivalent first.reading.name last.reading.name := by
  let periods := Sum.scaled_ofObservations sourceOutputs targetOutputs coefficient (fun side => quarters.get side)
    quarterWord sourcePeriod.1 targetPeriod.1 (period_heads first quarterWord quarterWordOriginal)
    (period_heads last quarterWord quarterWordOriginal)
  let raw := Endpoint.Prefix.transport_raw_output change positive first.arc last.arc coefficient
    sourceOutputs targetOutputs first.prefixOutput last.prefixOutput quarters arcMeaning prefixWord prefixWordOriginal
    first.raw.1 last.raw.1 (congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.1) first.raw_eq)
    (congrArg (fun pair : CoherentNamed × GeometricApproximation => pair.1) last.raw_eq)
  have numerators : NamedEquivalent last.endpoint.1.name (Arithmetic.Mul.scaleName factor first.endpoint.1).name := by
    rewrite [first.endpoint_eq_raw, last.endpoint_eq_raw]
    exact Eq.ndrec (motive := fun scalar => NamedEquivalent last.raw.1.name
      (CoherentNamed.mul scalar first.raw.1).name) raw coefficientOriginal
  let firstPeriod := physical_period first
  let lastPeriod := physical_period last
  let denominatorMeaning := lastPeriod.trans (periods.trans
    (Congruence.coherentMul_respects coefficient coefficient sourcePeriod.1 sourceComparison.first
      (NamedEquivalent.refl coefficient.name) firstPeriod.symm))
  have denominators : NamedEquivalent targetComparison.first.name
      (Arithmetic.Mul.scaleName factor sourceComparison.first).name :=
    Eq.ndrec (motive := fun scalar => NamedEquivalent targetComparison.first.name
      (CoherentNamed.mul scalar sourceComparison.first).name) denominatorMeaning coefficientOriginal
  have nonzero : factor ≠ 0 := by
    intro zero
    have real := congrArg Canonical.re (factorOriginal.symm.trans zero)
    exact positive.ne' real
  let quotients := Division.Prepared.Quotient.common_scale first.quotient last.quotient factor nonzero
    numerators denominators
  let winding := CoherentNamed.Coherence.exact (turn.winding : Canonical)
  let relation := coherentAdd_respects first.quotient.output last.quotient.output winding winding
    quotients (NamedEquivalent.refl winding.name)
  have firstOriginal : first.reading = CoherentNamed.add first.quotient.output winding := first.reading_eq
  have lastOriginal : last.reading = CoherentNamed.add last.quotient.output winding := last.reading_eq
  let before := Eq.ndrec (motive := fun name => NamedEquivalent first.reading.name name)
    (NamedEquivalent.refl first.reading.name) (congrArg CoherentNamed.name firstOriginal)
  let after := Eq.ndrec (motive := fun name => NamedEquivalent last.reading.name name)
    (NamedEquivalent.refl last.reading.name) (congrArg CoherentNamed.name lastOriginal)
  exact before.trans (relation.trans after.symm)

/-- Genuine retained positive-factor image geometry preserves the same two completed signed source readings.

Both original Source banks, image curves/preparations, weighted maps and
bounds, scalar programs, heads and geometric views remain supplied caches.
Actual quarter and prefix admissions derive the only local comparisons;
one materialized quarter bank serves both period and endpoint folds. The
original full-loop comparisons identify physical denominators, and both
completed quotients consume their own paid apartness. No desired source,
period, reading or integer equation is assumed or observed again.
-/
public def parameter_equivalent
    (change : Pair.ParameterMap Rational sourceParameter targetParameter) (positive : 0 < change.factor)
    (turn : Lifted sourceParameter)
    (first : TurnObservation source turn sourceComparison sourceOutputs sourcePeriod sourceDenominator)
    (last : TurnObservation target (Lifted.transport change positive target.positive turn)
      targetComparison targetOutputs targetPeriod targetDenominator)
    (images : VectorData RationalCurve 4)
    (imagesOriginal : ∀ side, images side = parameterSegment change ⟨(Quadrant.axis side).x,
      (Quadrant.axis side).y⟩ ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩)
    (preparations : DependentVector (fun side : Quadrant => Prepared (images side) 0 1))
    (matrices : VectorData (Matrix2 Rational) 4)
    (matricesOriginal : ∀ side, matrices side = parameterWeights change side)
    (floors tangents remainders : VectorData Rational 4)
    (floorsOriginal : ∀ side, floors side =
      min (parameterWeight change side) (parameterWeight change (Quadrant.next side)))
    (tangentsOriginal : ∀ side, tangents side = (matrices side).determinant ^ 2 / (floors side) ^ 4)
    (remaindersOriginal : ∀ side, remainders side =
      ((matrices side).determinant * (matrices side).c) ^ 2 / (floors side) ^ 6)
    (factor : Canonical) (factorOriginal : factor = ⟨change.factor, 0⟩)
    (coefficient : CoherentNamed) (coefficientOriginal : coefficient = CoherentNamed.Coherence.exact factor)
    (scaled : VectorData RefinementProgram 4)
    (scaledOriginal : ∀ side, scaled side = (source.programs side).scale factor)
    (scaledHeads : VectorData CoherentNamed 4) (scaledHeadsOriginal : ∀ side, scaledHeads side = (scaled side).output)
    (sourceViews scaledViews : VectorData GeometricApproximation 4)
    (sourceViewsOriginal : ∀ side, sourceViews side = (source.programs side).geometric)
    (scaledViewsOriginal : ∀ side, scaledViews side = (scaled side).geometric)
    (imageInterval : Prepared (images first.arc.quadrant) 0 first.arc.time)
    (restricted : Matrix2 Rational)
    (restrictedOriginal : restricted = Parameter.restrict (matrices first.arc.quadrant) 0 first.arc.time)
    (arcTangent arcRemainder : Rational)
    (arcTangentOriginal : arcTangent = restricted.determinant ^ 2 / (floors first.arc.quadrant) ^ 4)
    (arcRemainderOriginal : arcRemainder =
      (restricted.determinant * restricted.c) ^ 2 / (floors first.arc.quadrant) ^ 6)
    (scaledPrefix : RefinementProgram) (scaledPrefixOriginal : scaledPrefix = first.arc.program.scale factor)
    (scaledPrefixHead : CoherentNamed) (scaledPrefixHeadOriginal : scaledPrefixHead = scaledPrefix.output)
    (prefixView scaledPrefixView : GeometricApproximation)
    (prefixViewOriginal : prefixView = first.arc.program.geometric)
    (scaledPrefixViewOriginal : scaledPrefixView = scaledPrefix.geometric)
    (quarterWord : List Quadrant) (quarterWordOriginal : quarterWord = [0, 1, 2, 3])
    (prefixWord : List (Option Quadrant)) (prefixWordOriginal : prefixWord = Endpoint.occurrences first.arc.quadrant) :
    NamedEquivalent first.reading.name last.reading.name := by
  let quarters := DependentVector.ofFn fun side : Quadrant =>
    let relation := parameter_quarter_output change source target positive side (imagesOriginal side)
      (preparations.get side) (matrices side) (matricesOriginal side) (floors side) (tangents side) (remainders side)
      (floorsOriginal side) (tangentsOriginal side) (remaindersOriginal side) factor factorOriginal
      (scaled side) (scaledOriginal side) (sourceOutputs side) (targetOutputs side) (scaledHeads side)
      (first.outputs_eq side) (last.outputs_eq side) (scaledHeadsOriginal side)
      (sourceViews side) (scaledViews side) (sourceViewsOriginal side) (scaledViewsOriginal side)
    Eq.ndrec (motive := fun scalar => NamedEquivalent (targetOutputs side).name
      (CoherentNamed.mul scalar (sourceOutputs side)).name) relation coefficientOriginal.symm
  let prefixRelation := Endpoint.Prefix.transport_output change first.arc last.arc
    (preparations.get first.arc.quadrant) imageInterval (matrices first.arc.quadrant) (floors first.arc.quadrant)
    restricted arcTangent arcRemainder factor scaledPrefix
    first.prefixOutput last.prefixOutput scaledPrefixHead prefixView scaledPrefixView
    positive (imagesOriginal first.arc.quadrant) (matricesOriginal first.arc.quadrant)
    (floorsOriginal first.arc.quadrant) restrictedOriginal arcTangentOriginal arcRemainderOriginal
    factorOriginal scaledPrefixOriginal first.prefixOutput_eq last.prefixOutput_eq
    scaledPrefixHeadOriginal prefixViewOriginal scaledPrefixViewOriginal
  let arcMeaning := Eq.ndrec (motive := fun scalar => NamedEquivalent last.prefixOutput.name
    (CoherentNamed.mul scalar first.prefixOutput).name) prefixRelation coefficientOriginal.symm
  exact reading_from_heads change positive turn first last factor factorOriginal coefficient coefficientOriginal
    quarters arcMeaning quarterWord quarterWordOriginal prefixWord prefixWordOriginal

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.TurnObservation
