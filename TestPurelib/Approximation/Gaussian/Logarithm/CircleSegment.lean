module
import Purelib.Approximation.Matrix.Operational.Named

import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Segment.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning.Prefix
import Purelib.Examples.RationalFunctions.CircleQuarterTurning
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Affine
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source.Endpoint
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.RationalFunctions.Curve.Substitution
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Admission.Conjugate
import Purelib.Data.Gaussian.Constants
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Integration.Path.Primitive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Retained signed Cayley source segments

The same original circle and differential feed positive, negative and zero
segments. The nonzero endpoints lie outside the single guarded source
window. Their actual continued charts, source programs and endpoint
comparisons are constructed from the original finite primitive paths.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.CircleSegment

open Purelib
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Path.Primitive
open Purelib.Examples.RationalFunctions

/-- The actual original circle coefficient cache is built once for all three signed segments. -/
private def curve := Circle.circle 1

/-- The same exact original initial circle point is retained before constructing the source chart. -/
private def initialPoint := curve.point 0

/-- The original circle's two derivative tables are constructed once before source admission. -/
private def differential := RationalCurve.Differential.ofCurve curve

/-- The exact original unit anchor supplies the actual initial correction and chart. -/
private def seed : Chart.Anchored.AnchoredChart (CoherentNamed.Coherence.exact initialPoint) :=
  Chart.Anchor.Unit.exactOneAnchor

/-- The same actual initial anchored output is cached once for all signed segments and endpoint readers. -/
private def seedOutput := seed.output (input := CoherentNamed.Coherence.exact initialPoint)

/-- The positive endpoint uses seven genuine reanchored source edges. -/
private def positive :=
  Segment.ofCurve 1 (by decide) curve rfl 2 initialPoint rfl seed seedOutput rfl

/-- The negative endpoint uses the same source owners with genuinely signed restoring windows. -/
private def negative :=
  Segment.ofCurve 1 (by decide) curve rfl (-2) initialPoint rfl seed seedOutput rfl

/-- Endpoint zero retains one actual zero-width original source edge. -/
private def stationary :=
  Segment.ofCurve 1 (by decide) curve rfl 0 initialPoint rfl seed seedOutput rfl

/-- The positive actual program inventory has its independently computed original count. -/
private theorem positive_length : positive.programs.length = 7 :=
  (Segment.ofCurve_programs_length 1 (by decide) curve rfl 2 initialPoint rfl
    seed seedOutput rfl).trans (by decide)

/-- The negative actual program inventory has its independently computed original count. -/
private theorem negative_length : negative.programs.length = 7 :=
  (Segment.ofCurve_programs_length 1 (by decide) curve rfl (-2) initialPoint rfl
    seed seedOutput rfl).trans (by decide)

/-- The stationary program inventory retains the genuine zero-width source occurrence. -/
private theorem stationary_length : stationary.programs.length = 1 :=
  (Segment.ofCurve_programs_length 1 (by decide) curve rfl 0 initialPoint rfl
    seed seedOutput rfl).trans (by decide)

/-- Every positive actual source program has its same original differential and whole-cell payment. -/
private theorem positive_admission :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission differential program window.1 window.2)
      positive.programs
      (Segment.windows (Segment.width 2 7) 7 0) :=
  Segment.ofCurve_admission 1 (by decide) curve rfl 2 initialPoint rfl seed seedOutput rfl differential

/-- Every negative actual source program has the genuine signed coefficient and whole-cell payment. -/
private theorem negative_admission :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission differential program window.1 window.2)
      negative.programs
      (Segment.windows (Segment.width (-2) 7) 7 0) :=
  Segment.ofCurve_admission 1 (by decide) curve rfl (-2) initialPoint rfl seed seedOutput rfl differential

/-- The actual zero-width source program keeps the original whole-cell admission and correction. -/
private theorem stationary_admission :
    List.Forall₂ (fun program (window : Rational × Rational) =>
      RestoredAdmission differential program window.1 window.2)
      stationary.programs (Segment.windows 0 1 0) :=
  Segment.ofCurve_admission 1 (by decide) curve rfl 0 initialPoint rfl seed seedOutput rfl differential

/-- The same retained final physical point is the original positive parameter reading. -/
private theorem positive_point : positive.point = curve.point 2 := positive.point_eq

/-- The same retained final physical point is the original negative parameter reading. -/
private theorem negative_point : negative.point = curve.point (-2) := negative.point_eq

/-- Read the original primitive output once from an arbitrary retained actual source path. -/
private def output {source : CoherentNamed} {target : Canonical}
    (retained : Segment.Realization source target) : CoherentNamed :=
  retained.path.integralSum

/-- Read the original endpoint difference from those same source and terminal chart owners. -/
private def difference {source : CoherentNamed} {target : Canonical}
    (retained : Segment.Realization source target) : CoherentNamed :=
  primitiveDifference source retained.output

/-- The original finite FTC derives endpoint meaning for the same retained path and output. -/
private def meaning {source : CoherentNamed} {target : Canonical}
    (retained : Segment.Realization source target) :
    Equivalence.NamedEquivalent (output retained).name (difference retained).name :=
  retained.path.integralSum_eq_difference

/-- The actual positive source output is retained before its endpoint comparison. -/
private def positiveOutput := output (source := seedOutput) (target := curve.point 2) positive

/-- The actual positive terminal difference keeps its original continued chart correction. -/
private def positiveDifference := difference (source := seedOutput) (target := curve.point 2) positive

/-- The actual positive comparison consumes the same source path and its original finite FTC. -/
private def positiveMeaning : Equivalence.NamedEquivalent positiveOutput.name positiveDifference.name :=
  meaning (source := seedOutput) (target := curve.point 2) positive

/-- The actual negative source output is retained before its endpoint comparison. -/
private def negativeOutput := output (source := seedOutput) (target := curve.point (-2)) negative

/-- The actual negative terminal difference keeps its original signed continuation correction. -/
private def negativeDifference := difference (source := seedOutput) (target := curve.point (-2)) negative

/-- The actual negative comparison uses the original finite FTC without an assigned lift or carry. -/
private def negativeMeaning : Equivalence.NamedEquivalent negativeOutput.name negativeDifference.name :=
  meaning (source := seedOutput) (target := curve.point (-2)) negative

/-- Fold the actual supplied per-occurrence head observations once in their original order. -/
private def observedOutput (word : List RefinementProgram) (heads : Fin word.length → CoherentNamed) : CoherentNamed :=
  Coherent.Additive.Sum.sumList (List.ofFn heads)

/-- The supplied head bank has the exact original ordered program-output inventory. -/
private theorem observedHeads_eq (word : List RefinementProgram) (heads : Fin word.length → CoherentNamed)
    (original : ∀ index, heads index = (Segment.Source.program word index).output) :
    List.ofFn heads = word.map (fun value : RefinementProgram => value.output) := by
  have mapped : List.ofFn (fun index : Fin word.length => (Segment.Source.program word index).output) =
      word.map (fun value : RefinementProgram => value.output) :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin word.length => word[index.val]'index.isLt)
      (transform := fun value : RefinementProgram => value.output)).symm.trans
        (congrArg (List.map (fun value : RefinementProgram => value.output)) (OfFn.Basic.ofFn_getElem word))
  exact (OfFn.Basic.ofFn_congr original).trans mapped

/-- The retained head inventory supplies each original program's literal output equation. -/
private theorem observedHeads_original (word : List RefinementProgram) (heads : Fin word.length → CoherentNamed)
    (original : ∀ index, heads index = (Segment.Source.program word index).output) :
    List.Forall₂ (fun (value : CoherentNamed) (program : RefinementProgram) => value = program.output)
      (List.ofFn heads) word := by
  have actual (remaining : List RefinementProgram) :
      List.Forall₂ (fun (value : CoherentNamed) (program : RefinementProgram) => value = program.output)
        (remaining.map (fun value : RefinementProgram => value.output)) remaining := by
    induction remaining with
    | nil => exact .nil
    | cons head tail rest => exact .cons rfl rest
  exact (observedHeads_eq word heads original).symm ▸ actual word

/-- The head-cache fold is exactly the original program-output fold through its actual bounded inventory. -/
private theorem observedOutput_eq (word : List RefinementProgram) (heads : Fin word.length → CoherentNamed)
    (original : ∀ index, heads index = (Segment.Source.program word index).output) :
    observedOutput word heads = RefinementProgram.outputSum word :=
  (congrArg Coherent.Additive.Sum.sumList (observedHeads_eq word heads original)).trans
    (RefinementProgram.outputSum_eq_sumList word).symm

/-- The independent original signed whole source retains its own parameter, quotient and reciprocal-program caches. -/
private def positiveAffine := Circle.Source.affine 2

/-- The independent original imaginary integrand program is constructed once from that same affine source. -/
private def positiveWhole := positiveAffine.program.scale (⟨0, 1⟩ : Canonical)

/-- Every actual whole-source cell admits the signed circle coefficient through the original quotient construction. -/
private theorem positiveWhole_admitted : positiveWhole.Admits (Segment.Source.coefficient 2) :=
  Circle.Source.affine_imaginary_admits 2 positiveAffine positiveWhole rfl

/-- The original ordered program inventory is materialized once from the same retained Segment path. -/
private def positiveWord := positive.programs

/-- Every actual logarithm-program head observation is retained once over its original bounded occurrence. -/
private def positiveHeads : Data.Vector CoherentNamed positiveWord.length :=
  vectorOfFn (fun index => (Segment.Source.program positiveWord index).output)

/-- The original logarithm-word output is folded from those same retained heads once. -/
private def positiveWordOutput := observedOutput positiveWord positiveHeads

/-- The original logarithm-word geometric view is retained once over those same actual programs. -/
private def positiveWordGeometric := RefinementProgram.geometricSum positiveWord

/-- The independent original whole-source output is retained once before comparison. -/
private def positiveWholeOutput := positiveWhole.output

/-- The independent original whole-source geometric view is retained once before comparison. -/
private def positiveWholeGeometric := positiveWhole.geometric

/-- The derived signed finite source comparison consumes the original charts, programs, heads and both whole caches. -/
private def positiveSourceMeaning :
    Equivalence.NamedEquivalent positiveWholeOutput.name positiveWordOutput.name :=
  Segment.Source.ofCurve_output_equivalent 1 (by decide) curve rfl 2 initialPoint rfl seed seedOutput rfl
    positive rfl positiveWord rfl differential positiveWhole positiveWhole_admitted positiveHeads
    (fun index => vectorOfFn_apply _ index) positiveWholeOutput positiveWordOutput rfl
    (observedOutput_eq _ positiveHeads (fun index => vectorOfFn_apply _ index))
    positiveWholeGeometric positiveWordGeometric rfl rfl

/-- The independent original signed whole source retains its own parameter, quotient and reciprocal-program caches. -/
private def negativeAffine := Circle.Source.affine (-2)

/-- The independent original imaginary integrand program is constructed once from that same affine source. -/
private def negativeWhole := negativeAffine.program.scale (⟨0, 1⟩ : Canonical)

/-- Every actual whole-source cell admits the signed circle coefficient through the original quotient construction. -/
private theorem negativeWhole_admitted : negativeWhole.Admits (Segment.Source.coefficient (-2)) :=
  Circle.Source.affine_imaginary_admits (-2) negativeAffine negativeWhole rfl

/-- The original ordered program inventory is materialized once from the same retained Segment path. -/
private def negativeWord := negative.programs

/-- Every actual logarithm-program head observation is retained once over its original bounded occurrence. -/
private def negativeHeads : Data.Vector CoherentNamed negativeWord.length :=
  vectorOfFn (fun index => (Segment.Source.program negativeWord index).output)

/-- The original logarithm-word output is folded from those same retained heads once. -/
private def negativeWordOutput := observedOutput negativeWord negativeHeads

/-- The original logarithm-word geometric view is retained once over those same actual programs. -/
private def negativeWordGeometric := RefinementProgram.geometricSum negativeWord

/-- The independent original whole-source output is retained once before comparison. -/
private def negativeWholeOutput := negativeWhole.output

/-- The independent original whole-source geometric view is retained once before comparison. -/
private def negativeWholeGeometric := negativeWhole.geometric

/-- The derived signed finite source comparison consumes the original charts, programs, heads and both whole caches. -/
private def negativeSourceMeaning :
    Equivalence.NamedEquivalent negativeWholeOutput.name negativeWordOutput.name :=
  Segment.Source.ofCurve_output_equivalent 1 (by decide) curve rfl (-2) initialPoint rfl seed seedOutput rfl
    negative rfl negativeWord rfl differential negativeWhole negativeWhole_admitted negativeHeads
    (fun index => vectorOfFn_apply _ index) negativeWholeOutput negativeWordOutput rfl
    (observedOutput_eq _ negativeHeads (fun index => vectorOfFn_apply _ index))
    negativeWholeGeometric negativeWordGeometric rfl rfl

/-- The independent original signed whole source retains its own parameter, quotient and reciprocal-program caches. -/
private def stationaryAffine := Circle.Source.affine 0

/-- The independent original imaginary integrand program is constructed once from that same affine source. -/
private def stationaryWhole := stationaryAffine.program.scale (⟨0, 1⟩ : Canonical)

/-- Every actual whole-source cell admits the signed circle coefficient through the original quotient construction. -/
private theorem stationaryWhole_admitted : stationaryWhole.Admits (Segment.Source.coefficient 0) :=
  Circle.Source.affine_imaginary_admits 0 stationaryAffine stationaryWhole rfl

/-- The original ordered program inventory is materialized once from the same retained Segment path. -/
private def stationaryWord := stationary.programs

/-- Every actual logarithm-program head observation is retained once over its original bounded occurrence. -/
private def stationaryHeads : Data.Vector CoherentNamed stationaryWord.length :=
  vectorOfFn (fun index => (Segment.Source.program stationaryWord index).output)

/-- The original logarithm-word output is folded from those same retained heads once. -/
private def stationaryWordOutput := observedOutput stationaryWord stationaryHeads

/-- The original logarithm-word geometric view is retained once over those same actual programs. -/
private def stationaryWordGeometric := RefinementProgram.geometricSum stationaryWord

/-- The independent original whole-source output is retained once before comparison. -/
private def stationaryWholeOutput := stationaryWhole.output

/-- The independent original whole-source geometric view is retained once before comparison. -/
private def stationaryWholeGeometric := stationaryWhole.geometric

/-- The derived signed finite source comparison consumes the original charts, programs, heads and both whole caches. -/
private def stationarySourceMeaning :
    Equivalence.NamedEquivalent stationaryWholeOutput.name stationaryWordOutput.name :=
  Segment.Source.ofCurve_output_equivalent 1 (by decide) curve rfl 0 initialPoint rfl seed seedOutput rfl
    stationary rfl stationaryWord rfl differential stationaryWhole stationaryWhole_admitted stationaryHeads
    (fun index => vectorOfFn_apply _ index) stationaryWholeOutput stationaryWordOutput rfl
    (observedOutput_eq _ stationaryHeads (fun index => vectorOfFn_apply _ index))
    stationaryWholeGeometric stationaryWordGeometric rfl rfl

/-- The same negative original segment is split only at its actual finite quadrant axis. -/
private def endpointItems := Circle.Parameter.quadrantIntervals (-2)

/-- Each bounded original position reads that exact retained physical occurrence. -/
private def endpointOccurrence (index : Fin endpointItems.length) := endpointItems[index.val]'index.isLt

/-- The actual source windows are materialized once from those same physical occurrences. -/
private def endpointWindows := Circle.Parameter.quadrantWindows (-2) endpointItems

/-- The same original circle differential supplies both signed physical quarter preparations. -/
private def endpointPartials := Data.Vector.DependentVector.ofFn (fun index : Fin endpointItems.length =>
  RationalCurve.Turning.Prepared.ofDifferential differential
    (endpointOccurrence index).2.start (endpointOccurrence index).2.finish)

/-- The original affine source cache type retains its actual signed physical interval. -/
private abbrev EndpointIntervalSource (index : Fin endpointItems.length) :=
  RefinementProgram.AffineSource Circle.kernel (endpointOccurrence index).2 1
    (1 + 2 * ((endpointOccurrence index).2.start ^ 2 +
      ((endpointOccurrence index).2.finish - (endpointOccurrence index).2.start) ^ 2))
    (4 * ((endpointOccurrence index).2.finish - (endpointOccurrence index).2.start) ^ 2)

/-- Each independently constructed physical interval source is cached once over the original occurrence table. -/
private def endpointSources : Data.Vector.DependentVector EndpointIntervalSource :=
  Data.Vector.DependentVector.ofFn (fun index =>
    Circle.Source.interval (endpointOccurrence index).2.start (endpointOccurrence index).2.finish)

/-- The actual physical program table adopts the same retained source-program pointers. -/
private def endpointPrograms := vectorOfFn (fun index : Fin endpointItems.length =>
  (endpointSources.get index).program)

/-- Every actual interval source admits its own genuine same-circle coefficient and supplied differential. -/
private theorem endpoint_admitted (index : Fin endpointItems.length) :
    (endpointPrograms index).Admits ((endpointPartials.get index).turningCoefficient 1) := by
  dsimp only [endpointPrograms]
  rewrite [vectorOfFn_apply]
  exact Circle.Source.interval_admits _ _ _ _ _ (endpointSources.get index) (endpointPartials.get index)

/-- Both original nonlinear parameter matrices are cached once for their actual signed source intervals. -/
private def endpointMatrices := vectorOfFn (fun index : Fin endpointItems.length =>
  Geometry.Projective.Homography.Parameter.restrict (Circle.Parameter.quadrantMatrix (endpointOccurrence index).1)
    (endpointOccurrence index).2.start (endpointOccurrence index).2.finish)

/-- The actual physical program word preserves both original quadrant occurrences in order. -/
private def endpointWord := List.ofFn endpointPrograms

/-- Each original physical source head observation is retained before constructing either whole fold. -/
private def endpointHeads := vectorOfFn (fun index : Fin endpointItems.length => (endpointPrograms index).output)

/-- The same retained head table produces the physical word output once. -/
private def endpointWordOutput := Coherent.Additive.Sum.sumList (List.ofFn endpointHeads)

/-- The head-cache fold is the exact original ordered physical word output. -/
private theorem endpointWordOutput_original : endpointWordOutput = RefinementProgram.outputSum endpointWord := by
  dsimp only [endpointWordOutput, endpointWord]
  rewrite [RefinementProgram.outputSum_eq_sumList, OfFn.Basic.map_ofFn]
  apply congrArg Coherent.Additive.Sum.sumList
  exact OfFn.Basic.ofFn_congr (fun index => vectorOfFn_apply _ index)

/-- The original physical word geometric view is retained once with that same source ordering. -/
private def endpointWordGeometric := RefinementProgram.geometricSum endpointWord

/-- The proper unit-time curve uses the actual signed physical parameter rather than a reversed source convention. -/
private def endpointParameter : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial :=
  ⟨[⟨-2, 0⟩, 0]⟩

/-- The actual signed parameter table reads minus twice its original unit time. -/
private theorem endpointParameter_eval (time : Rational) :
    endpointParameter.eval (Data.Gaussian.Cast.Path.ofCoordinate time) =
      Data.Gaussian.Cast.Path.ofCoordinate ((-2) * time) := by
  apply Data.Gaussian.Basic.ext
  · change ((0 : Rational) * time - 0 * 0 + (-2)) * time - (0 * 0 + 0 * time + 0) * 0 + 0 = (-2) * time
    ring1
  · change ((0 : Rational) * time - 0 * 0 + (-2)) * 0 + (0 * 0 + 0 * time + 0) * time + 0 = 0
    ring1

/-- The actual unit-time original rational curve is materialized once from the same circle and signed parameter. -/
private def endpointCurve := curve.precompose endpointParameter

/-- The physical unit-time quotient derivative cache is constructed once for that same retained curve. -/
private def endpointDifferential := RationalCurve.Differential.ofCurve endpointCurve

/-- The physical independent scan keeps the same original derivative and cleared-path caches. -/
private def endpointPrepared := RationalCurve.Turning.Prepared.ofDifferential endpointDifferential 0 1

/-- The actual signed physical curve keeps the original all-time denominator domain. -/
private theorem endpoint_defined (time : Rational) : endpointCurve.denominatorAt time ≠ 0 :=
  curve.denominatorAt_precompose_ne endpointParameter time ((-2) * time)
    (endpointParameter_eval time) (Circle.circle_denominator_ne _ _)

/-- The original unit-time path reads the same physical circle point at its actual signed parameter. -/
private theorem endpoint_point (time : Rational) : endpointCurve.point time = curve.point ((-2) * time) :=
  curve.point_precompose endpointParameter time ((-2) * time) (endpointParameter_eval time)

/-- The same original unit-time denominator quadrance has a genuine unit lower bound. -/
private theorem endpoint_denominator_bound (time : Rational) : 1 ≤ (endpointCurve.denominatorAt time).normSq := by
  dsimp only [endpointCurve]
  rewrite [RationalCurve.denominatorAt_precompose _ _ _ _ (endpointParameter_eval time)]
  change 1 ≤ ((Circle.circle 1).denominatorAt ((-2) * time)).normSq
  rewrite [Circle.circle_denominatorAt]
  change 1 ≤ (((-2) * time) ^ 2 + 1) * (((-2) * time) ^ 2 + 1) + 0 * 0
  have floor : (1 : Rational) ≤ ((-2) * time) ^ 2 + 1 :=
    (show (1 : Rational) = 0 + 1 by decide).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.sq_nonneg_direct _) (Data.Rat.Fraction.Order.Basic.le_refl 1))
  have squared := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) floor 2
  rewrite [one_pow] at squared
  exact squared.trans_eq (by ring1)

/-- The original physical signed circle point has exact unit quadrance throughout its actual parameter domain. -/
private theorem endpoint_point_bound (time : Rational) : 1 ≤ (endpointCurve.point time).normSq := by
  rewrite [endpoint_point]
  change 1 ≤ ((Circle.circle 1).point ((-2) * time)).normSq
  rewrite [Circle.normSq_circle_point]
  change (1 : Rational) ≤ 1 * 1 + 0 * 0
  decide

/-- The independent original polynomial clearance retains genuine whole-unit denominator and point bounds. -/
private def endpointClearance := endpointPrepared.clearance (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds)
  1 1 (by decide) (by decide) (fun time _ => endpoint_defined time)
  (fun time _ => endpoint_denominator_bound time) (fun time _ => endpoint_point_bound time)

/-- The original cover and its signed normalization are scanned independently of every source program. -/
private def endpointComparison := Geometry.Rational.Plane.Turn.Path.Winding.Comparison.scan endpointPrepared.edge
  (parameter := (1 : Rational)) (by decide)
  (by rewrite [endpointPrepared.edge_start, endpointPrepared.edge_stop]; decide) endpointClearance

/-- The independently retained actual geometric scan computes the negative included-cut departure. -/
private theorem endpoint_crossings : endpointComparison.traversal.crossings = -1 :=
  (Circle.parameter_crossings endpointPrepared (by decide) (-2) (fun time _ _ => endpoint_defined time)
    (fun time _ _ => (endpoint_point time).trans
      (congrArg curve.point (show (-2) * time = (-2) * (time - 0) by ring1))) endpointComparison).trans (by decide)

/-- The same four original canonical diamond sides form one actual retained D1 source geometry bank. -/
private def canonicalCurves := vectorOfFn Line.Radial.diamondSide

/-- Each canonical original preparation retains the same side and constructs its derivative and edge once. -/
private def canonicalPreparations := Data.Vector.DependentVector.ofFn (fun index : Geometry.Plane.Quadrant =>
  RationalCurve.Turning.Prepared.ofCurve (canonicalCurves index) 0 1)

/-- The original D1 constructor builds the canonical quotient/program caches from those actual side owners. -/
private def canonical := Line.Radial.Diamond.Source.ofPrepared 1 (by decide) canonicalCurves
  (fun index => vectorOfFn_apply _ index) canonicalPreparations

/-- The original certified period program is retained once from that same four-side source bank. -/
private def canonicalPeriod := canonical.periodProgram

/-- The four actual canonical source heads are retained before either whole period fold. -/
private def canonicalHeads := vectorOfFn (fun index : Geometry.Plane.Quadrant => (canonical.programs index).output)

/-- The actual canonical period output is folded once from the same original four head observations. -/
private def canonicalOutput := Coherent.Additive.Sum.sumList
  [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3]

/-- The period head fold has its exact original program-word identity. -/
private theorem canonicalOutput_original : canonicalOutput = RefinementProgram.outputSum canonical.word := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3] =
    Coherent.Additive.Sum.sumList
      [(canonical.programs 0).output, (canonical.programs 1).output,
        (canonical.programs 2).output, (canonical.programs 3).output]
  dsimp only [canonicalHeads]
  rewrite [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The same retained four-side original source word supplies the genuine period geometric fold. -/
private def canonicalGeometric := RefinementProgram.geometricSum canonical.word

/-- The period observations retain both independently materialized original whole folds. -/
private def canonicalFold := (canonicalOutput, canonicalGeometric)

/-- The actual negative endpoint's radial coordinate is cached once from its genuine third-quadrant circle geometry. -/
private def endpointTime := Circle.Parameter.quadrantValue 2 (-2)

/-- The actual retained endpoint radial coordinate lies in the original closed unit diamond side. -/
private theorem endpointTime_inside : 0 ≤ endpointTime ∧ endpointTime ≤ 1 :=
  Circle.Parameter.quadrantValue_inside 2 (-2) (by decide)

/-- The endpoint preparation adopts the same original canonical side differential and caches its actual edge once. -/
private def endpointPrefix := RationalCurve.Turning.Prepared.ofDifferential
  (canonical.preparations.get 2).differential 0 endpointTime

/-- The actual canonical endpoint integrand is cached once at that retained prefix interval. -/
private def endpointPrefixExpression := canonical.intervalExpression 2 0 endpointTime

/-- The prefix reciprocal program uses the same side, original expression and actual whole-cell bounds. -/
private def endpointPrefixProgram := canonical.intervalProgram 2 0 endpointTime ⟨by decide, by decide⟩
  endpointTime_inside endpointPrefix endpointPrefixExpression rfl

/-- The actual endpoint prefix program has a genuine admission from the same original canonical geometry. -/
private theorem endpointPrefix_admitted : endpointPrefixProgram.Admits (endpointPrefix.turningCoefficient 1) :=
  canonical.interval_admitted 2 0 endpointTime ⟨by decide, by decide⟩ endpointTime_inside
    endpointPrefix endpointPrefixExpression rfl

/-- The actual original prefix source output is retained before constructing its endpoint fold. -/
private def endpointPrefixOutput := endpointPrefixProgram.output

/-- The same original endpoint source fold reads its preceding canonical heads and actual prefix output once. -/
private def endpointRaw := Endpoint.folds canonical 2 endpointPrefixProgram
  canonicalHeads endpointPrefixOutput

/-- The included-cut endpoint convention is applied through the original constructor to those same supplied folds. -/
private def endpointFold := Endpoint.ofFolds 2 endpointTime endpointRaw canonicalFold

/-- The actual source-meaning result keeps the same endpoint and independent scan's signed period factor. -/
private def endpointResult :=
  (CoherentNamed.add endpointFold.1
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (endpointComparison.traversal.crossings : Canonical))
      canonicalFold.1),
    endpointFold.2.add
      ((Geometric.GeometricApproximation.exact
        (endpointComparison.traversal.crossings : Canonical)).mul canonicalFold.2))

/-- The independent real whole-source output is retained once alongside its existing original signed quotient caches. -/
private def negativeRealOutput := negativeAffine.program.output

/-- The independent real whole-source geometric observation is retained before the source-meaning comparison. -/
private def negativeRealGeometric := negativeAffine.program.geometric

/-- The negative whole source derives its D1 endpoint potential and independently scanned negative period.

Both physical quarter programs and every original canonical prefix/period
head and whole fold remain actual retained caches. All local source bounds
and curve coefficients are constructed from the original owners; no desired
source identity or carry is supplied to the generic production adopter.
-/
private def negativeEndpointMeaning : Equivalence.NamedEquivalent negativeRealOutput.name endpointResult.1.name :=
  Circle.Source.affine_endpoint_output_equivalent (-2) canonical canonicalPeriod rfl endpointItems rfl
    endpointOccurrence (OfFn.Basic.ofFn_getElem endpointItems).symm endpointMatrices
    (fun index => vectorOfFn_apply _ index) endpointPartials.get endpointPrograms endpoint_admitted
    endpointWordGeometric rfl endpointPrepared (fun time _ _ => endpoint_defined time)
    (fun time _ _ => (endpoint_point time).trans
      (congrArg curve.point (show (-2) * time = (-2) * (time - 0) by ring1))) endpointComparison
    2 (by decide) endpointTime rfl endpointPrefix endpointPrefixProgram endpointPrefix_admitted
    endpointRaw canonicalFold endpointFold
    (Endpoint.folds_geometric canonical 2 endpointPrefixProgram
      canonicalHeads endpointPrefixOutput) rfl rfl endpointHeads (fun index => vectorOfFn_apply _ index)
    endpointWordOutput endpointWordOutput_original canonicalHeads (fun index => vectorOfFn_apply _ index)
    endpointPrefixOutput rfl (Endpoint.folds_output canonical 2 endpointPrefixProgram
      canonicalHeads endpointPrefixOutput (fun index => vectorOfFn_apply _ index) rfl)
    canonicalOutput_original endpointResult rfl rfl negativeAffine endpointWindows rfl
    negativeRealOutput rfl negativeRealGeometric rfl

/-- The original imaginary scaled program keeps the same actual real/imaginary whole output and geometric caches. -/
private def negativeScaledMeaning : Equivalence.NamedEquivalent
    (Arithmetic.Mul.scaleName (⟨0, 1⟩ : Canonical) negativeRealOutput).name negativeWholeOutput.name :=
  Integration.Program.Comparison.scaleProgram_output_equivalent_ofObservations (⟨0, 1⟩ : Canonical)
    negativeAffine.program negativeWhole rfl negativeRealOutput negativeWholeOutput
    negativeRealGeometric negativeWholeGeometric rfl rfl rfl rfl

/-- Adopt all four completed original stages once without replaying any source, scan, comparison or FTC constructor. -/
private def negativeEndpointReadings :=
  Segment.Source.endpointOfComparisons
    (count := endpointItems.length)
    (endpoint := (-2))
    (canonical := canonical)
    (period := canonicalPeriod)
    (period_original := rfl)
    (items := endpointItems)
    (original := rfl)
    (occurrences := endpointOccurrence)
    (inventory := (OfFn.Basic.ofFn_getElem endpointItems).symm)
    (matrices := endpointMatrices)
    (matrices_original := (fun index => vectorOfFn_apply _ index))
    (partials := endpointPartials.get)
    (programs := endpointPrograms)
    (admitted := endpoint_admitted)
    (geometric := endpointWordGeometric)
    (geometric_original := rfl)
    (curve := endpointCurve)
    (physical := endpointPrepared)
    (defined := (fun time _ _ => endpoint_defined time))
    (points := (fun time _ _ => (endpoint_point time).trans
      (congrArg curve.point (show (-2) * time = (-2) * (time - 0) by ring1))))
    (comparison := endpointComparison)
    (entry := 2)
    (inside := (by decide))
    (radial := endpointTime)
    (radial_original := rfl)
    (initialPreparation := endpointPrefix)
    (prefixProgram := endpointPrefixProgram)
    (prefixAdmitted := endpointPrefix_admitted)
    (raw := endpointRaw)
    (periodFold := canonicalFold)
    (actual := endpointFold)
    (raw_original := (Endpoint.folds_geometric canonical 2 endpointPrefixProgram
      canonicalHeads endpointPrefixOutput))
    (period_original_fold := rfl)
    (actual_original := rfl)
    (headOutputs := endpointHeads)
    (heads_original := (fun index => vectorOfFn_apply _ index))
    (sourceOutput := endpointWordOutput)
    (sourceOutput_original := endpointWordOutput_original)
    (quarterOutputs := canonicalHeads)
    (quarters_original := (fun index => vectorOfFn_apply _ index))
    (prefixOutput := endpointPrefixOutput)
    (prefixOutput_original := rfl)
    (rawOutput_original := (Endpoint.folds_output canonical 2 endpointPrefixProgram
      canonicalHeads endpointPrefixOutput (fun index => vectorOfFn_apply _ index) rfl))
    (periodOutput_original := canonicalOutput_original)
    (result := endpointResult)
    (resultOutput_original := rfl)
    (resultGeometric_original := rfl)
    (wholeSource := negativeAffine)
    (windows := endpointWindows)
    (windows_original := rfl)
    (wholeOutput := negativeRealOutput)
    (wholeOutput_original := rfl)
    (wholeGeometric := negativeRealGeometric)
    (wholeGeometric_original := rfl)
    (base := 1)
    (baseNonzero := (by decide))
    (logCurve := curve)
    (logCurve_original := rfl)
    (anchorPoint := initialPoint)
    (anchorPoint_original := rfl)
    (anchor := seed)
    (anchorOutput := seedOutput)
    (anchorOutput_original := rfl)
    (retained := negative)
    (retained_original := rfl)
    (logWord := negativeWord)
    (logWord_original := rfl)
    (differential := differential)
    (imaginaryProgram := negativeWhole)
    (imaginaryProgram_original := rfl)
    (logHeads := negativeHeads)
    (logHeads_original := (fun index => vectorOfFn_apply _ index))
    (imaginaryOutput := negativeWholeOutput)
    (logOutput := negativeWordOutput)
    (imaginaryOutput_original := rfl)
    (logOutput_original := (observedOutput_eq _ negativeHeads (fun index => vectorOfFn_apply _ index)))
    (imaginaryGeometric := negativeWholeGeometric)
    (logGeometric := negativeWordGeometric)
    (imaginaryGeometric_original := rfl)
    (logGeometric_original := rfl)
    negativeEndpointMeaning rfl negativeScaledMeaning rfl negativeSourceMeaning rfl negativeMeaning rfl

/-- The same original seven-program logarithm segment derives the independently scanned endpoint-period meaning.

The original Segment comparison and exact integrand-scaling comparison
connect its retained logarithm programs to the same real endpoint result.
The coefficient remains the original independent physical scan's reading;
no endpoint correction, period equality or proposed integer is supplied.
-/
private def negativeLogEndpointMeaning : Equivalence.NamedEquivalent negativeWordOutput.name
    (Arithmetic.Mul.scaleName (⟨0, 1⟩ : Canonical) endpointResult.1).name :=
  negativeEndpointReadings.1

/-- The positive finite parameter endpoint keeps both actual counterclockwise physical quadrant occurrences. -/
private theorem endpoint_positive_inventory : Circle.Parameter.quadrantIntervals 2 =
    [(0, (⟨0, 1⟩ : Integration.Partition.Interval)), (1, ⟨1, 2⟩)] := by decide

/-- Parameter zero retains a genuine stationary physical occurrence on the original initial quadrant. -/
private theorem endpoint_stationary_inventory : Circle.Parameter.quadrantIntervals 0 =
    [(0, (⟨0, 0⟩ : Integration.Partition.Interval))] := by decide

/-- The same stationary physical occurrence retains the whole original unit source cell. -/
private theorem endpoint_stationary_window : Circle.Parameter.quadrantWindows 0
    [(0, (⟨0, 0⟩ : Integration.Partition.Interval))] = [⟨0, 1⟩] := by decide

/-- The actual retained negative endpoint radial coordinate has its independently checked rational value. -/
private theorem endpoint_radial : endpointTime = 4 / 7 := by decide

/-- The stationary physical preparation keeps the same supplied original circle differential. -/
private def endpointStationary := RationalCurve.Turning.Prepared.ofDifferential differential 0 0

/-- The zero-width affine source keeps its actual zero numerator bound and positive denominator floor. -/
private def endpointStationarySource := Circle.Source.interval 0 0

/-- The actual stationary source has a genuine whole-cell coefficient admission without a winding premise. -/
private theorem endpointStationary_admitted :
    endpointStationarySource.program.Admits (endpointStationary.turningCoefficient 1) :=
  Circle.Source.interval_admits 0 0 _ _ _ endpointStationarySource endpointStationary

/-- The actual continued anchored endpoint has the same independent negative cut and retained D1 source units.

The seven original logarithm programs, final chart correction, same whole
source head and period caches are retained. This reads the second result
of the same once-adopted four stages; no source comparison or FTC repeats.
-/
private def negativeAnchoredEndpointMeaning : Equivalence.NamedEquivalent negativeDifference.name
    (Arithmetic.Mul.scaleName (⟨0, 1⟩ : Canonical) endpointResult.1).name :=
  negativeEndpointReadings.2

/-- The genuine zero-width original source coefficient is identically zero on its complete unit cell. -/
private theorem stationaryWhole_zero : stationaryWhole.Admits (fun _time => (0 : Canonical)) := by
  apply stationaryWhole_admitted.congr
  intro time _lower _upper
  apply Data.Gaussian.Basic.ext
  · rfl
  · change (0 : Rational) * _ = 0
    exact Data.Rat.Fraction.Field.zero_mul_direct _

/-- Actual stationary source admission identifies the same retained whole observation with exact zero. -/
private def stationaryWholeMeaning :=
  stationaryWhole_zero.output_equivalent_exact_ofOutput 0 stationaryWholeOutput rfl

/-- The retained original stationary logarithm word has zero output from its genuine source admission. -/
private def stationaryWordMeaning : Equivalence.NamedEquivalent stationaryWordOutput.name
    (CoherentNamed.Coherence.exact 0).name :=
  stationarySourceMeaning.symm.trans stationaryWholeMeaning

/-- The actual zero-width continuation has zero anchored increment through its same original path FTC. -/
private def stationaryAnchoredMeaning : Equivalence.NamedEquivalent
    (primitiveDifference seedOutput stationary.output).name (CoherentNamed.Coherence.exact 0).name := by
  have pathPrograms : stationary.path.programs = stationaryWord := rfl
  have output_eq : stationary.path.integralSum = stationaryWordOutput :=
    stationary.path.integralSum_eq_outputSum.trans
      ((congrArg RefinementProgram.outputSum pathPrograms).trans
        (observedOutput_eq _ stationaryHeads (fun index => vectorOfFn_apply _ index)).symm)
  have ftc : Equivalence.NamedEquivalent stationaryWordOutput.name
      (primitiveDifference seedOutput stationary.output).name :=
    Eq.ndrec (motive := fun output : CoherentNamed => Equivalence.NamedEquivalent output.name
      (primitiveDifference seedOutput stationary.output).name) stationary.path.integralSum_eq_difference output_eq
  exact ftc.symm.trans stationaryWordMeaning

/-- Retain the original canonical loop chart and twelve source programs once before the second continuation. -/
private def loop := Circle.Logarithm.unitLoop seed

/-- Read the completed loop endpoint from the same original path cache. -/
private def loopFinish := loop.2.target

/-- The cached actual loop finish is its original terminal chart output. -/
private theorem loopFinish_original : loopFinish = loop.1.output := loop.2.target_eq

/-- Adopt the actual loop under its cached endpoint outputs without constructing another source bank. -/
private def loopPath := loop.2.castEndpoints rfl loopFinish_original.symm

/-- Endpoint-cache adoption preserves the exact original ordered twelve-program bank. -/
private theorem loopPath_programs : loopPath.programs = loop.2.programs :=
  loop.2.castEndpoints_programs _ _

/-- Endpoint-cache adoption preserves the actual original loop increment. -/
private theorem loopPath_integral : loopPath.integralSum = loop.2.integralSum :=
  loop.2.castEndpoints_integralSum _ _

/-- Continue the same original negative physical segment from the genuinely continued loop branch. -/
private def shifted := Segment.ofCurve 1 (by decide) curve rfl (-2) initialPoint rfl
  loop.1 loopFinish loopFinish_original

/-- Retain the second actual seven-program word independently of the original negative word. -/
private def shiftedWord := shifted.programs

/-- Retain every original output head of the independently continued source word once. -/
private def shiftedHeads : Data.Vector CoherentNamed shiftedWord.length :=
  vectorOfFn (fun index => (Segment.Source.program shiftedWord index).output)

/-- Fold the same second original head bank once in its actual occurrence order. -/
private def shiftedWordOutput := observedOutput shiftedWord shiftedHeads

/-- Retain the second actual whole geometric fold once alongside its original output fold. -/
private def shiftedWordGeometric := RefinementProgram.geometricSum shiftedWord

/-- The second genuine restoring-word comparison uses the same retained whole source, output and geometric cache. -/
private def shiftedSourceMeaning :
    Equivalence.NamedEquivalent negativeWholeOutput.name shiftedWordOutput.name :=
  Segment.Source.ofCurve_output_equivalent 1 (by decide) curve rfl (-2) initialPoint rfl
    loop.1 loopFinish loopFinish_original shifted rfl shiftedWord rfl differential negativeWhole negativeWhole_admitted
    shiftedHeads (fun index => vectorOfFn_apply _ index) negativeWholeOutput shiftedWordOutput rfl
    (observedOutput_eq _ shiftedHeads (fun index => vectorOfFn_apply _ index))
    negativeWholeGeometric shiftedWordGeometric rfl rfl

/-- Retain the genuine second continuation FTC before adopting the paired source comparisons. -/
private def shiftedMeaning := shifted.path.integralSum_eq_difference

/-- The first retained head fold is the same original negative path's integral operation. -/
private theorem negativeIntegralOutput_original : negativeWordOutput = negative.path.integralSum :=
  (observedOutput_eq _ negativeHeads (fun index => vectorOfFn_apply _ index)).trans
    negative.path.integralSum_eq_outputSum.symm

/-- Transport the already completed original negative FTC to its retained head-fold output index. -/
private def negativeIntegralComparison : Equivalence.NamedEquivalent negativeWordOutput.name
    (primitiveDifference seedOutput negative.output).name :=
  Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent value.name
    (primitiveDifference seedOutput negative.output).name) negativeMeaning negativeIntegralOutput_original.symm

/-- Adopt the actual first source output, completed FTC and original ordered head objects once. -/
private def negativeIntegral : negative.path.Integral :=
  PrimitivePath.Integral.ofObservations negative.path negativeWordOutput negativeIntegralOutput_original
    negativeIntegralComparison (List.ofFn negativeHeads)
    (observedHeads_original negativeWord negativeHeads (fun index => vectorOfFn_apply _ index))

/-- First-path adoption preserves the supplied original head inventory. -/
private theorem negativeIntegral_heads : negativeIntegral.heads = List.ofFn negativeHeads :=
  PrimitivePath.Integral.ofObservations_heads negative.path negativeWordOutput negativeIntegralOutput_original
    negativeIntegralComparison (List.ofFn negativeHeads)
    (observedHeads_original negativeWord negativeHeads (fun index => vectorOfFn_apply _ index))

/-- The independently retained second head fold is the same shifted path's integral operation. -/
private theorem shiftedIntegralOutput_original : shiftedWordOutput = shifted.path.integralSum :=
  (observedOutput_eq _ shiftedHeads (fun index => vectorOfFn_apply _ index)).trans
    shifted.path.integralSum_eq_outputSum.symm

/-- Transport the already completed shifted FTC to that second retained head-fold index. -/
private def shiftedIntegralComparison : Equivalence.NamedEquivalent shiftedWordOutput.name
    (primitiveDifference loopFinish shifted.output).name :=
  Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent value.name
    (primitiveDifference loopFinish shifted.output).name) shiftedMeaning shiftedIntegralOutput_original.symm

/-- Adopt the second original source output, completed FTC and its distinct ordered head objects once. -/
private def shiftedIntegral : shifted.path.Integral :=
  PrimitivePath.Integral.ofObservations shifted.path shiftedWordOutput shiftedIntegralOutput_original
    shiftedIntegralComparison (List.ofFn shiftedHeads)
    (observedHeads_original shiftedWord shiftedHeads (fun index => vectorOfFn_apply _ index))

/-- Second-path adoption preserves its independently retained original head inventory. -/
private theorem shiftedIntegral_heads : shiftedIntegral.heads = List.ofFn shiftedHeads :=
  PrimitivePath.Integral.ofObservations_heads shifted.path shiftedWordOutput shiftedIntegralOutput_original
    shiftedIntegralComparison (List.ofFn shiftedHeads)
    (observedHeads_original shiftedWord shiftedHeads (fun index => vectorOfFn_apply _ index))

/-- Complete the genuine joining loop once and retain its whole FTC and ordered original heads together. -/
private def joiningIntegral := loopPath.prepareIntegral

/-- The same two completed source comparisons derive equality of the actual saved continuation outputs. -/
private def pairedIncrements : Equivalence.NamedEquivalent
    negativeIntegral.output.name shiftedIntegral.output.name := by
  have leftOriginal : negativeWordOutput = negativeIntegral.output :=
    negativeIntegralOutput_original.trans negativeIntegral.output_original.symm
  have rightOriginal : shiftedWordOutput = shiftedIntegral.output :=
    shiftedIntegralOutput_original.trans shiftedIntegral.output_original.symm
  have left : Equivalence.NamedEquivalent negativeIntegral.output.name shiftedWordOutput.name :=
    Eq.ndrec (motive := fun value : CoherentNamed =>
      Equivalence.NamedEquivalent value.name shiftedWordOutput.name)
      (negativeSourceMeaning.symm.trans shiftedSourceMeaning) leftOriginal
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    Equivalence.NamedEquivalent negativeIntegral.output.name value.name) left rightOriginal

/-- Their directed source increment cancels only after the genuine retained common-source comparisons. -/
private def pairedIncrementZero : Equivalence.NamedEquivalent
    (primitiveDifference negativeIntegral.output shiftedIntegral.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  (primitiveDifference_respects negativeIntegral.output negativeIntegral.output
    shiftedIntegral.output negativeIntegral.output (Equivalence.NamedEquivalent.refl _)
    pairedIncrements.symm).trans (primitiveDifference_self_zero negativeIntegral.output)

/-- Retain the full joining-plus-source-increment identity on the same three original Integral caches. -/
private def pairedSourceIdentity :=
  negativeIntegral.pairJoiningComparison shiftedIntegral joiningIntegral

/-- The genuine two source comparisons derive the actual terminal target-minus-source joining increment.

Both actual seven-program continuations retain their own anchored charts,
source heads and whole folds. The first original comparison and FTC are
adopted directly; neither is reconstructed for this paired-path consumer.
-/
private def pairedDifference : Equivalence.NamedEquivalent
    (primitiveDifference negative.output shifted.output).name loopPath.integralSum.name := by
  let sourceDifference := primitiveDifference negativeIntegral.output shiftedIntegral.output
  have cancelled := Sum.Congruence.coherentAdd_respects joiningIntegral.output joiningIntegral.output
    sourceDifference (CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl _) pairedIncrementZero
  have actual := pairedSourceIdentity.trans
    (cancelled.trans (Arithmetic.Add.coherentAdd_zero_right joiningIntegral.output))
  exact Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent
    (primitiveDifference negative.output shifted.output).name value.name) actual joiningIntegral.output_original

/-- The same independently scanned four-quarter word retains its complete original positive turn. -/
private def joiningTurn := Circle.prefixTurn CircleQuarterTurning.reduction0
  CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2
  CircleQuarterTurning.reduction3 [false]

/-- Compute the signed correction from the same four independent original comparison caches. -/
private def joiningCorrection := Circle.prefixCorrection CircleQuarterTurning.reduction0
  CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2
  CircleQuarterTurning.reduction3 [false] joiningTurn rfl

/-- Independent whole-path scans compute plus one, including the original included terminal cut. -/
private theorem joiningCount : joiningCorrection.value = 1 :=
  Circle.prefixCorrection_value CircleQuarterTurning.reduction0
    CircleQuarterTurning.reduction1 CircleQuarterTurning.reduction2
    CircleQuarterTurning.reduction3 [false] joiningTurn rfl joiningCorrection

/-- The actual paired terminal difference has the signed source period selected by the independent scan. -/
private def pairedPeriod : Equivalence.NamedEquivalent (primitiveDifference negative.output shifted.output).name
    (Coherent.Additive.Multiple.intMultiple joiningCorrection.value loop.2.integralSum).name := by
  have one : Equivalence.NamedEquivalent loopPath.integralSum.name
      (Coherent.Additive.Multiple.intMultiple (1 : Int) loop.2.integralSum).name := by
    rewrite [loopPath_integral]
    exact (Arithmetic.Add.coherentAdd_zero_right _).symm
  exact pairedDifference.trans (joiningCount.symm ▸ one)

/-- Source separation proves the genuine paired branch discrepancy nonzero, independently of exponential equality. -/
private theorem pairedNonzero : ¬ Equivalence.Zero.IsZero (primitiveDifference negative.output shifted.output) := by
  intro zero
  have count := (Circle.Logarithm.Period.isZero_iff_of_reading seed loop.1 loop.2 rfl
    _ joiningCorrection.value pairedPeriod).mp zero
  have contradiction : (1 : Int) = 0 := joiningCount.symm.trans count
  exact (by decide : (1 : Int) ≠ 0) contradiction

/-- Transport only the original negative terminal chart's physical-point index to its same actual endpoint. -/
private def negativeTerminal := negative.terminal.castExact negative.point_eq

/-- Transport only the original second terminal chart's physical-point index to that same actual endpoint. -/
private def shiftedTerminal := shifted.terminal.castExact shifted.point_eq

/-- The first supplied continued output remains that of its same original chart under exact input transport. -/
private theorem negativeTerminal_output : negative.output = negativeTerminal.output :=
  negative.output_eq.trans (negative.terminal.castExact_output negative.point_eq).symm

/-- The second supplied continued output remains that of its same original chart under exact input transport. -/
private theorem shiftedTerminal_output : shifted.output = shiftedTerminal.output :=
  shifted.output_eq.trans (shifted.terminal.castExact_output shifted.point_eq).symm

/-- The actual target-minus-source anchored chart transition has the geometry-selected plus-one source period.

The physical endpoint, original two continued chart corrections and original
source period remain unchanged. The integer is the independent original
scan's correction; it is not selected from exp(discrepancy)=1.
-/
private def pairedTransition : Equivalence.NamedEquivalent
    (Chart.Transition.transition negativeTerminal shiftedTerminal).name
    (Coherent.Additive.Multiple.intMultiple joiningCorrection.value loop.2.integralSum).name := by
  have actual : Chart.Transition.transition negativeTerminal shiftedTerminal =
      CoherentNamed.add shifted.output (CoherentNamed.neg negative.output) := by
    rewrite [negativeTerminal_output, shiftedTerminal_output]
    rfl
  exact actual ▸ ((Arithmetic.Add.coherentAdd_comm shifted.output (CoherentNamed.neg negative.output)).trans
    pairedPeriod)

/-- Reuse the original negative source banks for a genuine stationary joining path with the same initial owner. -/
private def stationaryJoining : PrimitivePath seedOutput seedOutput := .nil seedOutput

/-- Complete the genuine stationary joining path once and retain its original zero-span source cache. -/
private def stationaryJoiningIntegral := stationaryJoining.prepareIntegral

/-- The genuine stationary joining source cancels with the same original Integral output and FTC supplied twice. -/
private def pairedStationary : Equivalence.NamedEquivalent
    (primitiveDifference negative.output negative.output).name stationaryJoining.integralSum.name := by
  let sourceDifference := primitiveDifference negativeIntegral.output negativeIntegral.output
  have cancelled := Sum.Congruence.coherentAdd_respects
    stationaryJoiningIntegral.output stationaryJoiningIntegral.output
    sourceDifference (CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl _)
    (primitiveDifference_self_zero negativeIntegral.output)
  have actual := (negativeIntegral.pairJoiningComparison negativeIntegral stationaryJoiningIntegral).trans
    (cancelled.trans (Arithmetic.Add.coherentAdd_zero_right stationaryJoiningIntegral.output))
  exact Eq.ndrec (motive := fun value : CoherentNamed => Equivalence.NamedEquivalent
    (primitiveDifference negative.output negative.output).name value.name) actual
      stationaryJoiningIntegral.output_original

/-- The actual same-branch source discrepancy is zero by genuine stationary source FTC, not an exponential shortcut. -/
private def pairedStationaryZero : Equivalence.NamedEquivalent
    (primitiveDifference negative.output negative.output).name (CoherentNamed.Coherence.exact 0).name :=
  pairedStationary

namespace Angular

open Purelib.Data.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- The same admitted signed real source is the imaginary coordinate of the retained circle coefficient. -/
private theorem coefficient (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
    (⟨(-2 : Rational), 0⟩ : Canonical) * Circle.kernel.eval (Cast.Path.ofCoordinate (-2 * time)) =
      (⟨(Segment.Source.coefficient (-2) time).im, 0⟩ : Canonical) := by
  rewrite [Circle.kernel_eval]
  dsimp only [Segment.Source.coefficient]
  rewrite [Circle.kernel_eval]
  apply Basic.ext <;>
    dsimp only [Basic.mul_re, Basic.mul_im, RationalEmbedding.PolynomialEmbedding.coordinate] <;> ring1

/-- Retain the actual imaginary projection of the already completed negative whole-source stream once. -/
private def projected := (GeometricApproximation.exact Constants.inverseTwoI).mul
  (negativeWholeGeometric.sub negativeWholeGeometric.conj)

/-- Genuine signed whole-cell admissions compare the same original imaginary source with its existing real output.

Both original outputs and geometric caches predate this comparison. The
seven independently retained anchored programs remain connected through
their actual source comparison, with no program, head, fold or FTC replay.
-/
private def meaning := negativeWhole_admitted.imaginary_outputs_ofObservations
  (Circle.Source.affine_admits (-2) negativeAffine) coefficient
  negativeWholeGeometric negativeRealGeometric projected negativeWholeOutput negativeRealOutput
  rfl rfl rfl rfl rfl

/-- Keep the original anchored-word source meaning beside the genuinely derived angular projection comparison. -/
private def original_signed_source :
    Equivalence.NamedEquivalent negativeWholeOutput.name negativeWordOutput.name ×
      Equivalence.NamedEquivalent (geometricNamed projected).name negativeRealOutput.name :=
  ⟨negativeSourceMeaning, meaning.2⟩

end Angular

end TestPurelib.Approximation.Gaussian.Logarithm.CircleSegment
