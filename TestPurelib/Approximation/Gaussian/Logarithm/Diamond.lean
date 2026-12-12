module
import Purelib.Approximation.Gaussian.Arithmetic.Mul

import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Period
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Admission.Conjugate
import Purelib.Data.List.Map
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Tactic.Ring
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Expression
import Purelib.Integration.Path.Primitive
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Observation
import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Integration.CertifiedProgram
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Distributive
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Examples.RationalFunctions.CircleQuarterTurning

/-!
# The same canonical D1 and original anchored circle source period

Four retained canonical sides compare through the genuinely admitted
original kernel controller with all twelve original anchored loop programs.
The original loop and its terminal chart remain unchanged. The derived
source meaning includes its actual minus-imaginary scaling and the original
continued terminal-minus-seed primitive increment.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.Diamond

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Curves.Hyperelliptic.Periods
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive
open Purelib.Integration
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Examples.RationalFunctions

/-- Retain the four actual original canonical side curves once in their original order. -/
private def curves := vectorOfFn diamondSide

/-- Adopt the original side differential caches when preparing those same curves. -/
private def preparations := DependentVector.ofFn fun entry : Fin 4 => Prepared.ofCurve (curves entry) 0 1

/-- Construct the actual D1 source from the same retained original geometry banks. -/
private def canonical := Diamond.Source.ofPrepared 1 (by decide) curves (vectorOfFn_apply _) preparations

/-- Retain each actual canonical program head once for all whole-bank comparisons. -/
private def canonicalHeads := vectorOfFn fun entry : Fin 4 => (canonical.programs entry).output

/-- The retained canonical head bank reads its same original program parents. -/
private theorem canonicalHeads_original (entry : Fin 4) :
    canonicalHeads entry = (canonical.programs entry).output := vectorOfFn_apply _ entry

/-- Fold the four supplied canonical heads without invoking a program output factory again. -/
private def canonicalOutput := Coherent.Additive.Sum.sumList
  [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3]

/-- The retained canonical fold has its actual original four-side program identity. -/
private theorem canonicalOutput_original : canonicalOutput = RefinementProgram.outputSum canonical.word := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  change Coherent.Additive.Sum.sumList [canonicalHeads 0, canonicalHeads 1, canonicalHeads 2, canonicalHeads 3] =
    Coherent.Additive.Sum.sumList [(canonical.programs 0).output, (canonical.programs 1).output,
      (canonical.programs 2).output, (canonical.programs 3).output]
  rewrite [canonicalHeads_original 0, canonicalHeads_original 1, canonicalHeads_original 2, canonicalHeads_original 3]
  rfl

/-- Retain the one original kernel program instead of constructing four equal controller copies. -/
private def kernelProgram := Circle.Source.program

/-- Materialize the same original controller's output head once. -/
private def kernelHead := kernelProgram.output

/-- Keep four ordered occurrences of the same actual admitted kernel program. -/
private def kernels := [kernelProgram, kernelProgram, kernelProgram, kernelProgram]

/-- Materialize four bounded routes into the same already retained kernel output head. -/
private def kernelHeads := vectorOfFn fun _entry : Fin kernels.length => kernelHead

/-- The original kernel output fold reads its same shared head four times in order. -/
private def kernelOutput := Coherent.Additive.Sum.sumList [kernelHead, kernelHead, kernelHead, kernelHead]

/-- The supplied original kernel whole output retains all four actual ordered program occurrences. -/
private theorem kernelOutput_original : kernelOutput = RefinementProgram.outputSum kernels := rfl

/-- Retain the actual geometric fold of the same original four controller occurrences. -/
private def kernelGeometric := RefinementProgram.geometricSum kernels

/-- Continue the original exact unit anchor through its actual four distinct anchored quarter charts once. -/
private def loop := Circle.Logarithm.unitLoop Chart.Anchor.Unit.exactOneAnchor

/-- Retain the original path’s actual ordered source-program list once for all source folds. -/
private def originalPrograms := loop.2.programs

/-- The unchanged original source loop retains its twelve distinct ordered source program occurrences. -/
example : originalPrograms.length = 12 := Circle.Logarithm.unitLoop_programs_length _

/-- The actual minus-imaginary scaling keeps those same original ordered twelve source parents. -/
private def realPrograms := originalPrograms.map (fun program => program.scale (⟨0, -1⟩ : Canonical))

/-- Materialize each actual scaled source output once at its original bounded occurrence. -/
private def realHeads := vectorOfFn fun entry : Fin realPrograms.length =>
  (realPrograms[entry.val]'entry.isLt).output

/-- Each retained scaled source head has the same original occurrence and source program. -/
private theorem realHeads_original (entry : Fin realPrograms.length) :
    realHeads entry = (realPrograms[entry.val]'entry.isLt).output := vectorOfFn_apply _ entry

/-- Fold the already retained twelve scaled output heads in their actual original order. -/
private def realOutput := Coherent.Additive.Sum.sumList (List.ofFn fun entry => realHeads entry)

/-- The whole scaled source output is exactly the original ordered program fold. -/
private theorem realOutput_original : realOutput = RefinementProgram.outputSum realPrograms := by
  rewrite [RefinementProgram.outputSum_eq_sumList]
  apply congrArg Coherent.Additive.Sum.sumList
  exact (ofFn_congr realHeads_original).trans
    ((map_ofFn (function := fun entry : Fin realPrograms.length => realPrograms[entry.val]'entry.isLt)
      (transform := fun program : RefinementProgram => program.output)).symm.trans
        (congrArg (List.map (fun program : RefinementProgram => program.output)) (ofFn_getElem realPrograms)))

/-- Keep the actual equal-stage source model fold separately from its operational output observations. -/
private def realGeometric := RefinementProgram.geometricSum realPrograms

/-- Retain the genuine differential for each actual original circle quarter. -/
private def firstDifferential := RationalCurve.Differential.ofCurve (Circle.circle 1)

/-- Retain the next original axis quarter's genuine differential. -/
private def secondDifferential := RationalCurve.Differential.ofCurve (Circle.circle Constants.imaginaryUnit)

/-- Retain the third distinct original quarter's genuine differential. -/
private def thirdDifferential := RationalCurve.Differential.ofCurve (Circle.circle (-1))

/-- Retain the final distinct original quarter's genuine differential. -/
private def fourthDifferential := RationalCurve.Differential.ofCurve (Circle.circle (-Constants.imaginaryUnit))

/-- The bounded kernel bank routes every occurrence to the same original admitted head. -/
private theorem kernelHeads_original (entry : Fin kernels.length) :
    kernelHeads entry = (kernels[entry.val]'entry.isLt).output := by
  change (vectorOfFn fun _entry : Fin kernels.length => kernelHead) entry = _
  rewrite [vectorOfFn_apply]
  rcases entry with ⟨entry, bound⟩
  cases entry with
  | zero => rfl
  | succ first =>
    cases first with
    | zero => rfl
    | succ second =>
      cases second with
      | zero => rfl
      | succ third =>
        cases third with
        | zero => rfl
        | succ fourth =>
          exact (Nat.not_lt_zero fourth (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))))).elim

/-- Derive the actual D1 canonical4-to-original12 source relation through the same admitted kernel4 caches. -/
private def sourceComparison := Circle.Logarithm.unitLoop_diamond_compare canonical Chart.Anchor.Unit.exactOneAnchor
  firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram Circle.Source.admitted
  kernels realPrograms rfl rfl canonicalHeads kernelHeads realHeads canonicalHeads_original
  kernelHeads_original realHeads_original canonicalOutput kernelOutput realOutput kernelGeometric realGeometric
  canonicalOutput_original kernelOutput_original realOutput_original rfl rfl

/-- Both actual source-period outputs remain the original supplied whole objects. -/
private theorem sourceComparison_original : sourceComparison.first = realOutput ∧
    sourceComparison.last = canonicalOutput :=
  Circle.Logarithm.unitLoop_diamond_compare_original canonical Chart.Anchor.Unit.exactOneAnchor
    firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram Circle.Source.admitted
    kernels realPrograms rfl rfl canonicalHeads kernelHeads realHeads canonicalHeads_original
    kernelHeads_original realHeads_original canonicalOutput kernelOutput realOutput kernelGeometric realGeometric
    canonicalOutput_original kernelOutput_original realOutput_original rfl rfl

/-- Read the derived source-period relation on the same actual retained whole output observations. -/
private def sourceReading : NamedEquivalent realOutput.name canonicalOutput.name :=
  sourceComparison.onOutputs realOutput canonicalOutput sourceComparison_original.1 sourceComparison_original.2

/-- Complete the same original twelve-program path once, retaining its actual output heads and finite FTC. -/
private def originalIntegral := loop.2.prepareIntegral

/-- Read the actual whole source output from that same retained original path cache. -/
private def originalOutput := originalIntegral.output

/-- The saved whole output and ordered heads retain the same twelve original program occurrences. -/
example : originalIntegral.output = originalOutput ∧ originalIntegral.heads.length = originalPrograms.length :=
  ⟨rfl, originalIntegral.heads_length⟩

/-- Keep the same original unscaled source models for the genuine minus-imaginary sample relation. -/
private def originalGeometric := RefinementProgram.geometricSum originalPrograms

/-- The actual saved heads and completed FTC derive the original twelve-program source's scaled endpoint meaning.

The original path cache, unscaled program list, scaled programs/heads and
both geometric folds are consumed directly. Their genuine scaling and
completed finite primitive comparison supply the endpoint interpretation.
-/
private def originalScaling := originalIntegral.scaledComparison originalPrograms rfl
  (⟨0, -1⟩ : Canonical) realPrograms rfl realHeads realHeads_original realOutput
  originalGeometric realGeometric realOutput_original rfl rfl

/-- The canonical D1 source period is the actual minus-imaginary continued terminal-minus-seed increment.

The genuine source comparison and actual integrand scaling precede the
original primitive-path FTC. No exponential equality, winding assignment,
desired period balance or branch-identification premise supplies this
operational source meaning.
-/
private def originalMeaning : NamedEquivalent canonicalOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
      (primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output loop.1.output)).name :=
  sourceReading.symm.trans originalScaling

/-- The original anchored source meanings retain the final-minus-initial sign. -/
example : NamedEquivalent canonicalOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
      (primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output loop.1.output)).name := originalMeaning

/-- Retain the original target-minus-source return transition without changing either anchored chart. -/
private def originalReturn := Chart.Transition.transition loop.1 Chart.Anchor.Unit.exactOneAnchor

/-- The actual same-scanner full-circle data retain raw factor four and computed return integer minus one.

The four independent original covers, axes and included terminal cut
supply the integer before any angular source reading is interpreted.
-/
private theorem originalReturn_integer :
    CircleQuarterTurning.correction.value = -1 ∧
      (CircleQuarterTurning.prepared0.edge.doubledWinding + CircleQuarterTurning.prepared1.edge.doubledWinding) +
        (CircleQuarterTurning.prepared2.edge.doubledWinding +
          CircleQuarterTurning.prepared3.edge.doubledWinding) = 4 := by
  constructor
  · exact CircleQuarterTurning.original_return_integer
  · have raw := Circle.unitTurn_raw_eq CircleQuarterTurning.reduction0 CircleQuarterTurning.reduction1
      CircleQuarterTurning.reduction2 CircleQuarterTurning.reduction3
    change _ = 4 * CircleQuarterTurning.turning.winding at raw
    rewrite [CircleQuarterTurning.original_full_turn] at raw
    exact raw

/-- Retain the genuine empty reference path at the same original unit anchor. -/
private def seedPath : PrimitivePath Chart.Anchor.Unit.exactOneAnchor.output
    Chart.Anchor.Unit.exactOneAnchor.output := .nil _

/-- Complete that actual empty reference once, with its original empty head bank. -/
private def seedIntegral := seedPath.prepareIntegral

/-- The saved empty reference output is the original terminating zero operation. -/
private theorem seedIntegral_zero : seedIntegral.output = CoherentNamed.Coherence.exact 0 :=
  seedIntegral.output_original

/-- The original return reads the difference of both saved source outputs from their actual shared unit anchor. -/
private def pairedReturn : NamedEquivalent originalReturn.name
    (primitiveDifference originalIntegral.output seedIntegral.output).name :=
  (Arithmetic.Add.coherentAdd_comm Chart.Anchor.Unit.exactOneAnchor.output
    (CoherentNamed.neg loop.1.output)).trans (originalIntegral.pairSameStartComparison seedIntegral)

/-- The original retained return source is negative the genuine continued increment by the same two completed FTCs.

The original nonzero loop and genuine empty reference retain their actual
head banks and completed source outputs. Only their literal shared initial
anchor cancels; neither a desired source relation nor an exponential-unit
equation supplies the comparison.
-/
private def originalReturn_difference : NamedEquivalent originalReturn.name
    (CoherentNamed.neg (primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output loop.1.output)).name := by
  let increment := primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output loop.1.output
  let zero := CoherentNamed.Coherence.exact 0
  have empty : NamedEquivalent seedIntegral.output.name zero.name := by
    rewrite [seedIntegral_zero]
    exact NamedEquivalent.refl _
  have sources := primitiveDifference_respects originalIntegral.output increment seedIntegral.output zero
    originalIntegral.comparison empty
  exact pairedReturn.trans (sources.trans (Arithmetic.Add.coherentAdd_zero_right (CoherentNamed.neg increment)))

/-- Retain a genuine empty path at the distinct original continued terminal chart, without aligning it to the seed. -/
private def terminalPath : PrimitivePath loop.1.output loop.1.output := .nil _

/-- Its independent empty source/FTC cache is materialized once on that same actual terminal owner. -/
private def terminalIntegral := terminalPath.prepareIntegral

/-- Distinct original starting anchors remain in the paired law even when both genuine source words are empty.

The same independently scanned nonzero return is an initial correction
here. Empty source outputs do not discard either original chart or infer
that their transition vanishes.
-/
private def retainedInitialCorrection := terminalIntegral.pairComparison seedIntegral

/-- The same original anchored return has the genuine canonical D1 source-period units and geometric signed integer.

The completed original source comparison and its actual minus-imaginary
scaling are retained in originalMeaning. Operational negation gives the
return sign. Only the independent original scanner identifies its integer;
no exponential-unit equality or proposed source-period relation is used.
-/
private def originalCanonicalReturn : NamedEquivalent
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical)) originalReturn).name
    (Multiple.intMultiple CircleQuarterTurning.correction.value canonicalOutput).name := by
  let factor := CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical)
  let increment := primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output loop.1.output
  let normalized := CoherentNamed.mul factor increment
  have returned := Congruence.coherentMul_respects factor factor originalReturn (CoherentNamed.neg increment)
    (NamedEquivalent.refl _) originalReturn_difference
  have sign : NamedEquivalent (CoherentNamed.mul factor (CoherentNamed.neg increment)).name
      (CoherentNamed.neg normalized).name :=
    (Laws.coherentMul_comm factor (CoherentNamed.neg increment)).trans
      ((Arithmetic.Mul.coherentNeg_mul increment factor).trans
        (Coherent.Additive.coherentNeg_respects _ _ (Laws.coherentMul_comm increment factor)))
  have meaning := returned.trans (sign.trans (Coherent.Additive.coherentNeg_respects _ _ originalMeaning.symm))
  have integer := Multiple.intMultiple_neg_one canonicalOutput
  rewrite [← originalReturn_integer.1] at integer
  exact meaning.trans integer.symm

/-- The actual nonzero signed return reads the same original canonical period and both original anchored owners. -/
example : NamedEquivalent
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
      (Chart.Transition.transition loop.1 Chart.Anchor.Unit.exactOneAnchor)).name
    (Multiple.intMultiple CircleQuarterTurning.correction.value canonicalOutput).name := originalCanonicalReturn

/-- Materialize each same original side’s certified view once for numerator and denominator construction. -/
private def views := vectorOfFn fun entry : Fin 4 => (canonical.programs entry).certifiedView

/-- Retain the original D1 period’s actual certified model using those same source-view objects. -/
private def periodProgram := canonical.periodProgramOfViews views
  (fun entry => congrArg CertifiedProgram.View.producer (vectorOfFn_apply _ entry))

/-- Select the numerator from the same retained view bank used by the full-period model. -/
private def numerator := views 0

/-- The numerator retains the identical original first-side program parent. -/
example : numerator.producer = canonical.programs 0 :=
  congrArg CertifiedProgram.View.producer (vectorOfFn_apply _ (0 : Fin 4))

/-- Normalize the same original numerator against the genuinely compared anchored source period.

The paid denominator comes from the same actual positive canonical period
bank and its derived original twelve-program source comparison. Positivity
of arbitrary early samples of an equivalent source is not assumed.
-/
private def normalized (first last : CertifiedProgram.Request) :=
  let numeratorPrepared := numerator.program.prepare first
  let periodPrepared := periodProgram.prepare last
  canonical.normalizeOfPrepared sourceComparison numerator.program numeratorPrepared
    periodProgram rfl periodPrepared

/-- The actual quotient retains the same original numerator preparation and genuine source-period denominator. -/
example (first last : CertifiedProgram.Request) :
    (normalized first last).prepared = canonical.preparePeriod sourceComparison periodProgram rfl
      (periodProgram.prepare last).toState := rfl

/-- Request an actual positive squared-error target from the retained normalized source output. -/
private def coarse : Observation.Request := ⟨1, by decide⟩

/-- The second request retains its smaller positive squared-error target. -/
private def fine : Observation.Request := ⟨1 / 4, by decide⟩

/-- Retain the actual quotient and both successive original observation requests without replay.

The second request starts at the first reply's actual next history state.
Both replies use the same completed quotient and its original paid operand
caches; no numerical integer or branch discrepancy is selected here.
-/
private def requests (first last : CertifiedProgram.Request) :=
  let quotient := normalized first last
  let initial := Observation.Source.Recording.initial quotient.output.name.process quotient.output.name.state
  let before := initial.prepareRequest coarse
  let after := before.next.prepareRequest fine
  (quotient, before, after)

/-- Both genuine replies pay their own original requested squared-error bounds. -/
example (first last : CertifiedProgram.Request) :
    (requests first last).2.1.occurrence.reply.radiusSq < 1 ∧
      (requests first last).2.2.occurrence.reply.radiusSq < 1 / 4 := by
  constructor
  · have actual := (requests first last).2.1.occurrence.accurate
    rewrite [(requests first last).2.1.questionEq] at actual
    exact actual
  · have actual := (requests first last).2.2.occurrence.accurate
    rewrite [(requests first last).2.2.questionEq] at actual
    exact actual

/-- The second actual reply extends the first reply's same retained original request history. -/
example (first last : CertifiedProgram.Request) :
    (requests first last).2.2.occurrence.before = (requests first last).2.1.next.current.state :=
  congrArg Observation.Source.Occurrence.before (requests first last).2.2.occurrenceEq

/-- The same original unit kernel program genuinely admits any retained original circle-quarter reduction's coefficient.

The reduction retains its actual independent scanner and differential
pullback. Original endpoint readbacks give its unit physical domain;
the source admission belongs to the already-retained kernel program.
No new preparation, program, output observation or scan is executed.
-/
private theorem originalQuarterAdmission {curve : RationalCurve} {actual : Prepared curve 0 1}
    (reduction : RationalCurve.Turning.Reduction actual Circle.kernel (1 : Rational)) :
    kernelProgram.Admits (actual.turningCoefficient 1) := by
  have initialTime : reduction.1.interval.lower = 0 := reduction.1.start_eq.trans actual.edge_start
  have terminalTime : reduction.1.interval.upper = 1 := reduction.1.stop_eq.trans actual.edge_stop
  have initial : reduction.1.interval.Contains 0 := by
    change reduction.1.interval.lower ≤ 0 ∧ 0 ≤ reduction.1.interval.upper
    rewrite [initialTime, terminalTime]
    constructor <;> decide
  have terminal : reduction.1.interval.Contains 1 := by
    change reduction.1.interval.lower ≤ 1 ∧ 1 ≤ reduction.1.interval.upper
    rewrite [initialTime, terminalTime]
    constructor <;> decide
  exact reduction.2.unit_program_admitted initial terminal kernelProgram Circle.Source.admitted

/-- All four actual loop sources admit their own original prepared coefficients on the same kernel owner. -/
example :
    kernelProgram.Admits (CircleQuarterTurning.prepared0.turningCoefficient 1) ∧
      kernelProgram.Admits (CircleQuarterTurning.prepared1.turningCoefficient 1) ∧
        kernelProgram.Admits (CircleQuarterTurning.prepared2.turningCoefficient 1) ∧
          kernelProgram.Admits (CircleQuarterTurning.prepared3.turningCoefficient 1) :=
  ⟨originalQuarterAdmission CircleQuarterTurning.reduction0,
    originalQuarterAdmission CircleQuarterTurning.reduction1,
    originalQuarterAdmission CircleQuarterTurning.reduction2,
    originalQuarterAdmission CircleQuarterTurning.reduction3⟩

/-- Retain the actual conjugate trace of the same original twelve-source geometric fold once. -/
private def originalTrace := originalGeometric.add originalGeometric.conj

/-- Retain the genuine heterogeneous trace payment from those same original program allowances once. -/
private def originalTracePayment := (originalPrograms.length : Rational) *
  Squares.coordinateSum (originalPrograms.map (fun program => 16 * program.errorScale))

/-- Adopt the saved Integral heads and whole source through its original geometric comparison once. -/
private def originalSourceComparison := originalIntegral.geometricComparison originalGeometric rfl

/-- The actual four different quarter admissions pay the saved original twelve-program trace. -/
private def originalTraceMeaning := Circle.Logarithm.unitLoop_trace_outputs_ofObservations
  Chart.Anchor.Unit.exactOneAnchor firstDifferential secondDifferential thirdDifferential fourthDifferential
  originalPrograms rfl originalIntegral originalGeometric originalTrace rfl originalSourceComparison rfl rfl
  originalTracePayment rfl

/-- The same literal allowance fold is nonnegative before any requested trace comparison is paid. -/
private theorem originalTracePayment_nonnegative : 0 ≤ originalTracePayment :=
  Arithmetic.mul_nonneg_direct (Purelib.Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Squares.coordinateSum_map_nonnegative _ _ (by
      intro program _
      exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 16) program.errorScale_nonneg))

/-- Retain the actual imaginary projection of the same original unscaled source fold once. -/
private def originalImaginaryGeometric := (GeometricApproximation.exact Constants.inverseTwoI).mul
  (originalGeometric.sub originalGeometric.conj)

/-- The actual imaginary projection and retained minus-imaginary source fold have the paid trace discrepancy. -/
private theorem originalImaginary_samples (stage : Nat) :
    Norm.Basic.normSq (originalImaginaryGeometric.sample stage - realGeometric.sample stage) ≤
      quarterRadius ((1 / 4 : Rational) * originalTracePayment) stage := by
  have paid := Circle.Logarithm.unitLoop_trace_sample_le Chart.Anchor.Unit.exactOneAnchor
    firstDifferential secondDifferential thirdDifferential fourthDifferential stage
  have scaled := RefinementProgram.geometricSum_scale_sample originalPrograms (⟨0, -1⟩ : Canonical) stage
  change realGeometric.sample stage = (⟨0, -1⟩ : Canonical) * originalGeometric.sample stage at scaled
  have scalar (value : Canonical) : Norm.Basic.normSq
      (Constants.inverseTwoI * (value - Canonical.conj value) - (⟨0, -1⟩ : Canonical) * value) =
      (1 / 4 : Rational) * Norm.Basic.normSq (value + Canonical.conj value) := by
    rewrite [Constants.inverseTwoI_conjugate_difference]
    change (value.im - (0 * value.re - (-1) * value.im)) ^ 2 +
      (0 - (0 * value.im + (-1) * value.re)) ^ 2 =
        (1 / 4 : Rational) * ((value.re + value.re) ^ 2 + (value.im + -value.im) ^ 2)
    calc
      _ = value.re ^ 2 := by ring1
      _ = ((1 / 4 : Rational) * 4) * value.re ^ 2 := by
        rewrite [show (1 / 4 : Rational) * 4 = 1 by decide]
        ring1
      _ = _ := by ring1
  change Norm.Basic.normSq (originalGeometric.sample stage +
    Canonical.conj (originalGeometric.sample stage)) ≤ quarterRadius originalTracePayment stage at paid
  change Norm.Basic.normSq (Constants.inverseTwoI *
    (originalGeometric.sample stage - Canonical.conj (originalGeometric.sample stage)) -
      realGeometric.sample stage) ≤ _
  rewrite [scaled, scalar]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct paid (by decide : (0 : Rational) ≤ 1 / 4)).trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    exact (Purelib.Data.Rat.Fraction.Field.mul_assoc _ _ _).symm)

/-- Retain the missing arithmetic product of minus i and the saved original source output once. -/
private def rotatedOriginal := CoherentNamed.mul
  (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical)) originalOutput

/-- Retain its genuine equal-stage geometric arithmetic view without refolding any source programs. -/
private def rotatedOriginalGeometric := (GeometricApproximation.exact (⟨0, -1⟩ : Canonical)).mul originalGeometric

/-- The original saved scaled comparison and FTC identify the retained scaled output with that arithmetic view. -/
private def realOutput_rotated : NamedEquivalent realOutput.name rotatedOriginal.name :=
  originalScaling.trans (Congruence.coherentMul_respects
    (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
    (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical))
    (primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output loop.1.output) originalOutput
    (NamedEquivalent.refl _) originalIntegral.comparison.symm)

/-- Adopt the same scalar product and completed original source comparison without any output or fold factory. -/
private def rotatedOriginal_comparison := PeriodMatrix.ScaledInverseCertificate.coherentMul_equivalent_geometricMul
  (CoherentNamed.Coherence.exact (⟨0, -1⟩ : Canonical)) originalOutput
  (GeometricApproximation.exact (⟨0, -1⟩ : Canonical)) originalGeometric
  (Geometric.Coherent.Comparison.geometricExact_equivalent_exact _).symm originalTraceMeaning.1

/-- The actual retained scaled source models agree with their same scalar geometric arithmetic view. -/
private def rotatedOriginal_real := Comparison.geometricNamed_equivalent_of_samples_close
  rotatedOriginalGeometric realGeometric 0 (by decide) (by
    intro stage
    have scaled := RefinementProgram.geometricSum_scale_sample originalPrograms (⟨0, -1⟩ : Canonical) stage
    change realGeometric.sample stage = (⟨0, -1⟩ : Canonical) * originalGeometric.sample stage at scaled
    change Norm.Basic.normSq ((⟨0, -1⟩ : Canonical) * originalGeometric.sample stage -
      realGeometric.sample stage) ≤ _
    rewrite [scaled, Purelib.Data.Gaussian.Basic.sub_self, Norm.Basic.normSq_zero,
      quarterRadius_eq_mul_pow, Purelib.Data.Rat.Fraction.Field.zero_mul_direct]
    exact Basic.le_refl 0)

/-- The supplied original real output reads its same retained models through already completed comparisons. -/
private def realOutput_comparison := realOutput_rotated.trans
  (rotatedOriginal_comparison.trans rotatedOriginal_real)

/-- Adopt the original twelve source occurrences and saved scaled heads through genuine individual admissions.

Each occurrence uses its own actual quarter differential and restoring
window. The same original Integral/source comparison, projected stream,
real head bank and both whole folds are passed to the general word
comparison. No program, source observation, full fold or FTC is replayed.
-/
private def originalImaginaryOutputs :
    NamedEquivalent originalOutput.name (PeriodMatrix.geometricNamed originalGeometric).name ×
      NamedEquivalent (PeriodMatrix.geometricNamed originalImaginaryGeometric).name realOutput.name := by
  let programs := originalPrograms
  let positions := List.ofFn (fun index : Fin programs.length => index)
  let source := fun index : Fin programs.length => programs[index.val]'index.isLt
  have ordered : positions.map source = originalPrograms :=
    (map_ofFn).trans (ofFn_getElem programs)
  have count : realPrograms.length = programs.length := Map.length_map _ _
  let target := fun index : Fin programs.length => realPrograms[index.val]'(count.symm ▸ index.isLt)
  let heads := fun index : Fin programs.length => realHeads (Fin.cast count.symm index)
  have targetScaled (index : Fin programs.length) : target index = (source index).scale (⟨0, -1⟩ : Canonical) :=
    Map.getElem_map _ _ index.val index.isLt _
  have observedOriginal (index : Fin programs.length) : heads index = (target index).output :=
    realHeads_original (Fin.cast count.symm index)
  have targetWord : positions.map target = realPrograms := by
    apply (map_ofFn).trans
    apply Eq.trans ?_ (ofFn_getElem realPrograms)
    apply ofFn_congr_size count.symm
    intro first second same
    dsimp only [Function.comp_def, target]
    rcases first with ⟨first, firstBound⟩
    rcases second with ⟨second, secondBound⟩
    dsimp only at same
    cases same
    rfl
  have admitted (index : Fin programs.length) (_ : index ∈ positions) :
      ∃ coefficient : Rational → Rational, (source index).Admits
        (fun time => (⟨0, coefficient time⟩ : Canonical)) :=
    Circle.Logarithm.unitLoop_imaginary_admits Chart.Anchor.Unit.exactOneAnchor
      firstDifferential secondDifferential thirdDifferential fourthDifferential
      (source index) (List.getElem_mem index.isLt)
  exact RefinementProgram.Admits.imaginary_scaled_word_outputs_ofObservations positions source target
    targetScaled admitted originalGeometric realGeometric originalImaginaryGeometric originalOutput
    (congrArg RefinementProgram.geometricSum ordered).symm
    (congrArg RefinementProgram.geometricSum targetWord).symm rfl originalSourceComparison
    heads observedOriginal realOutput
    (realOutput_original.trans (congrArg RefinementProgram.outputSum targetWord).symm)

/-- Read the paid whole imaginary-source comparison from those same saved original observations. -/
private def originalImaginary_comparison := originalImaginaryOutputs.2

/-- Materialize only the missing imaginary-unit arithmetic product of the already retained real output. -/
private def originalReconstructed := CoherentNamed.mul
  (CoherentNamed.Coherence.exact Constants.imaginaryUnit) realOutput

/-- The actual heterogeneous original12 source is reconstructed from its paid trace and retained imaginary source.

The same original Integral, ordered heads, source and scaled geometric
folds, four curve differentials and chart seams enter completed comparisons.
No program, head, whole fold, source observation or FTC is replayed.
The independently scanned raw4/minus-one return remains separate.
-/
private def originalReconstruction := Geometric.Coherent.Comparison.coherentFromImaginary_ofObservations
  originalOutput realOutput originalReconstructed originalGeometric originalTrace originalImaginaryGeometric
  rfl rfl originalTraceMeaning.1 originalTraceMeaning.2 originalImaginary_comparison rfl

/-- The saved original nonzero loop reads i times its retained real source, with actual trace cancellation. -/
example : NamedEquivalent originalOutput.name originalReconstructed.name := originalReconstruction

/-- The actual original twelve-source imaginary observation reads the same retained canonical period. -/
private def originalImaginaryCanonical := originalImaginary_comparison.trans sourceReading

/-- Execute two chronological requests on the same saved original source and angular output names.

The original Integral output and real source fold remain distinct owners.
Each second request extends its own first reply's actual history. The
completed source reconstruction and canonical comparison stay saved; no
source program, whole fold, FTC, scanner or observer is replayed.
-/
private def originalWordRequests (first second : Observation.Request) :=
  let source := Observation.Source.Recording.initial originalOutput.name.process originalOutput.name.state
  let sourceFirst := source.prepareRequest first
  let sourceSecond := sourceFirst.next.prepareRequest second
  let angular := Observation.Source.Recording.initial realOutput.name.process realOutput.name.state
  let angularFirst := angular.prepareRequest first
  let angularSecond := angularFirst.next.prepareRequest second
  ((sourceFirst, sourceSecond), (angularFirst, angularSecond))

/-- Both genuine source histories pay arbitrary positive requests on their actual successive replies. -/
example (first second : Observation.Request) :
    (originalWordRequests first second).1.1.occurrence.reply.radiusSq < first.targetSq ∧
      (originalWordRequests first second).1.2.occurrence.reply.radiusSq < second.targetSq ∧
      (originalWordRequests first second).2.1.occurrence.reply.radiusSq < first.targetSq ∧
      (originalWordRequests first second).2.2.occurrence.reply.radiusSq < second.targetSq := by
  constructor
  · have paid := (originalWordRequests first second).1.1.occurrence.accurate
    rewrite [(originalWordRequests first second).1.1.questionEq] at paid
    exact paid
  constructor
  · have paid := (originalWordRequests first second).1.2.occurrence.accurate
    rewrite [(originalWordRequests first second).1.2.questionEq] at paid
    exact paid
  constructor
  · have paid := (originalWordRequests first second).2.1.occurrence.accurate
    rewrite [(originalWordRequests first second).2.1.questionEq] at paid
    exact paid
  · have paid := (originalWordRequests first second).2.2.occurrence.accurate
    rewrite [(originalWordRequests first second).2.2.questionEq] at paid
    exact paid

/-- Each second source occurrence retains its own actual predecessor history. -/
example (first second : Observation.Request) :
    (originalWordRequests first second).1.2.occurrence.before =
      (originalWordRequests first second).1.1.next.current.state ∧
    (originalWordRequests first second).2.2.occurrence.before =
      (originalWordRequests first second).2.1.next.current.state :=
  ⟨congrArg Observation.Source.Occurrence.before (originalWordRequests first second).1.2.occurrenceEq,
    congrArg Observation.Source.Occurrence.before (originalWordRequests first second).2.2.occurrenceEq⟩

/-- The paid whole imaginary observation and independently scanned nonzero integer remain separate evidence. -/
example : NamedEquivalent (PeriodMatrix.geometricNamed originalImaginaryGeometric).name canonicalOutput.name :=
  originalImaginaryCanonical

/-- Retain the missing endpoint-increment arithmetic value once from the same original anchored outputs. -/
private def originalIncrement := primitiveDifference Chart.Anchor.Unit.exactOneAnchor.output loop.1.output

/-- Retain the actual imaginary-unit canonical period product once beside the saved original twelve-source output. -/
private def originalComplexPeriod := CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit)
  canonicalOutput

/-- The actual nonzero original twelve-source Integral has the same unscaled canonical complex-period units.

Both completed original comparisons and their genuine constructor
provenance are adopted directly. All original programs, heads, Integral,
whole geometric streams and endpoint increment remain the same caches;
exact i*(-i)=1 derives this period relation without replay or a supplied
period/source/count equality.
-/
private def originalPeriodUnits := Circle.Logarithm.unitLoop_period_ofComparisons canonical
  Chart.Anchor.Unit.exactOneAnchor loop rfl originalPrograms rfl originalIntegral
  firstDifferential secondDifferential thirdDifferential fourthDifferential kernelProgram Circle.Source.admitted
  kernels realPrograms rfl rfl canonicalHeads kernelHeads realHeads canonicalHeads_original
  kernelHeads_original realHeads_original canonicalOutput kernelOutput realOutput kernelGeometric realGeometric
  canonicalOutput_original kernelOutput_original realOutput_original rfl rfl originalGeometric rfl
  sourceComparison rfl originalScaling rfl originalIncrement rfl originalComplexPeriod rfl

/-- The actual saved source is interpreted in the canonical complex-period units without an exponential premise. -/
example : NamedEquivalent originalOutput.name originalComplexPeriod.name := originalPeriodUnits

/-- Original finite twelve-source separation makes these derived canonical complex-period units nonzero. -/
private theorem originalComplexPeriod_nonzero : ¬ Equivalence.Zero.IsZero originalComplexPeriod := by
  have nonzero := Circle.Logarithm.Period.integralSum_not_isZero Chart.Anchor.Unit.exactOneAnchor loop.1 loop.2
    rfl originalGeometric rfl
  have outputNonzero : ¬ Equivalence.Zero.IsZero originalOutput := by
    change ¬ Equivalence.Zero.IsZero originalIntegral.output
    rewrite [originalIntegral.output_original]
    exact nonzero
  intro zero
  exact outputNonzero ((Equivalence.Zero.isZero_respects originalPeriodUnits).mpr zero)

/-- The original target-minus-source return reads the independent minus-one count in unscaled source units.

The signed integer was already derived from the original four scans,
included cut and raw4 normalization. Its operational meaning uses the
same completed Integral and actual directed return; no endpoint or
exponential equality selects the count.
-/
private def originalReturnPeriod : NamedEquivalent originalReturn.name
    (Multiple.intMultiple CircleQuarterTurning.correction.value loop.2.integralSum).name := by
  have negated := Coherent.Additive.coherentNeg_respects _ _ originalIntegral.comparison.symm
  have reading := originalReturn_difference.trans negated
  have integer := Multiple.intMultiple_neg_one originalOutput
  rewrite [← originalReturn_integer.1] at integer
  have actual := reading.trans integer.symm
  have outputOriginal : originalOutput = loop.2.integralSum := originalIntegral.output_original
  rewrite [outputOriginal] at actual
  exact actual

/-- The original Period zero law now applies to the actual retained anchored return and computed signed integer. -/
private theorem originalReturn_zero_iff :
    Nonempty (NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name loop.1.output.name) ↔
      CircleQuarterTurning.correction.value = 0 :=
  Circle.Logarithm.Period.equivalent_iff_of_reading Chart.Anchor.Unit.exactOneAnchor loop.1 loop.2 rfl
    loop.1.output Chart.Anchor.Unit.exactOneAnchor.output CircleQuarterTurning.correction.value originalReturnPeriod

/-- This same independently scanned nonzero return cannot identify the two original anchored outputs. -/
example : ¬ Nonempty (NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name loop.1.output.name) := by
  intro same
  have zero := originalReturn_zero_iff.mp same
  rewrite [originalReturn_integer.1] at zero
  exact (by decide : (-1 : Int) ≠ 0) zero

/-- Execute chronological requests on the same original source and its derived canonical complex-period channel. -/
private def originalPeriodRequests (first second : Observation.Request) :=
  let source := Observation.Source.Recording.initial originalOutput.name.process originalOutput.name.state
  let sourceFirst := source.prepareRequest first
  let sourceSecond := sourceFirst.next.prepareRequest second
  let canonical := Observation.Source.Recording.initial
    originalComplexPeriod.name.process originalComplexPeriod.name.state
  let canonicalFirst := canonical.prepareRequest first
  let canonicalSecond := canonicalFirst.next.prepareRequest second
  ((sourceFirst, sourceSecond), (canonicalFirst, canonicalSecond))

/-- Both original source and canonical-unit histories pay their actual successive positive requests. -/
example (first second : Observation.Request) :
    (originalPeriodRequests first second).1.1.occurrence.reply.radiusSq < first.targetSq ∧
      (originalPeriodRequests first second).1.2.occurrence.reply.radiusSq < second.targetSq ∧
        (originalPeriodRequests first second).2.1.occurrence.reply.radiusSq < first.targetSq ∧
          (originalPeriodRequests first second).2.2.occurrence.reply.radiusSq < second.targetSq := by
  constructor
  · have paid := (originalPeriodRequests first second).1.1.occurrence.accurate
    rewrite [(originalPeriodRequests first second).1.1.questionEq] at paid
    exact paid
  constructor
  · have paid := (originalPeriodRequests first second).1.2.occurrence.accurate
    rewrite [(originalPeriodRequests first second).1.2.questionEq] at paid
    exact paid
  constructor
  · have paid := (originalPeriodRequests first second).2.1.occurrence.accurate
    rewrite [(originalPeriodRequests first second).2.1.questionEq] at paid
    exact paid
  · have paid := (originalPeriodRequests first second).2.2.occurrence.accurate
    rewrite [(originalPeriodRequests first second).2.2.questionEq] at paid
    exact paid

/-- Each later canonical-unit reply retains its actual predecessor history rather than restarting the observer. -/
example (first second : Observation.Request) :
    (originalPeriodRequests first second).1.2.occurrence.before =
      (originalPeriodRequests first second).1.1.next.current.state ∧
        (originalPeriodRequests first second).2.2.occurrence.before =
          (originalPeriodRequests first second).2.1.next.current.state :=
  ⟨congrArg Observation.Source.Occurrence.before (originalPeriodRequests first second).1.2.occurrenceEq,
    congrArg Observation.Source.Occurrence.before (originalPeriodRequests first second).2.2.occurrenceEq⟩

/-- Transport every actual signed multiplicity through the same saved unscaled12 and canonical period units.

The integer remains arbitrary input data for the original repeated-addition
operation. Both original period values and their genuine completed units
comparison stay retained; no source/scanner count is supplied or changed.
The resulting product uses the same exact integer and canonical value.
-/
private def originalPeriodAction (count : Int) : NamedEquivalent
    (Multiple.intMultiple count loop.2.integralSum).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) originalComplexPeriod).name := by
  have retained := Multiple.intMultiple_respects originalOutput originalComplexPeriod originalPeriodUnits count
  have product := retained.trans (Multiple.intMultiple_mul originalComplexPeriod count)
  have original : originalOutput = loop.2.integralSum := originalIntegral.output_original
  exact Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent (Multiple.intMultiple count value).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) originalComplexPeriod).name)
    product original

/-- Original finite period separation detects zero for every signed canonical-unit product. -/
private theorem originalPeriodAction_zero_iff (count : Int) :
    Equivalence.Zero.IsZero
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) originalComplexPeriod) ↔ count = 0 :=
  (Equivalence.Zero.isZero_respects (originalPeriodAction count)).symm.trans
    (Circle.Logarithm.Period.intMultiple_isZero_iff Chart.Anchor.Unit.exactOneAnchor loop.1 loop.2 rfl count)

/-- Original period uniqueness retains both arbitrary signed coefficients of the same saved canonical-unit product. -/
private theorem originalPeriodAction_unique (first second : Int)
    (same : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (first : Canonical)) originalComplexPeriod).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (second : Canonical)) originalComplexPeriod).name) :
    first = second :=
  Circle.Logarithm.Period.intMultiple_injective Chart.Anchor.Unit.exactOneAnchor loop.1 loop.2 rfl first second
    ((originalPeriodAction first).trans (same.trans (originalPeriodAction second).symm))

/-- The actual retained return keeps its original computed signed coefficient through the general units action.

The same independent raw4/cut geometry already supplies the correction.
Only the original period basis is transported. The directed return and
its genuine initial-anchor discrepancy retain their original owners;
neither a fixed numerical replacement nor an anchor alignment is used.
-/
private def originalReturnCanonicalProduct := originalReturnPeriod.trans
  (originalPeriodAction CircleQuarterTurning.correction.value)

/-- The actual source return reads the same computed integer in the canonical complex-period product. -/
example : NamedEquivalent originalReturn.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (CircleQuarterTurning.correction.value : Canonical)) originalComplexPeriod).name := originalReturnCanonicalProduct

/-- All signed canonical-unit products retain the original source period's zero and coefficient laws. -/
example (first second : Int)
    (same : NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (first : Canonical)) originalComplexPeriod).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (second : Canonical)) originalComplexPeriod).name) :
    first = second ∧ (Equivalence.Zero.IsZero
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (first : Canonical)) originalComplexPeriod) ↔ first = 0) :=
  ⟨originalPeriodAction_unique first second same, originalPeriodAction_zero_iff first⟩

end TestPurelib.Approximation.Gaussian.Logarithm.Diamond
