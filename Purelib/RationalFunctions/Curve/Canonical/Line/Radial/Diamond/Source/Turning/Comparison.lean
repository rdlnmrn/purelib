module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Interval
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Prefix
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Scale
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Quadrant

/-!
# Completed readings in distinct original source banks

Both canonical source banks retain their own actual curves, preparations,
programs, head and whole observations, period units and paid denominators.
Genuine same-coefficient admissions compare their finite samples. Actual
prefix selection fixes the common ordered occurrence inventory, after which
ordinary cached quotient comparison preserves the original signed reading.
-/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.TurnObservation

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Arithmetic.Mul (coherentMul_one_left)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)

variable {parameter : Rational} {source target : Source parameter}
  {turn : Lifted parameter} {sourceWord targetWord : List RefinementProgram}
  {sourceComparison : RefinementProgram.OutputSumComparison sourceWord source.word}
  {targetComparison : RefinementProgram.OutputSumComparison targetWord target.word}
  {sourceOutputs targetOutputs : VectorData CoherentNamed 4}
  {sourcePeriod targetPeriod : CoherentNamed × GeometricApproximation}
  {sourceDenominator : Division.Prepared sourceComparison.first}
  {targetDenominator : Division.Prepared targetComparison.first}

/-- Whole-cell admissions to the same actual coefficient pay a comparison of two supplied completed output heads. -/
private def admitted_heads {first last : RefinementProgram}
    {coefficient : Rational → Canonical}
    (firstAdmitted : first.Admits coefficient) (lastAdmitted : last.Admits coefficient)
    (firstHead lastHead : CoherentNamed) (firstOriginal : firstHead = first.output)
    (lastOriginal : lastHead = last.output) : NamedEquivalent firstHead.name lastHead.name :=
  Program.Comparison.outputs_equivalent_of_samples_close first last firstHead lastHead firstOriginal lastOriginal
    (4 * (first.errorScale + last.errorScale))
    (Arithmetic.mul_nonneg_direct (by decide)
      (Arithmetic.add_le_add_direct first.errorScale_nonneg last.errorScale_nonneg))
    (firstAdmitted.difference_sample_le lastAdmitted)

/-- Same original canonical-side expressions identify both actual supplied derivative coefficients. -/
private theorem quarter_coefficient (entry : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (source.preparations.get entry).turningCoefficient parameter time =
      (target.preparations.get entry).turningCoefficient parameter time :=
  (source.coefficient entry time lower upper).symm.trans
    ((congrArg (fun expression => expression.eval ⟨time, 0⟩)
      ((source.expressions_eq entry).trans (target.expressions_eq entry).symm)).trans
        (target.coefficient entry time lower upper))

/-- Both retained original prefix selections use the same bounded quadrant and actual unit-side endpoint. -/
private theorem prefix_coordinates
    (first : TurnObservation source turn sourceComparison sourceOutputs sourcePeriod sourceDenominator)
    (last : TurnObservation target turn targetComparison targetOutputs targetPeriod targetDenominator) :
    first.arc.quadrant = last.arc.quadrant ∧ first.arc.time = last.arc.time := by
  have quadrant := first.arc.quadrant_eq.trans last.arc.quadrant_eq.symm
  refine ⟨quadrant, ?_⟩
  exact first.arc.time_eq.trans
    ((congrArg (fun entry => (Quadrant.unrotate entry ⟨turn.direction.value.re, turn.direction.value.im⟩).y)
      quadrant).trans last.arc.time_eq.symm)

/-- Genuine interval expressions identify the actual supplied prefix coefficients in their two retained source banks. -/
private theorem prefix_coefficient
    (first : TurnObservation source turn sourceComparison sourceOutputs sourcePeriod sourceDenominator)
    (last : TurnObservation target turn targetComparison targetOutputs targetPeriod targetDenominator)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    first.arc.prepared.turningCoefficient parameter time = last.arc.prepared.turningCoefficient parameter time := by
  have coordinates := prefix_coordinates first last
  have expressions : first.arc.expression = last.arc.expression := by
    rewrite [first.arc.expression_eq, last.arc.expression_eq,
      source.intervalExpression_eq, target.intervalExpression_eq, coordinates.1, coordinates.2]
    rfl
  exact (source.intervalCoefficient first.arc.quadrant 0 first.arc.time ⟨by decide, by decide⟩ first.arc.bounds
    first.arc.prepared first.arc.expression first.arc.expression_eq time lower upper).symm.trans
      ((congrArg (fun expression => expression.eval ⟨time, 0⟩) expressions).trans
        (target.intervalCoefficient last.arc.quadrant 0 last.arc.time ⟨by decide, by decide⟩ last.arc.bounds
          last.arc.prepared last.arc.expression last.arc.expression_eq time lower upper))

/-- The observed-bank comparison reads its supplied two whole folds without rebuilding either original output object. -/
private def observed_folds {Index : Type} (first last : Index → RefinementProgram)
    (firstHeads lastHeads : Index → CoherentNamed)
    (firstOriginal : ∀ entry, firstHeads entry = (first entry).output)
    (lastOriginal : ∀ entry, lastHeads entry = (last entry).output)
    (comparison : ∀ entry, NamedEquivalent (firstHeads entry).name (lastHeads entry).name)
    (word : List Index) (initial terminal : CoherentNamed)
    (initialOriginal : initial = RefinementProgram.outputSum (word.map first))
    (terminalOriginal : terminal = RefinementProgram.outputSum (word.map last)) :
    NamedEquivalent initial.name terminal.name := by
  let actual := RefinementProgram.outputSum_map_compare_ofObservations first last firstHeads lastHeads
    firstOriginal lastOriginal comparison word initial terminal initialOriginal terminalOriginal
  have original := RefinementProgram.outputSum_map_compare_ofObservations_original first last firstHeads lastHeads
    firstOriginal lastOriginal comparison word initial terminal initialOriginal terminalOriginal
  have relation := actual.equivalent
  let initialNames := Eq.ndrec (motive := fun name => NamedEquivalent name actual.last.name) relation
    (congrArg CoherentNamed.name original.1)
  exact Eq.ndrec (motive := fun name => NamedEquivalent initial.name name) initialNames
    (congrArg CoherentNamed.name original.2)

/-- The same original signed turn has equivalent completed readings in two genuine retained source banks.

Each source keeps its original geometry, program and head banks, both whole
folds, full-loop comparison and paid denominator. Actual quarter and prefix
admissions derive finite sample payments, and original prefix coordinates
derive the ordered occurrences. Both cached quotients are consumed; no
source equation, chosen count, bank equality or repeated observer is input.
-/
public def source_equivalent
    (first : TurnObservation source turn sourceComparison sourceOutputs sourcePeriod sourceDenominator)
    (last : TurnObservation target turn targetComparison targetOutputs targetPeriod targetDenominator) :
    NamedEquivalent first.reading.name last.reading.name := by
  let quarters := DependentVector.ofFn fun entry : Quadrant =>
    admitted_heads (source.admitted entry)
      ((target.admitted entry).congr (fun time lower upper =>
        (quarter_coefficient (source := source) (target := target) entry time lower upper).symm))
      (sourceOutputs entry) (targetOutputs entry) (first.outputs_eq entry) (last.outputs_eq entry)
  let arcComparison := admitted_heads first.arc.admitted
    (last.arc.admitted.congr (fun time lower upper => (prefix_coefficient first last time lower upper).symm))
    first.prefixOutput last.prefixOutput first.prefixOutput_eq last.prefixOutput_eq
  let periods := observed_folds (fun entry : Quadrant => source.programs entry) (fun entry => target.programs entry)
    sourceOutputs targetOutputs first.outputs_eq last.outputs_eq (fun entry => quarters.get entry) [0, 1, 2, 3]
    sourcePeriod.1 targetPeriod.1
    (first.period_output_eq.trans sourceComparison.target_eq)
    (last.period_output_eq.trans targetComparison.target_eq)
  have targetRaw : last.raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences first.arc.quadrant).map (Endpoint.program target last.arc.program)) := by
    rewrite [(prefix_coordinates first last).1]
    exact last.raw_output_eq
  let raw := observed_folds (Endpoint.program source first.arc.program) (Endpoint.program target last.arc.program)
    (Endpoint.observation sourceOutputs first.prefixOutput) (Endpoint.observation targetOutputs last.prefixOutput)
    (Endpoint.observation_original source first.arc.program sourceOutputs first.prefixOutput
      first.outputs_eq first.prefixOutput_eq)
    (Endpoint.observation_original target last.arc.program targetOutputs last.prefixOutput
      last.outputs_eq last.prefixOutput_eq)
    (fun entry => match entry with
      | none => arcComparison
      | some quadrant => quarters.get quadrant)
    (Endpoint.occurrences first.arc.quadrant) first.raw.1 last.raw.1 first.raw_output_eq targetRaw
  have numerators : NamedEquivalent first.endpoint.1.name last.endpoint.1.name := by
    rewrite [first.endpoint_eq_raw, last.endpoint_eq_raw]
    exact raw
  have denominators : NamedEquivalent sourceComparison.first.name targetComparison.first.name := by
    have initial : NamedEquivalent sourceComparison.first.name sourcePeriod.1.name := by
      rewrite [first.period_output_eq]
      exact sourceComparison.equivalent
    have terminal : NamedEquivalent targetComparison.first.name targetPeriod.1.name := by
      rewrite [last.period_output_eq]
      exact targetComparison.equivalent
    exact initial.trans (periods.trans terminal.symm)
  let quotients := Division.Prepared.Quotient.common_scale first.quotient last.quotient 1 (by decide)
    (numerators.symm.trans (coherentMul_one_left first.endpoint.1).symm)
    (denominators.symm.trans (coherentMul_one_left sourceComparison.first).symm)
  have readings := coherentAdd_respects first.quotient.output last.quotient.output
    (CoherentNamed.Coherence.exact (turn.winding : Canonical))
    (CoherentNamed.Coherence.exact (turn.winding : Canonical))
    quotients (NamedEquivalent.refl _)
  rewrite [first.reading_eq, last.reading_eq]
  exact readings

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.TurnObservation
