module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Period
public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Process.Apart.Preparation
import Purelib.Approximation.Gaussian.Name.Coherent.Apart
import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Requested normalization by an original positive-parameter source period

The actual period source and numerator retain their own original certified
programs and prepared caches. Exact later-sample floors certify candidate
apartness; the original paid preparation refines below its floor margin
before asserting whole-ball apartness. Original division and observation
recordings then retain actual operand states, replies, requests and histories.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Norm.Basic (normSq)

/-- Observe the four original quarter heads and the whole period that uses those same heads. -/
@[noinline] def observePeriod {parameter : Rational} (source : Source parameter) :
    (heads : Purelib.Data.Vector CoherentNamed 4) ×
      {period : CoherentNamed × Geometric.GeometricApproximation //
        (∀ index, heads index = (source.programs index).output) ∧
        period.1 = RefinementProgram.outputSum source.word ∧
        period.2 = RefinementProgram.geometricSum source.word} := by
  let heads := Data.Vector.Basic.vectorOfFn fun index => (source.programs index).output
  have original (index) : heads index = (source.programs index).output := Data.Vector.Basic.vectorOfFn_apply _ index
  let whole := Coherent.Additive.Sum.sumList [heads 0, heads 1, heads 2, heads 3]
  have readback : whole = RefinementProgram.outputSum source.word := by
    dsimp only [whole]
    rw [original 0, original 1, original 2, original 3]
    rfl
  exact ⟨heads, ⟨whole, RefinementProgram.geometricSum source.word⟩, original, readback, rfl⟩

/-- Exact later-sample provenance gives a positive norm floor for every actual period candidate.

A possible value is an explicitly witnessed later original sample. This
claim does not give a lower bound for arbitrary points of a coarse ball;
whole-ball exclusion requires the subsequent paid apartness preparation.
-/
def periodPossibleApart {parameter : Rational} (source : Source parameter)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram) :
    Process.Apart.Possible.PossibleApart program.process where
  lowerSq := (4 * source.reciprocal) * (4 * source.reciprocal)
  positive := Arithmetic.mul_pos_direct source.period_floor_pos source.period_floor_pos
  lower state := by
    intro value possible
    change program.approximation.Possible state.2.index _ at possible
    rcases possible with ⟨later, _, same⟩
    cases same
    have floor : 4 * source.reciprocal ≤ (program.stage later).sample.re := by
      cases original
      exact source.periodProgram_lower later
    have square := Arithmetic.mul_le_mul_direct floor floor source.period_floor_pos.le
      (source.period_floor_pos.trans_le floor).le
    rewrite [Purelib.Data.Gaussian.Norm.Basic.normSq_eq_canonical]
    change 4 * source.reciprocal * (4 * source.reciprocal) ≤
      (program.stage later).sample.re * (program.stage later).sample.re +
        (program.stage later).sample.im * (program.stage later).sample.im
    exact square.trans ((show (program.stage later).sample.re * (program.stage later).sample.re =
      (program.stage later).sample.re * (program.stage later).sample.re + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl _)
          ((Arithmetic.sq_nonneg_direct (program.stage later).sample.im).trans_eq (by ring1))))

/-- Prepare the original full-loop period using its actual retained source comparison and cached positive bank.

The supplied comparison retains both original ordered bank outputs. Its
period/source agreement is separate from geometric winding. The existing
apartification pays the positive candidate floor divided by twelve before
its retained denominator satisfies a whole-ball norm bound.
-/
@[expose] def preparePeriod {parameter : Rational} (source : Source parameter)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    (program : CertifiedProgram.Program periodOperations) (original : program = source.periodProgram)
    (state : program.State) : Division.Prepared comparison.first :=
  let channel := program.channel state
  let possibleApart := source.periodPossibleApart program original
  let prepared := channel.apartify possibleApart
  have agreement : Equivalence.NamedEquivalent comparison.first.name
      (RefinementProgram.outputSum source.word).name := by
    rcases comparison with ⟨first, last, value, first_eq, last_eq⟩
    cases last_eq
    exact value
  { denominator := prepared
    apart := ⟨Process.Apart.Preparation.apartifyApart possibleApart⟩
    equivalent := agreement.trans
      ((source.periodChannel_equivalent program original state).trans (channel.apartifyEquivalent possibleApart)) }

/-- Adopt the supplied original numerator and period preparations to construct their cached ordinary quotient.

The supplied preparations are adopted directly. Period apartification
performs its paid refinement once; already sufficient caches are reused.
The quotient keeps the original operand processes and full-loop comparison.
-/
@[expose] def normalizeOfPrepared {parameter : Rational} (source : Source parameter)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    {Model : Type} {operations : CertifiedProgram.ModelOperations Model}
    (numerator : CertifiedProgram.Program operations) {numeratorRequest : CertifiedProgram.Request}
    (numeratorPrepared : numerator.Prepared numeratorRequest)
    (period : CertifiedProgram.Program periodOperations) (original : period = source.periodProgram)
    {periodRequest : CertifiedProgram.Request} (periodPrepared : period.Prepared periodRequest) :
    Division.Prepared.Quotient (numerator.channel numeratorPrepared.toState) comparison.first :=
  let numeratorChannel := numerator.channel numeratorPrepared.toState
  let denominator := source.preparePeriod comparison period original periodPrepared.toState
  Division.Prepared.Quotient.quotient numeratorChannel denominator

/-- The quotient retains exactly the paid original period preparation built from the supplied caches and comparison. -/
theorem normalizeOfPrepared_preparation {parameter : Rational} (source : Source parameter)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    {Model : Type} {operations : CertifiedProgram.ModelOperations Model}
    (numerator : CertifiedProgram.Program operations) {numeratorRequest : CertifiedProgram.Request}
    (numeratorPrepared : numerator.Prepared numeratorRequest)
    (period : CertifiedProgram.Program periodOperations) (original : period = source.periodProgram)
    {periodRequest : CertifiedProgram.Request} (periodPrepared : period.Prepared periodRequest) :
    (source.normalizeOfPrepared comparison numerator numeratorPrepared period original periodPrepared).prepared =
      source.preparePeriod comparison period original periodPrepared.toState := rfl

/-- The actual quotient state contains the supplied numerator cache and the paid original denominator state. -/
theorem normalizeOfPrepared_state {parameter : Rational} (source : Source parameter)
    {originalWord : List RefinementProgram}
    (comparison : RefinementProgram.OutputSumComparison originalWord source.word)
    {Model : Type} {operations : CertifiedProgram.ModelOperations Model}
    (numerator : CertifiedProgram.Program operations) {numeratorRequest : CertifiedProgram.Request}
    (numeratorPrepared : numerator.Prepared numeratorRequest)
    (period : CertifiedProgram.Program periodOperations) (original : period = source.periodProgram)
    {periodRequest : CertifiedProgram.Request} (periodPrepared : period.Prepared periodRequest) :
    HEq
      (source.normalizeOfPrepared comparison numerator numeratorPrepared period original
        periodPrepared).output.name.state
      (numeratorPrepared.toState,
        (source.preparePeriod comparison period original periodPrepared.toState).denominator.name.state) := HEq.rfl

open Purelib.Data renaming Vector → VectorData
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

/-- A retained source period configuration adopts its original four heads, whole and paid denominator.

This is an exact tuple of the existing whole-output comparison and
prepared denominator. The original source, quarter heads and period
observation remain indices. The certificates are only their actual
programme and geometric readbacks, with no sector or angular meaning.
-/
abbrev PeriodInputs {parameter : Rational} (source : Source parameter)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation) :=
  (comparison : RefinementProgram.OutputSumComparison source.word source.word) ×
    {_denominator : Division.Prepared comparison.first //
      (∀ entry, outputs entry = (source.programs entry).output) ∧
        period.1 = comparison.last ∧ period.2 = RefinementProgram.geometricSum source.word}

namespace PeriodInputs

variable {parameter : Rational} {source : Source parameter}
    {outputs : VectorData CoherentNamed 4} {period : CoherentNamed × GeometricApproximation}

/-- Read the same retained original whole-output comparison. -/
@[expose] def comparison (input : PeriodInputs source outputs period) := input.1

/-- Read the same paid denominator, including its original preparation state and apartness payment. -/
@[expose] def denominator (input : PeriodInputs source outputs period) :
    Division.Prepared input.comparison.first := input.2.val

/-- Each original quarter head retains its actual programme output. -/
theorem outputs_original (input : PeriodInputs source outputs period) (entry) :
    outputs entry = (source.programs entry).output := input.2.property.1 entry

/-- The original period head is the same retained comparison target. -/
theorem period_output (input : PeriodInputs source outputs period) :
    period.1 = input.comparison.last := input.2.property.2.1

/-- The original geometric period observation keeps its same four-programme word. -/
theorem period_geometric (input : PeriodInputs source outputs period) :
    period.2 = RefinementProgram.geometricSum source.word := input.2.property.2.2

end PeriodInputs

/-- Adopt a complete period configuration before preparing only its missing genuine denominator.

The fresh branch compares the identical retained source word with itself.
The original period-programme state supplies its actual request and model
cache; existing paid apartification establishes whole-ball separation.
No source, programme, quarter output or period observation is rebuilt.
-/
@[noinline] def preparePeriodInputs {parameter : Rational} (source : Source parameter)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (period_original : period.1 = RefinementProgram.outputSum source.word)
    (geometric_original : period.2 = RefinementProgram.geometricSum source.word)
    (state : source.periodProgram.State) (cached : Option (PeriodInputs source outputs period)) :
    PeriodInputs source outputs period :=
  match cached with
  | some retained => retained
  | none =>
    let comparison := RefinementProgram.OutputSumComparison.ofOutputs period.1 period.1
      period_original period_original (Equivalence.NamedEquivalent.refl _)
    let denominator := source.preparePeriod comparison source.periodProgram rfl state
    ⟨comparison, denominator, outputs_original, rfl, geometric_original⟩

/-- Whole configuration adoption retains every original comparison, denominator and certificate. -/
theorem preparePeriodInputs_saved {parameter : Rational} (source : Source parameter)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (period_original : period.1 = RefinementProgram.outputSum source.word)
    (geometric_original : period.2 = RefinementProgram.geometricSum source.word)
    (state : source.periodProgram.State) (retained : PeriodInputs source outputs period) :
    source.preparePeriodInputs outputs period outputs_original period_original geometric_original state
      (some retained) = retained := by rfl

/-- The missing branch keeps its exact original state and paid denominator factory. -/
theorem preparePeriodInputs_new {parameter : Rational} (source : Source parameter)
    (outputs : VectorData CoherentNamed 4) (period : CoherentNamed × GeometricApproximation)
    (outputs_original : ∀ entry, outputs entry = (source.programs entry).output)
    (period_original : period.1 = RefinementProgram.outputSum source.word)
    (geometric_original : period.2 = RefinementProgram.geometricSum source.word)
    (state : source.periodProgram.State) :
    source.preparePeriodInputs outputs period outputs_original period_original geometric_original state none =
      (let comparison := RefinementProgram.OutputSumComparison.ofOutputs period.1 period.1
        period_original period_original (Equivalence.NamedEquivalent.refl _)
       let denominator := source.preparePeriod comparison source.periodProgram rfl state
       (⟨comparison, denominator, outputs_original, rfl, geometric_original⟩ :
         PeriodInputs source outputs period)) := by rfl

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
