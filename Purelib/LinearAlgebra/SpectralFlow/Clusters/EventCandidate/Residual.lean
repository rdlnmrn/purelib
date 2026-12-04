module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.AlgebraicSynthetic
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.Scan
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroScan
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Provenance.Rational.Arithmetic
import Purelib.Approximation.Gaussian.Division.Prepared.Rational
import Purelib.Approximation.Gaussian.Geometric.Preparation
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite inspection of a residual at its original indexed pencil candidates. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache ResultIndex SpectralSlice
  prepareSpectralSlice)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.RootIsolation

namespace AlgebraicSynthetic

/-- Continue the original Horner recursion while retaining every algebraic sidecar. -/
@[expose] def evaluateAux (point leading : AlgebraicReading) : List AlgebraicReading → AlgebraicReading
  | [] => leading
  | coefficient :: remaining =>
    let next : AlgebraicReading := ⟨(leading.1.mul point.1).add coefficient.1,
      (leading.2.mul point.2).add coefficient.2⟩
    evaluateAux point next remaining

/-- Read the same Horner remainder from the original coherent synthetic recursion. -/
theorem evaluateAux_reading (point leading : AlgebraicReading) : ∀ remaining : List AlgebraicReading,
    (evaluateAux point leading remaining).1 =
      (CoherentSynthetic.divideAux point.1 leading.1 (remaining.map (fun value => value.1))).2
  | [] => rfl
  | coefficient :: remaining => by
    let next : AlgebraicReading := ⟨(leading.1.mul point.1).add coefficient.1,
      (leading.2.mul point.2).add coefficient.2⟩
    exact evaluateAux_reading point next remaining

/-- Evaluate descending coefficients using the original point and coefficient sidecars.

A nonempty list starts at its original leading occurrence; the empty list has
an exact zero sidecar. No zero or apartness claim is made by evaluation. -/
@[expose] def evaluate (point : AlgebraicReading) : List AlgebraicReading → AlgebraicReading
  | [] => ⟨Reading.exact 0, Algebraic.Sidecar.ofRational (RationalSidecar.exact 0)⟩
  | leading :: remaining => evaluateAux point leading remaining

/-- The sidecar evaluation agrees with the same original coherent Horner evaluation. -/
def evaluate_readback (point : AlgebraicReading) (coefficients : List AlgebraicReading) :
    Equivalence.NamedEquivalent (evaluate point coefficients).1.channel.name
      (CoherentSynthetic.evaluate point.1 (coefficients.map (fun value => value.1))).channel.name := by
  cases coefficients with
  | nil => exact Equivalence.NamedEquivalent.refl _
  | cons leading remaining =>
    change Equivalence.NamedEquivalent (evaluateAux point leading remaining).1.channel.name _
    rw [evaluateAux_reading]
    exact CoherentSynthetic.remainder point.1 leading.1 (remaining.map (fun value => value.1))

end AlgebraicSynthetic

/-- The exact spectral slice reads back the same original characteristic fibre.

The two constructions use the retained characteristic coefficients and the
same original parameter samples, at the displayed exact spectral coordinate. -/
def characteristicAt_exactSlice {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache)
    (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (coordinate : Purelib.Data.Gaussian.Basic.Canonical)
    (slice : SpectralSlice cache coordinate) :
    Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (Reading.exact coordinate)).channel.name
      (Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.polynomialEval
        slice.coefficients root.value).name := by
  let reading := characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
    (Reading.exact coordinate)
  let evaluated := Purelib.Polynomial.Approximation.Evaluation.evaluate slice.coefficients root.geometric
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq reading.source.toApproximation
    evaluated.toApproximation (fun index => by
      rw [Geometric.GeometricApproximation.toApproximation_sample,
        Geometric.GeometricApproximation.toApproximation_sample]
      dsimp only [reading, evaluated]
      rw [characteristicReadingAt_sample]
      change Purelib.Polynomial.Dense.Bivariate.Basic.eval view.table
        ((Geometric.GeometricApproximation.exact coordinate).sample index) (root.geometric.sample index) = _
      rw [Geometric.GeometricApproximation.exact_sample,
        Purelib.Polynomial.Approximation.Evaluation.evaluate_sample, normalized_characteristic_eval,
        slice.eval_eq_pencil, Purelib.LinearAlgebra.PolynomialMatrix.Characteristic.eval_polynomial])
  exact reading.agreement.trans (samples.toNamed.trans
    (Purelib.Polynomial.Approximation.CoherentEvaluation.evaluate_agrees slice.coefficients
      root.value root.geometric root.geometric_agrees).symm)

set_option genInjectivity false in
/-- An exact candidate's actual characteristic slice and its original event-factor scan.

The scan retains a computed quotient and zero proof when divisibility succeeds;
a nonzero remainder retains the original unresolved slice. -/
structure ExactCandidateFibre {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (exact : RationalSidecar candidate.reading.channel) where
  /-- The actual characteristic slice at the retained exact coordinate. -/
  slice : SpectralSlice cache exact.value
  /-- The slice is computed from the same original coefficient cache. -/
  slice_eq : slice = prepareSpectralSlice cache exact.value
  /-- The division scan retains the actual original event root. -/
  scan : EventZeroScan root [slice.coefficients]
  /-- The scan is computed on that exact slice. -/
  scan_eq : scan = EventZeroScan.prepare root [slice.coefficients]

constructive_injectivity ExactCandidateFibre

/-- Compute an exact candidate's slice and the original event-factor division once. -/
def CandidateReading.prepareExactFibre {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (exact : RationalSidecar candidate.reading.channel) :
    ExactCandidateFibre candidate exact :=
  let slice := prepareSpectralSlice cache exact.value
  ⟨slice, rfl, EventZeroScan.prepare root [slice.coefficients], rfl⟩

/-- Read a computed fibre zero only when the retained slice division certified it. -/
def ExactCandidateFibre.zero? {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {candidate : CandidateReading source index} {exact : RationalSidecar candidate.reading.channel}
    (attempt : ExactCandidateFibre candidate exact)
    (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) :
    Option (Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        candidate.reading).channel) := by
  if positive : 0 < attempt.scan.count then
    have zero : Equivalence.NamedEquivalent
        (Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.polynomialEval
          attempt.slice.coefficients root.value).name
        (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
      simpa only [List.get_eq_getElem, List.getElem_cons_zero] using attempt.scan.zeroAt ⟨0, positive⟩
    have atExact := characteristicAt_exactSlice root view table tableEq exact.value attempt.slice
    have same := characteristicFibre_respects root view table tableEq candidate.reading
      (Reading.exact exact.value) exact.equivalent
    exact some (same.trans (atExact.trans zero))
  else
    exact none

set_option genInjectivity false in
/-- A certified original residual zero and its computed quotient at an original candidate. -/
structure CertifiedResidualSplit {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (coefficients : List AlgebraicReading) where
  /-- The same original residual is zero at this candidate. -/
  zero : Equivalence.Zero.ZeroIdentity
    (CoherentSynthetic.evaluate candidate.reading (coefficients.map (fun value => value.1))).channel
  /-- The quotient retains the original algebraic coefficient and candidate owners. -/
  quotient : List AlgebraicReading
  /-- The stored quotient is the actual synthetic construction. -/
  quotient_eq : quotient = AlgebraicSynthetic.quotient ⟨candidate.reading, candidate.owner⟩ coefficients

constructive_injectivity CertifiedResidualSplit

/-- The certified split removes exactly one original coefficient occurrence. -/
theorem CertifiedResidualSplit.quotient_length {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {candidate : CandidateReading source index} {coefficients : List AlgebraicReading}
    (split : CertifiedResidualSplit candidate coefficients) : split.quotient.length = coefficients.length - 1 := by
  rw [split.quotient_eq, AlgebraicSynthetic.quotient_length]

/-- The certified split factors the original residual through its actual retained quotient. -/
def CertifiedResidualSplit.factor {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {candidate : CandidateReading source index} {coefficients : List AlgebraicReading}
    (split : CertifiedResidualSplit candidate coefficients) (leading : AlgebraicReading)
    (remaining : List AlgebraicReading) (shape : coefficients = leading :: remaining) (point : Reading) :
    Equivalence.NamedEquivalent
      (CoherentSynthetic.evaluate point (coefficients.map (fun value => value.1))).channel.name
      ((point.add candidate.reading.neg).mul
        (CoherentSynthetic.evaluate point (split.quotient.map (fun value => value.1)))).channel.name := by
  cases shape
  exact AlgebraicSynthetic.factor_of_zero ⟨candidate.reading, candidate.owner⟩ leading remaining point
    split.quotient split.quotient_eq split.zero

/-- Construct the actual residual split from the two already certified characteristic zeros.

The prepared difference is for the two original candidate readings, and the
result retains their computed synthetic quotient. -/
def ExactCandidateFibre.splitOfZero {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {candidate : CandidateReading source index}
    (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (eventOwner : Algebraic.Sidecar root.value)
    (first : AlgebraicReading) (leading : AlgebraicReading) (remaining : List AlgebraicReading)
    (shape : view.table.coeffs.map (algebraicEventCoefficient root eventOwner) = leading :: remaining)
    (firstZero : Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate first.1 ((leading :: remaining).map (fun value => value.1))).channel)
    (difference : Division.Prepared (candidate.reading.add first.1.neg).channel)
    (fibreZero : Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        candidate.reading).channel) :
    CertifiedResidualSplit candidate (AlgebraicSynthetic.quotient first (leading :: remaining)) := by
  have pointZero := AlgebraicSynthetic.characteristic_zero root view table tableEq eventOwner
    candidate.reading fibreZero
  rw [shape] at pointZero
  have residualZero := AlgebraicSynthetic.quotient_zero first ⟨candidate.reading, candidate.owner⟩
    leading remaining difference firstZero pointZero
  let residual := AlgebraicSynthetic.quotient first (leading :: remaining)
  exact ⟨residualZero, AlgebraicSynthetic.quotient ⟨candidate.reading, candidate.owner⟩ residual, rfl⟩

set_option genInjectivity false in
/-- An exact-point request on the retained original candidate owner.

A rational cache is read first, including original linear factors. Otherwise
the original root inspection and its complete finite result are retained. -/
inductive CandidateExactPoint {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (start : Nat) : Type 1 where
  /-- The original algebraic cache already contains an exact rational reading. -/
  | rational (reading : RationalSidecar candidate.reading.channel)
      (computed : candidate.owner.scalar? = some reading) : CandidateExactPoint candidate start
  /-- Neither an exact reading nor an original root cache is available. -/
  | unavailable (scalar : candidate.owner.scalar? = none) (root : candidate.owner.cached.root? = none) :
      CandidateExactPoint candidate start
  /-- The original root's computed finite point inspection, including unresolved results. -/
  | inspected (scalar : candidate.owner.scalar? = none)
      (owner : PolynomialRoot.Sidecar candidate.reading.channel) (root : candidate.owner.cached.root? = some owner)
      (inspection : PolynomialRoot.Sidecar.PointInspection owner)
      (computed : inspection = PolynomialRoot.Sidecar.PointInspection.build owner start) :
      CandidateExactPoint candidate start

constructive_injectivity CandidateExactPoint

/-- Compute one point request without replacing the original candidate or its caches. -/
def CandidateReading.inspectExactPoint {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (start : Nat) : CandidateExactPoint candidate start := by
  cases scalar : candidate.owner.scalar? with
  | some reading => exact .rational reading scalar
  | none =>
    cases original : candidate.owner.cached.root? with
    | none => exact .unavailable scalar original
    | some owner =>
      exact .inspected scalar owner original (PolynomialRoot.Sidecar.PointInspection.build owner start) rfl

/-- Read a certified exact point from the same retained request, if available. -/
def CandidateExactPoint.reading {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {candidate : CandidateReading source index} {start : Nat} :
    CandidateExactPoint candidate start → Option (RationalSidecar candidate.reading.channel)
  | .rational reading _ => some reading
  | .unavailable _ _ => none
  | .inspected _ _ _ inspection _ => inspection.reading

set_option genInjectivity false in
/-- The computed outcome of attempting one exact candidate in the first residual.

Coincidence and an unresolved slice are retained separately and do not exclude
the candidate. The selected branch retains the same prepared difference and split. -/
inductive ExactStrippedOutcome {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (exact : RationalSidecar candidate.reading.channel)
    (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (eventOwner : Algebraic.Sidecar root.value)
    (first : AlgebraicReading) (firstExact : RationalSidecar first.1.channel)
    (leading : AlgebraicReading) (remaining : List AlgebraicReading)
    (shape : view.table.coeffs.map (algebraicEventCoefficient root eventOwner) = leading :: remaining)
    (firstZero : Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate first.1 ((leading :: remaining).map (fun value => value.1))).channel) : Type 1 where
  /-- The exact difference is zero; a repeated residual root is not excluded. -/
  | coincident (identity : Equivalence.Zero.ZeroIdentity (candidate.reading.add first.1.neg).channel)
      (decision : (exact.add (Provenance.Rational.Arithmetic.negateRational firstExact)).decide =
        .excluded identity) :
      ExactStrippedOutcome candidate exact table tableEq eventOwner first firstExact leading remaining shape firstZero
  /-- The difference is prepared, but the retained exact slice did not certify a zero. -/
  | unresolved (prepared : Division.Prepared (candidate.reading.add first.1.neg).channel)
      (decision : (exact.add (Provenance.Rational.Arithmetic.negateRational firstExact)).decide = .prepared prepared)
      (attempt : ExactCandidateFibre candidate exact) (computed : attempt = candidate.prepareExactFibre exact)
      (unresolved : attempt.zero? table tableEq = none) :
      ExactStrippedOutcome candidate exact table tableEq eventOwner first firstExact leading remaining shape firstZero
  /-- Both decisions produced the original candidate's computed residual split. -/
  | selected (prepared : Division.Prepared (candidate.reading.add first.1.neg).channel)
      (decision : (exact.add (Provenance.Rational.Arithmetic.negateRational firstExact)).decide = .prepared prepared)
      (attempt : ExactCandidateFibre candidate exact) (attempt_eq : attempt = candidate.prepareExactFibre exact)
      (fibreZero : Equivalence.Zero.ZeroIdentity
        (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
          candidate.reading).channel)
      (observed : attempt.zero? table tableEq = some fibreZero)
      (split : CertifiedResidualSplit candidate (AlgebraicSynthetic.quotient first (leading :: remaining)))
      (computed : split = ExactCandidateFibre.splitOfZero table tableEq eventOwner first leading remaining
        shape firstZero prepared fibreZero) :
      ExactStrippedOutcome candidate exact table tableEq eventOwner first firstExact leading remaining shape firstZero

constructive_injectivity ExactStrippedOutcome

/-- Decide an exact candidate once, retaining its original division and difference outcomes. -/
def CandidateReading.inspectStripped {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (exact : RationalSidecar candidate.reading.channel)
    (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (eventOwner : Algebraic.Sidecar root.value)
    (first : AlgebraicReading) (firstExact : RationalSidecar first.1.channel)
    (leading : AlgebraicReading) (remaining : List AlgebraicReading)
    (shape : view.table.coeffs.map (algebraicEventCoefficient root eventOwner) = leading :: remaining)
    (firstZero : Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate first.1 ((leading :: remaining).map (fun value => value.1))).channel) :
    ExactStrippedOutcome candidate exact table tableEq eventOwner first firstExact leading remaining
      shape firstZero := by
  cases decision : (exact.add (Provenance.Rational.Arithmetic.negateRational firstExact)).decide with
  | excluded identity => exact .coincident identity decision
  | prepared prepared =>
    let attempt := candidate.prepareExactFibre exact
    cases observed : attempt.zero? table tableEq with
    | none => exact .unresolved prepared decision attempt rfl observed
    | some fibreZero =>
      exact .selected prepared decision attempt rfl fibreZero observed
        (ExactCandidateFibre.splitOfZero table tableEq eventOwner first leading remaining shape firstZero
          prepared fibreZero) rfl

section ExactSelection

variable {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
variable {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
variable {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
variable (source : EventCandidateSource root view input)
variable (table : CoefficientTable)
variable (tableEq : table = progressiveTail view root.value) (eventOwner : Algebraic.Sidecar root.value)
variable (first : AlgebraicReading) (firstExact : RationalSidecar first.1.channel)
variable (leading : AlgebraicReading) (remaining : List AlgebraicReading)
variable (shape : view.table.coeffs.map (algebraicEventCoefficient root eventOwner) = leading :: remaining)
variable (firstZero : Equivalence.Zero.ZeroIdentity
  (CoherentSynthetic.evaluate first.1 ((leading :: remaining).map (fun value => value.1))).channel)

set_option genInjectivity false in
/-- One original candidate's computed exact-point request and residual-split outcome. -/
inductive ExactCandidateStep (index : ResultIndex source.isolation) (start : Nat) : Type 1 where
  /-- No exact reading was obtained; the entire point request remains available. -/
  | unrecognized (candidate : CandidateReading source index) (candidate_eq : candidate = source.candidateReading index)
      (point : CandidateExactPoint candidate start) (point_eq : point = candidate.inspectExactPoint start)
      (unrecognized : point.reading = none) :
      ExactCandidateStep index start
  /-- The exact reading and the actual computed split attempt remain available. -/
  | inspected (candidate : CandidateReading source index) (candidate_eq : candidate = source.candidateReading index)
      (point : CandidateExactPoint candidate start) (point_eq : point = candidate.inspectExactPoint start)
      (exact : RationalSidecar candidate.reading.channel) (recognized : point.reading = some exact)
      (outcome : ExactStrippedOutcome candidate exact table tableEq eventOwner first firstExact leading remaining
        shape firstZero)
      (outcome_eq : outcome = candidate.inspectStripped exact table tableEq eventOwner first firstExact leading
        remaining shape firstZero) :
      ExactCandidateStep index start

constructive_injectivity ExactCandidateStep

/-- Inspect an original candidate once, retaining exact-point and split observations. -/
def ExactCandidateStep.prepare (index : ResultIndex source.isolation) (start : Nat) :
    ExactCandidateStep source table tableEq eventOwner first firstExact leading remaining shape firstZero
      index start := by
  let candidate := source.candidateReading index
  let point := candidate.inspectExactPoint start
  cases recognized : point.reading with
  | none => exact .unrecognized candidate rfl point rfl recognized
  | some exact =>
    exact .inspected candidate rfl point rfl exact recognized
      (candidate.inspectStripped exact table tableEq eventOwner first firstExact leading remaining shape firstZero) rfl

/-- Read a selected split together with its original candidate and exact point. -/
def ExactCandidateStep.split? {index : ResultIndex source.isolation} {start : Nat}
    (step : ExactCandidateStep source table tableEq eventOwner first firstExact leading remaining shape firstZero
      index start) :
    Option ((candidate : CandidateReading source index) ×' (_exact : RationalSidecar candidate.reading.channel) ×'
      CertifiedResidualSplit candidate (AlgebraicSynthetic.quotient first (leading :: remaining))) :=
  match step with
  | .unrecognized .. => none
  | .inspected candidate _ _ _ exact _ outcome _ =>
    match outcome with
    | .selected _ _ _ _ _ _ split _ => some ⟨candidate, exact, split⟩
    | .coincident .. | .unresolved .. => none

set_option genInjectivity false in
/-- A candidate-budgeted pass over the original ordered isolation indices.

Every visited candidate retains its actual exact-point and split attempt. The
unvisited suffix remains available when the candidate budget is exhausted. -/
inductive ExactCandidatePass (start : Nat) : List (ResultIndex source.isolation) → Nat → Type 1 where
  /-- The original candidate list was exhausted. -/
  | nil (budget : Nat) :
      ExactCandidatePass start [] budget
  /-- No candidate inspection remains for the original suffix. -/
  | exhausted (index : ResultIndex source.isolation) (rest : List (ResultIndex source.isolation)) :
      ExactCandidatePass start (index :: rest) 0
  /-- One original index and its computed inspection, followed by the retained tail. -/
  | inspected (index : ResultIndex source.isolation) (rest : List (ResultIndex source.isolation)) (budget : Nat)
      (step : ExactCandidateStep source table tableEq eventOwner first firstExact leading remaining shape firstZero
        index start)
      (step_eq : step = ExactCandidateStep.prepare source table tableEq eventOwner first firstExact leading remaining
        shape firstZero index start)
      (tail : ExactCandidatePass start rest budget) :
      ExactCandidatePass start (index :: rest) (budget + 1)

constructive_injectivity ExactCandidatePass

/-- Compute at most the requested number of original candidate inspections. -/
def ExactCandidatePass.prepare (start : Nat) : (indices : List (ResultIndex source.isolation)) → (budget : Nat) →
    ExactCandidatePass source table tableEq eventOwner first firstExact leading remaining shape firstZero start
      indices budget
  | [], budget => .nil budget
  | index :: rest, 0 => .exhausted index rest
  | index :: rest, budget + 1 =>
    .inspected index rest budget
      (ExactCandidateStep.prepare source table tableEq eventOwner first firstExact leading remaining shape firstZero
        index start) rfl (prepare start rest budget)

/-- The original indices visited by the candidate-budgeted pass. -/
def ExactCandidatePass.visited {start : Nat} : {indices : List (ResultIndex source.isolation)} → {budget : Nat} →
    ExactCandidatePass source table tableEq eventOwner first firstExact leading remaining shape firstZero start
      indices budget → List (ResultIndex source.isolation)
  | _, _, .nil _ => []
  | _, _, .exhausted _ _ => []
  | _, _, .inspected index _ _ _ _ tail => index :: tail.visited

/-- The original candidate suffix not visited by the pass. -/
def ExactCandidatePass.unvisited {start : Nat} : {indices : List (ResultIndex source.isolation)} → {budget : Nat} →
    ExactCandidatePass source table tableEq eventOwner first firstExact leading remaining shape firstZero start
      indices budget → List (ResultIndex source.isolation)
  | _, _, .nil _ => []
  | _, _, .exhausted index rest => index :: rest
  | _, _, .inspected _ _ _ _ _ tail => tail.unvisited

/-- Visited candidates and the retained suffix recover the original enumeration. -/
theorem ExactCandidatePass.coverage {start : Nat} {indices : List (ResultIndex source.isolation)} {budget : Nat}
    (pass : ExactCandidatePass source table tableEq eventOwner first firstExact leading remaining shape firstZero start
      indices budget) : pass.visited ++ pass.unvisited = indices := by
  induction pass with
  | nil _ => rfl
  | exhausted _ _ => rfl
  | inspected index _ _ _ _ _ ih => exact congrArg (List.cons index) ih

/-- The number of visited original candidates does not exceed the request. -/
theorem ExactCandidatePass.visited_le {start : Nat} {indices : List (ResultIndex source.isolation)} {budget : Nat}
    (pass : ExactCandidatePass source table tableEq eventOwner first firstExact leading remaining shape firstZero start
      indices budget) : pass.visited.length ≤ budget := by
  induction pass with
  | nil budget => exact Nat.zero_le budget
  | exhausted _ _ => exact Nat.le_refl 0
  | inspected _ _ _ _ _ _ ih => exact Nat.succ_le_succ ih

/-- Read the first computed split without discarding the retained pass or its unresolved entries. -/
def ExactCandidatePass.firstSplit? {start : Nat} :
    {indices : List (ResultIndex source.isolation)} → {budget : Nat} →
    ExactCandidatePass source table tableEq eventOwner first firstExact leading remaining shape firstZero start
      indices budget →
    Option ((index : ResultIndex source.isolation) ×' (candidate : CandidateReading source index) ×'
      (_exact : RationalSidecar candidate.reading.channel) ×'
      CertifiedResidualSplit candidate (AlgebraicSynthetic.quotient first (leading :: remaining)))
  | _, _, .nil _ => none
  | _, _, .exhausted _ _ => none
  | _, _, .inspected index _ _ step _ tail =>
    match step.split? with
    | some ⟨candidate, exact, split⟩ => some ⟨index, candidate, exact, split⟩
    | none => tail.firstSplit?

/-- Inspect the original source's ordered indices with separate candidate and point requests. -/
def EventCandidateSource.inspectExactResidual (start budget : Nat) :
    ExactCandidatePass source table tableEq eventOwner first firstExact leading remaining shape firstZero start
      source.indices budget :=
  ExactCandidatePass.prepare source table tableEq eventOwner first firstExact leading remaining shape firstZero
    start source.indices budget

end ExactSelection

set_option genInjectivity false in
/-- A bounded pass over original candidate indices and their residual observations.

Each inspected entry keeps its original candidate and its actual geometric
observation. An uninspected suffix is retained when the request is exhausted;
an inconclusive observation does not certify a zero. -/
inductive ResidualCandidatePass {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (coefficients : List AlgebraicReading) :
    List (ResultIndex source.isolation) → Nat → Type 1 where
  /-- All original indices have been inspected. -/
  | nil (budget : Nat) : ResidualCandidatePass source coefficients [] budget
  /-- No request remains for the original nonempty suffix. -/
  | exhausted (first : ResultIndex source.isolation) (rest : List (ResultIndex source.isolation)) :
      ResidualCandidatePass source coefficients (first :: rest) 0
  /-- One original candidate, its actual residual reading and its finite observation. -/
  | inspected (index : ResultIndex source.isolation) (rest : List (ResultIndex source.isolation)) (budget : Nat)
      (candidate : CandidateReading source index) (candidate_eq : candidate = source.candidateReading index)
      (reading : Reading)
      (reading_eq : reading = CoherentSynthetic.evaluate candidate.reading (coefficients.map (fun value => value.1)))
      (observation : Geometric.Preparation.Observation reading.source reading.channel reading.agreement)
      (observation_eq : observation = Geometric.Preparation.inspectInitial reading.source reading.channel
        reading.agreement)
      (tail : ResidualCandidatePass source coefficients rest budget) :
      ResidualCandidatePass source coefficients (index :: rest) (budget + 1)

constructive_injectivity ResidualCandidatePass

/-- Inspect at most the requested number of the displayed original indices. -/
def ResidualCandidatePass.prepare {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (coefficients : List AlgebraicReading) :
    (indices : List (ResultIndex source.isolation)) → (budget : Nat) →
      ResidualCandidatePass source coefficients indices budget
  | [], budget => .nil budget
  | first :: rest, 0 => .exhausted first rest
  | first :: rest, budget + 1 =>
    let candidate := source.candidateReading first
    let reading := CoherentSynthetic.evaluate candidate.reading (coefficients.map (fun value => value.1))
    let observation := Geometric.Preparation.inspectInitial reading.source reading.channel reading.agreement
    .inspected first rest budget candidate rfl reading rfl observation rfl (prepare source coefficients rest budget)

/-- The exact number of original indices inspected by the retained pass. -/
def ResidualCandidatePass.spent {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {coefficients : List AlgebraicReading} :
    {indices : List (ResultIndex source.isolation)} → {budget : Nat} →
      ResidualCandidatePass source coefficients indices budget → Nat
  | _, _, .nil _ => 0
  | _, _, .exhausted _ _ => 0
  | _, _, .inspected _ _ _ _ _ _ _ _ _ tail => tail.spent + 1

/-- The original suffix not visited because its finite request was exhausted. -/
def ResidualCandidatePass.remaining {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {coefficients : List AlgebraicReading} :
    {indices : List (ResultIndex source.isolation)} → {budget : Nat} →
      ResidualCandidatePass source coefficients indices budget → List (ResultIndex source.isolation)
  | _, _, .nil _ => []
  | _, _, .exhausted first rest => first :: rest
  | _, _, .inspected _ _ _ _ _ _ _ _ _ tail => tail.remaining

/-- The count of inspected candidates whose actual finite ball was inconclusive. -/
def ResidualCandidatePass.inconclusive {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {coefficients : List AlgebraicReading} :
    {indices : List (ResultIndex source.isolation)} → {budget : Nat} →
      ResidualCandidatePass source coefficients indices budget → Nat
  | _, _, .nil _ => 0
  | _, _, .exhausted _ _ => 0
  | _, _, .inspected _ _ _ _ _ _ _ observation _ tail =>
    match observation.outcome with
    | .prepared .. => tail.inconclusive
    | .inconclusive _ => tail.inconclusive + 1

/-- The count of inspected candidates whose actual finite ball certified apartness. -/
def ResidualCandidatePass.prepared {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {coefficients : List AlgebraicReading} :
    {indices : List (ResultIndex source.isolation)} → {budget : Nat} →
      ResidualCandidatePass source coefficients indices budget → Nat
  | _, _, .nil _ => 0
  | _, _, .exhausted _ _ => 0
  | _, _, .inspected _ _ _ _ _ _ _ observation _ tail =>
    match observation.outcome with
    | .prepared .. => tail.prepared + 1
    | .inconclusive _ => tail.prepared

/-- Original indices visited by the actual finite pass, in order. -/
def ResidualCandidatePass.inspectedIndices {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {coefficients : List AlgebraicReading} :
    {indices : List (ResultIndex source.isolation)} → {budget : Nat} →
      ResidualCandidatePass source coefficients indices budget → List (ResultIndex source.isolation)
  | _, _, .nil _ => []
  | _, _, .exhausted _ _ => []
  | _, _, .inspected index _ _ _ _ _ _ _ _ tail => index :: tail.inspectedIndices

/-- The visited indices followed by the retained suffix recover the original ordered list. -/
theorem ResidualCandidatePass.coverage {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {coefficients : List AlgebraicReading}
    {indices : List (ResultIndex source.isolation)} {budget : Nat}
    (pass : ResidualCandidatePass source coefficients indices budget) :
    pass.inspectedIndices ++ pass.remaining = indices := by
  induction pass with
  | nil _ => rfl
  | exhausted _ _ => rfl
  | inspected index _ _ _ _ _ _ _ _ _ ih =>
    exact congrArg (List.cons index) ih

/-- The pass never inspects more original candidates than requested. -/
theorem ResidualCandidatePass.spent_le {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {coefficients : List AlgebraicReading}
    {indices : List (ResultIndex source.isolation)} {budget : Nat}
    (pass : ResidualCandidatePass source coefficients indices budget) : pass.spent ≤ budget := by
  induction pass with
  | nil budget => exact Nat.zero_le budget
  | exhausted _ _ => exact Nat.le_refl 0
  | inspected _ _ _ _ _ _ _ _ _ _ ih => exact Nat.add_le_add_right ih 1

/-- Every inspected candidate retains exactly one prepared or inconclusive observation. -/
theorem ResidualCandidatePass.outcomes {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {coefficients : List AlgebraicReading}
    {indices : List (ResultIndex source.isolation)} {budget : Nat}
    (pass : ResidualCandidatePass source coefficients indices budget) :
    pass.prepared + pass.inconclusive = pass.spent := by
  induction pass with
  | nil _ => rfl
  | exhausted _ _ => rfl
  | inspected _ _ _ _ _ _ _ observation _ _ ih =>
    cases observed : observation.outcome with
    | prepared _ _ _ =>
      simp only [prepared, inconclusive, spent, observed]
      omega0
    | inconclusive _ =>
      simp only [prepared, inconclusive, spent, observed]
      omega0

set_option genInjectivity false in
/-- The original source and residual caches with their bounded indexed observation pass. -/
structure ResidualCandidateBatch {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (coefficients : List AlgebraicReading) (budget : Nat) where
  /-- The same original event and candidate source. -/
  original : EventCandidateSource root view input
  /-- The source is the supplied original owner. -/
  original_eq : original = source
  /-- The same original algebraic residual coefficient caches. -/
  retained : List AlgebraicReading
  /-- The retained coefficients are exactly those supplied to the pass. -/
  retained_eq : retained = coefficients
  /-- The actual observations over the original ordered candidate enumeration. -/
  pass : ResidualCandidatePass original retained original.indices budget
  /-- The pass is computed from the retained caches and request. -/
  pass_eq : pass = ResidualCandidatePass.prepare original retained original.indices budget

constructive_injectivity ResidualCandidateBatch

/-- Inspect the original candidate enumeration while retaining both input caches. -/
def EventCandidateSource.inspectResidualCandidates {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (coefficients : List AlgebraicReading) (budget : Nat) :
    ResidualCandidateBatch source coefficients budget :=
  ⟨source, rfl, coefficients, rfl, ResidualCandidatePass.prepare source coefficients source.indices budget, rfl⟩

set_option genInjectivity false in
/-- An original candidate, its actual residual evaluation and one bounded inspection.

The original index belongs to the retained pencil isolation. The observation
concerns the supplied residual coefficients, not the unstripped characteristic. -/
structure ResidualCandidateInspection {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation)
    (coefficients : List AlgebraicReading) (budget : Nat) where
  /-- The candidate retains its original isolation index and algebraic owner. -/
  candidate : CandidateReading source index
  /-- This is the algebraic evaluation of the displayed residual at that candidate. -/
  evaluation : AlgebraicReading
  /-- The evaluation uses the retained candidate and the same coefficient list. -/
  evaluation_eq : evaluation = AlgebraicSynthetic.evaluate ⟨candidate.reading, candidate.owner⟩ coefficients
  /-- The original evaluation's finite zero/apartness inspection. -/
  scan : TranslatedScan [evaluation] budget
  /-- The scan was computed from that exact evaluation and request. -/
  scan_eq : scan = TranslatedScan.prepare [evaluation] budget

constructive_injectivity ResidualCandidateInspection

/-- Prepare one residual inspection using the actual original candidate reading. -/
def CandidateReading.inspectResidual {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (coefficients : List AlgebraicReading) (budget : Nat) :
    ResidualCandidateInspection source index coefficients budget :=
  let evaluation := AlgebraicSynthetic.evaluate ⟨candidate.reading, candidate.owner⟩ coefficients
  ⟨candidate, evaluation, rfl, TranslatedScan.prepare [evaluation] budget, rfl⟩

/-- Read a certified residual zero from the same retained finite inspection. -/
def ResidualCandidateInspection.zero {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {coefficients : List AlgebraicReading} {budget : Nat}
    (inspection : ResidualCandidateInspection source index coefficients budget)
    (positive : 0 < inspection.scan.count) :
    Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate inspection.candidate.reading (coefficients.map (fun value => value.1))).channel := by
  have identity := inspection.scan.zeroAt ⟨0, positive⟩
  change Equivalence.Zero.ZeroIdentity inspection.evaluation.1.channel at identity
  rw [inspection.evaluation_eq] at identity
  exact identity.transport (AlgebraicSynthetic.evaluate_readback
    ⟨inspection.candidate.reading, inspection.candidate.owner⟩ coefficients)

set_option genInjectivity false in
/-- A certified candidate zero and the actual quotient computed from that same residual. -/
structure ResidualCandidateSplit {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {coefficients : List AlgebraicReading} {budget : Nat}
    (inspection : ResidualCandidateInspection source index coefficients budget) where
  /-- The retained finite inspection produced its original zero certificate. -/
  positive : 0 < inspection.scan.count
  /-- The residual quotient reuses the original candidate and coefficient list. -/
  quotient : List AlgebraicReading
  /-- This is the output of the original quotient-only construction. -/
  quotient_eq : quotient = AlgebraicSynthetic.quotient
    ⟨inspection.candidate.reading, inspection.candidate.owner⟩ coefficients

constructive_injectivity ResidualCandidateSplit

/-- Select a zero-certified split from the retained inspection, if that inspection proved zero.

An exhausted, apart or unresolved inspection returns no split, while the
original inspection remains available to distinguish those outcomes. -/
def ResidualCandidateInspection.split? {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {coefficients : List AlgebraicReading} {budget : Nat}
    (inspection : ResidualCandidateInspection source index coefficients budget) :
    Option (ResidualCandidateSplit inspection) :=
  if positive : 0 < inspection.scan.count then
    some ⟨positive, AlgebraicSynthetic.quotient
      ⟨inspection.candidate.reading, inspection.candidate.owner⟩ coefficients, rfl⟩
  else none

/-- The selected quotient decreases the original displayed coefficient count by one. -/
theorem ResidualCandidateSplit.quotient_length {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {coefficients : List AlgebraicReading} {budget : Nat}
    {inspection : ResidualCandidateInspection source index coefficients budget}
    (split : ResidualCandidateSplit inspection) : split.quotient.length = coefficients.length - 1 := by
  rw [split.quotient_eq, AlgebraicSynthetic.quotient_length]

/-- The selected candidate is a zero of the original supplied residual readings. -/
def ResidualCandidateSplit.zero {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {coefficients : List AlgebraicReading} {budget : Nat}
    {inspection : ResidualCandidateInspection source index coefficients budget}
    (split : ResidualCandidateSplit inspection) :
    Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate inspection.candidate.reading (coefficients.map (fun value => value.1))).channel :=
  inspection.zero split.positive

/-- The selected candidate factors a nonempty residual through the retained quotient. -/
def ResidualCandidateSplit.factor {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {coefficients : List AlgebraicReading} {budget : Nat}
    {inspection : ResidualCandidateInspection source index coefficients budget}
    (split : ResidualCandidateSplit inspection) (leading : AlgebraicReading) (remaining : List AlgebraicReading)
    (shape : coefficients = leading :: remaining) (point : Reading) :
    Equivalence.NamedEquivalent
      (CoherentSynthetic.evaluate point (coefficients.map (fun value => value.1))).channel.name
      ((point.add inspection.candidate.reading.neg).mul
        (CoherentSynthetic.evaluate point (split.quotient.map (fun value => value.1)))).channel.name := by
  cases shape
  exact AlgebraicSynthetic.factor_of_zero ⟨inspection.candidate.reading, inspection.candidate.owner⟩
    leading remaining point split.quotient split.quotient_eq split.zero

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
