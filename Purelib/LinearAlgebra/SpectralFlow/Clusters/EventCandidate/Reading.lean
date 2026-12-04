module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Fibre
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Tensor.Bounds
public import Purelib.Polynomial.Approximation.Gaussian.Residual.Monomial
public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Riemann.RootContinuation.CoherentRoot.Accelerated
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity

/-! Original candidate-root readings and their algebraic provenance. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece FactorRootCaches)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
  (CoefficientCache FactorRoots FactorRoot ResultIndex RootIndex)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.RootIsolation
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian

/-- Read a retained factor root and its algebraic owner using one shared numerical construction.

Linear roots use their exact original point. Higher factors retain the original
root channel and compare it to a dyadic track on the same initial box, using
the original elimination certificate and total original fallback.
-/
def candidateFactorData {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (original : FactorRoot boxed) : (reading : Reading) ×' Algebraic.Sidecar reading.channel := by
  cases original with
  | linear root _ _ =>
    exact ⟨Reading.exact root.point, Algebraic.Sidecar.ofRational (RationalSidecar.exact root.point)⟩
  | higher boxes degree observed index =>
    let retained := FactorRootCaches.higherRoot roots boxes degree observed index
    let nonlinear : FTA.Squarefree.Input boxed.entry.part.polynomial := ⟨boxed.entry.factor.squarefree, degree⟩
    let elimination := boxes.elimination boxed.entry.factor.degreePositive
    let faster := Track.Accelerated.fromDyadic elimination (boxes.isolation.trackAt index)
    let numerical := Purelib.Riemann.RootContinuation.CoherentRoot.certifiedName faster retained.degreePositive
    let comparison := retained.equivalent_initial nonlinear numerical rfl
    let reading : Reading := ⟨retained.value, numerical.geometric, comparison.trans numerical.geometric_agrees⟩
    let owner := (Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated numerical nonlinear.toPositive)).transport
      comparison
    exact ⟨reading, owner⟩

/-- The prepared factor reading retains the original cached root name. -/
theorem candidateFactorData_name {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (original : FactorRoot boxed) : (candidateFactorData roots original).1.channel.name =
      FactorRootCaches.name roots original := by
  cases original with
  | linear root degree observed =>
    rw [FactorRootCaches.name_linear]
    rfl
  | higher boxes degree observed index =>
    rw [FactorRootCaches.name_higher]
    rfl

/-- The factor owner and reading consume the same numerical sample program. -/
theorem candidateFactorData_sample {boxed : FTA.Multiplicity.Basic.BoxFactor} (roots : FactorRoots boxed)
    (original : FactorRoot boxed) (index : Nat) :
    (candidateFactorData roots original).2.residual.source.sample index =
      (candidateFactorData roots original).1.source.sample index := by
  cases original with
  | linear root degree observed =>
    let reading : RationalSidecar (Reading.exact root.point).channel :=
      RationalSidecar.exact root.point
    exact congrArg (fun source : Geometric.GeometricApproximation => source.sample index)
      (Residual.transport_source (Residual.exact root.point) reading.equivalent)
  | higher boxes degree observed rootIndex =>
    dsimp only [candidateFactorData]
    rw [Algebraic.Sidecar.transport_sample, Algebraic.Sidecar.ofRoot_sample]
    exact PolynomialRoot.Sidecar.ofIsolated_residual_sample _ _ index

set_option genInjectivity false in
/-- A numerical and algebraic reading indexed by the original candidate isolation. -/
structure CandidateReading {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation) where
  /-- The original exact or tracked numerical reading. -/
  reading : Reading
  /-- The algebraic owner is attached to that actual reading. -/
  owner : Algebraic.Sidecar reading.channel
  /-- The owner's residual and the original candidate reading use the same samples. -/
  sample_eq : ∀ sample, owner.residual.source.sample sample = reading.source.sample sample
  /-- The same original isolation index determines the root name. -/
  name_eq : reading.channel.name = source.rootName index

constructive_injectivity CandidateReading

/-- Build a candidate reading and algebraic owner from one original isolation index. -/
def EventCandidateSource.candidateReading {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation) :
    CandidateReading source index := by
  cases observed : source.isolation with
  | zero _ => rw [observed] at index; exact nomatch index
  | constant _ _ => rw [observed] at index; exact nomatch index
  | positive preprocessing factors nonempty pairwise =>
    let branch : CandidatePositiveBranch source := ⟨preprocessing, factors, nonempty, pairwise, observed⟩
    let original : RootIndex factors := Eq.mp (congrArg ResultIndex observed) index
    let roots := source.isolationInventory.positiveRoots preprocessing factors nonempty pairwise observed
    let prepared := candidateFactorData (roots.get original.factor) original.factorRoot
    let reading := prepared.1
    let owner := prepared.2
    have transport : ∀ (result : FTA.Multiplicity.Basic.BoxResult source.pencil.polynomial)
        (same : result = .positive preprocessing factors nonempty pairwise) (index : ResultIndex result),
        same.symm ▸ (Eq.mp (congrArg ResultIndex same) index) = index := by
      intro result same index
      cases same
      rfl
    have sameIndex : observed.symm ▸ original = index := transport source.isolation observed index
    have sameName := source.rootName_positive branch original
    rw [sameIndex] at sameName
    have nameEq : reading.channel.name = source.rootName index :=
      (candidateFactorData_name (roots.get original.factor) original.factorRoot).trans sameName.symm
    exact ⟨reading, owner, candidateFactorData_sample _ _, nameEq⟩

set_option genInjectivity false in
/-- The actual characteristic evaluation of one original indexed candidate.

The original candidate, bivariate pencil bounds and characteristic residual are
retained together. Resolution remains a separate operation. -/
structure CandidateEventEvaluation {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) where
  /-- The original candidate reading and its algebraic owner. -/
  candidate : CandidateReading source index
  /-- The original event root's algebraic owner. -/
  eventOwner : Algebraic.Sidecar root.value
  /-- The event owner is attached to the same original root and factor input. -/
  eventOwner_eq : eventOwner = Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated root input)
  /-- The numerical event owner retains its original-channel comparison and actual cache. -/
  numericalOwner : Algebraic.Sidecar root.value
  /-- The numerical owner uses the same event polynomial as the retained root. -/
  numericalPolynomial : numericalOwner.polynomial = q
  /-- The fixed-carrier pencil and its original two-source disk bounds. -/
  bounds : BivariatePencilBounds source.companion
    (Dense.Companion.ofPositive candidate.owner.polynomial candidate.owner.residual.degreePositive)
    view.table (Eq.mp (congrArg (fun p => Residual p root.value) numericalPolynomial)
      numericalOwner.residual).source.centerBound candidate.owner.residual.source.centerBound
  /-- The actual characteristic reading has the retained pencil as an annihilator. -/
  evaluation : Residual bounds.pencil.polynomial
    (characteristicReadingAt view root.value
      (Eq.mp (congrArg (fun p => Residual p root.value) numericalPolynomial) numericalOwner.residual).source
      (Eq.mp (congrArg (fun p => Residual p root.value) numericalPolynomial) numericalOwner.residual).equivalent
      table tableEq candidate.reading).channel

constructive_injectivity CandidateEventEvaluation

/-- Compute the characteristic evaluation from the same retained candidate reading. -/
def CandidateReading.prepareEvaluationWith {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (numericalOwner : Algebraic.Sidecar root.value)
    (numericalPolynomial : numericalOwner.polynomial = q) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) :
    CandidateEventEvaluation source index table tableEq :=
  let eventOwner := Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated root input)
  let eventResidual : Residual q root.value :=
    Eq.mp (congrArg (fun p => Residual p root.value) numericalPolynomial) numericalOwner.residual
  let second := Dense.Companion.ofPositive candidate.owner.polynomial candidate.owner.residual.degreePositive
  let bounds := BivariatePencilBounds.prepare source.companion second view.table
    eventResidual.source.centerBound candidate.owner.residual.source.centerBound
    eventResidual.source.centerBound_nonneg candidate.owner.residual.source.centerBound_nonneg
  let reading := characteristicReadingAt view root.value eventResidual.source eventResidual.equivalent table tableEq
    candidate.reading
  let evaluation := bounds.residualFromSamples eventResidual candidate.owner.residual reading le_rfl le_rfl
    (fun index => by
      dsimp only [reading]
      rw [characteristicReadingAt_sample, candidate.sample_eq])
  ⟨candidate, eventOwner, rfl, numericalOwner, numericalPolynomial, bounds, evaluation⟩

/-- Prepare an evaluation using the original event root's residual program. -/
def CandidateReading.prepareEvaluation {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) : CandidateEventEvaluation source index table tableEq :=
  let owner := Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated root input)
  have polynomial : owner.polynomial = q := by
    exact (Algebraic.Sidecar.ofRoot_polynomial _).trans
      (PolynomialRoot.Sidecar.ofIsolated_residual_polynomial root input)
  candidate.prepareEvaluationWith owner polynomial table tableEq

/-- Evaluation preparation retains the very same supplied candidate reading. -/
theorem CandidateReading.prepareEvaluation_candidate {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    (candidate : CandidateReading source index) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) :
    (candidate.prepareEvaluation table tableEq).candidate = candidate := by
  unfold CandidateReading.prepareEvaluation CandidateReading.prepareEvaluationWith
  rfl

/-- Transport a supplied fibre zero to the same located original candidate reading. -/
def CandidateFibreLocation.candidateZero {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {positive : 0 < n} {table : CoefficientTable}
    {tableEq : table = progressiveTail view root.value} {spectral : Reading}
    {zero : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.residualCertificate.source
        root.residualCertificate.equivalent table tableEq spectral).channel.name
      (Name.Coherent.CoherentNamed.Coherence.exact 0).name}
    (located : CandidateFibreLocation source positive table tableEq spectral zero)
    (candidate : CandidateReading source located.location.resultIndex) :
    Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        candidate.reading).channel.name (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
  have same : Equivalence.NamedEquivalent spectral.channel.name candidate.reading.channel.name := by
    rw [candidate.name_eq]
    exact located.readback
  have original : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        spectral).channel.name (Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
    rw [← characteristicReadingAt_channel_source view root.value root.residualCertificate.source root.geometric
      root.residualCertificate.equivalent root.geometric_agrees table tableEq spectral]
    exact zero
  exact (characteristicFibre_respects root view table tableEq spectral candidate.reading same).symm.trans original

/-- Read an original candidate once and prepare its characteristic evaluation. -/
def EventCandidateSource.prepareCandidateEvaluation {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) :
    CandidateEventEvaluation source index table tableEq :=
  (source.candidateReading index).prepareEvaluation table tableEq

/-- Resolve the retained residual through its original observation and checked coefficient cases. -/
def CandidateEventEvaluation.resolve {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (prepared : CandidateEventEvaluation source index table tableEq) :=
  Residual.Origin.resolveMonomial prepared.evaluation

set_option genInjectivity false in
/-- A request for at most one finite inspection of an original candidate evaluation.

Zero budget retains the evaluation without inspecting it. A positive budget
consumes one inspection, including its original coefficient tests; an
inconclusive coefficient outcome does not invoke complete localization.
The budget counts inspections, not individual arithmetic operations. -/
inductive CandidateAttempt {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq) : Nat → Type 1 where
  /-- No inspection was requested. -/
  | exhausted : CandidateAttempt evaluation 0
  /-- The same residual was inspected once, retaining its actual finite outcome. -/
  | inspected (remaining : Nat)
      (observation : Residual.Origin.MonomialInspection evaluation.evaluation)
      (observation_eq : observation =
        Residual.Origin.inspectMonomialResidual evaluation.evaluation) :
      CandidateAttempt evaluation (remaining + 1)

constructive_injectivity CandidateAttempt

/-- The number of inspection passes consumed by this request. -/
def CandidateAttempt.spent {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    {evaluation : CandidateEventEvaluation source index table tableEq} {budget : Nat}
    (attempt : CandidateAttempt evaluation budget) : Nat :=
  match attempt with
  | .exhausted => 0
  | .inspected _ _ _ => 1

/-- A finite inspection never spends more passes than its request. -/
theorem CandidateAttempt.spent_le {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    {evaluation : CandidateEventEvaluation source index table tableEq} {budget : Nat}
    (attempt : CandidateAttempt evaluation budget) : attempt.spent ≤ budget := by
  cases attempt with
  | exhausted => exact Nat.le_refl 0
  | inspected remaining _ _ => exact Nat.succ_le_succ (Nat.zero_le remaining)

/-- Perform the requested finite candidate inspection without complete localization. -/
def CandidateEventEvaluation.attempt {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq) (budget : Nat) :
    CandidateAttempt evaluation budget :=
  match budget with
  | 0 => .exhausted
  | remaining + 1 => .inspected remaining
      (Residual.Origin.inspectMonomialResidual evaluation.evaluation) rfl

set_option genInjectivity false in
/-- An original candidate index, cached evaluation and its requested finite attempt. -/
structure CandidateInspection {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) (budget : Nat) where
  /-- The original candidate evaluation is retained for both inspection and later refinement. -/
  evaluation : CandidateEventEvaluation source index table tableEq
  /-- The actual finite attempt consumes the retained evaluation. -/
  attempt : CandidateAttempt evaluation budget
  /-- The retained attempt was computed for the original request. -/
  attempt_eq : attempt = evaluation.attempt budget

constructive_injectivity CandidateInspection

/-- A coefficient retry retains the original inspection and the observations made from its cached initial state. -/
abbrev CandidateCoefficientRetry {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq) (budget : Nat) :=
  (inspection : Residual.Origin.Inspection evaluation.evaluation) ×
    Residual.Origin.ObservationRetry evaluation.evaluation _ inspection.initial budget

/-- Retry an inconclusive coefficient observation from this candidate's retained inspection.

The optional result is absent when the prior request did not inspect a
coefficient case or that case already decided. It does not recompute the
candidate evaluation, coefficient caches or initial observation. -/
def CandidateInspection.retry {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value} {priorBudget : Nat}
    (candidate : CandidateInspection source index table tableEq priorBudget) (budget : Nat) :
    Option (CandidateCoefficientRetry candidate.evaluation budget) :=
  match candidate.attempt with
  | .exhausted => none
  | .inspected _ observation _ =>
    match observation with
    | .geometric .. => none
    | .monomial .. => none
    | .coefficient _ _ _ inspection _ =>
      match inspection.outcome with
      | .zero .. => none
      | .prepared .. => none
      | .inconclusive .. => some ⟨inspection, inspection.retry budget⟩

/-- Construct a checked dyadic event owner compared to the original root.

The original elimination and fallback track are reused. The returned sidecar
retains the new numerical root and the same-initial comparison on the original
channel; rejected proposals retain the total original refinement fallback.
-/
def EventCandidateSource.acceleratedEventOwner {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (_source : EventCandidateSource root view input) (nonlinear : FTA.Squarefree.Input q) {degree : Nat}
    (elimination : Polynomial.Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate q degree) :
    {owner : Algebraic.Sidecar root.value // owner.polynomial = q} := by
  let faster := Track.Accelerated.fromDyadic elimination track
  let numerical := Purelib.Riemann.RootContinuation.CoherentRoot.certifiedName faster root.degreePositive
  let comparison := root.equivalent_initial nonlinear numerical rfl
  let owner := (Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated numerical nonlinear.toPositive)).transport
    comparison
  have same : owner.polynomial = q := by
    change (Algebraic.Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated numerical nonlinear.toPositive)).polynomial = q
    rw [Algebraic.Sidecar.ofRoot_polynomial]
    exact PolynomialRoot.Sidecar.ofIsolated_residual_polynomial numerical nonlinear.toPositive
  exact ⟨owner, same⟩

/-- Inspect a candidate using the supplied compared numerical event owner.

The original event root and candidate index remain attached to the result. The
numerical owner's same residual supplies both the sample program and its bound.
-/
def EventCandidateSource.inspectCandidateWith {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation)
    (numericalOwner : Algebraic.Sidecar root.value) (numericalPolynomial : numericalOwner.polynomial = q)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) (budget : Nat) :
    CandidateInspection source index table tableEq budget :=
  let evaluation := (source.candidateReading index).prepareEvaluationWith numericalOwner numericalPolynomial
    table tableEq
  ⟨evaluation, evaluation.attempt budget, rfl⟩

/-- Prepare one original candidate and inspect its retained evaluation at the requested budget. -/
def EventCandidateSource.inspectCandidate {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) (budget : Nat) :
    CandidateInspection source index table tableEq budget :=
  let evaluation := source.prepareCandidateEvaluation index table tableEq
  ⟨evaluation, evaluation.attempt budget, rfl⟩

/-- An original candidate index paired with its own requested finite inspection. -/
abbrev IndexedCandidateInspection {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (budget : Nat) :=
  (index : ResultIndex source.isolation) × CandidateInspection source index table tableEq budget

/-- Inspect every original candidate in its retained order without filtering unresolved entries. -/
def EventCandidateSource.inspectCandidates {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (budget : Nat) :
    List (IndexedCandidateInspection source table tableEq budget) :=
  source.indices.map fun index => ⟨index, source.inspectCandidate index table tableEq budget⟩

/-- Every original isolation index appears in the finite inspection inventory. -/
theorem EventCandidateSource.inspectCandidates_covers {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (budget : Nat) (index : ResultIndex source.isolation) :
    ∃ entry ∈ source.inspectCandidates table tableEq budget, entry.1 = index := by
  refine ⟨⟨index, source.inspectCandidate index table tableEq budget⟩, ?_, rfl⟩
  exact Purelib.Data.List.Map.mem_map.mpr ⟨index, source.mem_indices index, rfl⟩

/-- Reading finite-attempt indices recovers the entire original ordered enumeration. -/
theorem EventCandidateSource.inspectCandidates_indices {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (budget : Nat) :
    (source.inspectCandidates table tableEq budget).map Sigma.fst = source.indices := by
  unfold EventCandidateSource.inspectCandidates
  rw [Purelib.Data.List.Map.map_map]
  exact Purelib.Data.List.Map.map_id _

set_option genInjectivity false in
/-- One original candidate index with its retained characteristic evaluation and resolution.

The resolution consumes that exact evaluation. Its decision supplies either
an original-channel zero identity or an apartness preparation. -/
structure CandidateClassification {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) where
  /-- The characteristic evaluation retains the original candidate and its computed pencil. -/
  evaluation : CandidateEventEvaluation source index table tableEq
  /-- The computed resolution retains the same actual characteristic residual. -/
  resolution : Residual.Origin.MonomialResolution evaluation.evaluation
  /-- The resolution is computed from the retained evaluation. -/
  resolution_eq : resolution = evaluation.resolve

constructive_injectivity CandidateClassification

/-- Complete an already inspected candidate using its retained finite observation.

An exhausted attempt has no observation to complete. An inspected attempt
reuses the same evaluation and coefficient inspection; an inconclusive
coefficient case may invoke the existing complete localization procedure.
-/
def CandidateInspection.complete {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value} {budget : Nat}
    (candidate : CandidateInspection source index table tableEq budget) :
    Option (Residual.Origin.MonomialResolution candidate.evaluation.evaluation) :=
  match candidate.attempt with
  | .exhausted => none
  | .inspected _ observation _ => some observation.complete

/-- An exhausted candidate attempt has no retained observation to complete. -/
theorem CandidateInspection.complete_zero {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (candidate : CandidateInspection source index table tableEq 0) : candidate.complete = none := by
  unfold CandidateInspection.complete
  cases candidate.attempt
  rfl

/-- Completing an inspected attempt consumes that same retained observation. -/
theorem CandidateInspection.complete_inspected {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value} {remaining : Nat}
    (candidate : CandidateInspection source index table tableEq (remaining + 1))
    (observation : Residual.Origin.MonomialInspection candidate.evaluation.evaluation)
    (observationEq : observation = Residual.Origin.inspectMonomialResidual candidate.evaluation.evaluation)
    (same : candidate.attempt = .inspected remaining observation observationEq) :
    candidate.complete = some observation.complete := by
  unfold CandidateInspection.complete
  rw [same]

/-- Compute one original-index classification using its retained candidate evaluation exactly once. -/
def EventCandidateSource.classifyCandidate {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (index : ResultIndex source.isolation)
    (table : CoefficientTable) (tableEq : table = progressiveTail view root.value) :
    CandidateClassification source index table tableEq :=
  let evaluation := source.prepareCandidateEvaluation index table tableEq
  ⟨evaluation, evaluation.resolve, rfl⟩

/-- An original candidate index paired with its own retained classification. -/
abbrev IndexedCandidateClassification {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) :=
  (index : ResultIndex source.isolation) × CandidateClassification source index table tableEq

/-- Classify the ordered original candidate isolation indices without filtering either decision.

Each entry runs the complete retained resolver. This list does not supply a
bounded inconclusive outcome, fibre multiplicities or converse fibre coverage. -/
def EventCandidateSource.classifyCandidates {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) : List (IndexedCandidateClassification source table tableEq) :=
  source.indices.map fun index => ⟨index, source.classifyCandidate index table tableEq⟩

/-- Every original candidate isolation index occurs in the computed classification list. -/
theorem EventCandidateSource.classifyCandidates_covers {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (index : ResultIndex source.isolation) :
    ∃ entry ∈ source.classifyCandidates table tableEq, entry.1 = index := by
  refine ⟨⟨index, source.classifyCandidate index table tableEq⟩, ?_, rfl⟩
  exact Purelib.Data.List.Map.mem_map.mpr ⟨index, source.mem_indices index, rfl⟩

/-- Reading classification indices recovers the same ordered original candidate enumeration. -/
theorem EventCandidateSource.classifyCandidates_indices {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    (source : EventCandidateSource root view input) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) :
    (source.classifyCandidates table tableEq).map Sigma.fst = source.indices := by
  unfold EventCandidateSource.classifyCandidates
  rw [Purelib.Data.List.Map.map_map]
  exact Purelib.Data.List.Map.map_id _

end Purelib.LinearAlgebra.SpectralFlow.Clusters
