module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation
public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.Synthetic
import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate
import Purelib.Approximation.Gaussian.Division.Obstruction.Zero
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Replicate
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.List.Append

/-! Bounded first-apart inspection of translated coefficient readings. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache ResultIndex)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Division.Obstruction.Zero

/-- Reflect zeros at distinct exact coordinates to the retained candidate's translated coefficients.

The nodes are original finite Gaussian inputs. The resulting positions refer to
the reversed retained coefficient readings used by synthetic division. -/
def CandidateEventEvaluation.reflectedTranslatedZeros {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq)
    (nodes : List Purelib.Data.Gaussian.Basic.Canonical)
    (length : nodes.length = (evaluation.translated.map (fun coefficient => coefficient.1)).reverse.length)
    (distinct : nodes.Nodup)
    (zeros : (position : Fin nodes.length) → Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (evaluation.candidate.reading.add (Reading.exact (nodes.get position)))).channel)
    (position : Fin (evaluation.translated.map (fun coefficient => coefficient.1)).reverse.length) :
    Equivalence.Zero.ZeroIdentity
      (((evaluation.translated.map (fun coefficient : AlgebraicReading => coefficient.1)).reverse).get
        position).channel :=
  CoherentSynthetic.translatedCoefficientZeros nodes evaluation.translated length distinct
    (fun position => (zeros position).transport (evaluation.translated_readback _).symm) position

/-- Compare the candidate's original translated coefficients with a finite descending polynomial.

The original characteristic readings at the supplied distinct exact nodes
are compared with the displayed other polynomial. The returned position is
an index of the candidate's original reversed coefficient table. -/
def CandidateEventEvaluation.comparedTranslatedCoefficients {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq)
    (nodes : List Purelib.Data.Gaussian.Basic.Canonical) (other : List Reading)
    (length : (evaluation.translated.map (fun coefficient => coefficient.1)).reverse.length = other.length)
    (nodeLength : nodes.length = (evaluation.translated.map (fun coefficient => coefficient.1)).reverse.length)
    (distinct : nodes.Nodup)
    (equal : (position : Fin nodes.length) → Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (evaluation.candidate.reading.add (Reading.exact (nodes.get position)))).channel.name
      (CoherentSynthetic.evaluate (Reading.exact (nodes.get position)) other).channel.name)
    (position : Fin (evaluation.translated.map (fun coefficient => coefficient.1)).reverse.length) :
    Equivalence.NamedEquivalent
      (((evaluation.translated.map (fun coefficient : AlgebraicReading => coefficient.1)).reverse).get
        position).channel.name (other.get ⟨position.val, length ▸ position.isLt⟩).channel.name := by
  apply CoherentSynthetic.coefficientsEqualFromNodes nodes _ other length nodeLength distinct ?_ position
  intro node
  exact (CoherentSynthetic.translatedReadback _ evaluation.translated).trans
    ((evaluation.translated_readback _).trans (equal node))

/-- Read the decision already established by a finite monomial inspection.

An inconclusive coefficient observation stays inconclusive; this does not call
the separate complete localization procedure. -/
def finiteCoefficientDecision {polynomial : CoefficientPolynomial}
    {channel : Name.Coherent.CoherentNamed} {residual : Residual polynomial channel}
    (inspection : Residual.Origin.MonomialInspection residual) : Option (Division.Prepared.Decision channel) :=
  match inspection with
  | .geometric _ _ result _ => some (.prepared result)
  | .monomial _ _ _ _ identity _ => some (.excluded identity)
  | .coefficient _ _ _ observation _ =>
    match observation.outcome with
    | .zero _ _ _ _ identity _ => some (.excluded identity)
    | .prepared _ result _ => some (.prepared result)
    | .inconclusive _ _ => none

set_option genInjectivity false in
/-- Apartness of a scanned coefficient, retaining a retry when it supplied the certificate. -/
inductive TranslatedApartEvidence (first : AlgebraicReading) :
    Residual.Origin.MonomialInspection first.2.residual → Type 1 where
  /-- A separately constructed certificate retains the original observation. -/
  | independent (observation : Residual.Origin.MonomialInspection first.2.residual)
      (prepared : Division.Prepared first.1.channel) : TranslatedApartEvidence first observation
  /-- A bounded retry retains the actual inspection, observations and successful result. -/
  | retried (initial : Residual.Origin.Initial first.2.residual)
      (preparation : Residual.Origin.Preparation first.2.residual)
      (attempt : Residual.Origin.MonomialOutcome first.2.residual preparation.origin)
      (inspection : Residual.Origin.Inspection first.2.residual)
      (inspection_eq : inspection = ⟨preparation, initial, preparation.inspect initial⟩)
      (budget : Nat) (retry : Residual.Origin.ObservationRetry first.2.residual _ inspection.initial budget)
      (retry_eq : retry = inspection.retry budget)
      (prepared : Division.Prepared first.1.channel) (result_eq : retry.prepared? = some prepared) :
      TranslatedApartEvidence first (.coefficient initial preparation attempt inspection inspection_eq)

constructive_injectivity TranslatedApartEvidence

/-- Read the certificate retained by independent or retry-based apartness evidence. -/
def TranslatedApartEvidence.prepared {first : AlgebraicReading}
    {observation : Residual.Origin.MonomialInspection first.2.residual}
    (evidence : TranslatedApartEvidence first observation) : Division.Prepared first.1.channel :=
  match evidence with
  | .independent _ prepared => prepared
  | .retried _ _ _ _ _ _ _ _ prepared _ => prepared

set_option genInjectivity false in
/-- A bounded scan retaining every original observation and the uninspected suffix.

Each inspected zero consumes one pass. The first apart coefficient stops the
scan; an inconclusive observation or an exhausted request retains its suffix. -/
inductive TranslatedScan : List AlgebraicReading → Nat → Type 1 where
  /-- The finite coefficient list is exhausted. -/
  | nil (budget : Nat) : TranslatedScan [] budget
  /-- No inspection budget remains for the original nonempty suffix. -/
  | exhausted (first : AlgebraicReading) (rest : List AlgebraicReading) : TranslatedScan (first :: rest) 0
  /-- A finite observation could not decide the first original coefficient. -/
  | unresolved (first : AlgebraicReading) (rest : List AlgebraicReading) (budget : Nat)
      (observation : Residual.Origin.MonomialInspection first.2.residual)
      (observed : observation = Residual.Origin.inspectMonomialResidual first.2.residual)
      (undecided : finiteCoefficientDecision observation = none) : TranslatedScan (first :: rest) (budget + 1)
  /-- A finite observation certifies the first original coefficient apart from zero. -/
  | apart (first : AlgebraicReading) (rest : List AlgebraicReading) (budget : Nat)
      (observation : Residual.Origin.MonomialInspection first.2.residual)
      (observed : observation = Residual.Origin.inspectMonomialResidual first.2.residual)
      (prepared : Division.Prepared first.1.channel)
      (decided : finiteCoefficientDecision observation = some (.prepared prepared)) :
      TranslatedScan (first :: rest) (budget + 1)
  /-- An independently prepared apartness certificate resolves a retained inconclusive observation. -/
  | reusedApart (first : AlgebraicReading) (rest : List AlgebraicReading) (budget : Nat)
      (observation : Residual.Origin.MonomialInspection first.2.residual)
      (observed : observation = Residual.Origin.inspectMonomialResidual first.2.residual)
      (undecided : finiteCoefficientDecision observation = none)
      (evidence : TranslatedApartEvidence first observation) : TranslatedScan (first :: rest) (budget + 1)
  /-- A finite observation certifies zero and the scan continues on the retained tail. -/
  | zero (first : AlgebraicReading) (rest : List AlgebraicReading) (budget : Nat)
      (observation : Residual.Origin.MonomialInspection first.2.residual)
      (observed : observation = Residual.Origin.inspectMonomialResidual first.2.residual)
      (identity : Equivalence.Zero.ZeroIdentity first.1.channel)
      (decided : finiteCoefficientDecision observation = some (.excluded identity))
      (tail : TranslatedScan rest budget) : TranslatedScan (first :: rest) (budget + 1)
  /-- An independent zero identity resolves an inconclusive retained observation. -/
  | reusedZero (first : AlgebraicReading) (rest : List AlgebraicReading) (budget : Nat)
      (observation : Residual.Origin.MonomialInspection first.2.residual)
      (observed : observation = Residual.Origin.inspectMonomialResidual first.2.residual)
      (undecided : finiteCoefficientDecision observation = none)
      (identity : Equivalence.Zero.ZeroIdentity first.1.channel)
      (tail : TranslatedScan rest budget) : TranslatedScan (first :: rest) (budget + 1)

constructive_injectivity TranslatedScan

/-- Inspect at most the requested number of original coefficient occurrences. -/
def TranslatedScan.prepare : (coefficients : List AlgebraicReading) → (budget : Nat) →
    TranslatedScan coefficients budget
  | [], budget => .nil budget
  | first :: rest, 0 => .exhausted first rest
  | first :: rest, budget + 1 =>
    let observation := Residual.Origin.inspectMonomialResidual first.2.residual
    match decided : finiteCoefficientDecision observation with
    | none => .unresolved first rest budget observation rfl decided
    | some (.prepared result) => .apart first rest budget observation rfl result decided
    | some (.excluded identity) => .zero first rest budget observation rfl identity decided (prepare rest budget)

/-- Continue an inconclusive first inspection using an independently certified zero.

The original observation is retained, and only its original tail is inspected.
The returned budget counts that observation and the new tail request; the work
that produced the independent zero certificate is accounted for separately. -/
def TranslatedScan.resumeUnresolved {first : AlgebraicReading} {rest : List AlgebraicReading}
    {priorBudget : Nat} (scan : TranslatedScan (first :: rest) (priorBudget + 1))
    (identity : Equivalence.Zero.ZeroIdentity first.1.channel) (tailBudget : Nat) :
    Option (TranslatedScan (first :: rest) (tailBudget + 1)) :=
  match scan with
  | .unresolved _ _ _ observation observed undecided =>
    some (.reusedZero first rest tailBudget observation observed undecided identity (prepare rest tailBudget))
  | _ => none

/-- Resolve an inconclusive scan position with an independently prepared apartness certificate.

The original observation and zero-prefix are retained. Retry-based evidence
keeps its separately budgeted observations and prepared result. -/
def TranslatedScan.resumeApart : {coefficients : List AlgebraicReading} → {budget : Nat} →
    (scan : TranslatedScan coefficients budget) →
    ((first : AlgebraicReading) → (observation : Residual.Origin.MonomialInspection first.2.residual) →
      Option (TranslatedApartEvidence first observation)) →
    TranslatedScan coefficients budget
  | _, _, .unresolved first rest budget observation observed undecided, prepare =>
    match prepare first observation with
    | none => .unresolved first rest budget observation observed undecided
    | some certificate => .reusedApart first rest budget observation observed undecided certificate
  | _, _, .zero first rest budget observation observed identity decided tail, prepare =>
    .zero first rest budget observation observed identity decided (tail.resumeApart prepare)
  | _, _, .reusedZero first rest budget observation observed undecided identity tail, prepare =>
    .reusedZero first rest budget observation observed undecided identity (tail.resumeApart prepare)
  | _, _, scan, _ => scan

/-- The number of retained leading zero certificates. -/
def TranslatedScan.count : {coefficients : List AlgebraicReading} → {budget : Nat} →
    TranslatedScan coefficients budget → Nat
  | _, _, .zero _ _ _ _ _ _ _ tail => tail.count + 1
  | _, _, .reusedZero _ _ _ _ _ _ _ tail => tail.count + 1
  | _, _, _ => 0

/-- Number of coefficient inspections performed by the scan. -/
def TranslatedScan.spent : {coefficients : List AlgebraicReading} → {budget : Nat} →
    TranslatedScan coefficients budget → Nat
  | _, _, .nil _ => 0
  | _, _, .exhausted _ _ => 0
  | _, _, .unresolved .. => 1
  | _, _, .apart .. => 1
  | _, _, .reusedApart .. => 1
  | _, _, .zero _ _ _ _ _ _ _ tail => tail.spent + 1
  | _, _, .reusedZero _ _ _ _ _ _ _ tail => tail.spent + 1

/-- The actual number of inspections does not exceed the requested budget. -/
theorem TranslatedScan.spent_le : {coefficients : List AlgebraicReading} → {budget : Nat} →
    (scan : TranslatedScan coefficients budget) → scan.spent ≤ budget
  | _, _, .nil _ => Nat.zero_le _
  | _, _, .exhausted _ _ => Nat.le_refl 0
  | _, _, .unresolved _ _ budget _ _ _ => Nat.succ_le_succ (Nat.zero_le budget)
  | _, _, .apart _ _ budget _ _ _ _ => Nat.succ_le_succ (Nat.zero_le budget)
  | _, _, .reusedApart _ _ budget _ _ _ _ => Nat.succ_le_succ (Nat.zero_le budget)
  | _, _, .zero _ _ _ _ _ _ _ tail => Nat.succ_le_succ tail.spent_le
  | _, _, .reusedZero _ _ _ _ _ _ _ tail => Nat.succ_le_succ tail.spent_le

/-- The certified zero prefix cannot exceed the original coefficient list. -/
theorem TranslatedScan.count_le : {coefficients : List AlgebraicReading} → {budget : Nat} →
    (scan : TranslatedScan coefficients budget) → scan.count ≤ coefficients.length
  | _, _, .nil _ => Nat.le_refl 0
  | _, _, .exhausted _ _ => Nat.zero_le _
  | _, _, .unresolved .. => Nat.zero_le _
  | _, _, .apart .. => Nat.zero_le _
  | _, _, .reusedApart .. => Nat.zero_le _
  | _, _, .zero _ _ _ _ _ _ _ tail => Nat.succ_le_succ tail.count_le
  | _, _, .reusedZero _ _ _ _ _ _ _ tail => Nat.succ_le_succ tail.count_le

/-- Every position in the retained leading prefix has its original zero identity. -/
def TranslatedScan.zeroAt : {coefficients : List AlgebraicReading} → {budget : Nat} →
    (scan : TranslatedScan coefficients budget) → (index : Fin scan.count) →
      Equivalence.Zero.ZeroIdentity
        (coefficients.get ⟨index.val, Nat.lt_of_lt_of_le index.isLt scan.count_le⟩).1.channel
  | _, _, .nil _, index => Fin.elim0 index
  | _, _, .exhausted _ _, index => Fin.elim0 index
  | _, _, .unresolved .., index => Fin.elim0 index
  | _, _, .apart .., index => Fin.elim0 index
  | _, _, .reusedApart .., index => Fin.elim0 index
  | _, _, .zero _ _ _ _ _ identity _ _, ⟨0, _⟩ => identity
  | _, _, .zero _ _ _ _ _ _ _ tail, ⟨index + 1, bound⟩ =>
      tail.zeroAt ⟨index, Nat.lt_of_succ_lt_succ bound⟩
  | _, _, .reusedZero _ _ _ _ _ _ identity _, ⟨0, _⟩ => identity
  | _, _, .reusedZero _ _ _ _ _ _ _ tail, ⟨index + 1, bound⟩ =>
      tail.zeroAt ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The first apart coefficient, when found, retains its original index and preparation. -/
def TranslatedScan.firstApart : {coefficients : List AlgebraicReading} → {budget : Nat} →
    (scan : TranslatedScan coefficients budget) →
    Option ((position : Fin coefficients.length) ×' (position.val = scan.count) ×'
      Division.Prepared (coefficients.get position).1.channel)
  | _, _, .nil _ => none
  | _, _, .exhausted _ _ => none
  | _, _, .unresolved .. => none
  | _, _, .apart _ _ _ _ _ prepared _ => some ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, prepared⟩
  | _, _, .reusedApart _ _ _ _ _ _ evidence => some ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, evidence.prepared⟩
  | _, _, .zero _ _ _ _ _ _ _ tail =>
    match tail.firstApart with
    | none => none
    | some result => some ⟨result.1.succ, congrArg Nat.succ result.2.1, result.2.2⟩
  | _, _, .reusedZero _ _ _ _ _ _ _ tail =>
    match tail.firstApart with
    | none => none
    | some result => some ⟨result.1.succ, congrArg Nat.succ result.2.1, result.2.2⟩

/-- Read the request and spent observations from a retained successful coefficient retry. -/
def TranslatedScan.retainedRetry : {coefficients : List AlgebraicReading} → {budget : Nat} →
    TranslatedScan coefficients budget → Option (Nat × Nat)
  | _, _, .reusedApart _ _ _ _ _ _ evidence =>
    match evidence with
    | .independent .. => none
    | .retried _ _ _ _ _ request retry _ _ _ => some (request, retry.spent)
  | _, _, .zero _ _ _ _ _ _ _ tail => tail.retainedRetry
  | _, _, .reusedZero _ _ _ _ _ _ _ tail => tail.retainedRetry
  | _, _, _ => none

/-- The untouched suffix beginning with the first unproved-zero coefficient. -/
def TranslatedScan.remaining : {coefficients : List AlgebraicReading} → {budget : Nat} →
    TranslatedScan coefficients budget → List AlgebraicReading
  | _, _, .nil _ => []
  | _, _, .exhausted first rest => first :: rest
  | _, _, .unresolved first rest .. => first :: rest
  | _, _, .apart first rest .. => first :: rest
  | _, _, .reusedApart first rest .. => first :: rest
  | _, _, .zero _ _ _ _ _ _ _ tail => tail.remaining
  | _, _, .reusedZero _ _ _ _ _ _ _ tail => tail.remaining

/-- Read the actual undecided observation at the end of the retained zero prefix. -/
def TranslatedScan.unresolvedObservation : {coefficients : List AlgebraicReading} → {budget : Nat} →
    TranslatedScan coefficients budget →
      Option ((first : AlgebraicReading) ×' Residual.Origin.MonomialInspection first.2.residual)
  | _, _, .unresolved first _ _ observation _ _ => some ⟨first, observation⟩
  | _, _, .zero _ _ _ _ _ _ _ tail => tail.unresolvedObservation
  | _, _, .reusedZero _ _ _ _ _ _ _ tail => tail.unresolvedObservation
  | _, _, _ => none

/-- Every coefficient before a found apart position has a retained zero identity. -/
def TranslatedScan.prefixZero {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget)
    (result : (position : Fin coefficients.length) ×' (position.val = scan.count) ×'
      Division.Prepared (coefficients.get position).1.channel)
    (index : Fin coefficients.length) (before : index.val < result.1.val) :
    Equivalence.Zero.ZeroIdentity (coefficients.get index).1.channel := by
  have bound : index.val < scan.count := by rwa [← result.2.1]
  exact scan.zeroAt ⟨index.val, bound⟩

/-- An apart coefficient prevents any strictly longer all-zero prefix. -/
theorem TranslatedScan.noHigherZeroPrefix {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget)
    (result : (position : Fin coefficients.length) ×' (position.val = scan.count) ×'
      Division.Prepared (coefficients.get position).1.channel)
    (higher : Nat) (strict : result.1.val < higher)
    (zeros : ∀ index : Fin coefficients.length, index.val < higher →
      Equivalence.Zero.ZeroIdentity (coefficients.get index).1.channel) : False :=
  ZeroIdentity.incompatible_prepared (zeros result.1 strict) result.2.2

/-- The first apart original coefficient uniquely determines the coefficientwise zero order.

Any other original position with zero identities before it and a prepared
apartness certificate at it has the same index. This is coefficient order;
it does not by itself reflect arbitrary polynomial evaluation identities. -/
theorem TranslatedScan.coefficientOrder_unique {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget)
    (result : (position : Fin coefficients.length) ×' (position.val = scan.count) ×'
      Division.Prepared (coefficients.get position).1.channel)
    (candidate : Fin coefficients.length)
    (earlier : ∀ position : Fin coefficients.length, position.val < candidate.val →
      Equivalence.Zero.ZeroIdentity (coefficients.get position).1.channel)
    (prepared : Division.Prepared (coefficients.get candidate).1.channel) : candidate.val = result.1.val := by
  by_cases smaller : candidate.val < scan.count
  · have zero : Equivalence.Zero.ZeroIdentity (coefficients.get candidate).1.channel :=
      scan.zeroAt ⟨candidate.val, smaller⟩
    exact (ZeroIdentity.incompatible_prepared zero prepared).elim
  · have ordered : scan.count ≤ candidate.val := Nat.le_of_not_gt smaller
    by_cases equal : scan.count = candidate.val
    · exact equal.symm.trans result.2.1.symm
    · have strict : result.1.val < candidate.val := by
        rw [result.2.1]
        exact Nat.lt_of_le_of_ne ordered equal
      exact (ZeroIdentity.incompatible_prepared (earlier result.1 strict) result.2.2).elim

/-- The retained zero prefix gives a coefficientwise shift of the original translated list.

Both sides use the original finite coefficient channels and default to the
same exact zero beyond their lengths. This is a formal coefficient comparison,
not a reflection theorem for equality of polynomial evaluations. -/
def TranslatedScan.coefficientShift : {coefficients : List AlgebraicReading} → {budget : Nat} →
    (scan : TranslatedScan coefficients budget) → (degree : Nat) → Equivalence.NamedEquivalent
      (Purelib.Data.List.getD (coefficients.map fun coefficient => coefficient.1.channel)
        degree (CoherentNamed.Coherence.exact 0)).name
      (Purelib.Data.List.getD (List.replicate scan.count (CoherentNamed.Coherence.exact 0) ++
        (scan.remaining.map fun coefficient => coefficient.1.channel))
        degree (CoherentNamed.Coherence.exact 0)).name
  | _, _, .nil _, _ => Equivalence.NamedEquivalent.refl _
  | _, _, .exhausted _ _, _ => Equivalence.NamedEquivalent.refl _
  | _, _, .unresolved .., _ => Equivalence.NamedEquivalent.refl _
  | _, _, .apart .., _ => Equivalence.NamedEquivalent.refl _
  | _, _, .reusedApart .., _ => Equivalence.NamedEquivalent.refl _
  | _, _, .zero _ _ _ _ _ identity _ _, 0 => identity
  | _, _, .zero _ _ _ _ _ _ _ tail, degree + 1 => tail.coefficientShift degree
  | _, _, .reusedZero _ _ _ _ _ _ identity _, 0 => identity
  | _, _, .reusedZero _ _ _ _ _ _ _ tail, degree + 1 => tail.coefficientShift degree

set_option genInjectivity false in
/-- A scan's actual first-apart result with its coefficient shift and uniqueness. -/
structure TranslatedScan.CoefficientOrder {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget) where
  /-- The scan's certified first-apart position, count equality and division preparation. -/
  result : (position : Fin coefficients.length) ×' (position.val = scan.count) ×'
    Division.Prepared (coefficients.get position).1.channel
  /-- The scan actually returned `result` as its first-apart outcome. -/
  firstApart_eq : scan.firstApart = some result
  /-- The original coefficient channels agree with the zero-shifted remaining channels. -/
  coefficientShift : (degree : Nat) → Equivalence.NamedEquivalent
    (Purelib.Data.List.getD (coefficients.map fun coefficient => coefficient.1.channel)
      degree (CoherentNamed.Coherence.exact 0)).name
    (Purelib.Data.List.getD (List.replicate scan.count (CoherentNamed.Coherence.exact 0) ++
      (scan.remaining.map fun coefficient => coefficient.1.channel))
      degree (CoherentNamed.Coherence.exact 0)).name
  /-- Any candidate with earlier zeros and an apart reading has the same position as `result`. -/
  unique : (candidate : Fin coefficients.length) →
    (∀ position : Fin coefficients.length, position.val < candidate.val →
      Equivalence.Zero.ZeroIdentity (coefficients.get position).1.channel) →
    Division.Prepared (coefficients.get candidate).1.channel → candidate.val = result.1.val

/-- Compute coefficient order only when this actual scan has found an apart coefficient.

An exhausted or inconclusive scan returns no order. The result proves formal
coefficient order and does not assume the missing evaluation-to-coefficient
reflection needed for polynomial root multiplicity. -/
def TranslatedScan.coefficientOrder {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget) : Option scan.CoefficientOrder :=
  match found : scan.firstApart with
  | none => none
  | some result => some ⟨result, found, scan.coefficientShift,
      fun candidate earlier prepared => scan.coefficientOrder_unique result candidate earlier prepared⟩

/-- An apart constant excludes every positive power in a uniform evaluation factorization.

The identity is tested at the exact zero coordinate and the original constant
channel is recovered by the translated evaluation readback. No coefficientwise
comparison of the proposed residual is needed. -/
theorem translated_noPositivePower (first : AlgebraicReading) (rest : List AlgebraicReading)
    (prepared : Division.Prepared first.1.channel) (exponent : Nat) (residual : Reading → Reading)
    (factor : ∀ coordinate : Reading, Equivalence.NamedEquivalent
      (evaluateTranslated coordinate (first :: rest)).channel.name
      (spectralPowerProduct coordinate (exponent + 1) (residual coordinate)).channel.name) : False := by
  let zero := Reading.exact 0
  have evaluatedZero : Equivalence.Zero.ZeroIdentity (evaluateTranslated zero (first :: rest)).channel :=
    (factor zero).trans (Arithmetic.Mul.coherentMul_zero_left
      (spectralPowerProduct zero exponent (residual zero)).channel)
  exact ZeroIdentity.incompatible_prepared
    (evaluatedZero.transport (evaluateTranslated_zero first rest)) prepared

/-- Read the original head preparation when a scan's first-apart position is zero. -/
def TranslatedScan.preparedAtHead {first : AlgebraicReading} {rest : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan (first :: rest) budget)
    (result : (position : Fin (first :: rest).length) ×' (position.val = scan.count) ×'
      Division.Prepared ((first :: rest).get position).1.channel)
    (atHead : result.1.val = 0) : Division.Prepared first.1.channel := by
  rcases result with ⟨⟨position, bound⟩, same, prepared⟩
  cases position with
  | zero => exact prepared
  | succ position => cases atHead

private theorem zeroPrefix_coordinate (zero : CoherentNamed) :
    ∀ (count index : Nat) (tail : List CoherentNamed), index < count →
      Purelib.Data.List.getD (List.replicate count zero ++ tail) index zero = zero
  | 0, _, _, impossible => (Nat.not_lt_zero _ impossible).elim
  | _ + 1, 0, _, _ => rfl
  | count + 1, index + 1, tail, bound =>
      zeroPrefix_coordinate zero count index tail (Nat.lt_of_succ_lt_succ bound)

/-- A found apart coefficient excludes any higher coefficientwise spectral-coordinate shift.

The comparison is between original translated coefficient channels and the
displayed shifted coefficient table. Evaluation-level factorization alone
does not provide this coefficientwise comparison. -/
theorem TranslatedScan.noHigherCoefficientShift {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget)
    (result : (position : Fin coefficients.length) ×' (position.val = scan.count) ×'
      Division.Prepared (coefficients.get position).1.channel)
    (higher : Nat) (tail : List CoherentNamed) (strict : result.1.val < higher)
    (comparison : ∀ index : Fin coefficients.length, Equivalence.NamedEquivalent
      (coefficients.get index).1.channel.name
      (Purelib.Data.List.getD (List.replicate higher (CoherentNamed.Coherence.exact 0) ++ tail)
        index.val (CoherentNamed.Coherence.exact 0)).name) : False := by
  have zero := comparison result.1
  rw [zeroPrefix_coordinate (CoherentNamed.Coherence.exact 0) higher result.1.val tail strict] at zero
  exact ZeroIdentity.incompatible_prepared zero result.2.2

/-- A retained first-apart coefficient excludes a higher finite-polynomial factor of the same table.

The supplied distinct exact nodes are a finite comparison bank of the displayed
size. Both the original translated table and the actual residual are padded with
exact zeros; the contradiction uses the original scan position. -/
theorem TranslatedScan.noHigherFinitePolynomialAtNodes {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget)
    (result : (position : Fin coefficients.length) ×' (position.val = scan.count) ×'
      Division.Prepared (coefficients.get position).1.channel)
    (higher : Nat) (residual : List Reading) (strict : result.1.val < higher)
    (nodes : List Purelib.Data.Gaussian.Basic.Canonical)
    (nodeLength : nodes.length = coefficients.length + higher + residual.length) (distinct : nodes.Nodup)
    (factor : ∀ coordinate : Reading, Equivalence.NamedEquivalent
      (evaluateTranslated coordinate coefficients).channel.name
      (spectralPowerProduct coordinate higher (CoherentSynthetic.evaluate coordinate residual.reverse)).channel.name) :
    False := by
  let original := coefficients.map (fun coefficient => coefficient.1)
  let shifted := List.replicate higher (Reading.exact 0) ++ residual
  let size := coefficients.length + higher + residual.length
  let left := CoherentSynthetic.padAscending size original
  let right := CoherentSynthetic.padAscending size shifted
  have originalLength : original.length = coefficients.length :=
    Purelib.Data.List.Map.length_map _ _
  have leftFits : original.length ≤ size := by rw [originalLength]; dsimp only [size]; omega0
  have rightFits : shifted.length ≤ size := by
    dsimp only [shifted, size]
    rw [Purelib.Data.List.Append.length_append, Purelib.Data.List.Replicate.length_replicate]
    omega0
  have leftLength : left.length = size := CoherentSynthetic.padAscending_length size original leftFits
  have rightLength : right.length = size := CoherentSynthetic.padAscending_length size shifted rightFits
  have sameLength : left.reverse.length = right.reverse.length := by
    rw [Purelib.Data.List.Reverse.length_reverse, Purelib.Data.List.Reverse.length_reverse, leftLength, rightLength]
  have bankLength : nodes.length = left.reverse.length := by
    rw [Purelib.Data.List.Reverse.length_reverse, leftLength]
    exact nodeLength
  have originalBound : result.1.val < original.length := originalLength.symm ▸ result.1.isLt
  have leftBound : result.1.val < left.length := by rw [leftLength]; dsimp only [size]; omega0
  have rightBound : result.1.val < right.length := by rw [rightLength]; dsimp only [size]; omega0
  let originalPosition : Fin original.length := ⟨result.1.val, originalBound⟩
  let leftPosition : Fin left.length := ⟨result.1.val, leftBound⟩
  let rightPosition : Fin right.length := ⟨result.1.val, rightBound⟩
  let reversed := CoherentSynthetic.reverseIndex left leftPosition
  let other : Fin right.reverse.length := ⟨reversed.val, sameLength ▸ reversed.isLt⟩
  have corresponding : other = CoherentSynthetic.reverseIndex right rightPosition := by
    apply Fin.ext
    dsimp only [other, reversed, CoherentSynthetic.reverseIndex, leftPosition, rightPosition]
    rw [leftLength, rightLength]
  have equal : (node : Fin nodes.length) → Equivalence.NamedEquivalent
      (CoherentSynthetic.evaluate (Reading.exact (nodes.get node)) left.reverse).channel.name
      (CoherentSynthetic.evaluate (Reading.exact (nodes.get node)) right.reverse).channel.name := by
    intro node
    let coordinate := Reading.exact (nodes.get node)
    exact (CoherentSynthetic.evaluatePadAscending coordinate size original).trans
      ((CoherentSynthetic.translatedReadback coordinate coefficients).trans
        ((factor coordinate).trans ((CoherentSynthetic.evaluateShift coordinate higher residual).symm.trans
          (CoherentSynthetic.evaluatePadAscending coordinate size shifted).symm)))
  have compared := CoherentSynthetic.coefficientsEqualFromNodes nodes left.reverse right.reverse
    sameLength bankLength distinct equal reversed
  have leftRead : left.reverse.get reversed = (coefficients.get result.1).1 := by
    rw [CoherentSynthetic.reverseIndex_get]
    change (CoherentSynthetic.padAscending size original).get leftPosition = _
    rw [show (CoherentSynthetic.padAscending size original).get leftPosition = original.get originalPosition from
      CoherentSynthetic.padAscending_get size original originalPosition leftBound]
    exact Purelib.Data.List.Map.getElem_map _ _ result.1.val result.1.isLt originalBound
  have rightRead : right.reverse.get other = Reading.exact 0 := by
    rw [corresponding, CoherentSynthetic.reverseIndex_get]
    exact CoherentSynthetic.padAscending_shift_get size higher residual result.1.val strict rightBound
  change Equivalence.NamedEquivalent (left.reverse.get reversed).channel.name
    (right.reverse.get other).channel.name at compared
  rw [leftRead, rightRead] at compared
  exact ZeroIdentity.incompatible_prepared compared result.2.2

/-- A computed exact node bank excludes every higher finite-polynomial factor of the same scanned table. -/
theorem TranslatedScan.noHigherFinitePolynomial {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget)
    (result : (position : Fin coefficients.length) ×' (position.val = scan.count) ×'
      Division.Prepared (coefficients.get position).1.channel)
    (higher : Nat) (residual : List Reading) (strict : result.1.val < higher)
    (factor : ∀ coordinate : Reading, Equivalence.NamedEquivalent
      (evaluateTranslated coordinate coefficients).channel.name
      (spectralPowerProduct coordinate higher (CoherentSynthetic.evaluate coordinate residual.reverse)).channel.name) :
    False :=
  scan.noHigherFinitePolynomialAtNodes result higher residual strict
    (CoherentSynthetic.nodeBank (coefficients.length + higher + residual.length))
    (CoherentSynthetic.nodeBank_length _) (CoherentSynthetic.nodeBank_nodup _) factor

/-- A candidate's original characteristic admits no higher finite-polynomial factor than its retained scan order. -/
theorem CandidateEventEvaluation.noHigherFinitePolynomial {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq) {budget : Nat}
    (scan : TranslatedScan evaluation.translated budget)
    (result : (position : Fin evaluation.translated.length) ×' (position.val = scan.count) ×'
      Division.Prepared (evaluation.translated.get position).1.channel)
    (higher : Nat) (residual : List Reading) (strict : result.1.val < higher)
    (factor : ∀ coordinate : Reading, Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (evaluation.candidate.reading.add coordinate)).channel.name
      (spectralPowerProduct coordinate higher (CoherentSynthetic.evaluate coordinate residual.reverse)).channel.name) :
    False :=
  scan.noHigherFinitePolynomial result higher residual strict
    (fun coordinate => (evaluation.translated_readback coordinate).trans (factor coordinate))

/-- The observed zero prefix factors evaluation by the same number of spectral coordinates. -/
def TranslatedScan.factor : {coefficients : List AlgebraicReading} → {budget : Nat} →
    (scan : TranslatedScan coefficients budget) → (coordinate : Reading) →
      Equivalence.NamedEquivalent (evaluateTranslated coordinate coefficients).channel.name
        (spectralPowerProduct coordinate scan.count (evaluateTranslated coordinate scan.remaining)).channel.name
  | _, _, .nil _, _ => Equivalence.NamedEquivalent.refl _
  | _, _, .exhausted _ _, _ => Equivalence.NamedEquivalent.refl _
  | _, _, .unresolved .., _ => Equivalence.NamedEquivalent.refl _
  | _, _, .apart .., _ => Equivalence.NamedEquivalent.refl _
  | _, _, .reusedApart .., _ => Equivalence.NamedEquivalent.refl _
  | _, _, .zero _ rest _ _ _ identity _ tail, coordinate => by
    let residual := evaluateTranslated coordinate rest
    let factor := spectralPowerProduct coordinate tail.count (evaluateTranslated coordinate tail.remaining)
    have mul := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      coordinate.channel coordinate.channel residual.channel factor.channel
      (Equivalence.NamedEquivalent.refl _) (tail.factor coordinate)
    have sum := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
      _ (CoherentNamed.Coherence.exact 0) (coordinate.mul residual).channel (coordinate.mul factor).channel
      identity mul
    exact sum.trans (Arithmetic.Add.coherentAdd_zero_left (coordinate.mul factor).channel)
  | _, _, .reusedZero _ rest _ _ _ _ identity tail, coordinate => by
    let residual := evaluateTranslated coordinate rest
    let factor := spectralPowerProduct coordinate tail.count (evaluateTranslated coordinate tail.remaining)
    have mul := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      coordinate.channel coordinate.channel residual.channel factor.channel
      (Equivalence.NamedEquivalent.refl _) (tail.factor coordinate)
    have sum := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
      _ (CoherentNamed.Coherence.exact 0) (coordinate.mul residual).channel (coordinate.mul factor).channel
      identity mul
    exact sum.trans (Arithmetic.Add.coherentAdd_zero_left (coordinate.mul factor).channel)

/-- Inspect the translated coefficients belonging to the retained candidate evaluation. -/
def CandidateEventEvaluation.scanTranslated {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq) (budget : Nat) :
    TranslatedScan evaluation.translated budget :=
  TranslatedScan.prepare evaluation.translated budget

/-- Resume the same candidate's inconclusive translated scan from its finite genuine-zero observation.

The candidate's original index and retained evaluation determine both the zero
identity and the translated coefficients. An absent result means that the
candidate attempt did not decide zero, the list was empty, or the supplied
scan did not stop inconclusively at its first coefficient. The candidate
inspection and the previous scan remain available to distinguish these cases.
The returned scan counts the previous coefficient inspection and the newly
requested tail inspections; the candidate inspection is accounted separately. -/
def CandidateInspection.resumeTranslated {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    {candidateBudget priorBudget : Nat} (candidate : CandidateInspection source index table tableEq candidateBudget)
    (scan : TranslatedScan candidate.evaluation.translated (priorBudget + 1)) (tailBudget : Nat) :
    Option (TranslatedScan candidate.evaluation.translated (tailBudget + 1)) :=
  match candidate.attempt with
  | .exhausted => none
  | .inspected _ observation _ =>
    match finiteCoefficientDecision observation with
    | some (.excluded identity) =>
      match shape : candidate.evaluation.translated with
      | [] => none
      | first :: rest =>
        let zero := candidate.evaluation.translated_constant_zero first rest shape identity
        let sameScan : TranslatedScan (first :: rest) (priorBudget + 1) := shape ▸ scan
        match sameScan.resumeUnresolved zero tailBudget with
        | none => none
        | some resumed => some (shape.symm ▸ resumed)
    | _ => none

/-- The scan's certified prefix factors the original characteristic at the translated coordinate. -/
def CandidateEventEvaluation.scanTranslated_factor {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq)
    {budget : Nat} (scan : TranslatedScan evaluation.translated budget) (coordinate : Reading) :
    Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (evaluation.candidate.reading.add coordinate)).channel.name
      (spectralPowerProduct coordinate scan.count (evaluateTranslated coordinate scan.remaining)).channel.name :=
  (evaluation.translated_readback coordinate).symm.trans (scan.factor coordinate)

set_option genInjectivity false in
/-- An observed coefficient order together with maximality against finite polynomial factors. -/
structure TranslatedScan.PolynomialOrder {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget) where
  /-- The underlying observed coefficient order of `scan`. -/
  order : scan.CoefficientOrder
  /-- The observed zero prefix factors translated evaluation by `scan.count` spectral coordinates. -/
  factor : (coordinate : Reading) → Equivalence.NamedEquivalent
    (evaluateTranslated coordinate coefficients).channel.name
    (spectralPowerProduct coordinate scan.count (evaluateTranslated coordinate scan.remaining)).channel.name
  /-- No strictly higher finite polynomial power can factor the same translated evaluation. -/
  maximal : (higher : Nat) → (residual : List Reading) → order.result.1.val < higher →
    (∀ coordinate : Reading, Equivalence.NamedEquivalent (evaluateTranslated coordinate coefficients).channel.name
      (spectralPowerProduct coordinate higher (CoherentSynthetic.evaluate coordinate residual.reverse)).channel.name) →
    False

/-- Construct finite-polynomial maximality only when the same scan found an apart coefficient. -/
def TranslatedScan.polynomialOrder {coefficients : List AlgebraicReading} {budget : Nat}
    (scan : TranslatedScan coefficients budget) : Option scan.PolynomialOrder :=
  match scan.coefficientOrder with
  | none => none
  | some order => some ⟨order, scan.factor, fun higher residual strict factor =>
      scan.noHigherFinitePolynomial order.result higher residual strict factor⟩

section

variable
  {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece} {q : GaussianPolynomial}
  {ambient : Box} {track : WindingOneTrack q ambient} {root : CertifiedName track}
  {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
  {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
  {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}

set_option genInjectivity false in
/-- An observed candidate order with maximality for its original characteristic fibre. -/
structure CandidateEventEvaluation.PolynomialOrder
    (evaluation : CandidateEventEvaluation source index table tableEq) {budget : Nat}
    (scan : TranslatedScan evaluation.translated budget) where
  /-- The underlying observed coefficient order of `scan`. -/
  order : scan.CoefficientOrder
  /-- The observed zero prefix factors the original characteristic fibre at the translated coordinate. -/
  factor : (coordinate : Reading) → Equivalence.NamedEquivalent
    (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
      (evaluation.candidate.reading.add coordinate)).channel.name
    (spectralPowerProduct coordinate scan.count (evaluateTranslated coordinate scan.remaining)).channel.name
  /-- No strictly higher finite polynomial power can factor the candidate's characteristic fibre. -/
  maximal : (higher : Nat) → (residual : List Reading) → order.result.1.val < higher →
    (∀ coordinate : Reading, Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (evaluation.candidate.reading.add coordinate)).channel.name
      (spectralPowerProduct coordinate higher (CoherentSynthetic.evaluate coordinate residual.reverse)).channel.name) →
    False

end

/-- Construct maximality for the retained candidate only when its same scan finds an apart coefficient. -/
def CandidateEventEvaluation.polynomialOrder {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq) {budget : Nat}
    (scan : TranslatedScan evaluation.translated budget) : Option (evaluation.PolynomialOrder scan) :=
  match scan.coefficientOrder with
  | none => none
  | some order => some ⟨order, evaluation.scanTranslated_factor scan, fun higher residual strict factor =>
      evaluation.noHigherFinitePolynomial scan order.result higher residual strict factor⟩

/-- Equivalent candidate readings transport a retained characteristic factorization. -/
def CandidateEventEvaluation.factorFromEquivalent {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {leftIndex rightIndex : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (left : CandidateEventEvaluation source leftIndex table tableEq)
    (right : CandidateEventEvaluation source rightIndex table tableEq) {budget : Nat}
    (scan : TranslatedScan right.translated budget)
    (same : Equivalence.NamedEquivalent left.candidate.reading.channel.name right.candidate.reading.channel.name)
    (coordinate : Reading) : Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (left.candidate.reading.add coordinate)).channel.name
      (spectralPowerProduct coordinate scan.count
        (CoherentSynthetic.evaluate coordinate
          (scan.remaining.map (fun coefficient : AlgebraicReading => coefficient.1)).reverse)).channel.name := by
  have shifted := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    left.candidate.reading.channel right.candidate.reading.channel coordinate.channel coordinate.channel
    same (Equivalence.NamedEquivalent.refl _)
  have fibre := characteristicFibre_respects root view table tableEq
    (left.candidate.reading.add coordinate) (right.candidate.reading.add coordinate) shifted
  have residual := (CoherentSynthetic.translatedReadback coordinate scan.remaining).symm
  exact fibre.trans ((right.scanTranslated_factor scan coordinate).trans
    (spectralPowerProduct_respects coordinate _ _ residual scan.count))

/-- Equivalent candidate roots have the same independently scanned characteristic polynomial order.

Both results refer to the actual characteristic fibre. The proof compares the
retained finite factors in both directions and does not use pencil multiplicity. -/
theorem CandidateEventEvaluation.polynomialOrder_unique {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {leftIndex rightIndex : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (left : CandidateEventEvaluation source leftIndex table tableEq)
    (right : CandidateEventEvaluation source rightIndex table tableEq) {leftBudget rightBudget : Nat}
    (leftScan : TranslatedScan left.translated leftBudget) (rightScan : TranslatedScan right.translated rightBudget)
    (leftOrder : left.PolynomialOrder leftScan) (rightOrder : right.PolynomialOrder rightScan)
    (same : Equivalence.NamedEquivalent left.candidate.reading.channel.name right.candidate.reading.channel.name) :
    leftScan.count = rightScan.count := by
  by_cases smaller : leftScan.count < rightScan.count
  · have strict : leftOrder.order.result.1.val < rightScan.count := by
      rw [leftOrder.order.result.2.1]; exact smaller
    exact (leftOrder.maximal rightScan.count (rightScan.remaining.map fun coefficient => coefficient.1) strict
      (left.factorFromEquivalent right rightScan same)).elim
  · by_cases larger : rightScan.count < leftScan.count
    · have strict : rightOrder.order.result.1.val < leftScan.count := by
        rw [rightOrder.order.result.2.1]; exact larger
      exact (rightOrder.maximal leftScan.count (leftScan.remaining.map fun coefficient => coefficient.1) strict
        (right.factorFromEquivalent left leftScan same.symm)).elim
    · omega0

/-- An apart translated constant excludes positive uniform factors of this candidate's actual fibre. -/
theorem CandidateEventEvaluation.noPositivePowerAtFirst {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq)
    (first : AlgebraicReading) (rest : List AlgebraicReading) (shape : evaluation.translated = first :: rest)
    (prepared : Division.Prepared first.1.channel) (exponent : Nat) (residual : Reading → Reading)
    (factor : ∀ coordinate : Reading, Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (evaluation.candidate.reading.add coordinate)).channel.name
      (spectralPowerProduct coordinate (exponent + 1) (residual coordinate)).channel.name) : False := by
  apply translated_noPositivePower first rest prepared exponent residual
  intro coordinate
  have readback := evaluation.translated_readback coordinate
  rw [shape] at readback
  exact readback.trans (factor coordinate)

/-- Read the computed coefficient order on the same original candidate and translated scan.

Inconclusive and exhausted scans remain without an order. The accompanying
characteristic evaluation factor is available from `scanTranslated_factor`;
coefficient order alone is not a spectral-root multiplicity theorem. -/
def CandidateInspection.translatedCoefficientOrder {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value} {candidateBudget budget : Nat}
    (candidate : CandidateInspection source index table tableEq candidateBudget)
    (scan : TranslatedScan candidate.evaluation.translated budget) : Option scan.CoefficientOrder :=
  scan.coefficientOrder

end Purelib.LinearAlgebra.SpectralFlow.Clusters
