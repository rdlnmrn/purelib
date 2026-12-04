module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Reading
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Tactic.Ring

/-! Affine translation of a retained characteristic fibre. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (ResultIndex)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RootIsolation

/-- A geometric reading together with an algebraic cache for that same channel. -/
abbrev AlgebraicReading := (reading : Reading) ×' Algebraic.Sidecar reading.channel

/-- Add two algebraic readings and retain the arithmetic cache for the result. -/
def AlgebraicReading.add (left right : AlgebraicReading) : AlgebraicReading :=
  ⟨left.1.add right.1, left.2.add right.2⟩

/-- Multiply two algebraic readings and retain the arithmetic cache for the result. -/
def AlgebraicReading.mul (left right : AlgebraicReading) : AlgebraicReading :=
  ⟨left.1.mul right.1, left.2.mul right.2⟩

/-- The original coefficient and its algebraic cache at the retained event. -/
def algebraicEventCoefficient {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (owner : Algebraic.Sidecar root.value) (coefficient : GaussianPolynomial) :
    AlgebraicReading :=
  ⟨eventCoefficient root coefficient, coefficientSidecar root owner coefficient⟩

/-- Add a constant to an ascending finite algebraic coefficient list. -/
def addConstant (constant : AlgebraicReading) : List AlgebraicReading → List AlgebraicReading
  | [] => [constant]
  | first :: rest => constant.add first :: rest

/-- The nonconstant terms in multiplication by an affine coordinate. -/
def affineTail (center previous : AlgebraicReading) : List AlgebraicReading → List AlgebraicReading
  | [] => [previous]
  | first :: rest => previous.add (center.mul first) :: affineTail center first rest

/-- Multiply an ascending finite coefficient list by `center + Y`. -/
def affineMultiply (center : AlgebraicReading) : List AlgebraicReading → List AlgebraicReading
  | [] => []
  | first :: rest => center.mul first :: affineTail center first rest

/-- Translate ascending coefficient readings by the retained algebraic center. -/
def translateCoefficients (center : AlgebraicReading) : List AlgebraicReading → List AlgebraicReading
  | [] => []
  | first :: rest => addConstant first (affineMultiply center (translateCoefficients center rest))

/-- Evaluate ascending algebraic coefficient readings at a supplied coherent coordinate. -/
@[expose] def evaluateTranslated (coordinate : Reading) : List AlgebraicReading → Reading
  | [] => Reading.exact 0
  | first :: rest => first.1.add (coordinate.mul (evaluateTranslated coordinate rest))

private theorem reading_add_sample (left right : Reading) (sample : Nat) :
    (left.add right).source.sample sample = left.source.sample sample + right.source.sample sample :=
  GeometricApproximation.add_sample left.source right.source sample

private theorem reading_mul_sample (left right : Reading) (sample : Nat) :
    (left.mul right).source.sample sample = left.source.sample sample * right.source.sample sample :=
  GeometricApproximation.mul_sample left.source right.source sample

private theorem reading_zero_sample (sample : Nat) : (Reading.exact 0).source.sample sample = 0 :=
  GeometricApproximation.exact_sample 0 sample

private theorem addConstant_sample (constant : AlgebraicReading) (coordinate : Reading) (sample : Nat) :
    ∀ coefficients, (evaluateTranslated coordinate (addConstant constant coefficients)).source.sample sample =
      constant.1.source.sample sample + (evaluateTranslated coordinate coefficients).source.sample sample
  | [] => by
    simp only [addConstant, evaluateTranslated, reading_add_sample, reading_mul_sample, reading_zero_sample]
    ring1
  | _ :: _ => by
    simp only [addConstant, evaluateTranslated, AlgebraicReading.add, reading_add_sample, reading_mul_sample]
    ring1

private theorem affineTail_sample (center previous : AlgebraicReading) (coordinate : Reading) (sample : Nat) :
    ∀ coefficients, (evaluateTranslated coordinate (affineTail center previous coefficients)).source.sample sample =
      previous.1.source.sample sample +
        (center.1.source.sample sample + coordinate.source.sample sample) *
          (evaluateTranslated coordinate coefficients).source.sample sample
  | [] => by
    simp only [affineTail, evaluateTranslated, reading_add_sample, reading_mul_sample, reading_zero_sample]
    ring1
  | first :: rest => by
    simp only [affineTail, evaluateTranslated, AlgebraicReading.add, AlgebraicReading.mul,
      reading_add_sample, reading_mul_sample, affineTail_sample]
    ring1

private theorem affineMultiply_sample (center : AlgebraicReading) (coordinate : Reading) (sample : Nat) :
    ∀ coefficients, (evaluateTranslated coordinate (affineMultiply center coefficients)).source.sample sample =
      (center.1.source.sample sample + coordinate.source.sample sample) *
        (evaluateTranslated coordinate coefficients).source.sample sample
  | [] => by
    simp only [affineMultiply, evaluateTranslated, reading_zero_sample]
    ring1
  | first :: rest => by
    simp only [affineMultiply, evaluateTranslated, AlgebraicReading.mul,
      reading_add_sample, reading_mul_sample, affineTail_sample]
    ring1

/-- Translation evaluates at the original coordinate plus the retained center, at every actual sample. -/
theorem translateCoefficients_sample (center : AlgebraicReading) (coordinate : Reading) (sample : Nat) :
    ∀ coefficients, (evaluateTranslated coordinate (translateCoefficients center coefficients)).source.sample sample =
      (evaluateTranslated (center.1.add coordinate) coefficients).source.sample sample
  | [] => rfl
  | first :: rest => by
    rw [translateCoefficients, addConstant_sample, affineMultiply_sample,
      translateCoefficients_sample center coordinate sample rest]
    change _ = (first.1.source.add ((center.1.source.add coordinate.source).mul
      (evaluateTranslated (center.1.add coordinate) rest).source)).sample sample
    rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
      GeometricApproximation.add_sample]

/-- Evaluation at zero recovers the first translated coefficient's original channel. -/
def evaluateTranslated_zero (first : AlgebraicReading) (rest : List AlgebraicReading) :
    Equivalence.NamedEquivalent (evaluateTranslated (Reading.exact 0) (first :: rest)).channel.name
      first.1.channel.name := by
  have product := Arithmetic.Mul.coherentMul_zero_left
    (evaluateTranslated (Reading.exact 0) rest).channel
  have sum := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    first.1.channel first.1.channel
    ((Reading.exact 0).mul (evaluateTranslated (Reading.exact 0) rest)).channel
    (Name.Coherent.CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl _) product
  exact sum.trans (Arithmetic.Add.coherentAdd_zero_right first.1.channel)

/-- Translate the original ascending characteristic coefficients at one retained candidate. -/
def translatedEventCoefficients {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (owner : Algebraic.Sidecar root.value)
    (candidate : AlgebraicReading) (coefficients : List GaussianPolynomial) : List AlgebraicReading :=
  translateCoefficients candidate (coefficients.map (algebraicEventCoefficient root owner))

/-- Original algebraic coefficient readings evaluate to the same event-polynomial samples. -/
theorem original_coefficients_sample {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} (root : CertifiedName track) (owner : Algebraic.Sidecar root.value)
    (spectral : Reading) (sample : Nat) : ∀ coefficients,
    (evaluateTranslated spectral (coefficients.map (algebraicEventCoefficient root owner))).source.sample sample =
      (eventPolynomial root spectral coefficients).source.sample sample
  | [] => rfl
  | _ :: rest => by
    change ((eventCoefficient root _).source.add (spectral.source.mul
      (evaluateTranslated spectral (rest.map (algebraicEventCoefficient root owner))).source)).sample sample = _
    rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample,
      original_coefficients_sample root owner spectral sample rest]
    rfl

/-- At zero the translated evaluation agrees with the original candidate evaluation. -/
def translatedEvent_zero {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (owner : Algebraic.Sidecar root.value)
    (candidate : AlgebraicReading) (coefficients : List GaussianPolynomial) :
    Equivalence.NamedEquivalent
      (evaluateTranslated (Reading.exact 0)
        (translatedEventCoefficients root owner candidate coefficients)).channel.name
      (eventPolynomial root candidate.1 coefficients).channel.name := by
  let translated := evaluateTranslated (Reading.exact 0)
    (translatedEventCoefficients root owner candidate coefficients)
  let original := eventPolynomial root candidate.1 coefficients
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq translated.source.toApproximation
    original.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [translated, translatedEventCoefficients, original]
      rw [translateCoefficients_sample, original_coefficients_sample]
      have coordinate : (candidate.1.add (Reading.exact 0)).source.sample index =
          candidate.1.source.sample index := by
        rw [reading_add_sample, reading_zero_sample]
        exact add_zero _
      rw [eventPolynomial_sample, eventPolynomial_sample]
      exact congrArg (fun spectral => coefficients.reverse.foldl (fun accumulator coefficient =>
        accumulator * spectral + coefficient.eval (root.geometric.sample index)) 0) coordinate)
  exact translated.agreement.trans (samples.toNamed.trans original.agreement.symm)

/-- The translated original characteristic agrees with its actual reading at `candidate + coordinate`. -/
def translatedEvent_characteristic {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (owner : Algebraic.Sidecar root.value)
    (candidate : AlgebraicReading) (coordinate : Reading) :
    Equivalence.NamedEquivalent
      (evaluateTranslated coordinate
        (translatedEventCoefficients root owner candidate view.table.coeffs.reverse)).channel.name
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (candidate.1.add coordinate)).channel.name := by
  let translated := evaluateTranslated coordinate
    (translatedEventCoefficients root owner candidate view.table.coeffs.reverse)
  let original := eventPolynomial root (candidate.1.add coordinate) view.table.coeffs.reverse
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq translated.source.toApproximation
    original.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [translated, translatedEventCoefficients, original]
      rw [translateCoefficients_sample, original_coefficients_sample])
  exact translated.agreement.trans (samples.toNamed.trans (original.agreement.symm.trans
    (eventCandidate_characteristic root view table tableEq (candidate.1.add coordinate)).symm))

/-- Translate the original characteristic at the candidate retained by an actual evaluation. -/
def CandidateEventEvaluation.translated {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq) : List AlgebraicReading :=
  translatedEventCoefficients root evaluation.numericalOwner
    ⟨evaluation.candidate.reading, evaluation.candidate.owner⟩ view.table.coeffs.reverse

/-- The candidate's translated coefficients read the original characteristic at the translated coordinate. -/
def CandidateEventEvaluation.translated_readback {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq) (coordinate : Reading) :
    Equivalence.NamedEquivalent (evaluateTranslated coordinate evaluation.translated).channel.name
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        (evaluation.candidate.reading.add coordinate)).channel.name :=
  translatedEvent_characteristic root view table tableEq evaluation.numericalOwner
    ⟨evaluation.candidate.reading, evaluation.candidate.owner⟩ coordinate

/-- A genuine candidate identity transports to the first actual translated coefficient. -/
def CandidateEventEvaluation.translated_constant_zero {n : Nat} {piece : RawPiece n}
    {cache : CoefficientCache piece} {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}
    {source : EventCandidateSource root view input} {index : ResultIndex source.isolation}
    {table : CoefficientTable} {tableEq : table = progressiveTail view root.value}
    (evaluation : CandidateEventEvaluation source index table tableEq)
    (first : AlgebraicReading) (rest : List AlgebraicReading) (shape : evaluation.translated = first :: rest)
    (zero : Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value
        (Eq.mp (congrArg (fun p => Residual p root.value) evaluation.numericalPolynomial)
          evaluation.numericalOwner.residual).source
        (Eq.mp (congrArg (fun p => Residual p root.value) evaluation.numericalPolynomial)
          evaluation.numericalOwner.residual).equivalent table tableEq evaluation.candidate.reading).channel) :
    Equivalence.Zero.ZeroIdentity first.1.channel := by
  let eventResidual := Eq.mp (congrArg (fun p => Residual p root.value) evaluation.numericalPolynomial)
    evaluation.numericalOwner.residual
  have same := characteristicReadingAt_channel_source view root.value eventResidual.source root.geometric
    eventResidual.equivalent root.geometric_agrees table tableEq evaluation.candidate.reading
  have atEvent : Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        evaluation.candidate.reading).channel := by
    rw [← same]
    exact zero
  have atOriginal := atEvent.transport
    (eventCandidate_characteristic root view table tableEq evaluation.candidate.reading)
  have atTranslated := atOriginal.transport
    (translatedEvent_zero root evaluation.numericalOwner
      ⟨evaluation.candidate.reading, evaluation.candidate.owner⟩ view.table.coeffs.reverse).symm
  change Equivalence.Zero.ZeroIdentity
    (evaluateTranslated (Reading.exact 0) evaluation.translated).channel at atTranslated
  rw [shape] at atTranslated
  exact atTranslated.transport (evaluateTranslated_zero first rest)

end Purelib.LinearAlgebra.SpectralFlow.Clusters
