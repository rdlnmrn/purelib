module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic
import Purelib.Polynomial.Approximation.CoherentEvaluation.Division
public import Purelib.Polynomial.Approximation.Evaluation
import Purelib.Data.Bool.Decide
import Purelib.Polynomial.Dense.Evaluation
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Exact finite polynomial evaluation on an original algebraic channel

Finite division by the retained annihilator reduces the fixed coefficient
polynomial. The original Horner evaluation and the reduced evaluation are
compared through the same retained input samples.
-/

public section

namespace Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence.Zero (ZeroIdentity)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-- Retain a constant evaluation of the same original input and polynomial. -/
private def constantReading {input : CoherentNamed} (root : Sidecar input)
    (polynomial : CoefficientPolynomial) (value : Canonical)
    (identity : ∀ point, polynomial.eval point = value) :
    Sidecar (Horner.polynomialEval polynomial input) :=
  let residual := root.residual
  let scalar := DensePolynomial.constant value
  let comparison := CoherentEvaluation.evaluate_of_eval_eq polynomial scalar input residual.source
    residual.equivalent (fun point => (identity point).trans (DensePolynomial.eval_constant value point).symm)
  .ofRational ⟨value, comparison.trans
    (CoherentEvaluation.evaluate_constant_agrees value input residual.source residual.equivalent)⟩

/-- Evaluate the finite coefficient suffix using algebraic certificates for the original Horner steps. -/
private def horner {input : CoherentNamed} (root : Sidecar input) :
    (initial : CoherentNamed) → Sidecar initial →
    (coefficients : List Canonical) → Sidecar (Horner.horner input initial coefficients)
  | _, accumulated, [] => accumulated
  | initial, accumulated, coefficient :: remaining => by
    rewrite [Horner.horner_cons]
    let next := (accumulated.mul root).add (Sidecar.ofRational (RationalSidecar.exact coefficient))
    exact horner root _ next remaining

/-- The remainder is read by exact constants or ordinary finite algebraic Horner evaluation. -/
private def remainderReading {input : CoherentNamed} (root : Sidecar input)
    (polynomial : CoefficientPolynomial) : Sidecar (Horner.polynomialEval polynomial input) :=
  if zero : polynomial.isZero = true then
    constantReading root polynomial 0 (fun point => DensePolynomial.eval_eq_zero_of_isZero zero point)
  else if degree : polynomial.natDegree = 0 then
    let nonzero := Purelib.Data.Bool.Decide.bool_eq_false_of_not_eq_true _ zero
    let same := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero nonzero degree
    constantReading root polynomial polynomial.leadingCoeff (fun point =>
      (DensePolynomial.eval_normalize polynomial point).symm.trans
        ((congrArg (fun stored : CoefficientPolynomial => stored.eval point) same).trans
          (DensePolynomial.eval_constant polynomial.leadingCoeff point)))
  else
    horner root _ (Sidecar.ofRational (RationalSidecar.exact 0)) polynomial.coeffs

set_option genInjectivity false in
/-- A completed exact evaluation of the original coefficient polynomial at the original algebraic channel.

The retained division uses the original annihilator. The remainder sidecar,
operational comparison and actual resolved decision use the same input
channel and the same division result.
-/
structure PolynomialReading {input : CoherentNamed} (root : Sidecar input)
    (polynomial : CoefficientPolynomial) where
  /-- The retained finite division by the root's original coefficient annihilator. -/
  division : DensePolynomial.DivResult polynomial root.polynomial
  /-- This is the original quotient and remainder computation. -/
  division_eq : division = polynomial.divMod root.polynomial
  /-- An algebraic sidecar indexed by the actual reduced evaluation. -/
  remainder : Sidecar (Horner.polynomialEval division.remainder input)
  /-- The original evaluation agrees with the retained remainder channel. -/
  agrees : NamedEquivalent (Horner.polynomialEval polynomial input).name
    (Horner.polynomialEval division.remainder input).name
  /-- The completed decision retains its original scalar, geometric or coefficient evidence. -/
  resolved : (remainder.transport agrees).Resolved
  /-- The stored decision is the resolution of the same retained transported sidecar. -/
  resolved_eq : resolved = (remainder.transport agrees).resolve

constructive_injectivity PolynomialReading

/-- Resolve the original polynomial with the same completed coefficient division. -/
private def readPolynomialDivision {input : CoherentNamed} (root : Sidecar input)
    (polynomial : CoefficientPolynomial) (division : DensePolynomial.DivResult polynomial root.polynomial)
    (computed : division = polynomial.divMod root.polynomial) : PolynomialReading root polynomial :=
  let reduced := remainderReading root division.remainder
  let agrees := CoherentEvaluation.remainder_agrees division computed input root.residual.source
    root.residual.equivalent root.equation
  let resolved := (reduced.transport agrees).resolve
  ⟨division, computed, reduced, agrees, resolved, rfl⟩

/-- Resolve a polynomial evaluation after one retained division by the input's annihilator. -/
def readPolynomial {input : CoherentNamed} (root : Sidecar input) (polynomial : CoefficientPolynomial) :
    PolynomialReading root polynomial :=
  readPolynomialDivision root polynomial (polynomial.divMod root.polynomial) rfl

/-- Read the exact zero or quantitative apartness decision for the original evaluation. -/
@[expose] def PolynomialReading.decision {input : CoherentNamed} {root : Sidecar input}
    {polynomial : CoefficientPolynomial} (reading : PolynomialReading root polynomial) :
    Division.Prepared.Decision (Horner.polynomialEval polynomial input) :=
  reading.resolved.decision

namespace PolynomialReading

/-- The original reading and the zero identity returned by its actual decision. -/
abbrev Zero {input : CoherentNamed} (root : Sidecar input) (polynomial : CoefficientPolynomial) :=
  (reading : PolynomialReading root polynomial) ×
    {identity : ZeroIdentity (Horner.polynomialEval polynomial input) // reading.decision = .excluded identity}

/-- The original reading and the apart denominator returned by its actual decision. -/
abbrev Nonzero {input : CoherentNamed} (root : Sidecar input) (polynomial : CoefficientPolynomial) :=
  (reading : PolynomialReading root polynomial) ×
    {apart : Division.Prepared (Horner.polynomialEval polynomial input) // reading.decision = .prepared apart}

/-- Separate the two exact decisions while retaining the actual computation and returned evidence. -/
def classify {input : CoherentNamed} {root : Sidecar input} {polynomial : CoefficientPolynomial}
    (reading : PolynomialReading root polynomial) : Sum (Zero root polynomial) (Nonzero root polynomial) :=
  match decided : reading.decision with
  | .excluded zero => .inl ⟨reading, zero, decided⟩
  | .prepared apart => .inr ⟨reading, apart, decided⟩

end PolynomialReading

set_option genInjectivity false in
/-- Two consecutive geometric observation states on the actual reduced coefficient evaluation.

The presentation computes each remainder sample directly from the original
parameter sample. The comparison still refers to the original unreduced
Horner evaluation.
-/
structure PolynomialObservation {input : CoherentNamed} (root : Sidecar input)
    (polynomial : CoefficientPolynomial) where
  /-- One execution of the original division by the parameter annihilator. -/
  division : {result : DensePolynomial.DivResult polynomial root.polynomial //
    result = polynomial.divMod root.polynomial}
  /-- The original remainder has positive degree. -/
  degree : 0 < division.val.remainder.natDegree
  /-- The geometric presentation reads the actual reduced polynomial on each original parameter sample. -/
  presentation : {value : GeometricApproximation //
    value = Evaluation.evaluate division.val.remainder root.residual.source}
  /-- The same channel evaluates the original unreduced polynomial. -/
  agrees : NamedEquivalent (Horner.polynomialEval polynomial input).name presentation.val.toApproximation.toNamed
  /-- The actual first observation of the retained presentation. -/
  initial : Preparation.Observation presentation.val (Horner.polynomialEval polynomial input) agrees
  /-- The first observation is the original initial inspection on that presentation. -/
  initial_eq : initial = Preparation.inspectInitial presentation.val (Horner.polynomialEval polynomial input) agrees

constructive_injectivity PolynomialObservation

namespace PolynomialObservation

/-- The second observation of the same presentation after one canonical refinement of its original state. -/
abbrev Refined {input : CoherentNamed} {root : Sidecar input} {polynomial : CoefficientPolynomial}
    (observed : PolynomialObservation root polynomial) :=
  {next : Preparation.Observation observed.presentation.val (Horner.polynomialEval polynomial input)
      observed.agrees observed.initial.state.advance //
    next = Preparation.inspectAt observed.presentation.val (Horner.polynomialEval polynomial input)
      observed.agrees observed.initial.state.advance}

set_option genInjectivity false in
/-- A direct scaled-ball certificate retains the complete observation whose actual result it uses. -/
structure Apart {source : GeometricApproximation} {channel : CoherentNamed}
    {agrees : NamedEquivalent channel.name source.toApproximation.toNamed} {state : Preparation.State source}
    (observation : Preparation.Observation source channel agrees state) : Type 1 where
  /-- The observed ball is separated from zero. -/
  separated : Preparation.Separated observation.ball
  /-- The quantitative prepared denominator constructed from the observed ball. -/
  prepared : Division.Prepared channel
  /-- The prepared denominator is built directly from this observation's state, ball and readback. -/
  computed : prepared = Preparation.fromBall source channel agrees observation.state
    observation.ball observation.readback separated
  /-- The observation's outcome is this exact prepared branch. -/
  outcome_eq : observation.outcome = .prepared separated prepared computed

end PolynomialObservation

set_option genInjectivity false in
/-- A complete exact test, optionally preceded by direct apartness observations on the original remainder.

The constant branch and inconclusive geometric branches use the same
retained coefficient division for the original exact reader.
-/
inductive PolynomialTest {input : CoherentNamed} (root : Sidecar input) (polynomial : CoefficientPolynomial) where
  /-- A scalar remainder is passed directly to the original exact reader. -/
  | scalar (reading : PolynomialReading root polynomial) (degree : reading.division.remainder.natDegree = 0)
  /-- The original initial retained observation certifies apartness. -/
  | initial (observed : PolynomialObservation root polynomial) (apart : PolynomialObservation.Apart observed.initial)
  /-- After one inconclusive initial observation, the retained refinement certifies apartness. -/
  | refined (observed : PolynomialObservation root polynomial) (before : ¬ Preparation.Separated observed.initial.ball)
      (before_eq : observed.initial.outcome = .inconclusive before) (next : observed.Refined)
      (apart : PolynomialObservation.Apart next.val)
  /-- Both observations are inconclusive, so the original exact reader uses the same retained division. -/
  | exact (observed : PolynomialObservation root polynomial) (before : ¬ Preparation.Separated observed.initial.ball)
      (before_eq : observed.initial.outcome = .inconclusive before) (next : observed.Refined)
      (after : ¬ Preparation.Separated next.val.ball) (after_eq : next.val.outcome = .inconclusive after)
      (reading : PolynomialReading root polynomial) (division_eq : reading.division = observed.division.val)

constructive_injectivity PolynomialTest

/-- Resolve the original polynomial after at most one direct geometric remainder refinement.

The initial and refined observations are sufficient tests only. Their
failure resumes the full original coefficient reader on the same division.
-/
def testPolynomial {input : CoherentNamed} (root : Sidecar input) (polynomial : CoefficientPolynomial) :
    PolynomialTest root polynomial :=
  let division := polynomial.divMod root.polynomial
  if scalar : division.remainder.natDegree = 0 then
    .scalar (readPolynomialDivision root polynomial division rfl) scalar
  else
    let residual := root.residual
    let presentation := Evaluation.evaluate division.remainder residual.source
    let channel := Horner.polynomialEval polynomial input
    let agrees := (CoherentEvaluation.remainder_agrees division rfl input residual.source residual.equivalent
      root.equation).trans
        (CoherentEvaluation.evaluate_agrees division.remainder input residual.source residual.equivalent)
    let initial := Preparation.inspectInitial presentation channel agrees
    let observed : PolynomialObservation root polynomial :=
      ⟨⟨division, rfl⟩, Nat.zero_lt_of_ne_zero scalar, ⟨presentation, rfl⟩, agrees, initial, rfl⟩
    match before_eq : observed.initial.outcome with
    | .prepared separated prepared ready => .initial observed ⟨separated, prepared, ready, before_eq⟩
    | .inconclusive before =>
      let next : observed.Refined := ⟨Preparation.inspectAt presentation channel agrees initial.state.advance, rfl⟩
      match after_eq : next.val.outcome with
      | .prepared separated prepared ready =>
        .refined observed before before_eq next ⟨separated, prepared, ready, after_eq⟩
      | .inconclusive after =>
        .exact observed before before_eq next after after_eq (readPolynomialDivision root polynomial division rfl) rfl

namespace PolynomialTest

/-- Read the decision retained by the same original coefficient or geometric test. -/
@[expose] def decision {input : CoherentNamed} {root : Sidecar input} {polynomial : CoefficientPolynomial} :
    PolynomialTest root polynomial → Division.Prepared.Decision (Horner.polynomialEval polynomial input)
  | .scalar reading _ | .exact _ _ _ _ _ _ reading _ => reading.decision
  | .initial _ apart | .refined _ _ _ _ apart => .prepared apart.prepared

/-- A completed test and its actual original evaluation's zero identity. -/
abbrev Zero {input : CoherentNamed} (root : Sidecar input) (polynomial : CoefficientPolynomial) :=
  (test : PolynomialTest root polynomial) ×
    {identity : ZeroIdentity (Horner.polynomialEval polynomial input) // test.decision = .excluded identity}

/-- A completed test and its actual prepared nonzero denominator on the original evaluation. -/
abbrev Nonzero {input : CoherentNamed} (root : Sidecar input) (polynomial : CoefficientPolynomial) :=
  (test : PolynomialTest root polynomial) ×
    {apart : Division.Prepared (Horner.polynomialEval polynomial input) // test.decision = .prepared apart}

/-- Separate both exact outcomes and retain the same test and its actual evidence. -/
def classify {input : CoherentNamed} {root : Sidecar input} {polynomial : CoefficientPolynomial}
    (test : PolynomialTest root polynomial) : Sum (Zero root polynomial) (Nonzero root polynomial) :=
  match computed : test.decision with
  | .excluded zero => .inl ⟨test, zero, computed⟩
  | .prepared apart => .inr ⟨test, apart, computed⟩

end PolynomialTest

end Purelib.Approximation.Gaussian.Provenance.Algebraic.Sidecar

end
