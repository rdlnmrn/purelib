module

public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
public import Purelib.Approximation.Gaussian.Provenance.Algebraic
public import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Algebraic provenance for the actual coherent Horner evaluation

The finite coefficient traversal keeps the original input sidecar, exact
coefficient sidecars, and each actual product and sum sidecar. Its final
sidecar is indexed by the original coherent Horner evaluation itself.
-/

public section

namespace Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)

set_option genInjectivity false in
/-- The original sidecars at every finite Horner coefficient step.

Each retained scalar is the exact original coefficient; the product consumes
the same original input and accumulator sidecars; and the sum consumes that
same retained product and scalar. The tail is indexed by that exact sum.
-/
inductive Trace {input : CoherentNamed} (source : Sidecar input) :
    {accumulator : CoherentNamed} → Sidecar accumulator → List Canonical → Type 2 where
  /-- The empty coefficient table retains the supplied original accumulator. -/
  | done {accumulator : CoherentNamed} (current : Sidecar accumulator) : Trace source current []
  /-- One coefficient step retains its scalar, product, sum and exact original tail. -/
  | step {accumulator : CoherentNamed} {current : Sidecar accumulator}
      {coefficient : Canonical} {remaining : List Canonical}
      (scalar : Sidecar (Coherence.exact coefficient))
      (scalar_eq : scalar = Sidecar.ofRational (RationalSidecar.exact coefficient))
      (product : Sidecar (accumulator.mul input)) (product_eq : product = current.mul source)
      (sum : Sidecar ((accumulator.mul input).add (Coherence.exact coefficient)))
      (sum_eq : sum = product.add scalar) (tail : Trace source sum remaining) :
      Trace source current (coefficient :: remaining)

constructive_injectivity Trace

namespace Trace

/-- Read the final original sidecar without replaying any retained coefficient step. -/
@[expose] def output {input : CoherentNamed} (source : Sidecar input) :
    {accumulator : CoherentNamed} → (current : Sidecar accumulator) →
    (coefficients : List Canonical) → Trace source current coefficients →
      Sidecar (Horner.horner input accumulator coefficients)
  | _, current, [], .done _ => current
  | _, _, _ :: remaining, .step _ _ _ _ sum _ tail => output source sum remaining tail

/-- Build each coefficient sidecar and arithmetic child exactly once in original Horner order. -/
@[expose] def build {input : CoherentNamed} (source : Sidecar input) :
    {accumulator : CoherentNamed} → (current : Sidecar accumulator) →
    (coefficients : List Canonical) → Trace source current coefficients
  | _, current, [] => .done current
  | _, current, coefficient :: remaining =>
      let scalar := Sidecar.ofRational (RationalSidecar.exact coefficient)
      let product := current.mul source
      let sum := product.add scalar
      .step scalar rfl product rfl sum rfl (build source sum remaining)

end Trace

set_option genInjectivity false in
/-- One original coefficient table, complete Horner sidecar trace and cached actual evaluation sidecar.

The input sidecar and coefficient polynomial remain indices. The cached output
is indexed by the original `polynomialEval` channel and is read from the same
stored trace, preserving all original arithmetic child records.
-/
structure Result {input : CoherentNamed} (source : Sidecar input) (polynomial : CoefficientPolynomial) where
  /-- Every actual coefficient step and its original sidecars. -/
  trace : Trace source (Sidecar.ofRational (RationalSidecar.exact 0)) polynomial.coeffs
  /-- The trace is the original finite Horner sidecar traversal. -/
  trace_eq : trace = Trace.build source (Sidecar.ofRational (RationalSidecar.exact 0)) polynomial.coeffs
  /-- The actual algebraic sidecar on the original coherent polynomial evaluation. -/
  output : Sidecar (Horner.polynomialEval polynomial input)
  /-- The output is read from the exact stored original trace. -/
  output_eq : output = trace.output source (Sidecar.ofRational (RationalSidecar.exact 0)) polynomial.coeffs

constructive_injectivity Result

/-- Construct and retain the original algebraic input's complete Horner evaluation once. -/
def evaluate {input : CoherentNamed} (source : Sidecar input) (polynomial : CoefficientPolynomial) :
    Result source polynomial :=
  let trace := Trace.build source (Sidecar.ofRational (RationalSidecar.exact 0)) polynomial.coeffs
  { trace := trace
    trace_eq := rfl
    output := trace.output source (Sidecar.ofRational (RationalSidecar.exact 0)) polynomial.coeffs
    output_eq := rfl }

end Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput

end
