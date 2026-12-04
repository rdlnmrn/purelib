module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventZeroFactor
public import Purelib.Approximation.Gaussian.Provenance.Algebraic
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Reverse

/-! Algebraic candidate evaluation at an original characteristic event. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

private def hornerSidecar (input : CoherentNamed) (owner : Algebraic.Sidecar input) :
    (initial : CoherentNamed) → Algebraic.Sidecar initial → (coefficients : List Canonical) →
      Algebraic.Sidecar (Horner.horner input initial coefficients)
  | _, cached, [] => cached
  | _, cached, coefficient :: remaining =>
      hornerSidecar input owner _
        ((cached.mul owner).add (Algebraic.Sidecar.ofRational (RationalSidecar.exact coefficient))) remaining

/-- The unit coefficient retains its event owner without a generic elimination. -/
private def unitCoefficientSidecar {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (owner : Algebraic.Sidecar root.value) (coefficient : GaussianPolynomial)
    (unit : coefficient.coeffs = [1]) : Algebraic.Sidecar (eventCoefficient root coefficient).channel := by
  let one := owner.pow 0
  apply one.transport
  change Equivalence.NamedEquivalent (Horner.polynomialEval coefficient root.value).name
    (CoherentNamed.Coherence.exact 1).name
  unfold Horner.polynomialEval
  rw [unit, Horner.horner_cons, Horner.horner_nil]
  have product := Arithmetic.Mul.coherentMul_zero_left root.value
  have sum := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) root.value) (CoherentNamed.Coherence.exact 0)
    (CoherentNamed.Coherence.exact 1) (CoherentNamed.Coherence.exact 1)
    product (Equivalence.NamedEquivalent.refl _)
  exact sum.trans (Arithmetic.Add.coherentAdd_zero_left (CoherentNamed.Coherence.exact 1))

/-- Construct the algebraic arithmetic cache for an original event coefficient. -/
def coefficientSidecar {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (owner : Algebraic.Sidecar root.value) (coefficient : GaussianPolynomial) :
    Algebraic.Sidecar (eventCoefficient root coefficient).channel :=
  if unit : coefficient.coeffs = [1] then
    unitCoefficientSidecar root owner coefficient unit
  else
    hornerSidecar root.value owner _ (Algebraic.Sidecar.ofRational (RationalSidecar.exact 0)) coefficient.coeffs

/-- The unit coefficient reuses the retained event owner's constant-one polynomial cache. -/
theorem coefficientSidecar_unit_polynomial {q : GaussianPolynomial} {ambient : Box}
    {track : WindingOneTrack q ambient} (root : CertifiedName track) (owner : Algebraic.Sidecar root.value)
    (coefficient : GaussianPolynomial) (unit : coefficient.coeffs = [1]) :
    (coefficientSidecar root owner coefficient).polynomial = (owner.pow 0).polynomial := by
  have selected : coefficientSidecar root owner coefficient =
      unitCoefficientSidecar root owner coefficient unit := dite_eq_left unit
  exact congrArg (fun sidecar => sidecar.polynomial) selected

/-- Evaluate the original characteristic coefficient occurrences at one algebraic candidate.

The output retains the same event and candidate channels through the actual algebraic
arithmetic caches. It does not assert that the candidate is a root. -/
def eventCandidateSidecar {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (owner : Algebraic.Sidecar root.value)
    (spectral : Reading) (candidate : Algebraic.Sidecar spectral.channel) :
    (coefficients : List GaussianPolynomial) → Algebraic.Sidecar (eventPolynomial root spectral coefficients).channel
  | [] => Algebraic.Sidecar.ofRational (RationalSidecar.exact 0)
  | coefficient :: remaining =>
      (coefficientSidecar root owner coefficient).add
        (candidate.mul (eventCandidateSidecar root owner spectral candidate remaining))

/-- The candidate evaluation agrees with the same cached characteristic reading. -/
def eventCandidate_characteristic {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (spectral : Reading) :
    Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq spectral).channel.name
      (eventPolynomial root spectral view.table.coeffs.reverse).channel.name := by
  let original := characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq spectral
  let ascending := eventPolynomial root spectral view.table.coeffs.reverse
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq original.source.toApproximation
    ascending.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      dsimp only [original, ascending]
      rw [characteristicReadingAt_sample, eventPolynomial_sample, Purelib.Data.List.Reverse.reverse_reverse]
      rfl)
  exact original.agreement.trans (samples.toNamed.trans ascending.agreement.symm)

/-- Equivalent spectral readings preserve the same original characteristic-fibre evaluation. -/
def characteristicFibre_respects {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (left right : Reading)
    (same : Equivalence.NamedEquivalent left.channel.name right.channel.name) :
    Equivalence.NamedEquivalent
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq left).channel.name
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq right).channel.name :=
  (eventCandidate_characteristic root view table tableEq left).trans
    ((eventPolynomial_respects root left right same view.table.coeffs.reverse).trans
      (eventCandidate_characteristic root view table tableEq right).symm)

/-- Decide a candidate against the actual characteristic table at the retained algebraic event.

The returned resolution retains the complete constructed evaluation sidecar. A zero
decision certifies this candidate only; it does not claim candidate completeness or multiplicity. -/
def resolveEventCandidate {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (owner : Algebraic.Sidecar root.value)
    (spectral : Reading) (candidate : Algebraic.Sidecar spectral.channel) :=
  let evaluated := (eventCandidateSidecar root owner spectral candidate view.table.coeffs.reverse).transport
    (eventCandidate_characteristic root view table tableEq spectral)
  (evaluated, evaluated.resolve)

end Purelib.LinearAlgebra.SpectralFlow.Clusters
