module

public import Purelib.Dynamics.Interval.Markov.Cycle
public import Purelib.Dynamics.Interval.PeriodicOrbit
public import Purelib.Dynamics.Interval.Sharkovsky.CycleInput
public import Purelib.Polynomial.Dense.Derivative
import Purelib.Approximation.Gaussian.Name.Coherent.Conjugation
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Data.List.Map
import Purelib.Polynomial.Approximation.CoherentEvaluation
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
import Purelib.Polynomial.Dense.Rational.Ascending.Gaussian
import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Orbit multipliers and constructive hyperbolicity classification

For any periodic base channel `x_0` of a rational polynomial `P` with period
`n`, evaluates the exact dynamical multiplier `λ = (P^[n])'(x_0)` as an
admitted real algebraic channel, proves operational agreement with the explicit
chain-rule product `∏_{k=0}^{n-1} P'(P^[k](x_0))` and with `Q_n'(x_0) + 1`,
and classifies `λ` against `±1` via `Sidecar.compareOrder`.
-/

public section
namespace Purelib.Dynamics.Interval.Stability

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical ext)
open Purelib.Data.Gaussian.Cast.CoordinateTaylor (ofCoordinate)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial)
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.AlgebraicInput.RealSign (outputReal)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.RealOrder (Strict)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Provenance.Algebraic (Sidecar)
open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Dynamics.Interval.EndpointCover

/-- Abbreviation for dense Gaussian-coefficient polynomials. -/
abbrev GaussianPoly := Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial

/-- The dense rational derivative of the `n`-th iterate `P^[n]`. -/
def iterateDerivativeDense (polynomial : CoefficientPolynomial) (n : Nat) :
    Basic.CoordinatePolynomial :=
  Derivative.derivative (Ascending.ofAscending (iterate polynomial n))

/-- The dense Gaussian derivative of the `n`-th iterate `P^[n]`. -/
def multiplierPoly (polynomial : CoefficientPolynomial) (n : Nat) : GaussianPoly :=
  Map.Gaussian.gaussianPolynomial (iterateDerivativeDense polynomial n)

/-- The exact Gaussian derivative polynomial of a rational polynomial `P`. -/
def stepDerivativePoly (polynomial : CoefficientPolynomial) : GaussianPoly :=
  Map.Gaussian.gaussianPolynomial (Derivative.derivative (Ascending.ofAscending polynomial))

/-- Explicit scalar chain-rule product `∏_{k=0}^{n-1} P'(P^[k](z))`. -/
@[expose] def scalarChainProduct (polynomial : CoefficientPolynomial) :
    Nat → Canonical → Canonical
  | 0, _ => 1
  | n + 1, z =>
    (stepDerivativePoly polynomial).eval ((gaussianTable (iterate polynomial n)).eval z) *
      scalarChainProduct polynomial n z

/-- Explicit coherent Horner chain-rule product `∏_{k=0}^{n-1} P'(P^[k](x))`. -/
@[expose] def chainProduct (polynomial : CoefficientPolynomial) :
    Nat → CoherentNamed → CoherentNamed
  | 0, _ => Coherence.exact 1
  | n + 1, x =>
    (Horner.polynomialEval (stepDerivativePoly polynomial) (iterateChannel polynomial n x)).mul
      (chainProduct polynomial n x)

/-- Two Gaussian polynomials with identical evaluations have identical derivative evaluations. -/
theorem eval_derivative_eq_of_eval_eq
    {p q : GaussianPoly}
    (same : ∀ z : Canonical, p.eval z = q.eval z) (z : Canonical) :
    (Derivative.derivative p).eval z = (Derivative.derivative q).eval z := by
  have subZero : (p - q).isZero = true :=
    Dense.Gaussian.Extensionality.isZero_of_eval_eq_zero (p - q) (fun w => by
      rw [DensePolynomial.eval_sub, same w, sub_self])
  exact Derivative.eval_derivative_eq_of_sub_isZero subZero z

/-- A Gaussian polynomial that vanishes on every real rational coordinate is zero. -/
theorem isZero_of_real_eval_zero (p : GaussianPoly)
    (hReal : ∀ q : Rational, p.eval (ofCoordinate q) = 0) : p.isZero = true :=
  Dense.Gaussian.Extensionality.isZero_of_grid_zero p (fun pt hMem => by
    unfold Dense.Gaussian.Extensionality.gaussianProbePoints at hMem
    have ⟨k, _, hEq⟩ := Purelib.Data.List.Map.mem_map.mp hMem
    subst hEq
    have hNat : (k : Canonical) = ofCoordinate (k : Rational) := by
      apply ext
      · exact Gaussian.Cast.natCast_re k
      · exact Gaussian.Cast.natCast_im k
    rw [hNat]
    exact hReal (k : Rational))

/-- `gaussianPolynomial` commutes with `Derivative.derivative` on all Gaussian evaluations. -/
theorem eval_gaussian_derivative (p : Basic.CoordinatePolynomial) (z : Canonical) :
    (Map.Gaussian.gaussianPolynomial (Derivative.derivative p)).eval z =
      (Derivative.derivative (Map.Gaussian.gaussianPolynomial p)).eval z := by
  let lhs := Map.Gaussian.gaussianPolynomial (Derivative.derivative p)
  let rhs := Derivative.derivative (Map.Gaussian.gaussianPolynomial p)
  have subZ : (lhs - rhs).isZero = true :=
    isZero_of_real_eval_zero (lhs - rhs) (fun q => by
      rw [DensePolynomial.eval_sub]
      dsimp only [lhs, rhs]
      rw [Map.Gaussian.eval_gaussianPolynomial, Map.Gaussian.eval_derivative_gaussianPolynomial, sub_self])
  have hEv := DensePolynomial.eval_eq_zero_of_isZero subZ z
  rw [DensePolynomial.eval_sub] at hEv
  calc lhs.eval z = (lhs.eval z - rhs.eval z) + rhs.eval z := by
        apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im] <;> ring1
    _ = 0 + rhs.eval z := by rw [hEv]
    _ = rhs.eval z := by
        apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.zero_re, Canonical.zero_im] <;> ring1

/-- Gaussian evaluation of `gaussianTable p` agrees with `GaussianEvaluation.eval`. -/
private theorem gaussianTable_eval_eq (p : CoefficientPolynomial) (z : Canonical) :
    (gaussianTable p).eval z = GaussianEvaluation.eval p z := by
  change (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending p)).eval z = _
  exact Ascending.eval_gaussian_ofAscending p z

/-- The linear indeterminate polynomial `X` over `Canonical`. -/
private abbrev polyX : GaussianPoly := ⟨[1, 0]⟩

private theorem eval_polyX (z : Canonical) : polyX.eval z = z := by
  change ((0 * z + 1) * z + 0) = z
  apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.mul_re, Canonical.mul_im,
    Canonical.zero_re, Canonical.zero_im, Canonical.one_re, Canonical.one_im] <;> ring1

private theorem eval_derivative_polyX (z : Canonical) : (Derivative.derivative polyX).eval z = 1 := by
  change (0 * z + (1 : Canonical) * 1) = 1
  apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.mul_re, Canonical.mul_im,
    Canonical.zero_re, Canonical.zero_im, Canonical.one_re, Canonical.one_im] <;> ring1

/-- Commuting one extra application across `iterateMap`. -/
private theorem iterateMap_comm (f : Canonical → Canonical) :
    (k : Nat) → (w : Canonical) →
    Data.Function.iterateMap f k (f w) = f (Data.Function.iterateMap f k w)
  | 0, _ => rfl
  | k + 1, w => iterateMap_comm f k (f w)

/-- Evaluation of `multiplierPoly` at a real rational coordinate equals the embedded rational derivative. -/
theorem eval_multiplierPoly_real (polynomial : CoefficientPolynomial) (n : Nat) (x : Rational) :
    (multiplierPoly polynomial n).eval (ofCoordinate x) =
      ofCoordinate ((iterateDerivativeDense polynomial n).eval x) :=
  Map.Gaussian.eval_gaussianPolynomial (iterateDerivativeDense polynomial n) x

/-- Evaluation of `stepDerivativePoly` agrees with the derivative of the embedded polynomial. -/
theorem eval_stepDerivativePoly (polynomial : CoefficientPolynomial) (z : Canonical) :
    (stepDerivativePoly polynomial).eval z =
      (Derivative.derivative (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial))).eval z :=
  eval_gaussian_derivative (Ascending.ofAscending polynomial) z

/-- Exact scalar chain rule: `(P^[n])'(z) = ∏_{k=0}^{n-1} P'(P^[k](z))` at every Gaussian point `z`. -/
theorem eval_multiplierPoly_eq_chain (polynomial : CoefficientPolynomial) (n : Nat) (z : Canonical) :
    (multiplierPoly polynomial n).eval z = scalarChainProduct polynomial n z := by
  induction n with
  | zero =>
    rw [multiplierPoly, iterateDerivativeDense, eval_gaussian_derivative]
    have hId : ∀ w : Canonical, (gaussianTable (iterate polynomial 0)).eval w = polyX.eval w := fun w => by
      rw [gaussianTable_eval_eq, gaussianEval_iterate, eval_polyX]
      rfl
    rw [eval_derivative_eq_of_eval_eq hId z, eval_derivative_polyX]
    rfl
  | succ n ih =>
    rw [multiplierPoly, iterateDerivativeDense, eval_gaussian_derivative]
    have hComp : ∀ w : Canonical,
        (gaussianTable (iterate polynomial (n + 1))).eval w =
          (Dense.Gaussian.Substitution.Composition.compose (gaussianTable polynomial)
            (gaussianTable (iterate polynomial n))).eval w := fun w => by
      rw [Dense.Gaussian.Substitution.Composition.eval_compose, gaussianTable_eval_eq,
        gaussianTable_eval_eq, gaussianTable_eval_eq, gaussianEval_iterate, gaussianEval_iterate]
      exact iterateMap_comm (GaussianEvaluation.eval polynomial) n w
    rw [eval_derivative_eq_of_eval_eq hComp z,
      Dense.Gaussian.Substitution.Composition.derivative_compose]
    change (Derivative.derivative (gaussianTable polynomial)).eval
        ((gaussianTable (iterate polynomial n)).eval z) *
      (Derivative.derivative (gaussianTable (iterate polynomial n))).eval z =
      (stepDerivativePoly polynomial).eval ((gaussianTable (iterate polynomial n)).eval z) *
        scalarChainProduct polynomial n z
    rw [← eval_gaussian_derivative (Ascending.ofAscending polynomial),
      ← eval_gaussian_derivative (Ascending.ofAscending (iterate polynomial n))]
    exact congrArg ((stepDerivativePoly polynomial).eval ((gaussianTable (iterate polynomial n)).eval z) * ·) ih

/-- Exact scalar return derivative identity: `Q_n'(z) = (P^[n])'(z) - 1`. -/
theorem eval_returnDerivative_eq (polynomial : CoefficientPolynomial) (n : Nat) (z : Canonical) :
    (Derivative.derivative (returnTable polynomial n).gaussian).eval z =
      (multiplierPoly polynomial n).eval z - 1 := by
  let table := returnTable polynomial n
  have hSub : ∀ w : Canonical, table.gaussian.eval w =
      (gaussianTable (iterate polynomial n) - polyX).eval w := by
    have subZ : (table.gaussian - (gaussianTable (iterate polynomial n) - polyX)).isZero = true :=
      isZero_of_real_eval_zero _ (fun q => by
        rw [DensePolynomial.eval_sub, DensePolynomial.eval_sub, eval_polyX,
          table.gaussian_eq, table.dense_eq, table.ascending_eq]
        change (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending (returnAscending polynomial n))).eval
            (ofCoordinate q) -
          ((Map.Gaussian.gaussianPolynomial (Ascending.ofAscending (iterate polynomial n))).eval
              (ofCoordinate q) -
            ofCoordinate q) = 0
        rw [Map.Gaussian.eval_gaussianPolynomial, Map.Gaussian.eval_gaussianPolynomial,
          Ascending.eval_ofAscending, Ascending.eval_ofAscending,
          scalarEval_returnAscending, scalarEval_iterate]
        apply ext <;> simp only [ofCoordinate,
          Canonical.sub_re, Canonical.sub_im, Canonical.zero_re, Canonical.zero_im] <;> ring1)
    intro w
    have hZ := DensePolynomial.eval_eq_zero_of_isZero subZ w
    rw [DensePolynomial.eval_sub] at hZ
    calc table.gaussian.eval w
        = (table.gaussian.eval w - (gaussianTable (iterate polynomial n) - polyX).eval w) +
            (gaussianTable (iterate polynomial n) - polyX).eval w := by
            apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.sub_re, Canonical.sub_im] <;> ring1
      _ = 0 + (gaussianTable (iterate polynomial n) - polyX).eval w := by rw [hZ]
      _ = (gaussianTable (iterate polynomial n) - polyX).eval w := by
            apply ext <;> simp only [Canonical.add_re, Canonical.add_im, Canonical.zero_re, Canonical.zero_im] <;> ring1
  rw [eval_derivative_eq_of_eval_eq hSub z, Derivative.eval_derivative_sub, eval_derivative_polyX,
    multiplierPoly, iterateDerivativeDense, eval_gaussian_derivative]

/-- Geometric approximation evaluating `scalarChainProduct` pointwise on a source stream. -/
private def geomIter (polynomial : CoefficientPolynomial) :
    Nat → GeometricApproximation → GeometricApproximation
  | 0, src => src
  | n + 1, src => Evaluation.evaluate (gaussianTable polynomial) (geomIter polynomial n src)

private theorem geomIter_sample (polynomial : CoefficientPolynomial) (n : Nat)
    (src : GeometricApproximation) (k : Nat) :
    (geomIter polynomial n src).sample k =
      (gaussianTable (iterate polynomial n)).eval (src.sample k) := by
  induction n with
  | zero =>
    rw [gaussianTable_eval_eq, gaussianEval_iterate]
    rfl
  | succ n ih =>
    change (Evaluation.evaluate (gaussianTable polynomial) (geomIter polynomial n src)).sample k = _
    rw [Evaluation.evaluate_sample, ih, gaussianTable_eval_eq, gaussianTable_eval_eq,
      gaussianTable_eval_eq, gaussianEval_iterate, gaussianEval_iterate]
    exact (iterateMap_comm (GaussianEvaluation.eval polynomial) n (src.sample k)).symm

private def geomIter_agrees (polynomial : CoefficientPolynomial) :
    (n : Nat) → (x : CoherentNamed) → (src : GeometricApproximation) →
    NamedEquivalent x.name src.toApproximation.toNamed →
    NamedEquivalent (iterateChannel polynomial n x).name (geomIter polynomial n src).toApproximation.toNamed
  | 0, _, _, eq => eq
  | n + 1, x, src, eq => by
    have hLast : iterateChannel polynomial (n + 1) x =
        output polynomial (iterateChannel polynomial n x) :=
      (Itinerary.iterateMap_last (output polynomial) n x).symm
    exact hLast.symm ▸ CoherentEvaluation.evaluate_agrees (gaussianTable polynomial)
      (iterateChannel polynomial n x) (geomIter polynomial n src)
      (geomIter_agrees polynomial n x src eq)

private def geomChain (polynomial : CoefficientPolynomial) :
    Nat → GeometricApproximation → GeometricApproximation
  | 0, _ => GeometricApproximation.exact 1
  | n + 1, src =>
    (Evaluation.evaluate (stepDerivativePoly polynomial) (geomIter polynomial n src)).mul
      (geomChain polynomial n src)

private theorem geomChain_sample (polynomial : CoefficientPolynomial) (n : Nat)
    (src : GeometricApproximation) (k : Nat) :
    (geomChain polynomial n src).sample k = scalarChainProduct polynomial n (src.sample k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((Evaluation.evaluate (stepDerivativePoly polynomial) (geomIter polynomial n src)).mul
      (geomChain polynomial n src)).sample k = _
    rw [GeometricApproximation.mul_sample, Evaluation.evaluate_sample, geomIter_sample, ih]
    rfl

private def geomChain_agrees (polynomial : CoefficientPolynomial) :
    (n : Nat) → (x : CoherentNamed) → (src : GeometricApproximation) →
    NamedEquivalent x.name src.toApproximation.toNamed →
    NamedEquivalent (chainProduct polynomial n x).name (geomChain polynomial n src).toApproximation.toNamed
  | 0, _, _, _ => NamedEquivalent.refl _
  | n + 1, x, src, eq =>
    CoherentEvaluation.mul_agrees
      (Horner.polynomialEval (stepDerivativePoly polynomial) (iterateChannel polynomial n x))
      (chainProduct polynomial n x)
      (Evaluation.evaluate (stepDerivativePoly polynomial) (geomIter polynomial n src))
      (geomChain polynomial n src)
      (CoherentEvaluation.evaluate_agrees (stepDerivativePoly polynomial)
        (iterateChannel polynomial n x) (geomIter polynomial n src)
        (geomIter_agrees polynomial n x src eq))
      (geomChain_agrees polynomial n x src eq)

/-- Operational chain rule: `Horner.polynomialEval (multiplierPoly P n) x ≃ ∏_{k=0}^{n-1} P'(P^[k](x))`. -/
def multiplier_eq_chainProduct (polynomial : CoefficientPolynomial) (n : Nat) (x : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (multiplierPoly polynomial n) x).name
      (chainProduct polynomial n x).name := by
  let src := GeometricApproximation.ofNamed x.name
  let eqSrc : NamedEquivalent x.name src.toApproximation.toNamed := CoherentEvaluation.named_agrees x
  let evMul := Evaluation.evaluate (multiplierPoly polynomial n) src
  let a1 := CoherentEvaluation.evaluate_agrees (multiplierPoly polynomial n) x src eqSrc
  let a2 := geomChain_agrees polynomial n x src eqSrc
  have hSamples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    evMul.toApproximation (geomChain polynomial n src).toApproximation (fun k => by
      change evMul.sample k = (geomChain polynomial n src).sample k
      rw [Evaluation.evaluate_sample, geomChain_sample, eval_multiplierPoly_eq_chain])
  exact a1.trans (hSamples.toNamed.trans a2.symm)

/-- Operational return derivative identity: `Q_n'(x) ≃ λ - 1`. -/
def returnDerivative_eq_multiplier_sub_one (polynomial : CoefficientPolynomial) (n : Nat)
    (x : CoherentNamed) :
    NamedEquivalent (Horner.polynomialEval (Derivative.derivative (returnTable polynomial n).gaussian) x).name
      ((Horner.polynomialEval (multiplierPoly polynomial n) x).add (Coherence.exact 1).neg).name := by
  let src := GeometricApproximation.ofNamed x.name
  let eqSrc : NamedEquivalent x.name src.toApproximation.toNamed := CoherentEvaluation.named_agrees x
  let evRet := Evaluation.evaluate (Derivative.derivative (returnTable polynomial n).gaussian) src
  let evMul := Evaluation.evaluate (multiplierPoly polynomial n) src
  let oneSrc := GeometricApproximation.exact 1
  let aRet := CoherentEvaluation.evaluate_agrees
    (Derivative.derivative (returnTable polynomial n).gaussian) x src eqSrc
  let aMul := CoherentEvaluation.evaluate_agrees (multiplierPoly polynomial n) x src eqSrc
  let aNeg := CoherentEvaluation.neg_agrees (Coherence.exact 1) oneSrc (NamedEquivalent.refl _)
  let aSub := CoherentEvaluation.add_agrees
    (Horner.polynomialEval (multiplierPoly polynomial n) x) (Coherence.exact 1).neg
    evMul oneSrc.neg aMul aNeg
  have hSamples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    evRet.toApproximation (evMul.add oneSrc.neg).toApproximation (fun k => by
      change evRet.sample k = (evMul.add oneSrc.neg).sample k
      rw [Evaluation.evaluate_sample, GeometricApproximation.add_sample,
        GeometricApproximation.neg_sample, Evaluation.evaluate_sample,
        eval_returnDerivative_eq]
      rfl)
  exact aRet.trans (hSamples.toNamed.trans aSub.symm)

/-- Operational realness of exact rational constants `±1`. -/
private def exactOneReal :
    NamedEquivalent (Coherence.exact 1).name (Coherence.exact 1).conj.name := by
  have same : Canonical.conj 1 = 1 := by
    apply ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (same ▸ CoherentNamed.conj_exact 1).symm

private def exactNegOneReal :
    NamedEquivalent (Coherence.exact (-1)).name (Coherence.exact (-1)).conj.name := by
  have same : Canonical.conj (-1) = -1 := by
    apply ext
    · rfl
    · change -(0 : Rational) = 0; decide
  exact (same ▸ CoherentNamed.conj_exact (-1)).symm

set_option genInjectivity false in
/-- Exact hyperbolicity classification of a real periodic-orbit multiplier `λ` against `±1`. -/
inductive Hyperbolicity (lam : CoherentNamed) : Type 2 where
  /-- Strictly attracting: `-1 < λ < 1`. -/
  | attracting (gtNegOne : Strict (Coherence.exact (-1)) lam) (ltOne : Strict lam (Coherence.exact 1)) :
      Hyperbolicity lam
  /-- Strictly repelling with positive multiplier: `1 < λ`. -/
  | repellingPos (gtOne : Strict (Coherence.exact 1) lam) :
      Hyperbolicity lam
  /-- Strictly repelling with negative (orientation-reversing) multiplier: `λ < -1`. -/
  | repellingNeg (ltNegOne : Strict lam (Coherence.exact (-1))) :
      Hyperbolicity lam
  /-- Non-hyperbolic saddle-node / tangent multiplier: `λ ≃ 1`. -/
  | saddleNode (eqOne : NamedEquivalent lam.name (Coherence.exact 1).name) :
      Hyperbolicity lam
  /-- Non-hyperbolic period-doubling / flip multiplier: `λ ≃ -1`. -/
  | periodDoubling (eqNegOne : NamedEquivalent lam.name (Coherence.exact (-1)).name) :
      Hyperbolicity lam

constructive_injectivity Hyperbolicity

/-- Classify any real algebraic multiplier `λ` against `±1` via `Sidecar.compareOrder`. -/
def classifyHyperbolicity {lam : CoherentNamed} (lamOwner : Sidecar lam)
    (lamReal : NamedEquivalent lam.name lam.conj.name) : Hyperbolicity lam :=
  let oneOwner : Sidecar (Coherence.exact 1) := Sidecar.ofRational (RationalSidecar.exact 1)
  let negOneOwner : Sidecar (Coherence.exact (-1)) := Sidecar.ofRational (RationalSidecar.exact (-1))
  match (Sidecar.compareOrder lamOwner oneOwner lamReal exactOneReal).order with
  | .inl eqOne => .saddleNode eqOne
  | .inr (.inr gtOne) => .repellingPos gtOne
  | .inr (.inl ltOne) =>
    match (Sidecar.compareOrder negOneOwner lamOwner exactNegOneReal lamReal).order with
    | .inl eqNegOne => .periodDoubling eqNegOne.symm
    | .inr (.inl gtNegOne) => .attracting gtNegOne ltOne
    | .inr (.inr ltNegOne) => .repellingNeg ltNegOne

set_option genInjectivity false in
/-- Complete multiplier certificate for a periodic base point `x_0` of period `n`. -/
structure OrbitMultiplier (polynomial : CoefficientPolynomial) (n : Nat) (base : CoherentNamed) : Type 2 where
  /-- The exact multiplier channel `λ = (P^[n])'(x_0)`. -/
  value : CoherentNamed
  /-- Retained algebraic sidecar for `λ`. -/
  owner : Sidecar value
  /-- Operational realness of `λ`. -/
  real : NamedEquivalent value.name value.conj.name
  /-- Operational agreement with the explicit chain-rule product `∏_{k=0}^{n-1} P'(P^[k](x_0))`. -/
  chainRule : NamedEquivalent value.name (chainProduct polynomial n base).name
  /-- Operational agreement `Q_n'(x_0) ≃ λ - 1`. -/
  returnDerivativeEq :
    NamedEquivalent (Horner.polynomialEval (Derivative.derivative (returnTable polynomial n).gaussian) base).name
      (value.add (Coherence.exact 1).neg).name
  /-- Exact hyperbolicity classification against `±1`. -/
  hyperbolicity : Hyperbolicity value

constructive_injectivity OrbitMultiplier

/-- Construct the full `OrbitMultiplier` certificate from any algebraic real base point `x_0`. -/
def OrbitMultiplier.ofBase (polynomial : CoefficientPolynomial) (n : Nat) {base : CoherentNamed}
    (baseOwner : Sidecar base) (baseReal : NamedEquivalent base.name base.conj.name) :
    OrbitMultiplier polynomial n base :=
  let eval := Horner.AlgebraicInput.evaluate baseOwner (multiplierPoly polynomial n)
  let lam := Horner.polynomialEval (multiplierPoly polynomial n) base
  let lamReal := outputReal (iterateDerivativeDense polynomial n) base baseReal
  { value := lam
    owner := eval.output
    real := lamReal
    chainRule := multiplier_eq_chainProduct polynomial n base
    returnDerivativeEq := returnDerivative_eq_multiplier_sub_one polynomial n base
    hyperbolicity := classifyHyperbolicity eval.output lamReal }

/-- Construct the full `OrbitMultiplier` certificate for any `PeriodicOrbit`. -/
def OrbitMultiplier.ofPeriodicOrbit {input : Input} {period : Nat} {positive : 0 < period}
    {request rootRequest : Option Rational}
    (orb : PeriodicOrbit input period positive request rootRequest) :
    OrbitMultiplier input.polynomial period orb.base :=
  OrbitMultiplier.ofBase input.polynomial period orb.baseOwner orb.baseReal

/-- Construct the full `OrbitMultiplier` certificate for any `Markov.MarkovOrbit`. -/
def OrbitMultiplier.ofMarkovOrbit {polynomial : CoefficientPolynomial} {k : Nat}
    {partition : Markov.OrderedPartition k} {graph : Markov.MarkovGraph polynomial partition}
    {n : Nat} {pos : 0 < n} {cycle : Markov.AdmissibleCycle graph n pos}
    (orb : Markov.MarkovOrbit cycle) :
    OrbitMultiplier polynomial n orb.base :=
  OrbitMultiplier.ofBase polynomial n orb.baseOwner orb.baseReal

/-- Construct the full `OrbitMultiplier` certificate for any `Sharkovsky.MinimalOrbit`. -/
def OrbitMultiplier.ofMinimalOrbit {polynomial : CoefficientPolynomial} {period : Nat}
    (orb : Sharkovsky.MinimalOrbit polynomial period) :
    OrbitMultiplier polynomial period orb.base :=
  OrbitMultiplier.ofBase polynomial period orb.baseOwner orb.baseReal

/-- Every non-saddle-node hyperbolicity class (`λ ≠ 1`) certifies `Q_n'(x_0) ≠ 0` (strictly ordered against `0`). -/
def Hyperbolicity.neOne {lam : CoherentNamed} :
    Hyperbolicity lam →
    Option (Strict lam (Coherence.exact 1) ⊕ Strict (Coherence.exact 1) lam)
  | .attracting _ ltOne => some (.inl ltOne)
  | .repellingPos gtOne => some (.inr gtOne)
  | .repellingNeg ltNegOne =>
    let negOneLtOne : Strict (Coherence.exact (-1)) (Coherence.exact 1) :=
      { firstState := ()
        firstPersists := fun h => h
        secondState := ()
        secondPersists := fun h => h
        gap := 2
        positive := by decide
        lower := fun hx hy => by
          have hx' : _ = (-1 : Canonical) := hx
          have hy' : _ = (1 : Canonical) := hy
          rw [hx', hy']
          decide }
    some (.inl (ltNegOne.trans negOneLtOne))
  | .periodDoubling eqNegOne =>
    let negOneLtOne : Strict (Coherence.exact (-1)) (Coherence.exact 1) :=
      { firstState := ()
        firstPersists := fun h => h
        secondState := ()
        secondPersists := fun h => h
        gap := 2
        positive := by decide
        lower := fun hx hy => by
          have hx' : _ = (-1 : Canonical) := hx
          have hy' : _ = (1 : Canonical) := hy
          rw [hx', hy']
          decide }
    some (.inl (negOneLtOne.replaceFirst eqNegOne.symm).2.val)
  | .saddleNode _ => none

/-- When `λ ≠ 1`, the return derivative `Q_n'(x_0)` is strictly nonzero (`< 0` or `> 0`). -/
def OrbitMultiplier.returnDerivativeStrict {polynomial : CoefficientPolynomial} {n : Nat}
    {base : CoherentNamed} (m : OrbitMultiplier polynomial n base)
    (neOne : Strict m.value (Coherence.exact 1) ⊕ Strict (Coherence.exact 1) m.value) :
    Strict (Horner.polynomialEval (Derivative.derivative (returnTable polynomial n).gaussian) base)
      (Coherence.exact 0) ⊕
    Strict (Coherence.exact 0)
      (Horner.polynomialEval (Derivative.derivative (returnTable polynomial n).gaussian) base) :=
  match neOne with
  | .inl lamLtOne =>
    .inl ((Strict.negativeDifference lamLtOne).replaceFirst m.returnDerivativeEq.symm).2.val
  | .inr oneLtLam =>
    .inr ((Strict.positiveDifference oneLtLam).replaceSecond m.returnDerivativeEq.symm).2.val

end Purelib.Dynamics.Interval.Stability
end
