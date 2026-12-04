module

public import Purelib.RootIsolation.Residual.Multiplicity.Clearance.Coordinate
public import Purelib.RootIsolation.Residual.Multiplicity.Clearance.Interval
public import Purelib.Polynomial.Dense.Gaussian.Path.Bounds.CommonFactor
public import Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Uniform
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context.Cofactor
import Purelib.Polynomial.Dense.Gaussian.Factorization.Identity
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic

/-! # An original affine path equation from its retained common-factor root

A selected multiplicity factor supplies the same original cofactor and
stored root channel. The coordinate Euclidean quotients then transport its
root equation to the original Gaussian polynomial along the affine path.
-/

public section

namespace Purelib.RootIsolation.Residual.Multiplicity.Clearance.Coordinate

open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Path.Bounds.Basic (Data)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Basis.Context
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition.Compute (PositivePreprocessing)
open Purelib.Polynomial.Dense.Rational.Map.Gaussian (gaussianPolynomial)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner (polynomialEval polynomialEval_exact)

variable {polynomial : CoefficientPolynomial} {origin direction : Canonical} {span : Interval.Bounds}

/-- The selected original multiplicity factor divides the retained affine polynomial.

The selected position identifies the original prefix and suffix of the
normalized common-factor decomposition. Its cofactor multiplies the same
coordinate Euclidean cofactor to recover the original affine equation.
-/
private def affineCofactor (data : Data polynomial origin direction span)
    (common : GCD.BezoutResult data.realPolynomial data.imagPolynomial)
    (source : PositivePreprocessing (gaussianPolynomial common.gcd))
    (prepared : Preparation source.decomposition) (index : Fin prepared.entries.length) :
    {cofactor : CoefficientPolynomial // ∀ point,
      data.parameterPolynomial.eval point = (prepared.entries.get index).part.polynomial.eval point *
        cofactor.eval point} := by
  let position := Fin.cast (Basic.positiveContexts_length prepared.entries).symm index
  let selected := (Basic.positiveContexts prepared.entries).get position
  have focus : selected.focus = prepared.entries.get index :=
    (Basic.positiveContexts_get_focus prepared.entries position).trans (congrArg prepared.entries.get (Fin.ext rfl))
  let reduced := selected.singleCofactor source.decomposition
  let combined := Data.commonCofactor common
  refine ⟨reduced * combined, ?_⟩
  intro point
  have reduced_eq : (gaussianPolynomial common.gcd).eval point =
      (prepared.entries.get index).part.polynomial.eval point * reduced.eval point := by
    have exactNormalized := Gaussian.Factorization.Identity.eval_factorization
      (selected.focusFactorization source.decomposition prepared.entries_eq) point
    rewrite [DensePolynomial.eval_normalize, focus] at exactNormalized
    exact exactNormalized
  calc
    _ = (gaussianPolynomial common.gcd).eval point * combined.eval point := data.commonFactor_eval common point
    _ = ((prepared.entries.get index).part.polynomial.eval point * reduced.eval point) *
        combined.eval point := congrArg (fun value : Canonical => value * combined.eval point) reduced_eq
    _ = _ := by rewrite [DensePolynomial.eval_mul, Basic.mul_assoc]; rfl

/-- A retained root of the selected original multiplicity factor makes the original affine polynomial zero.

The operational equation uses the original root channel and its same
ambient box. Finite Horner bounds pay the composed affine cofactor on that
box before invoking the retained root's factor equation.
-/
private def affineRootEquation (data : Data polynomial origin direction span)
    (common : GCD.BezoutResult data.realPolynomial data.imagPolynomial)
    (source : PositivePreprocessing (gaussianPolynomial common.gcd))
    (prepared : Preparation source.decomposition) (index : Fin prepared.entries.length)
    {ambient : Purelib.Geometry.Rational.Box}
    {track : CoherentRoot.WindingOneTrack
      (prepared.entries.get index).part.polynomial ambient}
    (root : CoherentRoot.CertifiedName track) :
    Equivalence.NamedEquivalent (polynomialEval data.parameterPolynomial root.value).name
      (CoherentNamed.Coherence.exact 0).name :=
  let cofactor := affineCofactor data common source prepared index
  let bound := Gaussian.Bounds.Box.denseEvalNormBound cofactor.val ambient
  root.factor_zero data.parameterPolynomial cofactor.val cofactor.property bound
    (Gaussian.Bounds.Box.denseHornerNormBounds_nonneg cofactor.val ambient).1
    (fun sample => Gaussian.Bounds.Box.normSq_eval_le_denseEvalNormBound cofactor.val (root.sample_inside sample))

/-- Read the literal root channel of a selected original factor. -/
def rootChannel {entry : Gaussian.Multiplicity.Basis.Positive.PositiveEntry} {factor : Factor entry}
    (witness : IntervalRoot span factor) : CoherentNamed :=
  match witness with
  | .linear (data := linear) _ => CoherentNamed.Coherence.exact linear.point
  | .higher _ root _ => root.value

set_option genInjectivity false in
/-- A certified zero of the original Gaussian polynomial along the retained affine interval. -/
inductive AffineObstruction (data : Data polynomial origin direction span) : Type 1 where
  /-- Both path coordinates vanish at the displayed original parameter. -/
  | rational (point : Fraction.Rational) (inside : span.Contains point)
      (zero : polynomial.eval (Affine.line origin direction point) = 0)
  /-- A genuine root of an original multiplicity factor, with its same affine equation. -/
  | factor (common : GCD.BezoutResult data.realPolynomial data.imagPolynomial)
      (source : PositivePreprocessing (gaussianPolynomial common.gcd))
      (prepared : Preparation source.decomposition) (index : Fin prepared.entries.length)
      (witness : IntervalRoot span (prepared.factors.get index))
      (zero : Equivalence.NamedEquivalent (polynomialEval data.parameterPolynomial (rootChannel witness)).name
        (CoherentNamed.Coherence.exact 0).name)

/-- Convert the retained factor root into the actual affine root equation without isolating it again. -/
private def equationOfFactor (data : Data polynomial origin direction span)
    (common : GCD.BezoutResult data.realPolynomial data.imagPolynomial)
    (source : PositivePreprocessing (gaussianPolynomial common.gcd))
    (prepared : Preparation source.decomposition) (index : Fin prepared.entries.length)
    {factor : Factor (prepared.entries.get index)} (witness : IntervalRoot span factor) :
    Equivalence.NamedEquivalent (polynomialEval data.parameterPolynomial (rootChannel witness)).name
      (CoherentNamed.Coherence.exact 0).name := by
  cases witness with
  | @linear degree linear inverseNorm inverseNorm_eq inside =>
    let cofactor := affineCofactor data common source prepared index
    have polynomialZero : data.parameterPolynomial.eval linear.point = 0 :=
      (cofactor.property linear.point).trans (by rewrite [linear.root, Basic.zero_mul]; rfl)
    exact polynomialZero ▸ polynomialEval_exact data.parameterPolynomial linear.point
  | higher rootIndex root placement =>
    exact affineRootEquation data common source prepared index root

/-- Decide avoidance on the same affine interval, producing a paid finite cover or an actual root.

A positive existing floor returns its retained data. Otherwise the
original coordinate tables produce one extended gcd and one complete
original-factor inspection. Exact interval avoidance pays the same
coordinate cover, and the first root carries the original affine equation.
-/
def inspectAffine (data : Data polynomial origin direction span) :
    Sum {retained : Data polynomial origin direction span // 0 < retained.lowerBound} (AffineObstruction data) :=
  if positive : 0 < data.lowerBound then .inl ⟨data, positive⟩
  else
    let common := Dense.GCD.extendedGCD data.realPolynomial data.imagPolynomial
    match inspect common span with
    | .zero zero =>
      have readback : data.value span.lower = 0 := Basic.ext
        ((data.real_eval span.lower).symm.trans zero.1) ((data.imag_eval span.lower).symm.trans zero.2)
      .inr (.rational span.lower ⟨Fraction.Order.Basic.le_refl _, span.valid⟩
        ((data.value_eq span.lower).symm.trans readback))
    | .constant clearance => .inl (data.withCoordinateClearance clearance)
    | .positive source prepared =>
      match inspectInterval prepared span with
      | .inl apart =>
        .inl (data.withCoordinateClearance (ofApartPreparation common span source prepared apart))
      | .inr ⟨index, witness⟩ =>
        .inr (.factor common source prepared index witness (equationOfFactor data common source prepared index witness))

end Purelib.RootIsolation.Residual.Multiplicity.Clearance.Coordinate

end
