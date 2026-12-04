module

public import Purelib.Polynomial.Dense.Rational.Bounds.Inverse
import Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic
public import Purelib.Polynomial.Dense.Rational.Sign.Interval.Prepare

/-!
# Actual strict signs on computed inverse brackets

The original parameter polynomial and the original nonzero source sample
supply the retained coefficient bounds and a sufficient finite depth.
The same supplied state vector determines the actual image interval.
Its original source polynomial receives a genuine strict-sign margin;
neither a rational inverse nor a replacement scan is constructed.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic.Certificate

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Dense.Rational.Bounds

/-- Construct a source strict-sign certificate using one larger-root parameter modulus.

The initial parameter bracket refines the retained parameter root. Both
original coefficient folds, the actual source-cut observation and
the complete finite state vector are supplied caches. Monotonicity and
the original image containment derive the new interval's containment;
the computed positive tolerance and depth derive its strict margin.
All construction equalities transport only proofs, and the original
polynomial and target-cut owners remain indices.
-/
@[expose] def ofInverseBracketOfRefines
    {parameterPolynomial sourcePolynomial : Dense.Rational.Basic.CoordinatePolynomial}
    {cut : Rational} {root parameterRoot : Interval.Bounds} (initial : Bracket parameterPolynomial.eval cut)
    (parameterWithin : initial.interval.Refines parameterRoot)
    (parameterModulus sourceModulus : Horner)
    (parameter_eq : parameterModulus = Lipschitz.denseHornerSqBounds parameterPolynomial parameterRoot)
    (source_eq : sourceModulus = Lipschitz.denseHornerSqBounds sourcePolynomial root)
    (value : Rational) (value_eq : value = sourcePolynomial.eval cut) (nonzero : value ≠ 0)
    (requestSq toleranceSq : Rational) (positive : 0 < requestSq)
    (tolerance_eq : toleranceSq = Prepare.toleranceSq sourceModulus.slope value requestSq)
    (states : VectorData (Bracket parameterPolynomial.eval cut)
      (initial.sufficientDepth parameterModulus.slope toleranceSq + 1))
    (states_eq : states = initial.refine (initial.sufficientDepth parameterModulus.slope toleranceSq))
    (initialImage : initial.image.Refines root)
    (monotone : ∀ first last, initial.interval.Contains first → initial.interval.Contains last →
      first ≤ last → parameterPolynomial.eval first ≤ parameterPolynomial.eval last) :
    Certificate sourcePolynomial (Bracket.latest states).image := by
  have slope_eq : sourceModulus.slope = Lipschitz.denseEvalSqLipschitzBound sourcePolynomial root :=
    congrArg Horner.slope source_eq
  have nonnegative := (Lipschitz.denseHornerSqBounds_nonneg sourcePolynomial root).2
  rewrite [← slope_eq] at nonnegative
  have tolerancePositive := Prepare.toleranceSq_pos nonnegative nonzero positive
  have strictMargin := Prepare.toleranceSq_margin (requestSq := requestSq) nonnegative nonzero
  rewrite [← tolerance_eq] at tolerancePositive strictMargin
  have parametersRefine := initial.refine_latest_refines (initial.sufficientDepth parameterModulus.slope toleranceSq)
  rewrite [← states_eq] at parametersRefine
  have imageRefine := initial.image_refines (Bracket.latest states) parametersRefine monotone
  have refines : (Bracket.latest states).image.Refines root :=
    ⟨initialImage.1.trans imageRefine.1, imageRefine.2.trans initialImage.2⟩
  have imageBound := Inverse.image_width_sq_le_of_refines parameterPolynomial parameterRoot initial parameterWithin
    parameterModulus parameter_eq
    toleranceSq tolerancePositive states states_eq
  have radiusBound := (Interval.Radius.sampleRadiusSq_le_widthSq
    (Bracket.latest states).target_inside).trans imageBound
  exact ofRefinedSample cut value sourceModulus.slope toleranceSq value_eq slope_eq
    (Bracket.latest states).target_inside refines radiusBound strictMargin

/-- Construct a genuine source-polynomial strict-sign certificate on the same computed finite inverse bracket.

Both original coefficient folds, the actual source-cut observation and
the complete finite state vector are supplied caches. Monotonicity and
the original image containment derive the new interval's containment;
the computed positive tolerance and depth derive its strict margin.
All construction equalities transport only proofs, and the original
polynomial and target-cut owners remain indices.
-/
@[expose] def ofInverseBracket {parameterPolynomial sourcePolynomial : Dense.Rational.Basic.CoordinatePolynomial}
    {cut : Rational} {root : Interval.Bounds} (initial : Bracket parameterPolynomial.eval cut)
    (parameterModulus sourceModulus : Horner)
    (parameter_eq : parameterModulus = Lipschitz.denseHornerSqBounds parameterPolynomial initial.interval)
    (source_eq : sourceModulus = Lipschitz.denseHornerSqBounds sourcePolynomial root)
    (value : Rational) (value_eq : value = sourcePolynomial.eval cut) (nonzero : value ≠ 0)
    (requestSq toleranceSq : Rational) (positive : 0 < requestSq)
    (tolerance_eq : toleranceSq = Prepare.toleranceSq sourceModulus.slope value requestSq)
    (states : VectorData (Bracket parameterPolynomial.eval cut)
      (initial.sufficientDepth parameterModulus.slope toleranceSq + 1))
    (states_eq : states = initial.refine (initial.sufficientDepth parameterModulus.slope toleranceSq))
    (initialImage : initial.image.Refines root)
    (monotone : ∀ first last, initial.interval.Contains first → initial.interval.Contains last →
      first ≤ last → parameterPolynomial.eval first ≤ parameterPolynomial.eval last) :
    Certificate sourcePolynomial (Bracket.latest states).image := by
  have slope_eq : sourceModulus.slope = Lipschitz.denseEvalSqLipschitzBound sourcePolynomial root :=
    congrArg Horner.slope source_eq
  have nonnegative := (Lipschitz.denseHornerSqBounds_nonneg sourcePolynomial root).2
  rewrite [← slope_eq] at nonnegative
  have tolerancePositive := Prepare.toleranceSq_pos nonnegative nonzero positive
  have strictMargin := Prepare.toleranceSq_margin (requestSq := requestSq) nonnegative nonzero
  rewrite [← tolerance_eq] at tolerancePositive strictMargin
  have parametersRefine := initial.refine_latest_refines (initial.sufficientDepth parameterModulus.slope toleranceSq)
  rewrite [← states_eq] at parametersRefine
  have imageRefine := initial.image_refines (Bracket.latest states) parametersRefine monotone
  have refines : (Bracket.latest states).image.Refines root :=
    ⟨initialImage.1.trans imageRefine.1, imageRefine.2.trans initialImage.2⟩
  have imageBound := Inverse.image_width_sq_le parameterPolynomial initial parameterModulus parameter_eq
    toleranceSq tolerancePositive states states_eq
  have radiusBound := (Interval.Radius.sampleRadiusSq_le_widthSq
    (Bracket.latest states).target_inside).trans imageBound
  exact ofRefinedSample cut value sourceModulus.slope toleranceSq value_eq slope_eq
    (Bracket.latest states).target_inside refines radiusBound strictMargin

/-- The computed inverse-bracket certificate retains the same supplied original source-cut sample. -/
theorem ofInverseBracket_sample {parameterPolynomial sourcePolynomial : Dense.Rational.Basic.CoordinatePolynomial}
    {cut : Rational} {root : Interval.Bounds} {initial : Bracket parameterPolynomial.eval cut}
    {parameterModulus sourceModulus : Horner}
    {parameter_eq : parameterModulus = Lipschitz.denseHornerSqBounds parameterPolynomial initial.interval}
    {source_eq : sourceModulus = Lipschitz.denseHornerSqBounds sourcePolynomial root}
    {value : Rational} {value_eq : value = sourcePolynomial.eval cut} {nonzero : value ≠ 0}
    {requestSq toleranceSq : Rational} {positive : 0 < requestSq}
    {tolerance_eq : toleranceSq = Prepare.toleranceSq sourceModulus.slope value requestSq}
    {states : VectorData (Bracket parameterPolynomial.eval cut)
      (initial.sufficientDepth parameterModulus.slope toleranceSq + 1)}
    {states_eq : states = initial.refine (initial.sufficientDepth parameterModulus.slope toleranceSq)}
    {initialImage : initial.image.Refines root}
    {monotone : ∀ first last, initial.interval.Contains first → initial.interval.Contains last →
      first ≤ last → parameterPolynomial.eval first ≤ parameterPolynomial.eval last} :
    (ofInverseBracket initial parameterModulus sourceModulus parameter_eq source_eq value value_eq nonzero
      requestSq toleranceSq positive tolerance_eq states states_eq initialImage monotone).sample = cut := by
  dsimp only [ofInverseBracket]
  exact ofRefinedSample_sample

end Purelib.Polynomial.Dense.Rational.Sign.Interval.Basic.Certificate
