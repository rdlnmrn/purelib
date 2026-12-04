module

public import Purelib.Approximation.Gaussian.Geometric.SignBracket
public import Purelib.Polynomial.Approximation.Gaussian.Residual.Localization
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
public import Purelib.Approximation.Gaussian.Provenance.PolynomialRoot
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Polynomial residuals from finite sign brackets

The original bracket's lower-endpoint samples form a real Gaussian channel.
Opposite endpoint signs and the polynomial's finite squared Lipschitz bound
give a geometric residual on those exact samples. The existing localization
constructor can select an original factor and root occurrence from it.
-/

public section
namespace Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric.SignBracket (channel sample source_sample channel_name)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Interval.SignBracket (Bracket)
open Purelib.Polynomial.Dense.Rational

/-- The squared residual of the lower endpoint is bounded by the squared endpoint-value difference. -/
private theorem lower_value_sq_le_difference {f : Fraction.Rational → Fraction.Rational}
    (bracket : Bracket f) : f bracket.interval.lower ^ 2 ≤
      (f bracket.interval.upper - f bracket.interval.lower) ^ 2 := by
  have negativeNonnegative : 0 ≤ -f bracket.interval.lower := by
    have h := Fraction.Order.Arithmetic.neg_le_neg_direct bracket.left
    rw [show -(0 : Fraction.Rational) = 0 by decide] at h
    exact h
  have negativeLeDifference : -f bracket.interval.lower ≤
      f bracket.interval.upper - f bracket.interval.lower := by
    have h := Fraction.Order.Arithmetic.sub_le_sub_right_direct bracket.right (f bracket.interval.lower)
    calc
      -f bracket.interval.lower = 0 - f bracket.interval.lower := by ring1
      _ ≤ f bracket.interval.upper - f bracket.interval.lower := h
  have squared := Fraction.Order.Arithmetic.pow_le_pow_direct negativeNonnegative negativeLeDifference 2
  calc
    f bracket.interval.lower ^ 2 = (-f bracket.interval.lower) ^ 2 := by ring1
    _ ≤ (f bracket.interval.upper - f bracket.interval.lower) ^ 2 := squared

/-- The finite sign bracket yields a quantitative residual on its unchanged coherent channel.

The polynomial is the existing coefficientwise Gaussian embedding of the
original rational polynomial. The explicit positive-degree proof licenses
the existing residual localization API, and the residual scale is the original
interval's finite squared Lipschitz bound times its squared width.
-/
def residualAt (polynomial : Basic.CoordinatePolynomial)
    (gaussian : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial)
    (same : gaussian = Map.Gaussian.gaussianPolynomial polynomial) (bracket : Bracket polynomial.eval)
    (degreePositive : 0 < gaussian.natDegree) : Residual gaussian (channel bracket) := by
  let slope := Bounds.Lipschitz.denseEvalSqLipschitzBound polynomial bracket.interval
  have slopeNonnegative : 0 ≤ slope :=
    (Bounds.Lipschitz.denseHornerSqBounds_nonneg polynomial bracket.interval).2
  have scaleNonnegative : 0 ≤ slope * bracket.interval.width ^ 2 :=
    Fraction.Order.Arithmetic.mul_nonneg_direct slopeNonnegative
      (Fraction.Order.Arithmetic.sq_nonneg_direct _)
  refine Residual.ofGeometric degreePositive (Geometric.SignBracket.source bracket) ?_
    (slope * bracket.interval.width ^ 2) scaleNonnegative ?_
  · rw [channel_name]
    exact Equivalence.NamedEquivalent.refl _
  · intro index
    let current := bracket.iterate index
    have refines := bracket.iterate_refines index
    have lowerInside : bracket.interval.Contains current.interval.lower :=
      ⟨refines.1, current.interval.valid.trans refines.2⟩
    have upperInside : bracket.interval.Contains current.interval.upper :=
      ⟨refines.1.trans current.interval.valid, refines.2⟩
    have lipschitz := Bounds.Lipschitz.eval_sub_sq_le polynomial bracket.interval lowerInside upperInside
    rw [source_sample]
    change Norm.Basic.normSq (gaussian.eval (Cast.CoordinateTaylor.ofCoordinate (sample bracket index))) ≤ _
    rw [same, Map.Gaussian.eval_gaussianPolynomial]
    change Norm.Basic.normSq (RationalEmbedding.realPoint
      (polynomial.eval (sample bracket index))) ≤ _
    rw [RationalEmbedding.normSq_realPoint]
    change polynomial.eval current.interval.lower ^ 2 ≤ _
    calc
      _ ≤ (polynomial.eval current.interval.upper - polynomial.eval current.interval.lower) ^ 2 :=
        lower_value_sq_le_difference current
      _ = (polynomial.eval current.interval.lower - polynomial.eval current.interval.upper) ^ 2 := by ring1
      _ ≤ slope * (current.interval.lower - current.interval.upper) ^ 2 := lipschitz
      _ = slope * current.interval.width ^ 2 := by
        change slope * (current.interval.lower - current.interval.upper) ^ 2 =
          slope * (current.interval.upper - current.interval.lower) ^ 2
        ring1
      _ = slope * quarterRadius (bracket.interval.width ^ 2) index := by
        rw [bracket.iterate_width_sq]
      _ = quarterRadius (slope * bracket.interval.width ^ 2) index := by
        rw [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        ring1

/-- Construct the residual for the original embedded rational polynomial. -/
def residual (polynomial : Basic.CoordinatePolynomial) (bracket : Bracket polynomial.eval)
    (degreePositive : 0 < (Map.Gaussian.gaussianPolynomial polynomial).natDegree) :
    Residual (Map.Gaussian.gaussianPolynomial polynomial) (channel bracket) :=
  residualAt polynomial (Map.Gaussian.gaussianPolynomial polynomial) rfl bracket degreePositive

/-- Select an actual polynomial-root owner linked to the bracket's original channel.

Localization decomposes the embedded polynomial and selects a dependent root
occurrence from its own retained factor family using the same residual samples.
The selected owner need not belong to an independently supplied root bank.
-/
def rootOwner (polynomial : Basic.CoordinatePolynomial) (bracket : Bracket polynomial.eval)
    (degreePositive : 0 < (Map.Gaussian.gaussianPolynomial polynomial).natDegree) :
    Provenance.PolynomialRoot.Sidecar (channel bracket) :=
  let retained := residual polynomial bracket degreePositive
  let preparation := retained.prepareLocalization
  Provenance.PolynomialRoot.Sidecar.ofSelection retained preparation preparation.select

/-- The selected bracket root retains the original embedded polynomial as its source owner. -/
theorem rootOwner_polynomial (polynomial : Basic.CoordinatePolynomial) (bracket : Bracket polynomial.eval)
    (degreePositive : 0 < (Map.Gaussian.gaussianPolynomial polynomial).natDegree) :
    (rootOwner polynomial bracket degreePositive).owner.polynomial = Map.Gaussian.gaussianPolynomial polynomial := by
  unfold rootOwner
  exact Provenance.PolynomialRoot.Sidecar.ofSelection_polynomial _ _ _

end Purelib.Polynomial.Approximation.Gaussian.Residual.SignBracket
