module

public import Purelib.RootIsolation.Residual.Global.Comparison
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence

/-!
# Original winding-owner assignments of coherent root readings

An operational polynomial zero equation supplies arbitrarily small actual
sample residuals. A finite request chooses one such original sample and
localizes it using the retained elimination and complete isolation caches.
-/

public section

namespace Purelib.RootIsolation.Residual.Global.Assignment

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {input : FTA.Squarefree.Input polynomial}

/-- One positive residual threshold paying both inside localization and outside-square exclusion. -/
@[expose] def uniformResidualTarget (input : FTA.Squarefree.Input polynomial) (epsilon : Fraction.Rational) :
    Fraction.Rational :=
  min (insideResidualTarget input epsilon) (Residual.Global.Bounds.outsideResidualThreshold polynomial)

/-- The joint inside-and-outside threshold is positive for every positive localization request. -/
theorem uniformResidualTarget_positive {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    0 < uniformResidualTarget input epsilon :=
  Fraction.Order.Basic.lt_min (insideResidualTarget_pos input positive)
    (Residual.Global.Bounds.outsideResidualThreshold_pos input.degreePositive)

/-- A retained original sample index and its complete winding-owner assignment at the displayed radius request.

The source sample program, starting floor, squarefree input and request remain
indices. The assigned result uses exactly that original maximum-free sample;
its localization state, track, owner and distance bounds are all retained.
-/
@[expose] def LocalizedReading (input : FTA.Squarefree.Input polynomial) (source : GeometricApproximation)
    (start : Nat) (epsilon : Fraction.Rational) : Type :=
  (index : { index : Nat // start ≤ index }) × AssignedResult input (source.sample index.val) epsilon

namespace Preparation

/-- Localize an original root-reading sample by a finite polynomial-zero request and retained isolation caches.

The operational comparison computes an index above the supplied floor with
residual below the joint threshold. Leading-term exclusion places that same
sample inside the original large square, where retained Newton localization
returns its original finite owner and quantitative distance certificates.
-/
def localize (prepared : Preparation input) (source : GeometricApproximation)
    (zero : Equivalent (Geometric.polynomialEval polynomial source).toApproximation
      (GeometricApproximation.exact 0).toApproximation)
    (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    LocalizedReading input source start epsilon := by
  let target := uniformResidualTarget input epsilon
  have targetPositive : 0 < target := uniformResidualTarget_positive positive
  let comparison := zero.compare start 0 target targetPositive
  let sample := source.sample comparison.leftIndex
  have residual := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  change Gaussian.Norm.Basic.normSq
    ((Geometric.polynomialEval polynomial source).sample comparison.leftIndex -
      (GeometricApproximation.exact 0).sample comparison.rightIndex) < target at residual
  rw [Geometric.polynomialEval_sample, GeometricApproximation.exact_sample, Gaussian.Basic.sub_zero] at residual
  have inside : (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial).Contains sample := by
    by_cases contained : (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial).Contains sample
    · exact contained
    · have outside := Residual.Global.Bounds.outsideResidualThreshold_le input.degreeAtLeastTwo sample contained
      exact (not_lt_of_ge ((Fraction.Order.Basic.min_le_right _ _).trans outside) residual).elim
  have small : Gaussian.Norm.Basic.normSq (polynomial.eval sample) < insideResidualTarget input epsilon :=
    residual.trans_le (Fraction.Order.Basic.min_le_left _ _)
  exact ⟨⟨comparison.leftIndex, comparison.left_ge⟩, prepared.assignInside sample inside positive small⟩

/-- Localize actual canonical readings of a coherent polynomial root with its retained operational zero equation.

Synchronized Horner evaluation consumes the same original name readings.
Its operational comparison transports the supplied equation to the finite
sample localizer, retaining that name's actual sampled program and request.
-/
def localizeNamed (prepared : Preparation input) (value : CoherentNamed)
    (zero : NamedEquivalent (Horner.polynomialEval polynomial value).name (Name.Basic.Named.exact 0))
    (start : Nat) {epsilon : Fraction.Rational} (positive : 0 < epsilon) :
    LocalizedReading input (GeometricApproximation.ofNamed value.name) start epsilon := by
  let samples := GeometricApproximation.ofNamed value.name
  have evaluation := Geometric.polynomialEval_equivalent polynomial value samples
    (GeometricApproximation.ofNamed_equivalent value.name).symm
  have sampleZero := GeometricApproximation.equivalent_of_named _ _
    (evaluation.symm.trans (zero.trans (Geometric.exact_equivalent 0)))
  exact prepared.localize samples sampleZero start positive

end Preparation

end Purelib.RootIsolation.Residual.Global.Assignment
