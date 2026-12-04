module

import Purelib.Approximation.Gaussian.Arithmetic.Mul

import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent

import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive

public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit

public import Purelib.RationalFunctions.Curve.Logarithm.Angular
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation

import Purelib.Approximation.Gaussian.Coherent.Additive

import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence

import Purelib.Approximation.Gaussian.Arithmetic.Distributive

import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws

public import Purelib.RationalFunctions.Curve.Logarithm.Admission
public import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
import Purelib.Data.Gaussian.Constants
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
public import Purelib.RationalFunctions.Curve.Conjugate.Coordinates
import Purelib.Integration.Program.Gaussian.Admission.Conjugate
import Purelib.Integration.Program.Gaussian.Rational
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Path.Primitive
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Data.List.Path
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Polynomial.Dense.Gaussian.Components
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Tactic.Ring

/-!
# The original norm-radius source on signed logarithm words

Actual physical cells retain their original curves, differentials, maps,
charts and source programs. Shared real norm-radius coefficient tables
supply their genuine scalar pullbacks; no source or endpoint-integral
identity is inferred from winding or an exponential kernel.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Rational

namespace Cell.Oriented

variable {curve : RationalCurve} {differential : Differential curve} {source target : BranchAt curve}

/-- Read the same original cell's physical parameter in the supplied normalized norm-radius tables.

The original signed map and retained scalar tables remain inputs. This
reader evaluates their genuine composition and constructs no curve,
map, derivative bank or source program.
-/
def radiusValue (numerator denominator : DensePolynomial Rational) (lowerValue factor : Rational)
    (cell : Oriented differential source target) (time : Rational) : Rational :=
  Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor
    ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re

/-- The normalized radius reader preserves the original physical map and all supplied scalar inputs. -/
theorem radiusValue_eq (numerator denominator : DensePolynomial Rational) (lowerValue factor : Rational)
    (cell : Oriented differential source target) (time : Rational) :
    radiusValue numerator denominator lowerValue factor cell time =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor
        ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re := by
  exact Eq.trans rfl rfl

/-- Read the original normalized formal radius tangent times the same actual signed map Jacobian.

Both radius derivative tables are supplied original caches. The physical
map's formal quotient-rule Jacobian keeps its true sign; no derivative
is inferred from an equality of point evaluations.
-/
def radiusTangent (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (factor : Rational) (cell : Oriented differential source target) (time : Rational) : Rational :=
  Quotient.normalizeTangent numerator denominator numeratorDerivative denominatorDerivative Primitive.unitInterval
    factor ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re *
      ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re

/-- The normalized tangent reader retains the actual original formal Jacobian and four supplied tables. -/
theorem radiusTangent_eq (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (factor : Rational) (cell : Oriented differential source target) (time : Rational) :
    radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor cell time =
      Quotient.normalizeTangent numerator denominator numeratorDerivative denominatorDerivative Primitive.unitInterval
        factor ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re *
          ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re := by
  exact Eq.trans rfl rfl

/-- The normalized radius begins at the actual original source branch parameter, for either retained orientation. -/
theorem radiusValue_first (numerator denominator : DensePolynomial Rational) (lowerValue factor : Rational)
    (cell : Oriented differential source target) :
    radiusValue numerator denominator lowerValue factor cell 0 =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor source.1 := by
  rewrite [radiusValue_eq]
  exact congrArg (fun point : Canonical =>
    Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor point.re) (first cell)

/-- The normalized radius ends at its actual target, including descending and zero-width endpoints. -/
theorem radiusValue_last (numerator denominator : DensePolynomial Rational) (lowerValue factor : Rational)
    (cell : Oriented differential source target) :
    radiusValue numerator denominator lowerValue factor cell 1 =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor target.1 := by
  rewrite [radiusValue_eq]
  exact congrArg (fun point : Canonical =>
    Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor point.re) (last cell)

/-- A retained backward cell reads the same original normalized radius at its complementary parameter. -/
theorem radiusValue_backward (numerator denominator : DensePolynomial Rational) (lowerValue factor : Rational)
    (cell : Cell differential source target) (reversed : Cell.Reversal cell)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    radiusValue numerator denominator lowerValue factor (backward cell reversed) time =
      radiusValue numerator denominator lowerValue factor (forward cell) (1 - time) := by
  rewrite [radiusValue_eq, radiusValue_eq]
  change Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor
    ((Cell.Reversal.map reversed).eval (Gaussian.Cast.Path.ofCoordinate time)).re = _
  rewrite [(Cell.Reversal.relation reversed time lower upper).2.1]
  rfl

/-- The actual reversed formal map gives the negative original normalized radius tangent at its complement. -/
theorem radiusTangent_backward
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational) (factor : Rational)
    (cell : Cell differential source target) (reversed : Cell.Reversal cell)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (backward cell reversed) time =
      -radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (forward cell) (1 - time) := by
  rewrite [radiusTangent_eq, radiusTangent_eq]
  change Quotient.normalizeTangent numerator denominator numeratorDerivative denominatorDerivative
    Primitive.unitInterval
    factor ((Cell.Reversal.map reversed).eval (Gaussian.Cast.Path.ofCoordinate time)).re *
      ((Cell.Reversal.map reversed).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re = _
  rewrite [(Cell.Reversal.relation reversed time lower upper).2.1,
    (Cell.Reversal.relation reversed time lower upper).2.2]
  dsimp only [forward, map]
  change _ * -((Cell.map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate (1 - time))).re = -(_ * _)
  ring1

/-- The actual original logarithmic source trace is its same normalized squared-radius pullback.

Original physical admission supplies the curve domain and point zero
exclusion. The actual map denominator makes its original formal Jacobian
real. Shared norm-radius coefficient/formal derivative caches then derive
the coefficient chain internally; no source, sample, output, endpoint
comparison or winding equation is a premise.
-/
theorem trace_radius (cell : Oriented differential source target)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (differential.tangent ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        curve.point ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
        (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) +
      Canonical.conj ((differential.tangent ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        curve.point ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
        (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) *
        radiusValue numerator denominator lowerValue factor cell time), 0⟩ : Canonical) *
        ⟨radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor cell time, 0⟩ := by
  have admission := (Cell.Oriented.admission cell) 0 time lower upper
  have real := (map cell).derivativeEval_real time (defined cell time lower upper)
  have jacobian : (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re, 0⟩ : Canonical) :=
    Canonical.ext rfl real
  have original := differential.normSq_coordinate_pullback conjugated radius numerator denominator
    numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal numeratorDerivativeOriginal
    denominatorDerivativeOriginal Primitive.unitInterval rfl rfl lowerValue upperValue factor
    ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re
    ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re ordered factorOriginal
    admission.1 admission.2.1
  rewrite [← jacobian] at original
  rewrite [radiusValue_eq, radiusTangent_eq]
  exact original

/-- A genuine cell's trace sample is paid by the same reference primitive at its actual branch endpoints.

Original signed-map admission, the internally derived radius coefficient
chain and true whole-cell C1 bounds supply the estimate. The actual
reference model, cell and primitive are adopted with their original
constructor equations. Both endpoint increments are derived from the
retained cell; no source-output or endpoint-integral relation is input.
-/
theorem radius_sample_le (cell : Oriented differential source target)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (reference : RefinementProgram) (coefficient : Rational → Canonical)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → coefficient time =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model])
    (inside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ radiusValue numerator denominator lowerValue factor cell time ∧
        radiusValue numerator denominator lowerValue factor cell time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 →
      radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor cell time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (radiusValue numerator denominator lowerValue factor cell x -
        radiusValue numerator denominator lowerValue factor cell y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (radiusValue numerator denominator lowerValue factor cell x -
        radiusValue numerator denominator lowerValue factor cell y -
          radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor cell y * (x - y)) ^ 2 ≤
        remainderBound * (x - y) ^ 4)
    (stage : Nat) (referenceCell : CellModel)
    (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Gaussian.Norm.Basic.normSq
      (referenceCell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval referenceCell.polynomial
        (⟨time, 0⟩ : Canonical) - coefficient time) ≤ referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Gaussian.Norm.Basic.normSq
      (actual.value.eval (⟨Quotient.normalize numerator denominator Primitive.unitInterval
          (-lowerValue) factor target.1, 0⟩ : Canonical) -
        actual.value.eval (⟨Quotient.normalize numerator denominator Primitive.unitInterval
          (-lowerValue) factor source.1, 0⟩ : Canonical) -
        (((primitive cell).program.model stage).integralSample +
          Canonical.conj ((primitive cell).program.model stage).integralSample)) ≤
      quarterRadius (4 * (tangentBound * reference.errorScale + 4 * (primitive cell).program.errorScale)) stage := by
  have tangentNonnegative := (Rat.Fraction.Order.Arithmetic.sq_nonneg_direct _).trans
    (tangent_le 0 (by decide) (by decide))
  have remainderNonnegative : 0 ≤ remainderBound := by
    have original := remainder 1 0 (by decide) (by decide) (by decide) (by decide)
    rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Rat.Fraction.Field.mul_one_direct] at original
    exact (Rat.Fraction.Order.Arithmetic.sq_nonneg_direct _).trans original
  have chain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      (differential.tangent ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
          curve.point ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
          (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) +
        Canonical.conj ((differential.tangent ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
          curve.point ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
          (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)) =
        coefficient (radiusValue numerator denominator lowerValue factor cell time) *
          (⟨radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor cell time, 0⟩ :
            Canonical) := by
    have contained := inside time lower upper
    rewrite [kernel _ contained.1 contained.2]
    exact trace_radius cell conjugated radius numerator denominator numeratorDerivative denominatorDerivative
      numeratorOriginal denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal
      lowerValue upperValue factor ordered factorOriginal time lower upper
  have estimate := (admits cell singletons).trace_reparameterization_cell_sample_le
    (source := (primitive cell).program)
    (first := fun time => (differential.tangent ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
      curve.point ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
        (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time))
    (second := coefficient) (reference := reference)
    (radiusValue numerator denominator lowerValue factor cell)
    (radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor cell)
    inside tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder chain stage referenceCell referenceOriginal referencePaid
  dsimp only at estimate
  have originalValue := congrArg
    (fun retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => retained.value)
    actualOriginal
  rewrite [← originalValue, radiusValue_first, radiusValue_last] at estimate
  exact estimate

/-- A genuine signed source cell uses the common radius primitive at its actual physical endpoints.

The original map admission derives both endpoint denominator exclusions.
The same original reference primitive and C1 payment give the estimate;
only the retained radius tables are read through their physical norm law.
This form preserves actual points across distinct curve/chart seams.
-/
theorem radius_point_sample_le (cell : Oriented differential source target)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (reference : RefinementProgram) (coefficient : Rational → Canonical)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → coefficient time =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model])
    (inside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ radiusValue numerator denominator lowerValue factor cell time ∧
        radiusValue numerator denominator lowerValue factor cell time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 →
      radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor cell time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (radiusValue numerator denominator lowerValue factor cell x -
        radiusValue numerator denominator lowerValue factor cell y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (radiusValue numerator denominator lowerValue factor cell x -
        radiusValue numerator denominator lowerValue factor cell y -
          radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor cell y * (x - y)) ^ 2 ≤
        remainderBound * (x - y) ^ 4)
    (stage : Nat) (referenceCell : CellModel)
    (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Gaussian.Norm.Basic.normSq
      (referenceCell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval referenceCell.polynomial
        (⟨time, 0⟩ : Canonical) - coefficient time) ≤ referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Gaussian.Norm.Basic.normSq
      (actual.value.eval (⟨factor * (Gaussian.Norm.Basic.normSq (curve.point target.1) + -lowerValue), 0⟩ : Canonical) -
        actual.value.eval
          (⟨factor * (Gaussian.Norm.Basic.normSq (curve.point source.1) + -lowerValue), 0⟩ : Canonical) -
        (((primitive cell).program.model stage).integralSample +
          Canonical.conj ((primitive cell).program.model stage).integralSample)) ≤
      quarterRadius (4 * (tangentBound * reference.errorScale + 4 * (primitive cell).program.errorScale)) stage := by
  have firstDefined := (admission cell 0 0 (by decide) (by decide)).1
  have lastDefined := (admission cell 0 1 (by decide) (by decide)).1
  rewrite [first cell] at firstDefined
  rewrite [last cell] at lastDefined
  have original := radius_sample_le cell conjugated radius numerator denominator
    numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
    numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
    reference coefficient kernel singletons inside tangentBound displacementBound remainderBound
    tangent_le displacement remainder stage referenceCell referenceOriginal referencePaid actual actualOriginal
  rewrite [normSq_normalize_point curve numerator denominator numeratorOriginal denominatorOriginal
    Primitive.unitInterval rfl rfl (-lowerValue) factor target.1 lastDefined,
    normSq_normalize_point curve numerator denominator numeratorOriginal denominatorOriginal
      Primitive.unitInterval rfl rfl (-lowerValue) factor source.1 firstDefined] at original
  exact original

end Cell.Oriented

namespace Word.Oriented

variable {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}

/-- The original normalized endpoint reads the same retained physical squared norm.

The actual curve denominator exclusion and retained norm coefficient
tables identify its normalized scalar. The genuine reference span and
its cached reciprocal then recover the physical endpoint without
rebuilding any curve, map or polynomial cache.
-/
theorem radius_endpoint (numerator denominator : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (lowerValue upperValue factor parameter endpoint value : Rational)
    (ordered : lowerValue < upperValue) (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (defined : curve.denominatorAt parameter ≠ 0)
    (valueOriginal : value = Gaussian.Norm.Basic.normSq (curve.point parameter))
    (endpointOriginal : endpoint =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor parameter) :
    value = lowerValue + (upperValue - lowerValue) * endpoint := by
  have normalized := curve.normSq_normalize_point numerator denominator numeratorOriginal denominatorOriginal
    Primitive.unitInterval rfl rfl (-lowerValue) factor parameter defined
  rewrite [← valueOriginal] at normalized
  rewrite [endpointOriginal.trans normalized, factorOriginal]
  have reciprocal := Rat.Fraction.Field.div_mul_cancel_of_ne 1 (upperValue - lowerValue)
    (Arithmetic.sub_pos_direct ordered).ne'
  calc
    value = lowerValue + ((1 / (upperValue - lowerValue)) * (upperValue - lowerValue)) *
        (value + -lowerValue) := by rewrite [reciprocal]; ring1
    _ = _ := by ring1

/-- Actual signed source samples telescope against one retained norm-radius primitive along their original word.

Every bounded occurrence supplies its genuine singleton source model and
whole-cell normalized radius bounds. The coefficient chain is derived
from the same original curve, differential and formal tables. The same
primitive supplies both sides of every shared endpoint, so no intermediate
source equality or desired cancellation is assumed.
-/
theorem radius_sample_le (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (reference : RefinementProgram) (coefficient : Rational → Canonical)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → coefficient time =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (stage : Nat) (referenceCell : CellModel)
    (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Gaussian.Norm.Basic.normSq
      (referenceCell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval referenceCell.polynomial
        (⟨time, 0⟩ : Canonical) - coefficient time) ≤ referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Gaussian.Norm.Basic.normSq
      (actual.value.eval (⟨Quotient.normalize numerator denominator Primitive.unitInterval
          (-lowerValue) factor (terminal word).1, 0⟩ : Canonical) -
        actual.value.eval (⟨Quotient.normalize numerator denominator Primitive.unitInterval
          (-lowerValue) factor source.1, 0⟩ : Canonical) -
        (Gaussian.Norm.Sum.Basic.gaussianSum (word.readSteps
            (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample)) +
          Canonical.conj (Gaussian.Norm.Sum.Basic.gaussianSum (word.readSteps
            (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample))))) ≤
      (word.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
        (word.positions.map (fun index => quarterRadius
          (4 * (tangentBound index * reference.errorScale +
            4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)) stage)) := by
  let potential (branch : BranchAt curve) : Canonical :=
    actual.value.eval (⟨Quotient.normalize numerator denominator Primitive.unitInterval
      (-lowerValue) factor branch.1, 0⟩ : Canonical)
  let sample {first last : BranchAt curve} (cell : Cell.Oriented differential first last) : Canonical :=
    ((Cell.Oriented.primitive cell).program.model stage).integralSample
  have estimate := Gaussian.Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum word.positions
    (fun index => potential (word.targetIndex index) - potential (word.sourceIndex index))
    (fun index => sample (word.step index) + Canonical.conj (sample (word.step index)))
    (fun index => quarterRadius (4 * (tangentBound index * reference.errorScale +
      4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)) stage)
    (fun index _ => Cell.Oriented.radius_sample_le (word.step index) conjugated radius
      numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      reference coefficient kernel (singletons index) (inside index)
      (tangentBound index) (displacementBound index) (remainderBound index)
      (tangent_le index) (displacement index) (remainder index)
      stage referenceCell referenceOriginal referencePaid actual actualOriginal)
  have endpointSum : Gaussian.Norm.Sum.Basic.gaussianSum
      (word.positions.map (fun index => potential (word.targetIndex index) - potential (word.sourceIndex index))) =
        potential (terminal word) - potential source := by
    rewrite [word.map_positions (fun {first last} _ => potential last - potential first)]
    exact Gaussian.Norm.Sum.Basic.gaussianSum_path_differences potential word
  have conjugateSum : Gaussian.Norm.Sum.Basic.gaussianSum
      (word.positions.map (fun index => Canonical.conj (sample (word.step index)))) =
        Canonical.conj (Gaussian.Norm.Sum.Basic.gaussianSum (word.readSteps sample)) := by
    have mapped := Data.List.Map.map_map Canonical.conj
      (fun index => sample (word.step index)) word.positions
    exact (congrArg Gaussian.Norm.Sum.Basic.gaussianSum mapped.symm).trans
      ((Gaussian.Norm.Sum.Basic.gaussianSum_conj _).trans
        (congrArg Canonical.conj (congrArg Gaussian.Norm.Sum.Basic.gaussianSum (word.map_positions sample))))
  rewrite [endpointSum, ← Gaussian.Norm.Sum.Basic.gaussianSum_map_add,
    word.map_positions sample, conjugateSum] at estimate
  exact estimate

/-- The same original signed word telescopes its retained radius primitive at physical endpoint norms.

The source word estimate and every original admission, map and C1 payment
remain unchanged. Genuine endpoint domain evidence reads the same scalar
potential at actual physical points, ready to cancel across curve seams
without identifying anchored output owners or supplying a source equality.
-/
theorem radius_point_sample_le (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (reference : RefinementProgram) (coefficient : Rational → Canonical)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → coefficient time =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (stage : Nat) (referenceCell : CellModel)
    (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Gaussian.Norm.Basic.normSq
      (referenceCell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval referenceCell.polynomial
        (⟨time, 0⟩ : Canonical) - coefficient time) ≤ referenceCell.weightedAllowance)
    (actual : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (actualOriginal : actual =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (firstDefined : curve.denominatorAt source.1 ≠ 0)
    (lastDefined : curve.denominatorAt (terminal word).1 ≠ 0) :
    Gaussian.Norm.Basic.normSq
      (actual.value.eval
        (⟨factor * (Gaussian.Norm.Basic.normSq (curve.point (terminal word).1) + -lowerValue), 0⟩ : Canonical) -
        actual.value.eval
          (⟨factor * (Gaussian.Norm.Basic.normSq (curve.point source.1) + -lowerValue), 0⟩ : Canonical) -
        (Gaussian.Norm.Sum.Basic.gaussianSum (word.readSteps
            (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample)) +
          Canonical.conj (Gaussian.Norm.Sum.Basic.gaussianSum (word.readSteps
            (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample))))) ≤
      (word.positions.length : Rational) * Algebra.FiniteSum.Rational.Squares.coordinateSum
        (word.positions.map (fun index => quarterRadius
          (4 * (tangentBound index * reference.errorScale +
            4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)) stage)) := by
  let coordinate (branch : BranchAt curve) : Rational :=
    Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor branch.1
  let sourceCoefficient {first last : BranchAt curve} (cell : Cell.Oriented differential first last)
      (time : Rational) : Canonical :=
    (differential.tangent ((Cell.Oriented.map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
      curve.point ((Cell.Oriented.map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
      (Cell.Oriented.map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)
  have chain (index : Fin targets.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      sourceCoefficient (word.step index) time + Canonical.conj (sourceCoefficient (word.step index) time) =
        coefficient (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time) *
          (⟨Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) time, 0⟩ : Canonical) := by
    have contained := inside index time lower upper
    rewrite [kernel _ contained.1 contained.2]
    exact Cell.Oriented.trace_radius (word.step index) conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      time lower upper
  have original := RefinementProgram.Admits.trace_path_sample_le word
    (fun cell => (Cell.Oriented.primitive cell).program) sourceCoefficient
    (fun index => Cell.Oriented.admits (word.step index) (singletons index)) coordinate
    (fun index => Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index))
    (fun index => Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
      (word.step index))
    (fun index => Cell.Oriented.radiusValue_first numerator denominator lowerValue factor (word.step index))
    (fun index => Cell.Oriented.radiusValue_last numerator denominator lowerValue factor (word.step index))
    inside tangentBound displacementBound remainderBound tangent_le displacement remainder
    reference coefficient chain stage referenceCell referenceOriginal referencePaid actual actualOriginal
  dsimp only [coordinate] at original
  rewrite [normSq_normalize_point curve numerator denominator numeratorOriginal denominatorOriginal
    Primitive.unitInterval rfl rfl (-lowerValue) factor (Data.List.Path.terminal word).1 lastDefined,
    normSq_normalize_point curve numerator denominator numeratorOriginal denominatorOriginal
      Primitive.unitInterval rfl rfl (-lowerValue) factor source.1 firstDefined] at original
  exact original

/-- Equal actual endpoint radii give the same coordinate in the retained normalized radius tables.

The original denominator exclusions and coefficient-table equations identify
both scalar quotients with the genuine squared norms. Only these physical
values are compared; no source, primitive or anchored-output relation is an
input to this identity.
-/
theorem radius_coordinate_eq (numerator denominator : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (lowerValue factor first last : Rational)
    (firstDefined : curve.denominatorAt first ≠ 0) (lastDefined : curve.denominatorAt last ≠ 0)
    (sameRadius : Gaussian.Norm.Basic.normSq (curve.point first) =
      Gaussian.Norm.Basic.normSq (curve.point last)) :
    Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor first =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor last := by
  have firstPoint := normSq_coordinate_point curve numerator denominator
    numeratorOriginal denominatorOriginal first firstDefined
  have lastPoint := normSq_coordinate_point curve numerator denominator
    numeratorOriginal denominatorOriginal last lastDefined
  rewrite [Quotient.normalize_eq, Quotient.normalize_eq]
  change factor * (numerator.eval (0 + (1 - 0) * first) /
    denominator.eval (0 + (1 - 0) * first) + -lowerValue) =
      factor * (numerator.eval (0 + (1 - 0) * last) /
        denominator.eval (0 + (1 - 0) * last) + -lowerValue)
  rewrite [show (0 + (1 - 0) * first : Rational) = first by ring1,
    show (0 + (1 - 0) * last : Rational) = last by ring1, firstPoint, lastPoint, sameRadius]
  rfl

/-- Compare a saved signed-word source and its genuine zero-radius trace without replaying its FTC.

The supplied rational reference retains its actual computing-constructor
identity and whole-cell bounds, from which admission is derived internally.
Every stage uses the supplied original reference cell and dense primitive.
Equal actual endpoint radii cancel that same primitive; genuine signed
source admissions and C1 estimates pay the remaining whole-word trace.
The supplied Integral comparison, whole geometric source, trace and
materialized finite payment keep all original head, path, chart and output
owners. The payment's literal bound readback leaves no budget fold in the
operational reader.
-/
def radius_closed_outputs_ofObservations (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (expression : RationalPolynomial) (referenceLower referenceUpper referenceBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds expression referenceLower referenceUpper referenceBound)
    (reference : RefinementProgram)
    (referenceOriginal : reference = RefinementProgram.ofRational expression
      referenceLower referenceUpper referenceBound referenceBounds)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (referenceCell : Nat → CellModel)
    (referenceCellOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (firstDefined : curve.denominatorAt source.1 ≠ 0)
    (lastDefined : curve.denominatorAt (terminal word).1 ≠ 0)
    (sameRadius : Gaussian.Norm.Basic.normSq (curve.point source.1) =
      Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric trace : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (word.positions.length : Rational) * Squares.coordinateSum
      (word.positions.map (fun index => 4 * (tangentBound index * reference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)))) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name (CoherentNamed.Coherence.exact 0).name := by
  let coordinate (branch : BranchAt curve) : Rational :=
    Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor branch.1
  let coefficient {first last : BranchAt curve} (cell : Cell.Oriented differential first last)
      (time : Rational) : Canonical :=
    (differential.tangent ((Cell.Oriented.map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
      curve.point ((Cell.Oriented.map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
      (Cell.Oriented.map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)
  have chain (index : Fin targets.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      coefficient (word.step index) time + Canonical.conj (coefficient (word.step index) time) =
        expression.eval (Gaussian.Cast.Path.ofCoordinate
          (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time)) *
            (⟨Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
              (word.step index) time, 0⟩ : Canonical) := by
    have contained := inside index time lower upper
    rewrite [kernel _ contained.1 contained.2]
    exact Cell.Oriented.trace_radius (word.step index) conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      time lower upper
  have admitted : reference.Admits (fun time => expression.eval (Gaussian.Cast.Path.ofCoordinate time)) := by
    rewrite [referenceOriginal]
    exact RefinementProgram.ofRational_admits expression referenceLower referenceUpper referenceBound referenceBounds
  have coordinateSame := (radius_coordinate_eq numerator denominator numeratorOriginal denominatorOriginal
    lowerValue factor source.1 (terminal word).1 firstDefined lastDefined sameRadius).symm
  have programs : path.programs = word.readSteps (fun cell => (Cell.Oriented.primitive cell).program) :=
    (congrArg PrimitivePath.programs pathOriginal).trans (primitiveTo_programs word (terminal word) rfl)
  exact RefinementProgram.Admits.trace_path_outputs_ofObservations word
    (fun cell => (Cell.Oriented.primitive cell).program) coefficient
    (fun index => Cell.Oriented.admits (word.step index) (singletons index)) coordinate
    (fun index => Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index))
    (fun index => Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
      (word.step index))
    (fun index => Cell.Oriented.radiusValue_first numerator denominator lowerValue factor (word.step index))
    (fun index => Cell.Oriented.radiusValue_last numerator denominator lowerValue factor (word.step index))
    inside tangentBound displacementBound remainderBound tangent_le displacement remainder
    reference (fun time => expression.eval (Gaussian.Cast.Path.ofCoordinate time)) chain coordinateSame admitted
    referenceCell referenceCellOriginal actual actualOriginal sourceGeometric trace integral.output
    (sourceOriginal.trans (congrArg RefinementProgram.geometricSum programs)) sourceComparison traceOriginal
    payment paymentOriginal

open Purelib.Integration.Partition

/-- Compare the actual signed-word trace with a retained positive-radius endpoint source.

The original radius coefficient tables and signed cell maps derive every
source admission and coefficient chain. The retained affine endpoint source
has its own true quotient bounds; the genuine mapped domain derives its
admission internally. Both observations and the completed original Integral
remain unchanged, including unequal or reversed radius endpoints.
-/
def radius_interval_outputs_ofObservations (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (expression : RationalPolynomial) (referenceLower referenceUpper referenceBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds expression referenceLower referenceUpper referenceBound)
    (reference : RefinementProgram)
    (referenceOriginal : reference = RefinementProgram.ofRational expression
      referenceLower referenceUpper referenceBound referenceBounds)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (endpointInterval : Interval)
    (endpointFirst : endpointInterval.start =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor source.1)
    (endpointLast : endpointInterval.finish =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor (terminal word).1)
    (endpointInside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter endpointInterval time ∧
        Affine.sourceParameter endpointInterval time ≤ 1)
    (endpointLower endpointUpper endpointBound : Rational)
    (endpointSource : RefinementProgram.AffineSource expression endpointInterval
      endpointLower endpointUpper endpointBound)
    (referenceCell : Nat → CellModel)
    (referenceCellOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric endpointGeometric trace : GeometricApproximation) (endpointOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (endpointOriginal : endpointGeometric = endpointSource.program.geometric)
    (endpointOutputOriginal : endpointOutput = endpointSource.program.output)
    (endpointComparison : Equivalence.NamedEquivalent endpointOutput.name
      (PeriodMatrix.geometricNamed endpointGeometric).name)
    (endpointComparisonOriginal : endpointComparison = Comparison.output_equivalent_geometric_ofObservations
      endpointSource.program endpointOutput endpointGeometric endpointOutputOriginal endpointOriginal)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (word.positions.length : Rational) * Squares.coordinateSum
      (word.positions.map (fun index => 4 * (tangentBound index * reference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale)))) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name endpointOutput.name := by
  let coordinate (branch : BranchAt curve) : Rational :=
    Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor branch.1
  let coefficient {first last : BranchAt curve} (cell : Cell.Oriented differential first last)
      (time : Rational) : Canonical :=
    (differential.tangent ((Cell.Oriented.map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
      curve.point ((Cell.Oriented.map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) *
      (Cell.Oriented.map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)
  have chain (index : Fin targets.length) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      coefficient (word.step index) time + Canonical.conj (coefficient (word.step index) time) =
        expression.eval (Gaussian.Cast.Path.ofCoordinate
          (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time)) *
            (⟨Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
              (word.step index) time, 0⟩ : Canonical) := by
    have contained := inside index time lower upper
    rewrite [kernel _ contained.1 contained.2]
    exact Cell.Oriented.trace_radius (word.step index) conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      time lower upper
  have admitted : reference.Admits (fun time => expression.eval (Gaussian.Cast.Path.ofCoordinate time)) := by
    rewrite [referenceOriginal]
    exact RefinementProgram.ofRational_admits expression referenceLower referenceUpper referenceBound referenceBounds
  have endpointAdmitted := endpointSource.admits (by
    intro time lower upper
    have contained := endpointInside time lower upper
    exact expression.defined_scalar _ ((referenceBounds.1.trans_le
      (referenceBounds.2.2 _ contained.1 contained.2).1).ne'))
  have programs : path.programs = word.readSteps (fun cell => (Cell.Oriented.primitive cell).program) :=
    (congrArg PrimitivePath.programs pathOriginal).trans (primitiveTo_programs word (terminal word) rfl)
  let span := endpointInterval.finish - endpointInterval.start
  have endpointChain (time : Rational) (_lower : 0 ≤ time) (_upper : time ≤ 1) :
      (⟨span, 0⟩ : Canonical) * expression.eval
        (⟨Affine.sourceParameter endpointInterval time, 0⟩ : Canonical) =
      expression.eval (Gaussian.Cast.Path.ofCoordinate
        (Affine.sourceParameter endpointInterval time)) * (⟨span, 0⟩ : Canonical) :=
    Gaussian.Basic.mul_comm _ _
  have endpointStart : Affine.sourceParameter endpointInterval 0 = coordinate source := by
    dsimp only [Affine.sourceParameter]
    exact (show endpointInterval.start + (endpointInterval.finish - endpointInterval.start) * 0 =
      endpointInterval.start by ring1).trans endpointFirst
  have endpointFinish : Affine.sourceParameter endpointInterval 1 =
      coordinate (Data.List.Path.terminal word) := by
    dsimp only [Affine.sourceParameter]
    exact (show endpointInterval.start + (endpointInterval.finish - endpointInterval.start) * 1 =
      endpointInterval.finish by ring1).trans endpointLast
  exact RefinementProgram.Admits.trace_path_interval_outputs_ofObservations word
    (fun cell => (Cell.Oriented.primitive cell).program) coefficient
    (fun index => Cell.Oriented.admits (word.step index) (singletons index)) coordinate
    (fun index => Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index))
    (fun index => Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
      (word.step index))
    (fun index => Cell.Oriented.radiusValue_first numerator denominator lowerValue factor (word.step index))
    (fun index => Cell.Oriented.radiusValue_last numerator denominator lowerValue factor (word.step index))
    inside tangentBound displacementBound remainderBound tangent_le displacement remainder
    reference (fun time => expression.eval (Gaussian.Cast.Path.ofCoordinate time)) chain endpointAdmitted
    (Affine.sourceParameter endpointInterval) (fun _ => span) endpointStart endpointFinish
    endpointInside (span ^ 2) (span ^ 2) 0 (fun _ _ _ => Rat.Fraction.Order.Basic.le_refl _)
    (by
      intro x y _ _ _ _
      dsimp only [Affine.sourceParameter]
      exact (show (endpointInterval.start + (endpointInterval.finish - endpointInterval.start) * x -
        (endpointInterval.start + (endpointInterval.finish - endpointInterval.start) * y)) ^ 2 =
          span ^ 2 * (x - y) ^ 2 by dsimp only [span]; ring1).le)
    (by
      intro x y _ _ _ _
      dsimp only [Affine.sourceParameter]
      exact (show (endpointInterval.start + (endpointInterval.finish - endpointInterval.start) * x -
        (endpointInterval.start + (endpointInterval.finish - endpointInterval.start) * y) - span * (x - y)) ^ 2 =
          0 * (x - y) ^ 4 by dsimp only [span]; ring1).le)
    endpointChain admitted referenceCell referenceCellOriginal actual actualOriginal
    sourceGeometric endpointGeometric trace integral.output endpointOutput
    (sourceOriginal.trans (congrArg RefinementProgram.geometricSum programs)) endpointOriginal sourceComparison
    endpointOutputOriginal endpointComparison endpointComparisonOriginal traceOriginal payment paymentOriginal

open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm

section

variable {unit : DyadicSource 1} {unitUnitHead : CoherentNamed} {unitUnitView : GeometricApproximation}
variable {unitUnitOriginal : unitUnitHead = unit.program.output} {unitUnitViewOriginal : unitUnitView =
    unit.program.geometric}
variable {unitUnitCompared : NamedEquivalent unitUnitHead.name unitUnitView.toApproximation.toNamed}
variable {unitUnitComparedOriginal : unitUnitCompared = Comparison.output_equivalent_geometric_ofObservations
  unit.program unitUnitHead unitUnitView unitUnitOriginal unitUnitViewOriginal} {unitCount : Nat}

open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Logarithm.Local
open Purelib.Approximation.Rat.Logarithm
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Data.Gaussian.Norm.Basic (normSq)

variable {unitReference : RefinementProgram}
variable {unitLocalProgram : RefinementProgram}
variable {unitFirst : Rational → Canonical}
variable {unitSecond : Rational → Canonical}
variable {unitThird : Rational → Canonical}
variable {unitReferenceAdmitted : unitReference.Admits unitFirst}
variable {unitUnitAdmitted : unit.program.Admits unitSecond}
variable {unitReduced : Canonical}
variable {unitReducedOriginal : unitReduced = coordinate (Reduction.reducedArgument 2)}
variable {unitBound : Gaussian.Norm.Basic.normSq unitReduced ≤ 1 / 9}
variable {unitSourceCoordinate : Spatial.Coordinate 0 unitReduced}
variable {unitLocalStages : ∀ depth, Primitive.Stage unitSourceCoordinate depth}
variable {unitLocalProgramOriginal : unitLocalProgram = Primitive.program unitLocalStages (of_decide_eq_true
    rfl) unitBound}
variable {unitThirdOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
    (unitReduced - 0) * (2 / (1 - (Geometry.Rational.Affine.line 0 (unitReduced - 0) time) ^ 2)) = unitThird time}
variable {unitReferenceStages : ∀ depth, RefinementProgram.PrimitiveStage unitReference depth}
variable {unitMap : Rational → Rational}
variable {unitTangent : Rational → Rational}
variable {unitInitial : Rational}
variable {unitTerminal : Rational}
variable {unitInitial_eq : unitMap 0 = unitInitial}
variable {unitTerminal_eq : unitMap 1 = unitTerminal}
variable {unitInside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ unitMap time ∧ unitMap time ≤ 1}
variable {unitTangentBound : Rational}
variable {unitDisplacementBound : Rational}
variable {unitRemainderBound : Rational}
variable {unitTangentNonnegative : 0 ≤ unitTangentBound}
variable {unitRemainderNonnegative : 0 ≤ unitRemainderBound}
variable {unitTangent_le : ∀ time, 0 ≤ time → time ≤ 1 → unitTangent time ^ 2 ≤ unitTangentBound}
variable {unitDisplacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (unitMap x - unitMap y) ^ 2 ≤ unitDisplacementBound * (x - y) ^ 2}
variable {unitRemainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    (unitMap x - unitMap y - unitTangent y * (x - y)) ^ 2 ≤ unitRemainderBound * (x - y) ^ 4}
variable {unitIntervalChain : ∀ time, 0 ≤ time → time ≤ 1 →
    unitSecond time = unitFirst (unitInitial + (unitTerminal - unitInitial) * time) * (⟨unitTerminal -
    unitInitial, 0⟩ : Canonical)}
variable {unitMappedChain : ∀ time, 0 ≤ time → time ≤ 1 →
    unitThird time = unitFirst (unitMap time) * (⟨unitTangent time, 0⟩ : Canonical)}
variable {unitPayment : Rational}
variable {unitPaymentOriginal : unitPayment = 8 * ((unitTangentBound + (unitTerminal - unitInitial) ^ 2) *
    unitReference.errorScale + unit.program.errorScale + unitLocalProgram.errorScale)}
variable {unitLocalHead : CoherentNamed}
variable {unitLocalGeometric : GeometricApproximation}
variable {unitLocalHeadOriginal : unitLocalHead = unitLocalProgram.output}
variable {unitLocalGeometricOriginal : unitLocalGeometric = unitLocalProgram.geometric}
variable {unitLocalCompared : NamedEquivalent unitLocalHead.name unitLocalGeometric.toApproximation.toNamed}
variable {unitLocalComparedOriginal : unitLocalCompared = Comparison.output_equivalent_geometric_ofObservations
    unitLocalProgram unitLocalHead unitLocalGeometric unitLocalHeadOriginal unitLocalGeometricOriginal}
variable {unitLocalSource : GeometricApproximation}
variable {unitLocalSourceOriginal : unitLocalSource = Primitive.source unitReduced unitBound}
variable {unitPrimitiveMeaning : NamedEquivalent unitLocalHead.name (PeriodMatrix.geometricNamed unitLocalSource).name}
variable {unitPrimitiveMeaningOriginal : unitPrimitiveMeaning = Primitive.output_equivalent_source_ofObservations
    unitLocalStages unitBound unitLocalProgram unitLocalProgramOriginal unitLocalSource unitLocalSourceOriginal
    unitLocalHead unitLocalGeometric
    unitLocalHeadOriginal unitLocalGeometricOriginal unitLocalCompared unitLocalComparedOriginal}
variable {unitSourceMeaning : NamedEquivalent (PeriodMatrix.geometricNamed unitLocalSource).name Dyadic.Name.logTwo}
variable {unitSourceMeaningOriginal : unitSourceMeaning = Local.Name.source_equivalent_ofExact
    (Named.exact (coordinate 2)) (Local.Domain.Chart.exact 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl)) 2
    (fun _candidate possible => possible) unitReduced unitReducedOriginal unitBound unitLocalSource
    unitLocalSourceOriginal}
variable {unitUnitMeaning : NamedEquivalent unitUnitHead.name unitLocalHead.name}
variable {unitUnitMeaningOriginal : Dyadic.Name.Calibration.UnitOriginal
    (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
    (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted :=
    unitUnitAdmitted)
    (reduced := unitReduced) (bound := unitBound) (sourceCoordinate := unitSourceCoordinate) (localStages :=
    unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
    (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
    (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside := unitInside)
    (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
    unitRemainderBound)
    (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
    (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
    (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
    (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
    (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal := unitUnitOriginal)
    (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
    (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
    (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
    (localComparedOriginal := unitLocalComparedOriginal)
    unitUnitMeaning}
variable {unitLocalMeaning : NamedEquivalent unitLocalHead.name Dyadic.Name.logTwo}
variable {unitLocalMeaningOriginal : Dyadic.Name.Calibration.LocalOriginal
    (localProgram := unitLocalProgram) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal) (bound
    := unitBound)
    (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (localHead := unitLocalHead) (localGeometric :=
    unitLocalGeometric)
    (localHeadOriginal := unitLocalHeadOriginal) (localGeometricOriginal := unitLocalGeometricOriginal)
    (localCompared := unitLocalCompared) (localComparedOriginal := unitLocalComparedOriginal)
    (localSource := unitLocalSource) (localSourceOriginal := unitLocalSourceOriginal)
    (primitiveMeaning := unitPrimitiveMeaning) (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal)
    (sourceMeaning := unitSourceMeaning) (sourceMeaningOriginal := unitSourceMeaningOriginal)
    unitLocalMeaning}

open Purelib.Approximation.Gaussian.Coherent.Additive (equivalent_neg_of_add_zero coherentNeg_respects)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product

variable (unitCalibration : Dyadic.Name.Calibration
    (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
    (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted) (unitAdmitted :=
    unitUnitAdmitted)
    (reduced := unitReduced) (reducedOriginal := unitReducedOriginal) (bound := unitBound)
    (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
    (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
    (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
    (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside := unitInside)
    (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound) (remainderBound :=
    unitRemainderBound)
    (tangentNonnegative := unitTangentNonnegative) (remainderNonnegative := unitRemainderNonnegative)
    (tangent_le := unitTangent_le) (displacement := unitDisplacement) (remainder := unitRemainder)
    (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain) (payment := unitPayment)
    (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead := unitLocalHead)
    (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal := unitUnitOriginal)
    (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
    (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
    (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
    (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
    (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
    (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
    (sourceMeaningOriginal := unitSourceMeaningOriginal)
    unitUnitMeaning unitUnitMeaningOriginal unitLocalMeaning unitLocalMeaningOriginal)
    (unitPeriodName : CoherentNamed) (unitPeriodOriginal : unitPeriodName.name = Dyadic.Name.logTwo)
    (unitRow : NamedEquivalent unitUnitHead.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((1 : Int) : Canonical)) unitPeriodName).name)
    (unitRowOriginal : unitRow = Dyadic.Name.Calibration.unitReading
      (reference := unitReference) (unit := unit.program) (localProgram := unitLocalProgram) (first := unitFirst)
      (second := unitSecond) (third := unitThird) (referenceAdmitted := unitReferenceAdmitted)
      (unitAdmitted := unitUnitAdmitted) (reduced := unitReduced) (reducedOriginal := unitReducedOriginal)
    (bound := unitBound)
      (sourceCoordinate := unitSourceCoordinate) (localStages := unitLocalStages)
      (localProgramOriginal := unitLocalProgramOriginal) (thirdOriginal := unitThirdOriginal)
      (referenceStages := unitReferenceStages) (map := unitMap) (tangent := unitTangent) (initial := unitInitial)
      (terminal := unitTerminal) (initial_eq := unitInitial_eq) (terminal_eq := unitTerminal_eq) (inside := unitInside)
      (tangentBound := unitTangentBound) (displacementBound := unitDisplacementBound)
      (remainderBound := unitRemainderBound) (tangentNonnegative := unitTangentNonnegative)
      (remainderNonnegative := unitRemainderNonnegative) (tangent_le := unitTangent_le) (displacement :=
    unitDisplacement)
      (remainder := unitRemainder) (intervalChain := unitIntervalChain) (mappedChain := unitMappedChain)
      (payment := unitPayment) (paymentOriginal := unitPaymentOriginal) (unitHead := unitUnitHead) (localHead
    := unitLocalHead)
      (unitGeometric := unitUnitView) (localGeometric := unitLocalGeometric) (unitHeadOriginal := unitUnitOriginal)
      (localHeadOriginal := unitLocalHeadOriginal) (unitGeometricOriginal := unitUnitViewOriginal)
      (localGeometricOriginal := unitLocalGeometricOriginal) (unitCompared := unitUnitCompared)
      (unitComparedOriginal := unitUnitComparedOriginal) (localCompared := unitLocalCompared)
      (localComparedOriginal := unitLocalComparedOriginal) (localSource := unitLocalSource)
      (localSourceOriginal := unitLocalSourceOriginal) (primitiveMeaning := unitPrimitiveMeaning)
      (primitiveMeaningOriginal := unitPrimitiveMeaningOriginal) (sourceMeaning := unitSourceMeaning)
      (sourceMeaningOriginal := unitSourceMeaningOriginal)
      (unitMeaning := unitUnitMeaning) (unitOriginal := unitUnitMeaningOriginal)
      (localMeaning := unitLocalMeaning) (localOriginal := unitLocalMeaningOriginal) unitCalibration
    unitPeriodName unitPeriodOriginal)

/-- Compare the retained norm-radius endpoint source using its same positive-interval observation and naming controller.

The original affine cache view, genuine endpoint bounds and formal
norm-table readbacks derive its admission. The supplied physical naming
comparison keeps its exact original factory provenance. The body is
exposed only so an existing completed composition can be adopted by its
whole original value without rerunning either controller.
-/
@[expose] def radius_positive_endpoint_ofObservations (word : Oriented differential source targets)
    (numerator denominator : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (expression : RationalPolynomial) (referenceLower referenceUpper referenceBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds expression referenceLower referenceUpper referenceBound)
    (referenceCoefficient : expression = intervalCoefficient lowerValue upperValue)
    (endpointInterval : Interval)
    (endpointFirst : endpointInterval.start =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor source.1)
    (endpointLast : endpointInterval.finish =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor (terminal word).1)
    (endpointInside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter endpointInterval time ∧ Affine.sourceParameter endpointInterval time ≤ 1)
    (endpointLower endpointUpper endpointBound : Rational)
    (endpointSource : RefinementProgram.AffineSource expression endpointInterval endpointLower endpointUpper
      endpointBound)
    (endpointGeometric : GeometricApproximation) (endpointOutput : CoherentNamed)
    (endpointOriginal : endpointGeometric = endpointSource.program.geometric)
    (endpointOutputOriginal : endpointOutput = endpointSource.program.output)
    (endpointComparison : NamedEquivalent endpointOutput.name (PeriodMatrix.geometricNamed endpointGeometric).name)
    (endpointComparisonOriginal : endpointComparison = Comparison.output_equivalent_geometric_ofObservations
      endpointSource.program endpointOutput endpointGeometric endpointOutputOriginal endpointOriginal)
    (firstNorm lastNorm : Rational)
    (firstNormOriginal : firstNorm = Gaussian.Norm.Basic.normSq (curve.point source.1))
    (lastNormOriginal : lastNorm = Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
    (firstDefined : curve.denominatorAt source.1 ≠ 0)
    (lastDefined : curve.denominatorAt (terminal word).1 ≠ 0)
    (firstPositive : 0 < firstNorm) (lastPositive : 0 < lastNorm)
    (physical : IntervalSource.Observed firstNorm lastNorm firstPositive lastPositive)
    (difference : CoherentNamed)
    (_differenceOriginal : difference = CoherentNamed.add
      (Positive.Coherent.positiveLog (Named.exact (coordinate lastNorm)) (PositiveReal.exact lastNorm lastPositive))
      (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate firstNorm)) (PositiveReal.exact firstNorm firstPositive))))
    (physicalCompared : NamedEquivalent (IntervalSource.Observed.output physical).name difference.name)
    (_physicalComparedOriginal : HEq physicalCompared
      (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        firstNorm lastNorm firstPositive lastPositive physical)) :
    NamedEquivalent endpointOutput.name difference.name := by
  have firstPhysical := radius_endpoint numerator denominator numeratorOriginal denominatorOriginal
    lowerValue upperValue factor source.1 endpointInterval.start firstNorm ordered factorOriginal
    firstDefined firstNormOriginal endpointFirst
  have lastPhysical := radius_endpoint numerator denominator numeratorOriginal denominatorOriginal
    lowerValue upperValue factor (terminal word).1 endpointInterval.finish lastNorm ordered factorOriginal
    lastDefined lastNormOriginal endpointLast
  have normalizedFirst : 0 ≤ endpointInterval.start ∧ endpointInterval.start ≤ 1 := by
    have paid := endpointInside 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    have start : Affine.sourceParameter endpointInterval 0 = endpointInterval.start := by
      dsimp only [Affine.sourceParameter]
      ring1
    rewrite [start] at paid
    exact paid
  have normalizedLast : 0 ≤ endpointInterval.finish ∧ endpointInterval.finish ≤ 1 := by
    have paid := endpointInside 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    have finish : Affine.sourceParameter endpointInterval 1 = endpointInterval.finish := by
      dsimp only [Affine.sourceParameter]
      ring1
    rewrite [finish] at paid
    exact paid
  let affine := endpointSource.cast referenceCoefficient rfl
  have affineProgram : affine.program = endpointSource.program := endpointSource.cast_program referenceCoefficient rfl
  have affineOutput : endpointOutput = affine.program.output :=
    endpointOutputOriginal.trans (congrArg RefinementProgram.output affineProgram).symm
  have affineGeometric : endpointGeometric = affine.program.geometric :=
    endpointOriginal.trans (congrArg RefinementProgram.geometric affineProgram).symm
  have transport (before after : RefinementProgram) (same : before = after)
      (head : CoherentNamed) (geometric : GeometricApproximation)
      (beforeHead : head = before.output) (afterHead : head = after.output)
      (beforeGeometric : geometric = before.geometric) (afterGeometric : geometric = after.geometric) :
      Comparison.output_equivalent_geometric_ofObservations before head geometric beforeHead beforeGeometric =
        Comparison.output_equivalent_geometric_ofObservations after head geometric afterHead afterGeometric := by
    cases same
    rfl
  have affineComparison : endpointComparison = Comparison.output_equivalent_geometric_ofObservations
      affine.program endpointOutput endpointGeometric affineOutput affineGeometric :=
    endpointComparisonOriginal.trans (transport endpointSource.program affine.program affineProgram.symm
      endpointOutput endpointGeometric endpointOutputOriginal affineOutput endpointOriginal affineGeometric)
  have exactBounds : RefinementProgram.RationalBounds (intervalCoefficient lowerValue upperValue)
      referenceLower referenceUpper referenceBound := referenceCoefficient ▸ referenceBounds
  have physicalMeaning := interval_affine_output_equivalent_ofObservations lowerValue upperValue ordered
    endpointInterval referenceLower referenceUpper referenceBound exactBounds affine normalizedFirst normalizedLast
    firstNorm lastNorm firstPhysical lastPhysical (IntervalSource.Observed.source physical)
    endpointOutput (IntervalSource.Observed.output physical) endpointGeometric
    (IntervalSource.Observed.geometric physical)
    affineOutput (IntervalSource.Observed.output_original physical) affineGeometric
    (IntervalSource.Observed.geometric_original physical) endpointComparison
    (IntervalSource.Observed.comparison physical)
    affineComparison (IntervalSource.Observed.comparison_original physical)
  exact physicalMeaning.trans physicalCompared

/-- A signed original word retains its genuine unscaled norm-square logarithm endpoint comparison.

The supplied radius and positive endpoint controllers keep their exact
original factory provenance, source Integral, physical endpoint norms,
reference, unit calibration and total-positive-log names. Only those
completed values are composed; source observations and naming programmes
are neither replaced nor prepared again.
-/
def radius_trace_outputs_ofObservations (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (expression : RationalPolynomial) (referenceLower referenceUpper referenceBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds expression referenceLower referenceUpper referenceBound)
    (reference : RefinementProgram)
    (referenceOriginal : reference = RefinementProgram.ofRational expression
      referenceLower referenceUpper referenceBound referenceBounds)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (endpointInterval : Interval)
    (endpointFirst : endpointInterval.start =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor source.1)
    (endpointLast : endpointInterval.finish =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor (terminal word).1)
    (endpointInside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter endpointInterval time ∧
        Affine.sourceParameter endpointInterval time ≤ 1)
    (endpointLower endpointUpper endpointBound : Rational)
    (endpointSource : RefinementProgram.AffineSource expression endpointInterval
      endpointLower endpointUpper endpointBound)
    (referenceCell : Nat → CellModel)
    (referenceCellOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric endpointGeometric trace : GeometricApproximation) (endpointOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (endpointOriginal : endpointGeometric = endpointSource.program.geometric)
    (endpointOutputOriginal : endpointOutput = endpointSource.program.output)
    (endpointComparison : Equivalence.NamedEquivalent endpointOutput.name
      (PeriodMatrix.geometricNamed endpointGeometric).name)
    (endpointComparisonOriginal : endpointComparison = Comparison.output_equivalent_geometric_ofObservations
      endpointSource.program endpointOutput endpointGeometric endpointOutputOriginal endpointOriginal)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (word.positions.length : Rational) * Squares.coordinateSum
      (word.positions.map (fun index => 4 * (tangentBound index * reference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale))))
    (radiusCompared :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name endpointOutput.name)
    (_radiusComparedOriginal : radiusCompared =
      radius_interval_outputs_ofObservations word conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      expression referenceLower referenceUpper referenceBound referenceBounds reference referenceOriginal kernel
      singletons inside tangentBound displacementBound remainderBound tangent_le displacement remainder
      endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
    endpointSource
      referenceCell referenceCellOriginal actual actualOriginal path pathOriginal integral
      sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison _comparisonOriginal
      endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal traceOriginal
      payment paymentOriginal)
    (referenceCoefficient : expression = intervalCoefficient lowerValue upperValue)
    (firstNorm lastNorm : Rational)
    (firstNormOriginal : firstNorm = Gaussian.Norm.Basic.normSq (curve.point source.1))
    (lastNormOriginal : lastNorm = Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
    (firstDefined : curve.denominatorAt source.1 ≠ 0)
    (lastDefined : curve.denominatorAt (terminal word).1 ≠ 0)
    (firstPositive : 0 < firstNorm) (lastPositive : 0 < lastNorm)
    (physical : IntervalSource.Observed firstNorm lastNorm firstPositive lastPositive)
    (traceOutput difference : CoherentNamed)
    (traceOutputOriginal : traceOutput = PeriodMatrix.geometricNamed trace)
    (_differenceOriginal : difference = CoherentNamed.add
      (Positive.Coherent.positiveLog (Named.exact (coordinate lastNorm)) (PositiveReal.exact lastNorm lastPositive))
      (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate firstNorm)) (PositiveReal.exact firstNorm firstPositive))))
    (physicalCompared : NamedEquivalent (IntervalSource.Observed.output physical).name difference.name)
    (_physicalComparedOriginal : HEq physicalCompared
      (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        firstNorm lastNorm firstPositive lastPositive physical))
    (endpointCompared : NamedEquivalent endpointOutput.name difference.name)
    (_endpointComparedOriginal : HEq endpointCompared
      (radius_positive_endpoint_ofObservations
        (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
        word numerator denominator numeratorOriginal denominatorOriginal lowerValue upperValue factor ordered
        factorOriginal expression referenceLower referenceUpper referenceBound referenceBounds referenceCoefficient
        endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
      endpointSource
        endpointGeometric endpointOutput endpointOriginal endpointOutputOriginal endpointComparison
      endpointComparisonOriginal
        firstNorm lastNorm firstNormOriginal lastNormOriginal firstDefined lastDefined firstPositive lastPositive
        physical difference _differenceOriginal physicalCompared _physicalComparedOriginal)) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent traceOutput.name difference.name := by
  have named : NamedEquivalent traceOutput.name difference.name := by
    rewrite [traceOutputOriginal]
    exact radiusCompared.2.trans endpointCompared
  exact ⟨radiusCompared.1, named⟩

/-- The complete unscaled pair is the original composition on the same saved radius and endpoint controllers. -/
theorem radius_trace_outputs_ofObservations_original (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (expression : RationalPolynomial) (referenceLower referenceUpper referenceBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds expression referenceLower referenceUpper referenceBound)
    (reference : RefinementProgram)
    (referenceOriginal : reference = RefinementProgram.ofRational expression
      referenceLower referenceUpper referenceBound referenceBounds)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (endpointInterval : Interval)
    (endpointFirst : endpointInterval.start =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor source.1)
    (endpointLast : endpointInterval.finish =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor (terminal word).1)
    (endpointInside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter endpointInterval time ∧
        Affine.sourceParameter endpointInterval time ≤ 1)
    (endpointLower endpointUpper endpointBound : Rational)
    (endpointSource : RefinementProgram.AffineSource expression endpointInterval
      endpointLower endpointUpper endpointBound)
    (referenceCell : Nat → CellModel)
    (referenceCellOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric endpointGeometric trace : GeometricApproximation) (endpointOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (endpointOriginal : endpointGeometric = endpointSource.program.geometric)
    (endpointOutputOriginal : endpointOutput = endpointSource.program.output)
    (endpointComparison : Equivalence.NamedEquivalent endpointOutput.name
      (PeriodMatrix.geometricNamed endpointGeometric).name)
    (endpointComparisonOriginal : endpointComparison = Comparison.output_equivalent_geometric_ofObservations
      endpointSource.program endpointOutput endpointGeometric endpointOutputOriginal endpointOriginal)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (word.positions.length : Rational) * Squares.coordinateSum
      (word.positions.map (fun index => 4 * (tangentBound index * reference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale))))
    (radiusCompared :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name endpointOutput.name)
    (_radiusComparedOriginal : radiusCompared =
      radius_interval_outputs_ofObservations word conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      expression referenceLower referenceUpper referenceBound referenceBounds reference referenceOriginal kernel
      singletons inside tangentBound displacementBound remainderBound tangent_le displacement remainder
      endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
    endpointSource
      referenceCell referenceCellOriginal actual actualOriginal path pathOriginal integral
      sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison _comparisonOriginal
      endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal traceOriginal
      payment paymentOriginal)
    (referenceCoefficient : expression = intervalCoefficient lowerValue upperValue)
    (firstNorm lastNorm : Rational)
    (firstNormOriginal : firstNorm = Gaussian.Norm.Basic.normSq (curve.point source.1))
    (lastNormOriginal : lastNorm = Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
    (firstDefined : curve.denominatorAt source.1 ≠ 0)
    (lastDefined : curve.denominatorAt (terminal word).1 ≠ 0)
    (firstPositive : 0 < firstNorm) (lastPositive : 0 < lastNorm)
    (physical : IntervalSource.Observed firstNorm lastNorm firstPositive lastPositive)
    (traceOutput difference : CoherentNamed)
    (traceOutputOriginal : traceOutput = PeriodMatrix.geometricNamed trace)
    (_differenceOriginal : difference = CoherentNamed.add
      (Positive.Coherent.positiveLog (Named.exact (coordinate lastNorm)) (PositiveReal.exact lastNorm lastPositive))
      (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate firstNorm)) (PositiveReal.exact firstNorm firstPositive))))
    (physicalCompared : NamedEquivalent (IntervalSource.Observed.output physical).name difference.name)
    (_physicalComparedOriginal : HEq physicalCompared
      (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        firstNorm lastNorm firstPositive lastPositive physical))
    (endpointCompared : NamedEquivalent endpointOutput.name difference.name)
    (_endpointComparedOriginal : HEq endpointCompared
      (radius_positive_endpoint_ofObservations
        (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
        word numerator denominator numeratorOriginal denominatorOriginal lowerValue upperValue factor ordered
        factorOriginal expression referenceLower referenceUpper referenceBound referenceBounds referenceCoefficient
        endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
      endpointSource
        endpointGeometric endpointOutput endpointOriginal endpointOutputOriginal endpointComparison
      endpointComparisonOriginal
        firstNorm lastNorm firstNormOriginal lastNormOriginal firstDefined lastDefined firstPositive lastPositive
        physical difference _differenceOriginal physicalCompared _physicalComparedOriginal)) :
    radius_trace_outputs_ofObservations
    (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
    (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal) word
    conjugated radius numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal
    denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor
    ordered factorOriginal expression referenceLower referenceUpper referenceBound referenceBounds reference
    referenceOriginal kernel singletons inside tangentBound displacementBound remainderBound tangent_le
    displacement remainder endpointInterval endpointFirst endpointLast endpointInside endpointLower
    endpointUpper endpointBound endpointSource referenceCell referenceCellOriginal actual actualOriginal path
    pathOriginal integral sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison
    _comparisonOriginal endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal
    traceOriginal payment paymentOriginal radiusCompared _radiusComparedOriginal referenceCoefficient firstNorm
    lastNorm firstNormOriginal lastNormOriginal firstDefined lastDefined firstPositive lastPositive physical
    traceOutput difference traceOutputOriginal _differenceOriginal physicalCompared _physicalComparedOriginal
    endpointCompared _endpointComparedOriginal =
      (radiusCompared.1, by
        rewrite [traceOutputOriginal]
        exact radiusCompared.2.trans endpointCompared) := by
  rfl

/-- A retained signed logarithm word has its original half-trace positive-log endpoint reading.

The completed original radius comparison is adopted with its actual
constructor provenance. Its same affine endpoint source is viewed under
the exact retained positive-reference coefficient, then compared to the
supplied physical norm interval observation. Genuine source admissions
and the common primitive telescope derive both total-positive-log endpoint
names. The original Integral, ordered signed occurrences, heads, geometry,
controllers and supplied trace-name/difference caches stay retained.
-/
def radius_positive_outputs_ofObservations (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (expression : RationalPolynomial) (referenceLower referenceUpper referenceBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds expression referenceLower referenceUpper referenceBound)
    (reference : RefinementProgram)
    (referenceOriginal : reference = RefinementProgram.ofRational expression
      referenceLower referenceUpper referenceBound referenceBounds)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (endpointInterval : Interval)
    (endpointFirst : endpointInterval.start =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor source.1)
    (endpointLast : endpointInterval.finish =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor (terminal word).1)
    (endpointInside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter endpointInterval time ∧
        Affine.sourceParameter endpointInterval time ≤ 1)
    (endpointLower endpointUpper endpointBound : Rational)
    (endpointSource : RefinementProgram.AffineSource expression endpointInterval
      endpointLower endpointUpper endpointBound)
    (referenceCell : Nat → CellModel)
    (referenceCellOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric endpointGeometric trace : GeometricApproximation) (endpointOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (endpointOriginal : endpointGeometric = endpointSource.program.geometric)
    (endpointOutputOriginal : endpointOutput = endpointSource.program.output)
    (endpointComparison : Equivalence.NamedEquivalent endpointOutput.name
      (PeriodMatrix.geometricNamed endpointGeometric).name)
    (endpointComparisonOriginal : endpointComparison = Comparison.output_equivalent_geometric_ofObservations
      endpointSource.program endpointOutput endpointGeometric endpointOutputOriginal endpointOriginal)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (word.positions.length : Rational) * Squares.coordinateSum
      (word.positions.map (fun index => 4 * (tangentBound index * reference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale))))
    (radiusCompared :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name endpointOutput.name)
    (_radiusComparedOriginal : radiusCompared =
      radius_interval_outputs_ofObservations word conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      expression referenceLower referenceUpper referenceBound referenceBounds reference referenceOriginal kernel
      singletons inside tangentBound displacementBound remainderBound tangent_le displacement remainder
      endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
    endpointSource
      referenceCell referenceCellOriginal actual actualOriginal path pathOriginal integral
      sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison _comparisonOriginal
      endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal traceOriginal
      payment paymentOriginal)
    (referenceCoefficient : expression = intervalCoefficient lowerValue upperValue)
    (firstNorm lastNorm : Rational)
    (firstNormOriginal : firstNorm = Gaussian.Norm.Basic.normSq (curve.point source.1))
    (lastNormOriginal : lastNorm = Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
    (firstDefined : curve.denominatorAt source.1 ≠ 0)
    (lastDefined : curve.denominatorAt (terminal word).1 ≠ 0)
    (firstPositive : 0 < firstNorm) (lastPositive : 0 < lastNorm)
    (physical : IntervalSource.Observed firstNorm lastNorm firstPositive lastPositive)
    (traceOutput difference : CoherentNamed)
    (traceOutputOriginal : traceOutput = PeriodMatrix.geometricNamed trace)
    (_differenceOriginal : difference = CoherentNamed.add
      (Positive.Coherent.positiveLog (Named.exact (coordinate lastNorm)) (PositiveReal.exact lastNorm lastPositive))
      (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate firstNorm)) (PositiveReal.exact firstNorm firstPositive))))
    (physicalCompared : NamedEquivalent (IntervalSource.Observed.output physical).name difference.name)
    (_physicalComparedOriginal : HEq physicalCompared
      (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        firstNorm lastNorm firstPositive lastPositive physical))
    (endpointCompared : NamedEquivalent endpointOutput.name difference.name)
    (_endpointComparedOriginal : HEq endpointCompared
      (radius_positive_endpoint_ofObservations
        (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
        word numerator denominator numeratorOriginal denominatorOriginal lowerValue upperValue factor ordered
        factorOriginal expression referenceLower referenceUpper referenceBound referenceBounds referenceCoefficient
        endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
      endpointSource
        endpointGeometric endpointOutput endpointOriginal endpointOutputOriginal endpointComparison
      endpointComparisonOriginal
        firstNorm lastNorm firstNormOriginal lastNormOriginal firstDefined lastDefined firstPositive lastPositive
        physical difference _differenceOriginal physicalCompared _physicalComparedOriginal)) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) traceOutput).name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) difference).name := by
  have named := (radius_trace_outputs_ofObservations
    (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
    (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal) word
    conjugated radius numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal
    denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor
    ordered factorOriginal expression referenceLower referenceUpper referenceBound referenceBounds reference
    referenceOriginal kernel singletons inside tangentBound displacementBound remainderBound tangent_le
    displacement remainder endpointInterval endpointFirst endpointLast endpointInside endpointLower
    endpointUpper endpointBound endpointSource referenceCell referenceCellOriginal actual actualOriginal path
    pathOriginal integral sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison
    _comparisonOriginal endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal
    traceOriginal payment paymentOriginal radiusCompared _radiusComparedOriginal referenceCoefficient firstNorm
    lastNorm firstNormOriginal lastNormOriginal firstDefined lastDefined firstPositive lastPositive physical
    traceOutput difference traceOutputOriginal _differenceOriginal physicalCompared _physicalComparedOriginal
    endpointCompared _endpointComparedOriginal).2
  have scaled := Product.Congruence.coherentMul_respects
    (CoherentNamed.Coherence.exact Gaussian.Constants.half) (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    traceOutput difference (Equivalence.NamedEquivalent.refl _) named
  exact ⟨radiusCompared.1, scaled⟩

/-- Half-trace naming retains the complete previous value on all original inputs and paid controllers. -/
theorem radius_positive_outputs_ofObservations_original (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (expression : RationalPolynomial) (referenceLower referenceUpper referenceBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds expression referenceLower referenceUpper referenceBound)
    (reference : RefinementProgram)
    (referenceOriginal : reference = RefinementProgram.ofRational expression
      referenceLower referenceUpper referenceBound referenceBounds)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (endpointInterval : Interval)
    (endpointFirst : endpointInterval.start =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor source.1)
    (endpointLast : endpointInterval.finish =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor (terminal word).1)
    (endpointInside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter endpointInterval time ∧
        Affine.sourceParameter endpointInterval time ≤ 1)
    (endpointLower endpointUpper endpointBound : Rational)
    (endpointSource : RefinementProgram.AffineSource expression endpointInterval
      endpointLower endpointUpper endpointBound)
    (referenceCell : Nat → CellModel)
    (referenceCellOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric endpointGeometric trace : GeometricApproximation) (endpointOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (endpointOriginal : endpointGeometric = endpointSource.program.geometric)
    (endpointOutputOriginal : endpointOutput = endpointSource.program.output)
    (endpointComparison : Equivalence.NamedEquivalent endpointOutput.name
      (PeriodMatrix.geometricNamed endpointGeometric).name)
    (endpointComparisonOriginal : endpointComparison = Comparison.output_equivalent_geometric_ofObservations
      endpointSource.program endpointOutput endpointGeometric endpointOutputOriginal endpointOriginal)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (word.positions.length : Rational) * Squares.coordinateSum
      (word.positions.map (fun index => 4 * (tangentBound index * reference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale))))
    (radiusCompared :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name endpointOutput.name)
    (_radiusComparedOriginal : radiusCompared =
      radius_interval_outputs_ofObservations word conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      expression referenceLower referenceUpper referenceBound referenceBounds reference referenceOriginal kernel
      singletons inside tangentBound displacementBound remainderBound tangent_le displacement remainder
      endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
    endpointSource
      referenceCell referenceCellOriginal actual actualOriginal path pathOriginal integral
      sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison _comparisonOriginal
      endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal traceOriginal
      payment paymentOriginal)
    (referenceCoefficient : expression = intervalCoefficient lowerValue upperValue)
    (firstNorm lastNorm : Rational)
    (firstNormOriginal : firstNorm = Gaussian.Norm.Basic.normSq (curve.point source.1))
    (lastNormOriginal : lastNorm = Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
    (firstDefined : curve.denominatorAt source.1 ≠ 0)
    (lastDefined : curve.denominatorAt (terminal word).1 ≠ 0)
    (firstPositive : 0 < firstNorm) (lastPositive : 0 < lastNorm)
    (physical : IntervalSource.Observed firstNorm lastNorm firstPositive lastPositive)
    (traceOutput difference : CoherentNamed)
    (traceOutputOriginal : traceOutput = PeriodMatrix.geometricNamed trace)
    (_differenceOriginal : difference = CoherentNamed.add
      (Positive.Coherent.positiveLog (Named.exact (coordinate lastNorm)) (PositiveReal.exact lastNorm lastPositive))
      (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate firstNorm)) (PositiveReal.exact firstNorm firstPositive))))
    (physicalCompared : NamedEquivalent (IntervalSource.Observed.output physical).name difference.name)
    (_physicalComparedOriginal : HEq physicalCompared
      (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        firstNorm lastNorm firstPositive lastPositive physical))
    (endpointCompared : NamedEquivalent endpointOutput.name difference.name)
    (_endpointComparedOriginal : HEq endpointCompared
      (radius_positive_endpoint_ofObservations
        (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
        word numerator denominator numeratorOriginal denominatorOriginal lowerValue upperValue factor ordered
        factorOriginal expression referenceLower referenceUpper referenceBound referenceBounds referenceCoefficient
        endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
      endpointSource
        endpointGeometric endpointOutput endpointOriginal endpointOutputOriginal endpointComparison
      endpointComparisonOriginal
        firstNorm lastNorm firstNormOriginal lastNormOriginal firstDefined lastDefined firstPositive lastPositive
        physical difference _differenceOriginal physicalCompared _physicalComparedOriginal)) :
    radius_positive_outputs_ofObservations
    (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
    (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal) word
    conjugated radius numerator denominator numeratorDerivative denominatorDerivative numeratorOriginal
    denominatorOriginal numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor
    ordered factorOriginal expression referenceLower referenceUpper referenceBound referenceBounds reference
    referenceOriginal kernel singletons inside tangentBound displacementBound remainderBound tangent_le
    displacement remainder endpointInterval endpointFirst endpointLast endpointInside endpointLower
    endpointUpper endpointBound endpointSource referenceCell referenceCellOriginal actual actualOriginal path
    pathOriginal integral sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison
    _comparisonOriginal endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal
    traceOriginal payment paymentOriginal radiusCompared _radiusComparedOriginal referenceCoefficient firstNorm
    lastNorm firstNormOriginal lastNormOriginal firstDefined lastDefined firstPositive lastPositive physical
    traceOutput difference traceOutputOriginal _differenceOriginal physicalCompared _physicalComparedOriginal
    endpointCompared _endpointComparedOriginal =
      (by
    have named : NamedEquivalent traceOutput.name difference.name := by
      rewrite [traceOutputOriginal]
      exact radiusCompared.2.trans endpointCompared
    have scaled := Product.Congruence.coherentMul_respects
      (CoherentNamed.Coherence.exact Gaussian.Constants.half) (CoherentNamed.Coherence.exact Gaussian.Constants.half)
      traceOutput difference (Equivalence.NamedEquivalent.refl _) named
    exact ⟨radiusCompared.1, scaled⟩
) := by
  rfl

/-- Positive endpoint naming retains the exact already completed original source controller.

The original radius, affine endpoint and physical naming comparisons
remain completed inputs with their exact genuine factory provenance.
The original Integral/whole-geometric controller stays identical.
-/
theorem radius_positive_outputs_ofObservations_source (word : Oriented differential source targets)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq)
    (numerator denominator numeratorDerivative denominatorDerivative : DensePolynomial Rational)
    (numeratorOriginal : numerator = Components.realPart curve.normSq.numerator)
    (denominatorOriginal : denominator = Components.realPart curve.normSq.denominator)
    (numeratorDerivativeOriginal : numeratorDerivative = Dense.Derivative.derivative numerator)
    (denominatorDerivativeOriginal : denominatorDerivative = Dense.Derivative.derivative denominator)
    (lowerValue upperValue factor : Rational) (ordered : lowerValue < upperValue)
    (factorOriginal : factor = 1 / (upperValue - lowerValue))
    (expression : RationalPolynomial) (referenceLower referenceUpper referenceBound : Rational)
    (referenceBounds : RefinementProgram.RationalBounds expression referenceLower referenceUpper referenceBound)
    (reference : RefinementProgram)
    (referenceOriginal : reference = RefinementProgram.ofRational expression
      referenceLower referenceUpper referenceBound referenceBounds)
    (kernel : ∀ time, 0 ≤ time → time ≤ 1 → expression.eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨(upperValue - lowerValue) / (lowerValue + (upperValue - lowerValue) * time), 0⟩ : Canonical))
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (inside : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ∧
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index : Fin targets.length, ∀ time, 0 ≤ time → time ≤ 1 →
      Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
        (word.step index) time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y) ^ 2 ≤
          displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index : Fin targets.length, ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) x -
        Cell.Oriented.radiusValue numerator denominator lowerValue factor (word.step index) y -
          Cell.Oriented.radiusTangent numerator denominator numeratorDerivative denominatorDerivative factor
            (word.step index) y * (x - y)) ^ 2 ≤ remainderBound index * (x - y) ^ 4)
    (endpointInterval : Interval)
    (endpointFirst : endpointInterval.start =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor source.1)
    (endpointLast : endpointInterval.finish =
      Quotient.normalize numerator denominator Primitive.unitInterval (-lowerValue) factor (terminal word).1)
    (endpointInside : ∀ time, 0 ≤ time → time ≤ 1 →
      0 ≤ Affine.sourceParameter endpointInterval time ∧
        Affine.sourceParameter endpointInterval time ≤ 1)
    (endpointLower endpointUpper endpointBound : Rational)
    (endpointSource : RefinementProgram.AffineSource expression endpointInterval
      endpointLower endpointUpper endpointBound)
    (referenceCell : Nat → CellModel)
    (referenceCellOriginal : ∀ stage, (reference.model stage).cells = [referenceCell stage])
    (actual : ∀ stage, DensePrimitive (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (actualOriginal : ∀ stage, actual stage =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial (referenceCell stage)) Primitive.unitBox)
    (path : PrimitivePath (BranchAt.output source) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric endpointGeometric trace : GeometricApproximation) (endpointOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (endpointOriginal : endpointGeometric = endpointSource.program.geometric)
    (endpointOutputOriginal : endpointOutput = endpointSource.program.output)
    (endpointComparison : Equivalence.NamedEquivalent endpointOutput.name
      (PeriodMatrix.geometricNamed endpointGeometric).name)
    (endpointComparisonOriginal : endpointComparison = Comparison.output_equivalent_geometric_ofObservations
      endpointSource.program endpointOutput endpointGeometric endpointOutputOriginal endpointOriginal)
    (traceOriginal : trace = sourceGeometric.add sourceGeometric.conj)
    (payment : Rational)
    (paymentOriginal : payment = (word.positions.length : Rational) * Squares.coordinateSum
      (word.positions.map (fun index => 4 * (tangentBound index * reference.errorScale +
        4 * (Cell.Oriented.primitive (word.step index)).program.errorScale))))
    (radiusCompared :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed trace).name endpointOutput.name)
    (_radiusComparedOriginal : radiusCompared =
      radius_interval_outputs_ofObservations word conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      expression referenceLower referenceUpper referenceBound referenceBounds reference referenceOriginal kernel
      singletons inside tangentBound displacementBound remainderBound tangent_le displacement remainder
      endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
    endpointSource
      referenceCell referenceCellOriginal actual actualOriginal path pathOriginal integral
      sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison _comparisonOriginal
      endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal traceOriginal
      payment paymentOriginal)
    (referenceCoefficient : expression = intervalCoefficient lowerValue upperValue)
    (firstNorm lastNorm : Rational)
    (firstNormOriginal : firstNorm = Gaussian.Norm.Basic.normSq (curve.point source.1))
    (lastNormOriginal : lastNorm = Gaussian.Norm.Basic.normSq (curve.point (terminal word).1))
    (firstDefined : curve.denominatorAt source.1 ≠ 0)
    (lastDefined : curve.denominatorAt (terminal word).1 ≠ 0)
    (firstPositive : 0 < firstNorm) (lastPositive : 0 < lastNorm)
    (physical : IntervalSource.Observed firstNorm lastNorm firstPositive lastPositive)
    (traceOutput difference : CoherentNamed)
    (traceOutputOriginal : traceOutput = PeriodMatrix.geometricNamed trace)
    (_differenceOriginal : difference = CoherentNamed.add
      (Positive.Coherent.positiveLog (Named.exact (coordinate lastNorm)) (PositiveReal.exact lastNorm lastPositive))
      (CoherentNamed.neg (Positive.Coherent.positiveLog
        (Named.exact (coordinate firstNorm)) (PositiveReal.exact firstNorm firstPositive))))
    (physicalCompared : NamedEquivalent (IntervalSource.Observed.output physical).name difference.name)
    (_physicalComparedOriginal : HEq physicalCompared
      (IntervalSource.Observed.positive_interval_output_equivalent
        unitCalibration unitPeriodName unitPeriodOriginal unitRow unitRowOriginal
        firstNorm lastNorm firstPositive lastPositive physical))
    (endpointCompared : NamedEquivalent endpointOutput.name difference.name)
    (_endpointComparedOriginal : HEq endpointCompared
      (radius_positive_endpoint_ofObservations
        (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
        (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
        word numerator denominator numeratorOriginal denominatorOriginal lowerValue upperValue factor ordered
        factorOriginal expression referenceLower referenceUpper referenceBound referenceBounds referenceCoefficient
        endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
      endpointSource
        endpointGeometric endpointOutput endpointOriginal endpointOutputOriginal endpointComparison
      endpointComparisonOriginal
        firstNorm lastNorm firstNormOriginal lastNormOriginal firstDefined lastDefined firstPositive lastPositive
        physical difference _differenceOriginal physicalCompared _physicalComparedOriginal)) :
    (radius_positive_outputs_ofObservations
      (unitCalibration := unitCalibration) (unitPeriodName := unitPeriodName)
      (unitPeriodOriginal := unitPeriodOriginal) (unitRow := unitRow) (unitRowOriginal := unitRowOriginal)
      word conjugated radius numerator denominator
      numeratorDerivative denominatorDerivative numeratorOriginal denominatorOriginal
      numeratorDerivativeOriginal denominatorDerivativeOriginal lowerValue upperValue factor ordered factorOriginal
      expression referenceLower referenceUpper referenceBound referenceBounds reference referenceOriginal kernel
      singletons inside tangentBound displacementBound remainderBound tangent_le displacement remainder
      endpointInterval endpointFirst endpointLast endpointInside endpointLower endpointUpper endpointBound
    endpointSource
      referenceCell referenceCellOriginal actual actualOriginal path pathOriginal integral
      sourceGeometric endpointGeometric trace endpointOutput sourceOriginal sourceComparison _comparisonOriginal
      endpointOriginal endpointOutputOriginal endpointComparison endpointComparisonOriginal traceOriginal
      payment paymentOriginal
      radiusCompared _radiusComparedOriginal referenceCoefficient firstNorm lastNorm firstNormOriginal lastNormOriginal
      firstDefined lastDefined firstPositive lastPositive physical traceOutput difference traceOutputOriginal
      _differenceOriginal physicalCompared _physicalComparedOriginal endpointCompared
      _endpointComparedOriginal).1 = radiusCompared.1 := by
  rfl

end

section CanonicalPotentials

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

/-- Group the retained half-radius and angular components against their same supplied endpoint potential caches.

All names and the complex period stay original runtime operands. Their
constructor equations transport only comparison types. The signed
coefficient remains arbitrary here; its geometric selection belongs to
the original source reader, which supplies no value through this algebra.
-/
@[expose] def canonicalGrouping
    (firstName lastName difference angularFirst angularLast angularReading canonicalPeriod period
      firstPotential lastPotential reading : CoherentNamed) (count : Int)
    (differenceOriginal : difference = CoherentNamed.add lastName (CoherentNamed.neg firstName))
    (angularOriginal : angularReading = CoherentNamed.add
      (Coherent.Additive.subtractName angularLast angularFirst)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) canonicalPeriod))
    (periodOriginal : period = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) canonicalPeriod)
    (firstOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) firstName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) angularFirst))
    (lastOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) lastName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) angularLast))
    (readingOriginal : reading = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half) difference)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) angularReading)) :
    NamedEquivalent reading.name (CoherentNamed.add
      (Coherent.Additive.subtractName lastPotential firstPotential)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period)).name := by
  let half := CoherentNamed.Coherence.exact Gaussian.Constants.half
  let imaginary := CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit
  let coefficient := CoherentNamed.Coherence.exact (count : Canonical)
  let radiusDifference := primitiveDifference firstName lastName
  let angularDifference := primitiveDifference angularFirst angularLast
  let radiusPart := CoherentNamed.mul half radiusDifference
  let angularPart := CoherentNamed.mul imaginary angularDifference
  let periodPart := CoherentNamed.mul coefficient canonicalPeriod
  have radiusOrder : NamedEquivalent difference.name radiusDifference.name :=
    Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name radiusDifference.name)
      (Arithmetic.Add.coherentAdd_comm lastName (CoherentNamed.neg firstName)) differenceOriginal.symm
  have angularOrder : NamedEquivalent (Coherent.Additive.subtractName angularLast angularFirst).name
      angularDifference.name := Arithmetic.Add.coherentAdd_comm angularLast (CoherentNamed.neg angularFirst)
  have normalizedSource : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.mul half difference) (CoherentNamed.mul imaginary angularReading)).name
      (CoherentNamed.add radiusPart (CoherentNamed.mul imaginary
        (CoherentNamed.add angularDifference periodPart))).name :=
    Sum.Congruence.coherentAdd_respects (CoherentNamed.mul half difference) radiusPart
      (CoherentNamed.mul imaginary angularReading)
      (CoherentNamed.mul imaginary (CoherentNamed.add angularDifference periodPart))
      (Product.Congruence.coherentMul_respects half half difference radiusDifference
        (NamedEquivalent.refl half.name) radiusOrder)
      (Product.Congruence.coherentMul_respects imaginary imaginary angularReading
        (CoherentNamed.add angularDifference periodPart) (NamedEquivalent.refl imaginary.name)
        (Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name
          (CoherentNamed.add angularDifference periodPart).name)
          (Sum.Congruence.coherentAdd_respects
            (Coherent.Additive.subtractName angularLast angularFirst) angularDifference
            periodPart periodPart angularOrder (NamedEquivalent.refl periodPart.name)) angularOriginal.symm))
  have normalized : NamedEquivalent reading.name
      (CoherentNamed.add radiusPart (CoherentNamed.mul imaginary
        (CoherentNamed.add angularDifference periodPart))).name :=
    Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name
      (CoherentNamed.add radiusPart (CoherentNamed.mul imaginary
        (CoherentNamed.add angularDifference periodPart))).name) normalizedSource readingOriginal.symm
  have split : NamedEquivalent
      (CoherentNamed.add radiusPart (CoherentNamed.mul imaginary
        (CoherentNamed.add angularDifference periodPart))).name
      (CoherentNamed.add radiusPart (CoherentNamed.add angularPart
        (CoherentNamed.mul imaginary periodPart))).name :=
    Sum.Congruence.coherentAdd_respects radiusPart radiusPart
      (CoherentNamed.mul imaginary (CoherentNamed.add angularDifference periodPart))
      (CoherentNamed.add angularPart (CoherentNamed.mul imaginary periodPart))
      (NamedEquivalent.refl radiusPart.name)
      (Arithmetic.Distributive.coherentMul_add_left imaginary angularDifference periodPart)
  have linearSource := primitiveDifference_linear half imaginary firstName lastName angularFirst angularLast
  have potentials := congrArg₂ primitiveDifference firstOriginal lastOriginal
  have linear : NamedEquivalent (CoherentNamed.add radiusPart angularPart).name
      (primitiveDifference firstPotential lastPotential).name :=
    Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent
      (CoherentNamed.add radiusPart angularPart).name value.name) linearSource potentials.symm
  have periodOrder : NamedEquivalent (CoherentNamed.mul imaginary periodPart).name
      (CoherentNamed.mul coefficient period).name :=
    Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent
      (CoherentNamed.mul imaginary periodPart).name (CoherentNamed.mul coefficient value).name)
      (Product.Laws.coherentMul_left_comm imaginary coefficient canonicalPeriod) periodOriginal.symm
  have combine : NamedEquivalent
      (CoherentNamed.add (CoherentNamed.add radiusPart angularPart)
        (CoherentNamed.mul imaginary periodPart)).name
      (CoherentNamed.add (primitiveDifference firstPotential lastPotential)
        (CoherentNamed.mul coefficient period)).name :=
    Sum.Congruence.coherentAdd_respects (CoherentNamed.add radiusPart angularPart)
      (primitiveDifference firstPotential lastPotential)
      (CoherentNamed.mul imaginary periodPart) (CoherentNamed.mul coefficient period)
      linear periodOrder
  have finalOrder : NamedEquivalent
      (CoherentNamed.add (primitiveDifference firstPotential lastPotential)
        (CoherentNamed.mul coefficient period)).name
      (CoherentNamed.add (Coherent.Additive.subtractName lastPotential firstPotential)
        (CoherentNamed.mul coefficient period)).name :=
    Sum.Congruence.coherentAdd_respects (primitiveDifference firstPotential lastPotential)
      (Coherent.Additive.subtractName lastPotential firstPotential)
      (CoherentNamed.mul coefficient period) (CoherentNamed.mul coefficient period)
      (Arithmetic.Add.coherentAdd_comm (CoherentNamed.neg firstPotential) lastPotential)
      (NamedEquivalent.refl (CoherentNamed.mul coefficient period).name)
  exact normalized.trans (split.trans
    ((Arithmetic.Add.coherentAdd_assoc radiusPart angularPart (CoherentNamed.mul imaginary periodPart)).symm.trans
      (combine.trans finalOrder)))

end CanonicalPotentials

end Word.Oriented

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration.Path.Primitive
open Purelib.Integration.Program
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Rational

namespace Word.Oriented

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Real
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration
open Purelib.Riemann.Periods

/-- A constant-target transport keeps the same completed comparison value. -/
theorem canonical_transport {Index : Sort u} {first last : Index} {Value : Sort v}
    (actual : Value) (original : first = last) :
    Eq.ndrec (motive := fun _ : Index => Value) actual original = actual := by
  cases original
  rfl

/-- Calibrate the same original unit-seeded programme by transporting only its certified output pointer.

The supplied potential-to-unit comparison remains the completed operand.
Its inverse is reindexed along the genuine original unit-seed identity;
no endpoint programme or observation is constructed or replayed.
-/
def unitSeedCalibration (first potential : CoherentNamed)
    (firstOriginal : first = Chart.Anchor.Unit.exactOneAnchor.output)
    (calibrated : NamedEquivalent potential.name Chart.Anchor.Unit.exactOneAnchor.output.name) :
    NamedEquivalent first.name potential.name :=
  Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name potential.name)
    calibrated.symm firstOriginal.symm

/-- Unit-seed pointer adoption retains the complete original inverse-and-transport comparison value. -/
theorem unitSeedCalibration_original (first potential : CoherentNamed)
    (firstOriginal : first = Chart.Anchor.Unit.exactOneAnchor.output)
    (calibrated : NamedEquivalent potential.name Chart.Anchor.Unit.exactOneAnchor.output.name) :
    unitSeedCalibration first potential firstOriginal calibrated =
      Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent value.name potential.name)
        calibrated.symm firstOriginal.symm := by
  rfl

/-- The same zero norm-log and positive-axis prefix give the actual half-radius complex potential zero.

The retained norm and prefix names are scaled by their original half and
imaginary factors. Only finite zero grouping is constructed; both paid
zero controllers and the supplied potential remain the operands.
-/
def unitPotentialZero (normName prefixName potential : CoherentNamed)
    (potentialOriginal : potential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) normName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) prefixName))
    (normZero : NamedEquivalent normName.name (CoherentNamed.Coherence.exact 0).name)
    (prefixZero : NamedEquivalent prefixName.name (CoherentNamed.Coherence.exact 0).name) :
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name := by
  let zero := CoherentNamed.Coherence.exact 0
  let half := CoherentNamed.Coherence.exact Constants.half
  let imaginary := CoherentNamed.Coherence.exact Constants.imaginaryUnit
  have realZero := (Product.Congruence.coherentMul_respects half half normName zero
    (NamedEquivalent.refl half.name) normZero).trans (Arithmetic.Mul.coherentMul_zero_right half)
  have imaginaryZero := (Product.Congruence.coherentMul_respects imaginary imaginary prefixName zero
    (NamedEquivalent.refl imaginary.name) prefixZero).trans (Arithmetic.Mul.coherentMul_zero_right imaginary)
  have parts := (Congruence.coherentAdd_respects (CoherentNamed.mul half normName) zero
    (CoherentNamed.mul imaginary prefixName) zero realZero imaginaryZero).trans
      (Arithmetic.Add.coherentAdd_zero_left zero)
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent value.name zero.name) parts potentialOriginal.symm

/-- Zero-potential grouping retains the complete original finite scaled-zero construction.

All original names and both completed zero controllers remain the exact
arguments of the comparison. The equation does not expose the producer's
body or replace either source observation.
-/
theorem unitPotentialZero_original (normName prefixName potential : CoherentNamed)
    (potentialOriginal : potential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) normName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) prefixName))
    (normZero : NamedEquivalent normName.name (CoherentNamed.Coherence.exact 0).name)
    (prefixZero : NamedEquivalent prefixName.name (CoherentNamed.Coherence.exact 0).name) :
    unitPotentialZero normName prefixName potential potentialOriginal normZero prefixZero = (by
  let zero := CoherentNamed.Coherence.exact 0
  let half := CoherentNamed.Coherence.exact Constants.half
  let imaginary := CoherentNamed.Coherence.exact Constants.imaginaryUnit
  have realZero := (Product.Congruence.coherentMul_respects half half normName zero
    (NamedEquivalent.refl half.name) normZero).trans (Arithmetic.Mul.coherentMul_zero_right half)
  have imaginaryZero := (Product.Congruence.coherentMul_respects imaginary imaginary prefixName zero
    (NamedEquivalent.refl imaginary.name) prefixZero).trans (Arithmetic.Mul.coherentMul_zero_right imaginary)
  have parts := (Congruence.coherentAdd_respects (CoherentNamed.mul half normName) zero
    (CoherentNamed.mul imaginary prefixName) zero realZero imaginaryZero).trans
      (Arithmetic.Add.coherentAdd_zero_left zero)
  exact Eq.ndrec (motive := fun value : CoherentNamed =>
    NamedEquivalent value.name zero.name) parts potentialOriginal.symm) := by
  rfl

/-- Genuine unit norm and positive-axis source geometry calibrate the retained first potential to the original seed.

The actual automatic positive-log programme, complete original canonical
endpoint observation and unit chart's own local programme supply zero.
Every completed controller is adopted with its original factory equation.
The saved potential-zero and seed-zero controllers remain the only final
composition operands. No branch discrepancy, winding, proposed initial
integer or exponential-kernel conclusion is a premise.
-/
def unit_potential_ofObservations (canonical : Source 1)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (phase : Direction 1) (unitPhase : phase.value = ⟨1, 0⟩)
    (initial : Endpoint.Prefix canonical phase) (head : CoherentNamed) (headOriginal : head = initial.program.output)
    (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (firstFold : CoherentNamed × GeometricApproximation)
    (foldOriginal : firstFold = Endpoint.ofFolds initial.quadrant initial.time raw periodFold)
    (actual : Endpoint.Observation canonical periodFold phase)
    (actualOriginal : actual = Endpoint.Observation.ofCaches initial head headOriginal raw rawOutput rawGeometric
      firstFold foldOriginal)
    (actualFoldOriginal : actual.fold = firstFold)
    (quarterHeads : Purelib.Data.Vector CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (rawCompared : NamedEquivalent raw.1.name (PeriodMatrix.geometricNamed raw.2).name)
    (rawComparedOriginal : rawCompared = Endpoint.folds_equivalent canonical initial.quadrant
      initial.program quarterHeads head quartersOriginal headOriginal raw rawOutput rawGeometric)
    (periodCompared : NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name)
    (periodComparedOriginal : periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
      (fun entry : Fin 4 => canonical.programs entry) quarterHeads quartersOriginal [0, 1, 2, 3]
      periodFold.1 periodFold.2 periodOutput periodGeometric)
    (firstCompared : NamedEquivalent firstFold.1.name (PeriodMatrix.geometricNamed firstFold.2).name)
    (firstComparedOriginal : firstCompared = Endpoint.equivalent initial.quadrant initial.time
      raw periodFold firstFold foldOriginal rawCompared periodCompared)
    (normPositive : 0 < (1 : Rational)) (normName : CoherentNamed)
    (normOriginal : normName = Positive.Coherent.positiveLog (Named.exact 1) (PositiveReal.exact 1 normPositive))
    (normZero : NamedEquivalent normName.name (CoherentNamed.Coherence.exact 0).name)
    (normZeroOriginal : normZero = Positive.Coherent.one_ofOutput normPositive normName normOriginal)
    (prefixZero : NamedEquivalent firstFold.1.name (CoherentNamed.Coherence.exact 0).name)
    (prefixZeroOriginal : prefixZero = Eq.ndrec
      (motive := fun fold : CoherentNamed × GeometricApproximation =>
        NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name)
      (Endpoint.Observation.zero_ofComparison canonical period periodOriginal periodFold periodGeometric phase
        unitPhase actual (Eq.ndrec
          (motive := fun fold : CoherentNamed × GeometricApproximation =>
            NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name)
          firstCompared actualFoldOriginal.symm)) actualFoldOriginal)
    (seedZero : NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name
      (CoherentNamed.Coherence.exact 0).name)
    (seedZeroOriginal : seedZero = (Arithmetic.Add.coherentAdd_zero_right _).trans
      (Chart.Primitive.localOutput_zero 1 Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl)))
    (potential : CoherentNamed)
    (potentialOriginal : potential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) normName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) firstFold.1))
    (potentialZero : NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name)
    (potentialZeroOriginal : potentialZero =
      unitPotentialZero normName firstFold.1 potential potentialOriginal normZero prefixZero) :
    NamedEquivalent potential.name Chart.Anchor.Unit.exactOneAnchor.output.name := by
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name) potentialZero potentialZeroOriginal
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name) retained normZeroOriginal
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name) retained prefixZeroOriginal
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name) retained firstComparedOriginal
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name) retained rawComparedOriginal
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name) retained periodComparedOriginal
  let retained := Eq.ndrec (motive := fun _ =>
    NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name) retained actualOriginal
  let seed := Eq.ndrec (motive := fun _ => NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name
    (CoherentNamed.Coherence.exact 0).name) seedZero seedZeroOriginal
  exact retained.trans seed.symm

/-- The adopted initial calibration is exactly the two original completed comparison operands.

All source, phase and automatic-programme equations remain proof indices.
The complete returned value is the retained potential-zero comparison
followed by the retained unit-seed-zero comparison in reverse.
-/
theorem unit_potential_ofObservations_original (canonical : Source 1)
    (period : CertifiedProgram.Program periodOperations) (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × GeometricApproximation)
    (periodOutput : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (phase : Direction 1) (unitPhase : phase.value = ⟨1, 0⟩)
    (initial : Endpoint.Prefix canonical phase) (head : CoherentNamed) (headOriginal : head = initial.program.output)
    (raw : CoherentNamed × GeometricApproximation)
    (rawOutput : raw.1 = RefinementProgram.outputSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (rawGeometric : raw.2 = RefinementProgram.geometricSum
      ((Endpoint.occurrences initial.quadrant).map (Endpoint.program canonical initial.program)))
    (firstFold : CoherentNamed × GeometricApproximation)
    (foldOriginal : firstFold = Endpoint.ofFolds initial.quadrant initial.time raw periodFold)
    (actual : Endpoint.Observation canonical periodFold phase)
    (actualOriginal : actual = Endpoint.Observation.ofCaches initial head headOriginal raw rawOutput rawGeometric
      firstFold foldOriginal)
    (actualFoldOriginal : actual.fold = firstFold)
    (quarterHeads : Purelib.Data.Vector CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (rawCompared : NamedEquivalent raw.1.name (PeriodMatrix.geometricNamed raw.2).name)
    (rawComparedOriginal : rawCompared = Endpoint.folds_equivalent canonical initial.quadrant
      initial.program quarterHeads head quartersOriginal headOriginal raw rawOutput rawGeometric)
    (periodCompared : NamedEquivalent periodFold.1.name (PeriodMatrix.geometricNamed periodFold.2).name)
    (periodComparedOriginal : periodCompared = RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
      (fun entry : Fin 4 => canonical.programs entry) quarterHeads quartersOriginal [0, 1, 2, 3]
      periodFold.1 periodFold.2 periodOutput periodGeometric)
    (firstCompared : NamedEquivalent firstFold.1.name (PeriodMatrix.geometricNamed firstFold.2).name)
    (firstComparedOriginal : firstCompared = Endpoint.equivalent initial.quadrant initial.time
      raw periodFold firstFold foldOriginal rawCompared periodCompared)
    (normPositive : 0 < (1 : Rational)) (normName : CoherentNamed)
    (normOriginal : normName = Positive.Coherent.positiveLog (Named.exact 1) (PositiveReal.exact 1 normPositive))
    (normZero : NamedEquivalent normName.name (CoherentNamed.Coherence.exact 0).name)
    (normZeroOriginal : normZero = Positive.Coherent.one_ofOutput normPositive normName normOriginal)
    (prefixZero : NamedEquivalent firstFold.1.name (CoherentNamed.Coherence.exact 0).name)
    (prefixZeroOriginal : prefixZero = Eq.ndrec
      (motive := fun fold : CoherentNamed × GeometricApproximation =>
        NamedEquivalent fold.1.name (CoherentNamed.Coherence.exact 0).name)
      (Endpoint.Observation.zero_ofComparison canonical period periodOriginal periodFold periodGeometric phase
        unitPhase actual (Eq.ndrec
          (motive := fun fold : CoherentNamed × GeometricApproximation =>
            NamedEquivalent fold.1.name (PeriodMatrix.geometricNamed fold.2).name)
          firstCompared actualFoldOriginal.symm)) actualFoldOriginal)
    (seedZero : NamedEquivalent Chart.Anchor.Unit.exactOneAnchor.output.name
      (CoherentNamed.Coherence.exact 0).name)
    (seedZeroOriginal : seedZero = (Arithmetic.Add.coherentAdd_zero_right _).trans
      (Chart.Primitive.localOutput_zero 1 Chart.Anchor.Unit.exactOneAnchor.chart (of_decide_eq_true rfl)))
    (potential : CoherentNamed)
    (potentialOriginal : potential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.half) normName)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Constants.imaginaryUnit) firstFold.1))
    (potentialZero : NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name)
    (potentialZeroOriginal : potentialZero =
      unitPotentialZero normName firstFold.1 potential potentialOriginal normZero prefixZero) :
    unit_potential_ofObservations
    canonical period periodOriginal periodFold periodOutput periodGeometric phase unitPhase initial head
    headOriginal raw rawOutput rawGeometric firstFold foldOriginal actual actualOriginal actualFoldOriginal
    quarterHeads quartersOriginal rawCompared rawComparedOriginal periodCompared periodComparedOriginal
    firstCompared firstComparedOriginal normPositive normName normOriginal normZero normZeroOriginal prefixZero
    prefixZeroOriginal seedZero seedZeroOriginal potential potentialOriginal potentialZero potentialZeroOriginal
      = potentialZero.trans seedZero.symm := by
  delta unit_potential_ofObservations
  have retain {Index : Type} {first last : Index} (original : first = last)
      {value : NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name}
      (saved : value = potentialZero) :
      Eq.ndrec (motive := fun _ : Index =>
        NamedEquivalent potential.name (CoherentNamed.Coherence.exact 0).name) value original = potentialZero :=
    (canonical_transport value original).trans saved
  have retained := retain potentialZeroOriginal (Eq.refl potentialZero)
  have retained := retain normZeroOriginal retained
  have retained := retain prefixZeroOriginal retained
  have retained := retain firstComparedOriginal retained
  have retained := retain rawComparedOriginal retained
  have retained := retain periodComparedOriginal retained
  have retained := (canonical_transport _ actualOriginal).trans retained
  refine congrArg₂ NamedEquivalent.trans ?_ ?_
  · exact retained
  · refine congrArg NamedEquivalent.symm ?_
    subst seedZero
    rfl

end Word.Oriented

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

end
