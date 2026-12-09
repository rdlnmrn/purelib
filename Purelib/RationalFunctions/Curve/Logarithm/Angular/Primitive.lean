module

import Purelib.Data.Rat.Fraction.Field

import Purelib.Tactic.Ring
import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Constants
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Map
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Integration.Path.Primitive
import Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Polynomial.Ascending.Gaussian.Evaluation
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Rational
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Integration.Polynomial.Gaussian.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Substitution
public import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.RationalFunctions.Curve.Logarithm.Admission
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Turning.Restriction
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical
import Purelib.Integration.Partition.Affine.Normalization
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization
import Purelib.Integration.Program.Gaussian.Admission.Conjugate
import Purelib.Geometry.Rational.Plane.Turn.Differential.Gaussian
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

/-!
# Angular meaning of original logarithm source cells

The original preparation and signed source cell retain the same differential.
Their actual rational map and formal real Jacobian derive the parameter-one
angular coefficient. Genuine source admissions pay finite samples and compare
supplied completed observations; no winding or endpoint value is assumed.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Cell.Oriented

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Geometric
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Ascending.Rational.Basic (CoefficientPolynomial scale)
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Program.Gaussian.Basic.RefinementProgram (RationalSource)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational.Plane
open Purelib.Riemann.Periods

variable {curve : RationalCurve} {start stop : Rational} {first last : BranchAt curve}

/-- Read the same original preparation's turning form through the actual signed logarithm source map.

The original map value and its formal Jacobian are each read once. This
coefficient view constructs no curve, derivative bank, scanner or program;
the physical map can be descending or stationary.
-/
def angularCoefficient (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last) (time : Rational) : Canonical :=
  let original := ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re
  let jacobian := ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re
  ⟨jacobian * Turn.Differential.eta (prepared.position 1 original) (prepared.tangent 1 original), 0⟩

/-- Read the original actual map and formal Jacobian of the retained angular coefficient. -/
theorem angularCoefficient_eq (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last) (time : Rational) :
    angularCoefficient prepared cell time =
      (let original := ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re
       let jacobian := ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re
       (⟨jacobian * Turn.Differential.eta
         (prepared.position 1 original) (prepared.tangent 1 original), 0⟩ : Canonical)) := by
  dsimp only [angularCoefficient]

/-- Supplied scalar value and Jacobian caches read the same original angular coefficient without reconstruction. -/
theorem angularCoefficient_ofValues (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last) (time value jacobian : Rational)
    (valueOriginal : value = ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (jacobianOriginal : jacobian = ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re) :
    angularCoefficient prepared cell time =
      (⟨jacobian * Turn.Differential.eta (prepared.position 1 value) (prepared.tangent 1 value), 0⟩ : Canonical) := by
  rewrite [angularCoefficient_eq, ← valueOriginal, ← jacobianOriginal]
  rfl

/-- The actual admitted logarithm differential has exactly the same original angular coefficient.

The retained signed map supplies its true denominator domain. Its actual
formal derivative is real there, so the Gaussian quotient identity applies
to the original physical position and retained differential cache.
-/
theorem angularCoefficient_logarithmic (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    angularCoefficient prepared cell time = (⟨((prepared.differential.tangent
      ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        curve.point (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re)) *
          (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).im, 0⟩ : Canonical) := by
  have real := (map cell).derivativeEval_real time (defined cell time lower upper)
  have jacobian : (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re, 0⟩ : Canonical) :=
    Canonical.ext rfl real
  rewrite [angularCoefficient_eq, jacobian]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (Turn.Differential.Gaussian.quotient_imaginary_tangent
      (curve.point (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re))
      (prepared.differential.tangent (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re))
      ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re).symm

/-- The original angular coefficient has its true normalized physical-interval chain factor.

The supplied reciprocal belongs to the original nonzero interval span.
The same original map value and formal Jacobian supply the normalized
coordinate and tangent. No parameter inverse or source meaning is assumed.
-/
theorem angularCoefficient_affine_chain (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last) (factor : Rational)
    (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0) (time : Rational) :
    angularCoefficient prepared cell time =
      (let original := ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re
       let jacobian := ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re
       prepared.turningCoefficient 1 (factor * (original - start)) * (⟨factor * jacobian, 0⟩ : Canonical)) := by
  let original := ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re
  let jacobian := ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re
  have cancel : (stop - start) * factor = 1 := by
    rewrite [factorOriginal]
    exact Rat.Fraction.mul_inv_cancel _ spanNonzero
  have parameter : start + (stop - start) * (factor * (original - start)) = original := by
    calc
      _ = start + ((stop - start) * factor) * (original - start) := by ring1
      _ = original := by rewrite [cancel]; ring1
  rewrite [angularCoefficient_eq]
  change (⟨jacobian * Turn.Differential.eta (prepared.position 1 original)
    (prepared.tangent 1 original), 0⟩ : Canonical) = _
  dsimp only [Turning.Prepared.turningCoefficient]
  rewrite [parameter]
  have scalar (value : Rational) : jacobian * value = ((stop - start) * value) * (factor * jacobian) := by
    calc
      _ = ((stop - start) * factor) * (jacobian * value) := by rewrite [cancel]; ring1
      _ = _ := by ring1
  apply Canonical.ext
  · change jacobian * _ = ((stop - start) * _) * (factor * jacobian) - 0 * 0
    exact (scalar _).trans (by ring1)
  · change (0 : Rational) = ((stop - start) * _) * 0 + 0 * (factor * jacobian)
    ring1

/-- Equal actual endpoint parameters force the same original signed cell map to that parameter throughout its cell. -/
theorem parameter_eq_of_endpoints (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last) (parameter : Rational)
    (firstOriginal : first.time = parameter) (lastOriginal : last.time = parameter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re = parameter := by
  cases cell with
  | inl cell =>
      have actual := (Cell.parameterization cell).range time lower upper
      rewrite [firstOriginal, lastOriginal] at actual
      exact actual.2.antisymm actual.1
  | inr reversed =>
      have actual := Reversal.range reversed.2 time lower upper
      rewrite [firstOriginal, lastOriginal] at actual
      exact actual.2.antisymm actual.1

/-- An actual constant-parameter signed cell has the true constant physical angular kernel times its formal Jacobian.

The original endpoint/range evidence supplies the constant physical point.
The Jacobian remains the original formal derivative; it is not inferred
from differentiation of a pointwise identity.
-/
theorem angularCoefficient_constant_chain (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last) (parameter : Rational)
    (firstOriginal : first.time = parameter) (lastOriginal : last.time = parameter)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    angularCoefficient prepared cell time =
      (⟨Turn.Differential.eta (prepared.position 1 parameter) (prepared.tangent 1 parameter), 0⟩ : Canonical) *
        (⟨((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re, 0⟩ : Canonical) := by
  rewrite [angularCoefficient_eq,
    parameter_eq_of_endpoints prepared cell parameter firstOriginal lastOriginal time lower upper]
  apply Canonical.ext
  · change _ * _ = _ * _ - 0 * 0
    ring1
  · change (0 : Rational) = _ * 0 + 0 * _
    ring1

/-- The actual rational pullback along the same signed cell map has its genuine original angular coefficient.

The original cell supplies its map domain, real values and actual curve
zero exclusion. The supplied original edge partials and formal rational
Jacobian derive the chain rule. Neither an angular admission nor a desired
source, winding or output relation enters this coefficient identity.
-/
theorem angularExpression_coefficient (prepared : Turning.Prepared curve start stop)
    (partials : Data.Vector (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (cell : Oriented prepared.differential first last)
    (expressionOriginal : expression = raw.pullback (map cell))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    expression.eval (Gaussian.Cast.Path.ofCoordinate time) = angularCoefficient prepared cell time := by
  let original := ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re
  have physical := (admission cell) 0 time lower upper
  have nonzero : prepared.position 1 original ≠ 0 := by
    intro zero
    exact physical.2.1 (Canonical.ext (congrArg Algebra.Quadratic.Pair.re zero)
      (congrArg Algebra.Quadratic.Pair.im zero))
  have mapped : (map cell).eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨original, 0⟩ : Canonical) :=
    Canonical.ext rfl (real cell time lower upper)
  have rawDefined : raw.Defined ((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)) := by
    rewrite [mapped]
    exact prepared.turningExpression_defined partials 1 (by decide) raw rawOriginal original physical.1 nonzero
  have jacobian : (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re, 0⟩ : Canonical) :=
    Canonical.ext rfl ((map cell).derivativeEval_real time (defined cell time lower upper))
  rewrite [expressionOriginal, RationalPolynomial.pullback_eval raw (map cell) _
    (defined cell time lower upper) rawDefined, mapped,
      prepared.turningExpression_physical partials partialsOriginal 1 (by decide) raw rawOriginal original
        physical.1 nonzero, jacobian, angularCoefficient_eq]
  apply Canonical.ext
  · change _ * _ - 0 * 0 = _ * _
    ring1
  · change _ * 0 + 0 * _ = 0
    ring1

/-- Genuine finite quotient bounds construct admission of the same original signed cell's angular source.

The program and all rational-expression/reciprocal caches are supplied
with their literal original constructor equations. The original physical
cell and formal derivative laws derive its coefficient internally.
No target admission, source/period equality or scanner count is assumed.
-/
theorem angularExpression_admitted (prepared : Turning.Prepared curve start stop)
    (partials : Data.Vector (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (raw expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (cell : Oriented prepared.differential first last)
    (expressionOriginal : expression = raw.pullback (map cell))
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RefinementProgram.RationalBounds expression lower upper numeratorBound)
    (reciprocalOriginal : reciprocal = upper⁻¹) (scaledNumerator residual : CoefficientPolynomial)
    (scaledOriginal : scaledNumerator = Basic.scale reciprocal expression.numerator)
    (residualOriginal : residual = Purelib.Polynomial.Ascending.Rational.Reciprocal.residual
      expression.denominator reciprocal)
    (block : Nat) (blockOriginal : block = Contraction.block lower upper) (program : RefinementProgram)
    (programOriginal : program = RefinementProgram.ofRationalCaches expression lower upper numeratorBound reciprocal
      bounds reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal) :
    program.Admits (angularCoefficient prepared cell) := by
  have admitted := RefinementProgram.ofRationalCaches_admits expression lower upper numeratorBound reciprocal
    bounds reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal
  rewrite [← programOriginal] at admitted
  exact admitted.congr (angularExpression_coefficient prepared partials partialsOriginal raw expression
    rawOriginal cell expressionOriginal)

/-- Original signed-cell angular admission also follows from its retained squared-denominator realization.

The original pullback and its computed positive realization remain separate
supplied caches. Actual finite bounds and literal rational-program provenance
derive admission, with the same original curve/map formal chain identity.
-/
theorem angularSquaredExpression_admitted (prepared : Turning.Prepared curve start stop)
    (partials : Data.Vector (DensePolynomial Rational) 2) (partialsOriginal : partials = prepared.edge.derivatives)
    (raw source expression : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (cell : Oriented prepared.differential first last) (sourceOriginal : source = raw.pullback (map cell))
    (expressionOriginal : expression = source.squareDenominator)
    (lower upper numeratorBound reciprocal : Rational)
    (bounds : RefinementProgram.RationalBounds expression lower upper numeratorBound)
    (reciprocalOriginal : reciprocal = upper⁻¹) (scaledNumerator residual : CoefficientPolynomial)
    (scaledOriginal : scaledNumerator = Basic.scale reciprocal expression.numerator)
    (residualOriginal : residual = Purelib.Polynomial.Ascending.Rational.Reciprocal.residual
      expression.denominator reciprocal)
    (block : Nat) (blockOriginal : block = Contraction.block lower upper) (program : RefinementProgram)
    (programOriginal : program = RefinementProgram.ofRationalCaches expression lower upper numeratorBound reciprocal
      bounds reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal) :
    program.Admits (angularCoefficient prepared cell) := by
  have actual : program.Admits (fun time => expression.eval ⟨time, 0⟩) := programOriginal.symm ▸
    RefinementProgram.ofRationalCaches_admits expression lower upper numeratorBound reciprocal bounds
      reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal
  have original := actual.squareDenominator expressionOriginal (by
    intro time timeLower timeUpper
    exact expression.defined_scalar time
      (bounds.1.trans_le (bounds.2.2 time timeLower timeUpper).1).ne')
  exact original.congr (angularExpression_coefficient prepared partials partialsOriginal raw source
    rawOriginal cell sourceOriginal)

/-- Genuine original whole and affine-interval sources compare with the constructed signed-cell angular program.

The target admission is derived from its retained positive realization and
literal rational-program caches. The actual map and formal Jacobian supply
the normalized coordinate chain. One original whole-source primitive pays
both samples; descending or equal inner endpoints need no inverse map.
The original physical outer interval must have nonzero span.
-/
theorem angularSquaredExpression_interval_sample_le (prepared : Turning.Prepared curve start stop)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (raw source expression : RationalPolynomial)
    (cell : Oriented prepared.differential first last)
    (lower upper numeratorBound reciprocal : Rational)
    (scaledNumerator residual : CoefficientPolynomial)
    (block : Nat) (target common interval : RefinementProgram)
    (initial terminal : Rational)
    (intervalPrepared : Turning.Prepared curve
      (start + (stop - start) * initial) (start + (stop - start) * terminal))
    (factor : Rational) (parameter tangent : Rational → Rational)
    (tangentBound displacementBound remainderBound : Rational) (stage : Nat) :
    partials = prepared.edge.derivatives →
    raw = prepared.turningExpression partials 1 →
    source = raw.pullback (map cell) →
    expression = source.squareDenominator →
    (bounds : RefinementProgram.RationalBounds expression lower upper numeratorBound) →
    (reciprocalOriginal : reciprocal = upper⁻¹) →
    (scaledOriginal : scaledNumerator = Basic.scale reciprocal expression.numerator) →
    (residualOriginal : residual = Purelib.Polynomial.Ascending.Rational.Reciprocal.residual
      expression.denominator reciprocal) →
    (blockOriginal : block = Contraction.block lower upper) →
    target = RefinementProgram.ofRationalCaches expression lower upper numeratorBound reciprocal
      bounds reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal →
    common.Admits (prepared.turningCoefficient 1) →
    interval.Admits (intervalPrepared.turningCoefficient 1) →
    factor = (stop - start)⁻¹ → stop - start ≠ 0 →
    (∀ time, 0 ≤ time → time ≤ 1 → parameter time =
      factor * (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start)) →
    (∀ time, 0 ≤ time → time ≤ 1 → tangent time =
      factor * ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re) →
    parameter 0 = initial → parameter 1 = terminal →
    (∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter time ∧ parameter time ≤ 1) →
    0 ≤ tangentBound → 0 ≤ remainderBound →
    (∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound) →
    (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter x - parameter y) ^ 2 ≤ displacementBound * (x - y) ^ 2) →
    (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter x - parameter y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4) →
    Gaussian.Norm.Basic.normSq ((interval.model stage).integralSample - (target.model stage).integralSample) ≤
      quarterRadius (8 * ((tangentBound + (terminal - initial) ^ 2) * common.errorScale +
        interval.errorScale + target.errorScale)) stage := by
  intro partialsOriginal rawOriginal sourceOriginal expressionOriginal bounds reciprocalOriginal
    scaledOriginal residualOriginal blockOriginal targetOriginal commonAdmitted intervalAdmitted
    factorOriginal spanNonzero parameterOriginal tangentOriginal initial_eq terminal_eq inside
    tangentNonnegative remainderNonnegative tangent_le displacement remainder
  have targetAdmitted := angularSquaredExpression_admitted prepared partials partialsOriginal raw source expression
    rawOriginal cell sourceOriginal expressionOriginal lower upper numeratorBound reciprocal bounds reciprocalOriginal
    scaledNumerator residual scaledOriginal residualOriginal block blockOriginal target targetOriginal
  have intervalChain (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
      intervalPrepared.turningCoefficient 1 time =
        prepared.turningCoefficient 1 (initial + (terminal - initial) * time) *
          (⟨terminal - initial, 0⟩ : Canonical) :=
    (intervalPrepared.turningCoefficient_congr
      (prepared.restrict (start + (stop - start) * initial) (start + (stop - start) * terminal))
      rfl rfl rfl 1 time).trans (prepared.turningCoefficient_restrict initial terminal 1 time)
  have mappedChain (time : Rational) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
      angularCoefficient prepared cell time =
        prepared.turningCoefficient 1 (parameter time) * (⟨tangent time, 0⟩ : Canonical) := by
    rewrite [parameterOriginal time timeLower timeUpper, tangentOriginal time timeLower timeUpper]
    exact angularCoefficient_affine_chain prepared cell factor factorOriginal spanNonzero time
  exact RefinementProgram.Admits.interval_reparameterization_sample_le commonAdmitted intervalAdmitted
    targetAdmitted parameter tangent initial terminal initial_eq terminal_eq inside
    tangentBound displacementBound remainderBound tangentNonnegative remainderNonnegative
    tangent_le displacement remainder intervalChain mappedChain stage

/-- True original singleton admissions pay this same logarithm cell's angular sample comparison. -/
theorem angular_sample_le (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last)
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model])
    (target : RefinementProgram) (targetAdmitted : target.Admits (angularCoefficient prepared cell)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((target.model stage).integralSample -
      (⟨((primitive cell).program.model stage).integralSample.im, 0⟩ : Canonical)) ≤
        quarterRadius (4 * (target.errorScale + (primitive cell).program.errorScale)) stage :=
  (admits cell singletons).imaginary_sample_le targetAdmitted
    (angularCoefficient_logarithmic prepared cell) stage

/-- The original signed logarithm sample has the same retained normalized turning primitive increment.

The rational target's genuine cached construction and physical coefficient
identity derive its admission internally. Its actual map and formal
Jacobian supply the normalized chain. Both finite estimates use the same
supplied reference cell and primitive; endpoints may descend or coincide.
-/
theorem angular_primitive_sample_le (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last)
    (expression : RationalPolynomial) (lower upper numeratorBound : Rational)
    (bounds : RefinementProgram.RationalBounds expression lower upper numeratorBound)
    (actual : RationalSource expression lower upper numeratorBound bounds)
    (coefficients : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate time) = angularCoefficient prepared cell time)
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model])
    (reference : RefinementProgram) (factor : Rational)
    (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (parameter tangent : Rational → Rational)
    (parameterOriginal : ∀ time, 0 ≤ time → time ≤ 1 → parameter time =
      factor * (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ time, 0 ≤ time → time ≤ 1 → tangent time =
      factor * ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter time ∧ parameter time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter x - parameter y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter x - parameter y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Gaussian.Norm.Basic.normSq
      (referenceCell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval referenceCell.polynomial
        (⟨time, 0⟩ : Canonical) - prepared.turningCoefficient 1 time) ≤ referenceCell.weightedAllowance)
    (retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (retainedOriginal : retained =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Gaussian.Norm.Basic.normSq
      (retained.value.eval (⟨factor * (last.time - start), 0⟩ : Canonical) -
        retained.value.eval (⟨factor * (first.time - start), 0⟩ : Canonical) -
          (⟨((primitive cell).program.model stage).integralSample.im, 0⟩ : Canonical)) ≤
      quarterRadius (8 * (tangentBound * reference.errorScale +
        2 * actual.program.errorScale + (primitive cell).program.errorScale)) stage := by
  have admitted := actual.admitted.congr coefficients
  have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans (tangent_le 0 (by decide) (by decide))
  have remainderNonnegative : 0 ≤ remainderBound := by
    have original := remainder 1 0 (by decide) (by decide) (by decide) (by decide)
    rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Rat.Fraction.Field.mul_one_direct] at original
    exact (Arithmetic.sq_nonneg_direct _).trans original
  have chain (time : Rational) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
      angularCoefficient prepared cell time =
        prepared.turningCoefficient 1 (parameter time) * (⟨tangent time, 0⟩ : Canonical) := by
    rewrite [parameterOriginal time timeLower timeUpper, tangentOriginal time timeLower timeUpper]
    exact angularCoefficient_affine_chain prepared cell factor factorOriginal spanNonzero time
  have mapped := RefinementProgram.Admits.reparameterization_cell_sample_le (source := reference)
    admitted parameter tangent inside tangentBound displacementBound remainderBound
    tangentNonnegative remainderNonnegative tangent_le displacement remainder chain
    stage referenceCell referenceOriginal referencePaid
  dsimp only at mapped
  have primitiveOriginal := congrArg
    (fun value : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => value.value)
    retainedOriginal
  have initial := parameterOriginal 0 (by decide) (by decide)
  have terminal := parameterOriginal 1 (by decide) (by decide)
  rewrite [Cell.Oriented.first cell] at initial
  rewrite [Cell.Oriented.last cell] at terminal
  rewrite [← primitiveOriginal, initial, terminal] at mapped
  have angular := angular_sample_le prepared cell singletons actual.program admitted stage
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ ((actual.program.model stage).integralSample) _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct mapped angular)
      (by decide : (0 : Rational) ≤ 2)).trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        generalize (1 / 4 : Rational) ^ stage = decay
        ring1))

/-- Adopt both completed original source observations and their retained same-stage angular projection.

The independently admitted target reads the same physical turning form.
Its genuine coefficient relation is derived internally from the original
map/differential; no source, output, period or winding equality is supplied.
-/
def angular_outputs_ofObservations (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last)
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model])
    (target : RefinementProgram) (targetAdmitted : target.Admits (angularCoefficient prepared cell))
    (sourceGeometric targetGeometric projected : GeometricApproximation) (sourceOutput targetOutput : CoherentNamed)
    (sourceOriginal : sourceGeometric = (primitive cell).program.geometric)
    (targetOriginal : targetGeometric = target.geometric)
    (projectionOriginal : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (sourceOutputOriginal : sourceOutput = (primitive cell).program.output)
    (targetOutputOriginal : targetOutput = target.output) :
    Equivalence.NamedEquivalent sourceOutput.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name targetOutput.name :=
  (admits cell singletons).imaginary_outputs_ofObservations targetAdmitted
    (angularCoefficient_logarithmic prepared cell) sourceGeometric targetGeometric projected sourceOutput targetOutput
    sourceOriginal targetOriginal projectionOriginal sourceOutputOriginal targetOutputOriginal

/-- Genuine signed interval estimates compare the same supplied completed angular source observations.

The mapped target admission is derived from the original raw pullback,
positive realization and rational-program caches. Both original affine
source admissions, formal map/Jacobian and true C1 bounds pay the existing
finite estimate. Inner endpoints may descend or coincide; the enclosing
physical span remains nonzero. The supplied outputs and geometric views
are consumed directly, without program, observer or primitive replay.
-/
def angularSquaredExpression_interval_outputs_ofObservations (prepared : Turning.Prepared curve start stop)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (raw source expression : RationalPolynomial)
    (cell : Oriented prepared.differential first last)
    (lower upper numeratorBound reciprocal : Rational)
    (scaledNumerator residual : CoefficientPolynomial)
    (block : Nat) (target common interval : RefinementProgram)
    (initial terminal : Rational)
    (intervalPrepared : Turning.Prepared curve
      (start + (stop - start) * initial) (start + (stop - start) * terminal))
    (factor : Rational) (parameter tangent : Rational → Rational)
    (tangentBound displacementBound remainderBound : Rational)
    (intervalOutput targetOutput : CoherentNamed)
    (intervalGeometric targetGeometric : GeometricApproximation) :
    partials = prepared.edge.derivatives →
    raw = prepared.turningExpression partials 1 →
    source = raw.pullback (map cell) →
    expression = source.squareDenominator →
    (bounds : RefinementProgram.RationalBounds expression lower upper numeratorBound) →
    (reciprocalOriginal : reciprocal = upper⁻¹) →
    (scaledOriginal : scaledNumerator = Basic.scale reciprocal expression.numerator) →
    (residualOriginal : residual = Purelib.Polynomial.Ascending.Rational.Reciprocal.residual
      expression.denominator reciprocal) →
    (blockOriginal : block = Contraction.block lower upper) →
    target = RefinementProgram.ofRationalCaches expression lower upper numeratorBound reciprocal
      bounds reciprocalOriginal scaledNumerator residual scaledOriginal residualOriginal block blockOriginal →
    common.Admits (prepared.turningCoefficient 1) →
    interval.Admits (intervalPrepared.turningCoefficient 1) →
    factor = (stop - start)⁻¹ → stop - start ≠ 0 →
    (∀ time, 0 ≤ time → time ≤ 1 → parameter time =
      factor * (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start)) →
    (∀ time, 0 ≤ time → time ≤ 1 → tangent time =
      factor * ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re) →
    parameter 0 = initial → parameter 1 = terminal →
    (∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter time ∧ parameter time ≤ 1) →
    0 ≤ tangentBound → 0 ≤ remainderBound →
    (∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound) →
    (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter x - parameter y) ^ 2 ≤ displacementBound * (x - y) ^ 2) →
    (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter x - parameter y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4) →
    intervalOutput = interval.output → targetOutput = target.output →
    intervalGeometric = interval.geometric → targetGeometric = target.geometric →
    Equivalence.NamedEquivalent intervalOutput.name targetOutput.name := by
  intro partialsOriginal rawOriginal sourceOriginal expressionOriginal bounds reciprocalOriginal
    scaledOriginal residualOriginal blockOriginal targetOriginal commonAdmitted intervalAdmitted
    factorOriginal spanNonzero parameterOriginal tangentOriginal initial_eq terminal_eq inside
    tangentNonnegative remainderNonnegative tangent_le displacement remainder
    intervalOutputOriginal targetOutputOriginal intervalGeometricOriginal targetGeometricOriginal
  let payment := 8 * ((tangentBound + (terminal - initial) ^ 2) * common.errorScale +
    interval.errorScale + target.errorScale)
  have nonnegative : 0 ≤ payment := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.add_le_add_direct tangentNonnegative (Arithmetic.sq_nonneg_direct _))
          common.errorScale_nonneg) interval.errorScale_nonneg) target.errorScale_nonneg)
  have samples (stage : Nat) :
      Gaussian.Norm.Basic.normSq (intervalGeometric.sample stage - targetGeometric.sample stage) ≤
        quarterRadius payment stage := by
    rewrite [intervalGeometricOriginal, targetGeometricOriginal]
    exact angularSquaredExpression_interval_sample_le prepared partials raw source expression cell
      lower upper numeratorBound reciprocal scaledNumerator residual block target common interval
      initial terminal intervalPrepared factor parameter tangent tangentBound displacementBound remainderBound stage
      partialsOriginal rawOriginal sourceOriginal expressionOriginal bounds reciprocalOriginal
      scaledOriginal residualOriginal blockOriginal targetOriginal commonAdmitted intervalAdmitted
      factorOriginal spanNonzero parameterOriginal tangentOriginal initial_eq terminal_eq inside
      tangentNonnegative remainderNonnegative tangent_le displacement remainder
  let firstView := Comparison.output_equivalent_geometric_ofObservations interval intervalOutput intervalGeometric
    intervalOutputOriginal intervalGeometricOriginal
  let lastView := Comparison.output_equivalent_geometric_ofObservations target targetOutput targetGeometric
    targetOutputOriginal targetGeometricOriginal
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    intervalGeometric targetGeometric payment nonnegative samples
  exact firstView.trans (compared.trans lastView.symm)

/-- The actual original logarithm cell's imaginary sample reads one retained physical turning primitive directly.

Its original singleton admission and formal map/Jacobian derive the true
angular coefficient chain. The same source allowance and reference cell
pay the finite primitive discrepancy, without an angular target program,
rational realization or target admission. Signed or coincident endpoints
and the original source/model/primitive caches remain retained.
-/
theorem imaginary_primitive_sample_le (prepared : Turning.Prepared curve start stop)
    (cell : Oriented prepared.differential first last)
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model])
    (reference : RefinementProgram) (factor : Rational)
    (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (parameter tangent : Rational → Rational)
    (parameterOriginal : ∀ time, 0 ≤ time → time ≤ 1 → parameter time =
      factor * (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ time, 0 ≤ time → time ≤ 1 → tangent time =
      factor * ((map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter time ∧ parameter time ≤ 1)
    (tangentBound displacementBound remainderBound : Rational)
    (tangent_le : ∀ time, 0 ≤ time → time ≤ 1 → tangent time ^ 2 ≤ tangentBound)
    (displacement : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter x - parameter y) ^ 2 ≤ displacementBound * (x - y) ^ 2)
    (remainder : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter x - parameter y - tangent y * (x - y)) ^ 2 ≤ remainderBound * (x - y) ^ 4)
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Gaussian.Norm.Basic.normSq
      (referenceCell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval referenceCell.polynomial
        (⟨time, 0⟩ : Canonical) - prepared.turningCoefficient 1 time) ≤ referenceCell.weightedAllowance)
    (retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (retainedOriginal : retained =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Gaussian.Norm.Basic.normSq
      (retained.value.eval (⟨factor * (last.time - start), 0⟩ : Canonical) -
        retained.value.eval (⟨factor * (first.time - start), 0⟩ : Canonical) -
          (⟨((primitive cell).program.model stage).integralSample.im, 0⟩ : Canonical)) ≤
      quarterRadius (4 * (tangentBound * reference.errorScale + (primitive cell).program.errorScale)) stage := by
  have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans (tangent_le 0 (by decide) (by decide))
  have remainderNonnegative : 0 ≤ remainderBound := by
    have original := remainder 1 0 (by decide) (by decide) (by decide) (by decide)
    rewrite [show (1 - 0 : Rational) ^ 4 = 1 by decide, Rat.Fraction.Field.mul_one_direct] at original
    exact (Arithmetic.sq_nonneg_direct _).trans original
  have chain (time : Rational) (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
      (⟨((prepared.differential.tangent (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) /
        curve.point (((map cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re)) *
          (map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).im, 0⟩ : Canonical) =
      prepared.turningCoefficient 1 (parameter time) * (⟨tangent time, 0⟩ : Canonical) := by
    have angular : angularCoefficient prepared cell time =
        prepared.turningCoefficient 1 (parameter time) * (⟨tangent time, 0⟩ : Canonical) := by
      rewrite [parameterOriginal time timeLower timeUpper, tangentOriginal time timeLower timeUpper]
      exact angularCoefficient_affine_chain prepared cell factor factorOriginal spanNonzero time
    exact (angularCoefficient_logarithmic prepared cell time timeLower timeUpper).symm.trans angular
  have mapped := (admits cell singletons).imaginary_reparameterization_cell_sample_le
    (reference := reference) parameter tangent inside tangentBound displacementBound remainderBound
    tangentNonnegative remainderNonnegative tangent_le displacement remainder chain
    stage referenceCell referenceOriginal referencePaid
  dsimp only at mapped
  have primitiveOriginal := congrArg
    (fun value : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox => value.value)
    retainedOriginal
  have initial := parameterOriginal 0 (by decide) (by decide)
  have terminal := parameterOriginal 1 (by decide) (by decide)
  rewrite [Cell.Oriented.first cell] at initial
  rewrite [Cell.Oriented.last cell] at terminal
  rewrite [← primitiveOriginal, initial, terminal] at mapped
  exact mapped

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Cell.Oriented

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

open Purelib
open Purelib.Integration.Partition
open Purelib.Geometry.Rational.Box (coordinate_between)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Basic.RefinementProgram (RationalSource)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Integration.Path.Primitive
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.Periods
open Purelib.Integration.Program
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Polynomial.Gaussian.Cell.Basic (CellModel)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

variable {curve : RationalCurve} {start stop : Rational} {first : BranchAt curve}
    {targets : List (BranchAt curve)}

/-- The same finite list of retained scales shares its original stage decay. -/
private theorem sum_radius {Item : Type} (items : List Item) (scale : Item → Rational) (stage : Nat) :
    Squares.coordinateSum (items.map (fun item => quarterRadius (scale item) stage)) =
      Squares.coordinateSum (items.map scale) * (1 / 4 : Rational) ^ stage := by
  induction items with
  | nil => change (0 : Rational) = 0 * _; ring1
  | cons head tail retained =>
      change quarterRadius (scale head) stage +
        Squares.coordinateSum (tail.map (fun item => quarterRadius (scale item) stage)) =
          (scale head + Squares.coordinateSum (tail.map scale)) * _
      rewrite [retained, quarterRadius_eq_mul_pow]
      generalize (1 / 4 : Rational) ^ stage = decay
      ring1

/-- Genuine retained quotient caches pay the whole original signed word's angular projection.

Every actual physical occurrence retains its original source program and
singleton admission. The target programs come from supplied original
rational-cache views with true whole-cell bounds. A genuine scalar
coefficient identity uses the same preparation, map and formal Jacobian;
no target admission, output equality or scanner count is a premise.
-/
theorem angular_sample_le (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (expression : Fin targets.length → RationalPolynomial)
    (lower upper numeratorBound : Fin targets.length → Rational)
    (bounds : ∀ index, RefinementProgram.RationalBounds (expression index)
      (lower index) (upper index) (numeratorBound index))
    (actual : ∀ index, RationalSource (expression index) (lower index) (upper index)
      (numeratorBound index) (bounds index))
    (coefficients : ∀ index time, 0 ≤ time → time ≤ 1 →
      (expression index).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Cell.Oriented.angularCoefficient prepared (word.step index) time)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model]) (stage : Nat) :
    Norm.Basic.normSq
      (Norm.Sum.Basic.gaussianSum (word.positions.map
          (fun index => ((actual index).program.model stage).integralSample)) -
        (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps
          (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample))).im, 0⟩ : Canonical)) ≤
      quarterRadius ((word.positions.length : Rational) * Squares.coordinateSum (word.positions.map
        (fun index => 4 * ((actual index).program.errorScale +
          (Cell.Oriented.primitive (word.step index)).program.errorScale)))) stage := by
  let sample {source target : BranchAt curve} (cell : Cell.Oriented prepared.differential source target) :=
    ((Cell.Oriented.primitive cell).program.model stage).integralSample
  have estimate := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum word.positions
    (fun index => ((actual index).program.model stage).integralSample)
    (fun index => (⟨(sample (word.step index)).im, 0⟩ : Canonical))
    (fun index => quarterRadius (4 * ((actual index).program.errorScale +
      (Cell.Oriented.primitive (word.step index)).program.errorScale)) stage) (by
      intro index _
      exact Cell.Oriented.angular_sample_le prepared (word.step index) (singletons index)
        (actual index).program ((actual index).admitted.congr (coefficients index)) stage)
  have projected : Norm.Sum.Basic.gaussianSum
      (word.positions.map (fun index => (⟨(sample (word.step index)).im, 0⟩ : Canonical))) =
        (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps sample)).im, 0⟩ : Canonical) := by
    have mapped := List.Map.map_map (fun value : Canonical => (⟨value.im, 0⟩ : Canonical))
      (fun index => sample (word.step index)) word.positions
    exact (congrArg Norm.Sum.Basic.gaussianSum mapped.symm).trans
      ((Norm.Sum.Basic.gaussianSum_imaginary _).trans
        (congrArg (fun value : Canonical => (⟨value.im, 0⟩ : Canonical))
          (congrArg Norm.Sum.Basic.gaussianSum (word.map_positions sample))))
  rewrite [projected] at estimate
  exact estimate.trans_eq (by
    rewrite [sum_radius, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

/-- One retained normalized turning primitive telescopes the original signed logarithm word.

Every occurrence keeps its original map, Jacobian, source program and
rational target caches. Genuine bounds derive each target admission and
its finite endpoint estimate. The same reference cell and primitive are
used at all endpoints; the original ordered path cancels intermediate
values, including descending or coincident occurrences.
-/
theorem angular_primitive_sample_le (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (expression : Fin targets.length → RationalPolynomial)
    (lower upper numeratorBound : Fin targets.length → Rational)
    (bounds : ∀ index, RefinementProgram.RationalBounds (expression index)
      (lower index) (upper index) (numeratorBound index))
    (actual : ∀ index, RationalSource (expression index) (lower index) (upper index)
      (numeratorBound index) (bounds index))
    (coefficients : ∀ index time, 0 ≤ time → time ≤ 1 →
      (expression index).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Cell.Oriented.angularCoefficient prepared (word.step index) time)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (reference : RefinementProgram) (factor : Rational)
    (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4)
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval referenceCell.polynomial
        (⟨time, 0⟩ : Canonical) - prepared.turningCoefficient 1 time) ≤ referenceCell.weightedAllowance)
    (retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (retainedOriginal : retained =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Norm.Basic.normSq
      (retained.value.eval (⟨factor * ((terminal word).time - start), 0⟩ : Canonical) -
        retained.value.eval (⟨factor * (first.time - start), 0⟩ : Canonical) -
          (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps
            (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample))).im, 0⟩ : Canonical)) ≤
      quarterRadius ((word.positions.length : Rational) * Squares.coordinateSum (word.positions.map
        (fun index => 8 * (tangentBound index * reference.errorScale +
          2 * (actual index).program.errorScale +
            (Cell.Oriented.primitive (word.step index)).program.errorScale)))) stage := by
  let potential (branch : BranchAt curve) : Canonical :=
    retained.value.eval (⟨factor * (branch.time - start), 0⟩ : Canonical)
  let sample {source target : BranchAt curve} (cell : Cell.Oriented prepared.differential source target) :=
    ((Cell.Oriented.primitive cell).program.model stage).integralSample
  have estimate := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum word.positions
    (fun index => potential (word.targetIndex index) - potential (word.sourceIndex index))
    (fun index => (⟨(sample (word.step index)).im, 0⟩ : Canonical))
    (fun index => quarterRadius (8 * (tangentBound index * reference.errorScale +
      2 * (actual index).program.errorScale +
        (Cell.Oriented.primitive (word.step index)).program.errorScale)) stage) (by
      intro index _
      exact Cell.Oriented.angular_primitive_sample_le prepared (word.step index) (expression index)
        (lower index) (upper index) (numeratorBound index) (bounds index) (actual index)
        (coefficients index) (singletons index) reference factor factorOriginal spanNonzero
        (parameter index) (tangent index) (parameterOriginal index) (tangentOriginal index) (inside index)
        (tangentBound index) (displacementBound index) (remainderBound index)
        (tangent_le index) (displacement index) (remainder index)
        stage referenceCell referenceOriginal referencePaid retained retainedOriginal)
  have endpointSum : Norm.Sum.Basic.gaussianSum
      (word.positions.map (fun index => potential (word.targetIndex index) - potential (word.sourceIndex index))) =
        potential (terminal word) - potential first := by
    rewrite [word.map_positions (fun {first last} _ => potential last - potential first)]
    exact Norm.Sum.Basic.gaussianSum_path_differences potential word
  have projected : Norm.Sum.Basic.gaussianSum
      (word.positions.map (fun index => (⟨(sample (word.step index)).im, 0⟩ : Canonical))) =
        (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps sample)).im, 0⟩ : Canonical) := by
    have mapped := List.Map.map_map (fun value : Canonical => (⟨value.im, 0⟩ : Canonical))
      (fun index => sample (word.step index)) word.positions
    exact (congrArg Norm.Sum.Basic.gaussianSum mapped.symm).trans
      ((Norm.Sum.Basic.gaussianSum_imaginary _).trans
        (congrArg (fun value : Canonical => (⟨value.im, 0⟩ : Canonical))
          (congrArg Norm.Sum.Basic.gaussianSum (word.map_positions sample))))
  rewrite [endpointSum, projected] at estimate
  exact estimate.trans_eq (by
    rewrite [sum_radius, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

/-- Compare supplied completed signed-word observations with their genuine retained angular source bank.

The original path and its already-completed Integral supply the same
whole output and saved head bank. Both geometric folds, every target
head and its whole output are actual supplied caches. Per-occurrence
quotient bounds and physical coefficient identities derive the finite
comparison; no source, FTC, full fold or scanner is replayed.
-/
def angular_outputs_ofObservations (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (positions : List (Fin targets.length)) (positionsOriginal : positions = word.positions)
    (expression : Fin targets.length → RationalPolynomial)
    (lower upper numeratorBound : Fin targets.length → Rational)
    (bounds : ∀ index, RefinementProgram.RationalBounds (expression index)
      (lower index) (upper index) (numeratorBound index))
    (actual : ∀ index, RationalSource (expression index) (lower index) (upper index)
      (numeratorBound index) (bounds index))
    (coefficients : ∀ index time, 0 ≤ time → time ≤ 1 →
      (expression index).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Cell.Oriented.angularCoefficient prepared (word.step index) time)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (path : PrimitivePath (BranchAt.output first) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric targetGeometric projected : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (targetOriginal : targetGeometric = RefinementProgram.geometricSum
      (positions.map (fun index => (actual index).program)))
    (projectionOriginal : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (targetHeads : Fin targets.length → CoherentNamed)
    (headsOriginal : ∀ index, targetHeads index = (actual index).program.output)
    (targetOutput : CoherentNamed)
    (targetOutputOriginal : targetOutput = RefinementProgram.outputSum
      (positions.map (fun index => (actual index).program))) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name targetOutput.name := by
  let sources := fun index => (Cell.Oriented.primitive (word.step index)).program
  let sourceCoefficients := fun index time =>
    (prepared.differential.tangent
      ((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re /
        curve.point (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re)) *
      (Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)
  have originalPrograms : path.programs = word.readSteps
      (fun cell => (Cell.Oriented.primitive cell).program) :=
    (congrArg PrimitivePath.programs pathOriginal).trans (primitiveTo_programs word (terminal word) rfl)
  have displayed : positions.map sources = word.readSteps (fun cell => (Cell.Oriented.primitive cell).program) := by
    rewrite [positionsOriginal]
    exact word.map_positions (fun cell => (Cell.Oriented.primitive cell).program)
  have sourcePrograms := originalPrograms.trans displayed.symm
  have sourceAdmitted : ∀ index ∈ positions, (sources index).Admits (sourceCoefficients index) :=
    fun index _ => Cell.Oriented.admits (word.step index) (singletons index)
  have targetAdmitted : ∀ index ∈ positions, ((actual index).program).Admits
      (fun time => (expression index).eval (Gaussian.Cast.Path.ofCoordinate time)) :=
    fun index _ => (actual index).admitted
  have chain (index : Fin targets.length) (_ : index ∈ positions) (time : Rational)
      (timeLower : 0 ≤ time) (timeUpper : time ≤ 1) :
      (expression index).eval (Gaussian.Cast.Path.ofCoordinate time) =
        (⟨(sourceCoefficients index time).im, 0⟩ : Canonical) :=
    (coefficients index time timeLower timeUpper).trans
      (Cell.Oriented.angularCoefficient_logarithmic prepared (word.step index) time timeLower timeUpper)
  exact RefinementProgram.Admits.imaginary_word_outputs_ofObservations positions sources
    (fun index => (actual index).program) sourceCoefficients
    (fun index time => (expression index).eval (Gaussian.Cast.Path.ofCoordinate time))
    sourceAdmitted targetAdmitted chain sourceGeometric targetGeometric projected integral.output
    (sourceOriginal.trans (congrArg RefinementProgram.geometricSum sourcePrograms))
    targetOriginal projectionOriginal sourceComparison targetHeads headsOriginal targetOutput targetOutputOriginal

/-- The original signed logarithm word has the same actual whole-interval physical angular source sample.

The retained affine source's genuine bounds, original derivative tables
and physical domain derive its admission internally. One common original
cell primitive telescopes the signed word; its true normalized endpoints
read that same source's sample. No source equality or scanner count is an
input, and the physical enclosing interval may descend.
-/
theorem angular_whole_sample_le (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (firstOriginal : first.time = start) (terminalOriginal : (terminal word).time = stop)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (referenceLower referenceUpper referenceBound : Rational)
    (reference : RefinementProgram.AffineSource raw ⟨start, stop⟩ referenceLower referenceUpper referenceBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (expression : Fin targets.length → RationalPolynomial)
    (lower upper numeratorBound : Fin targets.length → Rational)
    (bounds : ∀ index, RefinementProgram.RationalBounds (expression index)
      (lower index) (upper index) (numeratorBound index))
    (actual : ∀ index, RationalSource (expression index) (lower index) (upper index)
      (numeratorBound index) (bounds index))
    (coefficients : ∀ index time, 0 ≤ time → time ≤ 1 →
      (expression index).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Cell.Oriented.angularCoefficient prepared (word.step index) time)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (factor : Rational) (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4) (stage : Nat) :
    Norm.Basic.normSq ((reference.program.model stage).integralSample -
      (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps
        (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample))).im, 0⟩ : Canonical)) ≤
      quarterRadius ((word.positions.length : Rational) * Squares.coordinateSum (word.positions.map
        (fun index => 8 * (tangentBound index * reference.program.errorScale +
          2 * (actual index).program.errorScale +
            (Cell.Oriented.primitive (word.step index)).program.errorScale)))) stage := by
  have admitted := prepared.turningExpression_affineSource_admitted_of_domain
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    partials partialsOriginal raw rawOriginal
    referenceLower referenceUpper referenceBound reference defined
  obtain ⟨cell, original, paid⟩ := admitted stage
  have estimate := angular_primitive_sample_le prepared word expression lower upper numeratorBound bounds actual
    coefficients singletons reference.program factor factorOriginal spanNonzero parameter tangent
    parameterOriginal tangentOriginal inside tangentBound displacementBound remainderBound
    tangent_le displacement remainder stage cell original paid
    (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) rfl
  have firstParameter : factor * (first.time - start) = 0 := by
    rewrite [firstOriginal]
    ring1
  have lastParameter : factor * ((terminal word).time - start) = 1 := by
    rewrite [terminalOriginal, factorOriginal]
    exact (show (stop - start)⁻¹ * (stop - start) = (stop - start) * (stop - start)⁻¹ by ring1).trans
      (Rat.Fraction.mul_inv_cancel _ spanNonzero)
  rewrite [firstParameter, lastParameter] at estimate
  change Norm.Basic.normSq
    ((DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox).value.eval 1 -
      (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox).value.eval 0 - _) ≤ _
    at estimate
  rewrite [Primitive.displacedPrimitive_increment] at estimate
  have sample : (reference.program.model stage).integralSample = cell.integralSample := by
    change (Integration.Polynomial.Gaussian.Path.Basic.PathModel.mk
      (reference.program.model stage).cells).integralSample = _
    rewrite [original]
    exact Integration.Polynomial.Gaussian.Path.Basic.PathModel.singleton_integralSample cell
  rewrite [← sample] at estimate
  exact estimate

/-- Adopt the same completed signed-word observations against their genuine whole physical angular source.

The whole source is the supplied original affine-cache program; its bounds
and actual physical domain derive admission internally. Original signed
maps and true C1 evidence pay the finite telescope. Both supplied whole
geometric/output views and the completed original Integral comparison
are consumed directly, without another source fold, program or FTC.
-/
def angular_whole_outputs_ofObservations (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (positions : List (Fin targets.length)) (positionsOriginal : positions = word.positions)
    (firstOriginal : first.time = start) (terminalOriginal : (terminal word).time = stop)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (referenceLower referenceUpper referenceBound : Rational)
    (reference : RefinementProgram.AffineSource raw ⟨start, stop⟩ referenceLower referenceUpper referenceBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (expression : Fin targets.length → RationalPolynomial)
    (lower upper numeratorBound : Fin targets.length → Rational)
    (bounds : ∀ index, RefinementProgram.RationalBounds (expression index)
      (lower index) (upper index) (numeratorBound index))
    (actual : ∀ index, RationalSource (expression index) (lower index) (upper index)
      (numeratorBound index) (bounds index))
    (coefficients : ∀ index time, 0 ≤ time → time ≤ 1 →
      (expression index).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Cell.Oriented.angularCoefficient prepared (word.step index) time)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (factor : Rational) (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4)
    (path : PrimitivePath (BranchAt.output first) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric referenceGeometric projected : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (projectionOriginal : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (referenceOutput : CoherentNamed) (referenceOutputOriginal : referenceOutput = reference.program.output)
    (referenceGeometricOriginal : referenceGeometric = reference.program.geometric) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name referenceOutput.name := by
  let referenceProgram := reference.program
  let referenceScale := referenceProgram.errorScale
  let payment := (positions.length : Rational) * Squares.coordinateSum (positions.map
    (fun index => 8 * (tangentBound index * referenceScale + 2 * (actual index).program.errorScale +
      (Cell.Oriented.primitive (word.step index)).program.errorScale)))
  have nonnegative : 0 ≤ payment := Arithmetic.mul_nonneg_direct
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Squares.coordinateSum_map_nonnegative _ _ (by
      intro index _
      have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans
        (tangent_le index 0 (by decide) (by decide))
      exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct
            (Arithmetic.mul_nonneg_direct tangentNonnegative referenceProgram.errorScale_nonneg)
            (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (actual index).program.errorScale_nonneg))
          (Cell.Oriented.primitive (word.step index)).program.errorScale_nonneg)))
  have programs : path.programs =
      word.readSteps (fun cell => (Cell.Oriented.primitive cell).program) :=
    (congrArg PrimitivePath.programs pathOriginal).trans (primitiveTo_programs word (terminal word) rfl)
  have samples (stage : Nat) : Norm.Basic.normSq (projected.sample stage - referenceGeometric.sample stage) ≤
      quarterRadius payment stage := by
    rewrite [projectionOriginal, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      GeometricApproximation.sub_sample, GeometricApproximation.conj_sample,
      Gaussian.Constants.inverseTwoI_conjugate_difference]
    have sourceSample : sourceGeometric.sample stage = Norm.Sum.Basic.gaussianSum (word.readSteps
        (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample)) := by
      rewrite [sourceOriginal, RefinementProgram.geometricSum_sample_eq_gaussianSum, programs]
      exact congrArg Norm.Sum.Basic.gaussianSum
        (word.map_readSteps (fun cell => (Cell.Oriented.primitive cell).program)
          (fun program => (program.model stage).integralSample))
    rewrite [sourceSample, referenceGeometricOriginal]
    have estimate := angular_whole_sample_le prepared word firstOriginal terminalOriginal partials partialsOriginal
      raw rawOriginal referenceLower referenceUpper referenceBound reference defined expression lower upper
      numeratorBound bounds actual coefficients singletons factor factorOriginal spanNonzero parameter tangent
      parameterOriginal tangentOriginal inside tangentBound displacementBound remainderBound
      tangent_le displacement remainder stage
    rewrite [← positionsOriginal] at estimate
    exact (Norm.Bounds.normSq_sub_symm _ _).trans_le estimate
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    projected referenceGeometric payment nonnegative samples
  let adopted := Comparison.output_equivalent_geometric_ofObservations referenceProgram referenceOutput
    referenceGeometric referenceOutputOriginal referenceGeometricOriginal
  exact ⟨sourceComparison, compared.trans adopted.symm⟩

/-- The same enclosing primitive compares an original signed word with its actual physical endpoint interval.

Both source programs are actual retained affine quotient caches with true
bounds. Their admissions and the partial interval's domain are derived
internally from the original tables, physical domain and normalized
endpoint bounds. The same primitive cancels every ordered intermediate
endpoint; the actual endpoint interval may descend or have zero span.
Only the genuine enclosing span is inverted, never the endpoint span.
-/
theorem angular_interval_sample_le (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (referenceLower referenceUpper referenceBound : Rational)
    (reference : RefinementProgram.AffineSource raw ⟨start, stop⟩ referenceLower referenceUpper referenceBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (expression : Fin targets.length → RationalPolynomial)
    (lower upper numeratorBound : Fin targets.length → Rational)
    (bounds : ∀ index, RefinementProgram.RationalBounds (expression index)
      (lower index) (upper index) (numeratorBound index))
    (actual : ∀ index, RationalSource (expression index) (lower index) (upper index)
      (numeratorBound index) (bounds index))
    (coefficients : ∀ index time, 0 ≤ time → time ≤ 1 →
      (expression index).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Cell.Oriented.angularCoefficient prepared (word.step index) time)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (intervalLower intervalUpper intervalBound : Rational)
    (interval : RefinementProgram.AffineSource raw ⟨first.time, (terminal word).time⟩
      intervalLower intervalUpper intervalBound)
    (factor : Rational) (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (firstInside : 0 ≤ factor * (first.time - start) ∧ factor * (first.time - start) ≤ 1)
    (lastInside : 0 ≤ factor * ((terminal word).time - start) ∧ factor * ((terminal word).time - start) ≤ 1)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4) (stage : Nat) :
    Norm.Basic.normSq ((interval.program.model stage).integralSample -
      (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps
        (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample))).im, 0⟩ : Canonical)) ≤
      quarterRadius (2 * ((word.positions.length : Rational) * Squares.coordinateSum (word.positions.map
        (fun index => 8 * (tangentBound index * reference.program.errorScale +
          2 * (actual index).program.errorScale +
            (Cell.Oriented.primitive (word.step index)).program.errorScale))) +
        4 * ((factor * ((terminal word).time - start) - factor * (first.time - start)) ^ 2 *
          reference.program.errorScale + interval.program.errorScale))) stage := by
  let initial := factor * (first.time - start)
  let finish := factor * ((terminal word).time - start)
  let normalized := Affine.normalize ⟨start, stop⟩ factor factorOriginal ⟨first.time, (terminal word).time⟩
  have initialReading : normalized.start = initial :=
    (Affine.normalize_start ⟨start, stop⟩ factor factorOriginal ⟨first.time, (terminal word).time⟩).trans
      (Affine.coordinate_eq ⟨start, stop⟩ factor factorOriginal first.time)
  have finishReading : normalized.finish = finish :=
    (Affine.normalize_finish ⟨start, stop⟩ factor factorOriginal ⟨first.time, (terminal word).time⟩).trans
      (Affine.coordinate_eq ⟨start, stop⟩ factor factorOriginal (terminal word).time)
  let linear := fun time : Rational => initial + (finish - initial) * time
  have linearInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ linear time ∧ linear time ≤ 1 := by
    have actual := coordinate_between firstInside lastInside ⟨lower, upper⟩
    change 0 ≤ initial + (finish - initial) * time ∧ initial + (finish - initial) * time ≤ 1
    rewrite [show initial + (finish - initial) * time = initial + time * (finish - initial) by ring1]
    exact actual
  have firstCoordinate := Affine.source_coordinate ⟨start, stop⟩ factor factorOriginal spanNonzero first.time
  have lastCoordinate := Affine.source_coordinate ⟨start, stop⟩ factor factorOriginal spanNonzero (terminal word).time
  rewrite [Affine.coordinate_eq] at firstCoordinate lastCoordinate
  change start + (stop - start) * initial = first.time at firstCoordinate
  change start + (stop - start) * finish = (terminal word).time at lastCoordinate
  have physical (time : Rational) : start + (stop - start) * linear time =
      first.time + ((terminal word).time - first.time) * time := by
    calc
      _ = (start + (stop - start) * initial) +
        ((start + (stop - start) * finish) - (start + (stop - start) * initial)) * time := by
          dsimp only [linear]
          ring1
      _ = _ := by rewrite [firstCoordinate, lastCoordinate]; rfl
  have intervalDomain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      curve.denominatorAt (first.time + ((terminal word).time - first.time) * time) ≠ 0 := by
    rewrite [← physical time]
    exact defined (linear time) (linearInside time lower upper).1 (linearInside time lower upper).2
  let piece := prepared.restrict first.time (terminal word).time
  have intervalAdmitted := piece.turningExpression_affineSource_admitted_of_domain
      (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      partials partialsOriginal raw
      (rawOriginal.trans (prepared.turningExpression_restrict partials 1 first.time (terminal word).time).symm)
      intervalLower intervalUpper intervalBound interval intervalDomain
  have chain (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
      (prepared.restrict first.time (terminal word).time).turningCoefficient 1 time =
        prepared.turningCoefficient 1 (linear time) * (⟨finish - initial, 0⟩ : Canonical) := by
    have actual := prepared.turningCoefficient_normalized factor factorOriginal spanNonzero
      ⟨first.time, (terminal word).time⟩ normalized rfl (prepared.restrict first.time (terminal word).time) 1 time
    dsimp only [Affine.sourceParameter] at actual
    rewrite [initialReading, finishReading] at actual
    exact actual
  have linearDisplacement (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y) ^ 2 ≤ (finish - initial) ^ 2 * (x - y) ^ 2 := by
    exact (show (linear x - linear y) ^ 2 = (finish - initial) ^ 2 * (x - y) ^ 2 by
      dsimp only [linear]; ring1).le
  have linearRemainder (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y - (finish - initial) * (x - y)) ^ 2 ≤ 0 * (x - y) ^ 4 := by
    exact (show (linear x - linear y - (finish - initial) * (x - y)) ^ 2 = 0 * (x - y) ^ 4 by
      dsimp only [linear]; ring1).le
  have referenceAdmitted := prepared.turningExpression_affineSource_admitted_of_domain
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    partials partialsOriginal raw rawOriginal referenceLower referenceUpper referenceBound reference defined
  obtain ⟨cell, original, paid⟩ := referenceAdmitted stage
  have mapped := angular_primitive_sample_le prepared word expression lower upper numeratorBound bounds actual
    coefficients singletons reference.program factor factorOriginal spanNonzero parameter tangent
    parameterOriginal tangentOriginal inside tangentBound displacementBound remainderBound
    tangent_le displacement remainder stage cell original paid
    (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) rfl
  have affine := RefinementProgram.Admits.reparameterization_cell_sample_le
    (source := reference.program) intervalAdmitted linear (fun _ => finish - initial) linearInside
    ((finish - initial) ^ 2) ((finish - initial) ^ 2) 0 (Arithmetic.sq_nonneg_direct _) (by decide)
    (fun _ _ _ => Basic.le_refl _) linearDisplacement linearRemainder chain stage cell original paid
  dsimp only at affine
  have firstParameter : linear 0 = initial := by dsimp only [linear]; ring1
  have lastParameter : linear 1 = finish := by dsimp only [linear]; ring1
  rewrite [firstParameter, lastParameter] at affine
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
  let increment := primitive.value.eval (⟨finish, 0⟩ : Canonical) - primitive.value.eval (⟨initial, 0⟩ : Canonical)
  change Norm.Basic.normSq (increment - _) ≤ _ at affine mapped
  have reverseAffine :=
    (Norm.Bounds.normSq_sub_symm (interval.program.model stage).integralSample increment).trans_le affine
  exact ((Norm.Bounds.normSq_sub_le_via _ increment _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct reverseAffine mapped)
      (by decide : (0 : Rational) ≤ 2))).trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        ring1)

/-- Adopt completed original signed-word observations against their actual partial physical source.

Both source caches retain genuine constructor equations and whole-cell
bounds. The same enclosing primitive derives the finite comparison even
for coincident or descending word endpoints. Supplied normalized endpoint
coordinates and both program scales are cached outside occurrence readers.
The original completed Integral comparison and both whole observations
are consumed directly; no source program, head, fold or FTC is replayed.
-/
def angular_interval_outputs_ofObservations (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (positions : List (Fin targets.length)) (positionsOriginal : positions = word.positions)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (referenceLower referenceUpper referenceBound : Rational)
    (reference : RefinementProgram.AffineSource raw ⟨start, stop⟩ referenceLower referenceUpper referenceBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (expression : Fin targets.length → RationalPolynomial)
    (lower upper numeratorBound : Fin targets.length → Rational)
    (bounds : ∀ index, RefinementProgram.RationalBounds (expression index)
      (lower index) (upper index) (numeratorBound index))
    (actual : ∀ index, RationalSource (expression index) (lower index) (upper index)
      (numeratorBound index) (bounds index))
    (coefficients : ∀ index time, 0 ≤ time → time ≤ 1 →
      (expression index).eval (Gaussian.Cast.Path.ofCoordinate time) =
        Cell.Oriented.angularCoefficient prepared (word.step index) time)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (intervalLower intervalUpper intervalBound : Rational)
    (interval : RefinementProgram.AffineSource raw ⟨first.time, (terminal word).time⟩
      intervalLower intervalUpper intervalBound)
    (factor : Rational) (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (initial finish : Rational)
    (initialOriginal : initial = factor * (first.time - start))
    (finishOriginal : finish = factor * ((terminal word).time - start))
    (firstInside : 0 ≤ initial ∧ initial ≤ 1) (lastInside : 0 ≤ finish ∧ finish ≤ 1)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4)
    (path : PrimitivePath (BranchAt.output first) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric intervalGeometric projected : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (projectionOriginal : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (intervalOutput : CoherentNamed) (intervalOutputOriginal : intervalOutput = interval.program.output)
    (intervalGeometricOriginal : intervalGeometric = interval.program.geometric) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name intervalOutput.name := by
  let referenceProgram := reference.program
  let referenceScale := referenceProgram.errorScale
  let intervalProgram := interval.program
  let intervalScale := intervalProgram.errorScale
  let cellBudget := (positions.length : Rational) * Squares.coordinateSum (positions.map
    (fun index => 8 * (tangentBound index * referenceScale + 2 * (actual index).program.errorScale +
      (Cell.Oriented.primitive (word.step index)).program.errorScale)))
  let payment := 2 * (cellBudget + 4 * ((finish - initial) ^ 2 * referenceScale + intervalScale))
  have cellNonnegative : 0 ≤ cellBudget := Arithmetic.mul_nonneg_direct
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Squares.coordinateSum_map_nonnegative _ _ (by
      intro index _
      have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans
        (tangent_le index 0 (by decide) (by decide))
      exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 8)
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct
            (Arithmetic.mul_nonneg_direct tangentNonnegative referenceProgram.errorScale_nonneg)
            (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (actual index).program.errorScale_nonneg))
          (Cell.Oriented.primitive (word.step index)).program.errorScale_nonneg)))
  have nonnegative : 0 ≤ payment := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (Arithmetic.add_le_add_direct cellNonnegative (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) referenceProgram.errorScale_nonneg)
        intervalProgram.errorScale_nonneg)))
  have programs : path.programs =
      word.readSteps (fun cell => (Cell.Oriented.primitive cell).program) :=
    (congrArg PrimitivePath.programs pathOriginal).trans (primitiveTo_programs word (terminal word) rfl)
  have samples (stage : Nat) : Norm.Basic.normSq (projected.sample stage - intervalGeometric.sample stage) ≤
      quarterRadius payment stage := by
    rewrite [projectionOriginal, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      GeometricApproximation.sub_sample, GeometricApproximation.conj_sample,
      Gaussian.Constants.inverseTwoI_conjugate_difference]
    have sourceSample : sourceGeometric.sample stage = Norm.Sum.Basic.gaussianSum (word.readSteps
        (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample)) := by
      rewrite [sourceOriginal, RefinementProgram.geometricSum_sample_eq_gaussianSum, programs]
      exact congrArg Norm.Sum.Basic.gaussianSum
        (word.map_readSteps (fun cell => (Cell.Oriented.primitive cell).program)
          (fun program => (program.model stage).integralSample))
    rewrite [sourceSample, intervalGeometricOriginal]
    have initialInside : 0 ≤ factor * (first.time - start) ∧ factor * (first.time - start) ≤ 1 :=
      Eq.mp (congrArg (fun value : Rational => 0 ≤ value ∧ value ≤ 1) initialOriginal) firstInside
    have finishInside : 0 ≤ factor * ((terminal word).time - start) ∧ factor * ((terminal word).time - start) ≤ 1 :=
      Eq.mp (congrArg (fun value : Rational => 0 ≤ value ∧ value ≤ 1) finishOriginal) lastInside
    have estimate := angular_interval_sample_le prepared word partials partialsOriginal raw rawOriginal
      referenceLower referenceUpper referenceBound reference defined expression lower upper numeratorBound bounds actual
      coefficients singletons intervalLower intervalUpper intervalBound interval factor factorOriginal spanNonzero
      initialInside finishInside parameter tangent parameterOriginal tangentOriginal inside tangentBound
      displacementBound remainderBound tangent_le displacement remainder stage
    rewrite [← positionsOriginal, ← initialOriginal, ← finishOriginal] at estimate
    exact (Norm.Bounds.normSq_sub_symm _ _).trans_le estimate
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    projected intervalGeometric payment nonnegative samples
  let adopted := Comparison.output_equivalent_geometric_ofObservations intervalProgram intervalOutput
    intervalGeometric intervalOutputOriginal intervalGeometricOriginal
  exact ⟨sourceComparison, compared.trans adopted.symm⟩

/-- The original signed logarithm word's imaginary samples telescope on the same retained physical primitive.

Every occurrence supplies its original admitted source cell and genuine
map/Jacobian/C1 evidence. Direct imaginary projection pays the source's
own allowance; no per-occurrence angular target factory is needed. The
same primitive values cancel in the original ordered endpoint inventory,
retaining each sign and the actual first and terminal parameters.
-/
theorem imaginary_primitive_sample_le (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (reference : RefinementProgram) (factor : Rational)
    (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4)
    (stage : Nat) (referenceCell : CellModel) (referenceOriginal : (reference.model stage).cells = [referenceCell])
    (referencePaid : ∀ time, 0 ≤ time → time ≤ 1 → Norm.Basic.normSq
      (referenceCell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval referenceCell.polynomial
        (⟨time, 0⟩ : Canonical) - prepared.turningCoefficient 1 time) ≤ referenceCell.weightedAllowance)
    (retained : DensePrimitive (Primitive.displacedPolynomial referenceCell) Primitive.unitBox)
    (retainedOriginal : retained =
      DensePrimitive.ofPolynomial (Primitive.displacedPolynomial referenceCell) Primitive.unitBox) :
    Norm.Basic.normSq
      (retained.value.eval (⟨factor * ((terminal word).time - start), 0⟩ : Canonical) -
        retained.value.eval (⟨factor * (first.time - start), 0⟩ : Canonical) -
          (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps
            (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample))).im, 0⟩ : Canonical)) ≤
      quarterRadius ((word.positions.length : Rational) * Squares.coordinateSum (word.positions.map
        (fun index => 4 * (tangentBound index * reference.errorScale +
          (Cell.Oriented.primitive (word.step index)).program.errorScale)))) stage := by
  let potential (branch : BranchAt curve) : Canonical :=
    retained.value.eval (⟨factor * (branch.time - start), 0⟩ : Canonical)
  let sample {source target : BranchAt curve} (cell : Cell.Oriented prepared.differential source target) :=
    ((Cell.Oriented.primitive cell).program.model stage).integralSample
  have estimate := Norm.Sum.Bounds.normSq_gaussianSum_map_sub_le_sum word.positions
    (fun index => potential (word.targetIndex index) - potential (word.sourceIndex index))
    (fun index => (⟨(sample (word.step index)).im, 0⟩ : Canonical))
    (fun index => quarterRadius (4 * (tangentBound index * reference.errorScale +
      (Cell.Oriented.primitive (word.step index)).program.errorScale)) stage) (by
      intro index _
      exact Cell.Oriented.imaginary_primitive_sample_le prepared (word.step index)
        (singletons index) reference factor factorOriginal spanNonzero
        (parameter index) (tangent index) (parameterOriginal index) (tangentOriginal index) (inside index)
        (tangentBound index) (displacementBound index) (remainderBound index)
        (tangent_le index) (displacement index) (remainder index)
        stage referenceCell referenceOriginal referencePaid retained retainedOriginal)
  have endpointSum : Norm.Sum.Basic.gaussianSum
      (word.positions.map (fun index => potential (word.targetIndex index) - potential (word.sourceIndex index))) =
        potential (terminal word) - potential first := by
    rewrite [word.map_positions (fun {first last} _ => potential last - potential first)]
    exact Norm.Sum.Basic.gaussianSum_path_differences potential word
  have projected : Norm.Sum.Basic.gaussianSum
      (word.positions.map (fun index => (⟨(sample (word.step index)).im, 0⟩ : Canonical))) =
        (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps sample)).im, 0⟩ : Canonical) := by
    have mapped := List.Map.map_map (fun value : Canonical => (⟨value.im, 0⟩ : Canonical))
      (fun index => sample (word.step index)) word.positions
    exact (congrArg Norm.Sum.Basic.gaussianSum mapped.symm).trans
      ((Norm.Sum.Basic.gaussianSum_imaginary _).trans
        (congrArg (fun value : Canonical => (⟨value.im, 0⟩ : Canonical))
          (congrArg Norm.Sum.Basic.gaussianSum (word.map_positions sample))))
  rewrite [endpointSum, projected] at estimate
  exact estimate.trans_eq (by
    rewrite [sum_radius, quarterRadius_eq_mul_pow]
    generalize (1 / 4 : Rational) ^ stage = decay
    ring1)

/-- Original imaginary source samples compare with their actual physical endpoint interval.

The same enclosing primitive cancels the ordered signed word's interior
endpoints directly on its original logarithm samples. Both affine source
admissions follow from the original coefficient tables, domain and true
bounds. The endpoint interval may descend or have zero span; only the
nonzero enclosing span is inverted. No per-occurrence angular source
program or additional target admission is required.
-/
theorem imaginary_interval_sample_le (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (referenceLower referenceUpper referenceBound : Rational)
    (reference : RefinementProgram.AffineSource raw ⟨start, stop⟩ referenceLower referenceUpper referenceBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (intervalLower intervalUpper intervalBound : Rational)
    (interval : RefinementProgram.AffineSource raw ⟨first.time, (terminal word).time⟩
      intervalLower intervalUpper intervalBound)
    (factor : Rational) (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (firstInside : 0 ≤ factor * (first.time - start) ∧ factor * (first.time - start) ≤ 1)
    (lastInside : 0 ≤ factor * ((terminal word).time - start) ∧ factor * ((terminal word).time - start) ≤ 1)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4) (stage : Nat) :
    Norm.Basic.normSq ((interval.program.model stage).integralSample -
      (⟨(Norm.Sum.Basic.gaussianSum (word.readSteps
        (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample))).im, 0⟩ : Canonical)) ≤
      quarterRadius (2 * ((word.positions.length : Rational) * Squares.coordinateSum (word.positions.map
        (fun index => 4 * (tangentBound index * reference.program.errorScale +
          (Cell.Oriented.primitive (word.step index)).program.errorScale))) +
        4 * ((factor * ((terminal word).time - start) - factor * (first.time - start)) ^ 2 *
          reference.program.errorScale + interval.program.errorScale))) stage := by
  let initial := factor * (first.time - start)
  let finish := factor * ((terminal word).time - start)
  let normalized := Affine.normalize ⟨start, stop⟩ factor factorOriginal ⟨first.time, (terminal word).time⟩
  have initialReading : normalized.start = initial :=
    (Affine.normalize_start ⟨start, stop⟩ factor factorOriginal ⟨first.time, (terminal word).time⟩).trans
      (Affine.coordinate_eq ⟨start, stop⟩ factor factorOriginal first.time)
  have finishReading : normalized.finish = finish :=
    (Affine.normalize_finish ⟨start, stop⟩ factor factorOriginal ⟨first.time, (terminal word).time⟩).trans
      (Affine.coordinate_eq ⟨start, stop⟩ factor factorOriginal (terminal word).time)
  let linear := fun time : Rational => initial + (finish - initial) * time
  have linearInside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      0 ≤ linear time ∧ linear time ≤ 1 := by
    have actual := coordinate_between firstInside lastInside ⟨lower, upper⟩
    change 0 ≤ initial + (finish - initial) * time ∧ initial + (finish - initial) * time ≤ 1
    rewrite [show initial + (finish - initial) * time = initial + time * (finish - initial) by ring1]
    exact actual
  have firstCoordinate := Affine.source_coordinate ⟨start, stop⟩ factor factorOriginal spanNonzero first.time
  have lastCoordinate := Affine.source_coordinate ⟨start, stop⟩ factor factorOriginal spanNonzero (terminal word).time
  rewrite [Affine.coordinate_eq] at firstCoordinate lastCoordinate
  change start + (stop - start) * initial = first.time at firstCoordinate
  change start + (stop - start) * finish = (terminal word).time at lastCoordinate
  have physical (time : Rational) : start + (stop - start) * linear time =
      first.time + ((terminal word).time - first.time) * time := by
    calc
      _ = (start + (stop - start) * initial) +
        ((start + (stop - start) * finish) - (start + (stop - start) * initial)) * time := by
          dsimp only [linear]
          ring1
      _ = _ := by rewrite [firstCoordinate, lastCoordinate]; rfl
  have intervalDomain (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      curve.denominatorAt (first.time + ((terminal word).time - first.time) * time) ≠ 0 := by
    rewrite [← physical time]
    exact defined (linear time) (linearInside time lower upper).1 (linearInside time lower upper).2
  let piece := prepared.restrict first.time (terminal word).time
  have intervalAdmitted := piece.turningExpression_affineSource_admitted_of_domain
      (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
      partials partialsOriginal raw
      (rawOriginal.trans (prepared.turningExpression_restrict partials 1 first.time (terminal word).time).symm)
      intervalLower intervalUpper intervalBound interval intervalDomain
  have chain (time : Rational) (_ : 0 ≤ time) (_ : time ≤ 1) :
      (prepared.restrict first.time (terminal word).time).turningCoefficient 1 time =
        prepared.turningCoefficient 1 (linear time) * (⟨finish - initial, 0⟩ : Canonical) := by
    have actual := prepared.turningCoefficient_normalized factor factorOriginal spanNonzero
      ⟨first.time, (terminal word).time⟩ normalized rfl (prepared.restrict first.time (terminal word).time) 1 time
    dsimp only [Affine.sourceParameter] at actual
    rewrite [initialReading, finishReading] at actual
    exact actual
  have linearDisplacement (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y) ^ 2 ≤ (finish - initial) ^ 2 * (x - y) ^ 2 := by
    exact (show (linear x - linear y) ^ 2 = (finish - initial) ^ 2 * (x - y) ^ 2 by
      dsimp only [linear]; ring1).le
  have linearRemainder (x y : Rational) (_ : 0 ≤ x) (_ : x ≤ 1) (_ : 0 ≤ y) (_ : y ≤ 1) :
      (linear x - linear y - (finish - initial) * (x - y)) ^ 2 ≤ 0 * (x - y) ^ 4 := by
    exact (show (linear x - linear y - (finish - initial) * (x - y)) ^ 2 = 0 * (x - y) ^ 4 by
      dsimp only [linear]; ring1).le
  have referenceAdmitted := prepared.turningExpression_affineSource_admitted_of_domain
    (positive := Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1) (Nat.zero_lt_succ 0))
    partials partialsOriginal raw rawOriginal referenceLower referenceUpper referenceBound reference defined
  obtain ⟨cell, original, paid⟩ := referenceAdmitted stage
  have mapped := imaginary_primitive_sample_le prepared word singletons reference.program
    factor factorOriginal spanNonzero parameter tangent
    parameterOriginal tangentOriginal inside tangentBound displacementBound remainderBound
    tangent_le displacement remainder stage cell original paid
    (DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox) rfl
  have affine := RefinementProgram.Admits.reparameterization_cell_sample_le
    (source := reference.program) intervalAdmitted linear (fun _ => finish - initial) linearInside
    ((finish - initial) ^ 2) ((finish - initial) ^ 2) 0 (Arithmetic.sq_nonneg_direct _) (by decide)
    (fun _ _ _ => Basic.le_refl _) linearDisplacement linearRemainder chain stage cell original paid
  dsimp only at affine
  have firstParameter : linear 0 = initial := by dsimp only [linear]; ring1
  have lastParameter : linear 1 = finish := by dsimp only [linear]; ring1
  rewrite [firstParameter, lastParameter] at affine
  let primitive := DensePrimitive.ofPolynomial (Primitive.displacedPolynomial cell) Primitive.unitBox
  let increment := primitive.value.eval (⟨finish, 0⟩ : Canonical) - primitive.value.eval (⟨initial, 0⟩ : Canonical)
  change Norm.Basic.normSq (increment - _) ≤ _ at affine mapped
  have reverseAffine :=
    (Norm.Bounds.normSq_sub_symm (interval.program.model stage).integralSample increment).trans_le affine
  exact ((Norm.Bounds.normSq_sub_le_via _ increment _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct reverseAffine mapped)
      (by decide : (0 : Rational) ≤ 2))).trans_eq (by
        rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
        ring1)

/-- Compare supplied original word observations through direct imaginary source projection.

The actual enclosing and endpoint source caches derive the finite payment
without per-occurrence angular targets. Both program scales and normalized
endpoint coordinates are retained outside occurrence readers. The result
keeps the supplied Integral comparison and compares the supplied projected
whole observation with the supplied endpoint program output; no original
program, head, whole fold or FTC is recomputed.
-/
def imaginary_interval_outputs_ofObservations (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (positions : List (Fin targets.length)) (positionsOriginal : positions = word.positions)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (referenceLower referenceUpper referenceBound : Rational)
    (reference : RefinementProgram.AffineSource raw ⟨start, stop⟩ referenceLower referenceUpper referenceBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (intervalLower intervalUpper intervalBound : Rational)
    (interval : RefinementProgram.AffineSource raw ⟨first.time, (terminal word).time⟩
      intervalLower intervalUpper intervalBound)
    (factor : Rational) (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (initial finish : Rational)
    (initialOriginal : initial = factor * (first.time - start))
    (finishOriginal : finish = factor * ((terminal word).time - start))
    (firstInside : 0 ≤ initial ∧ initial ≤ 1) (lastInside : 0 ≤ finish ∧ finish ≤ 1)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4)
    (path : PrimitivePath (BranchAt.output first) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric intervalGeometric projected : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (_comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (projectionOriginal : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (intervalOutput : CoherentNamed) (intervalOutputOriginal : intervalOutput = interval.program.output)
    (intervalGeometricOriginal : intervalGeometric = interval.program.geometric) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name intervalOutput.name := by
  let referenceProgram := reference.program
  let referenceScale := referenceProgram.errorScale
  let intervalProgram := interval.program
  let intervalScale := intervalProgram.errorScale
  let cellBudget := (positions.length : Rational) * Squares.coordinateSum (positions.map
    (fun index => 4 * (tangentBound index * referenceScale +
      (Cell.Oriented.primitive (word.step index)).program.errorScale)))
  let payment := 2 * (cellBudget + 4 * ((finish - initial) ^ 2 * referenceScale + intervalScale))
  have cellNonnegative : 0 ≤ cellBudget := Arithmetic.mul_nonneg_direct
    (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
    (Squares.coordinateSum_map_nonnegative _ _ (by
      intro index _
      have tangentNonnegative := (Arithmetic.sq_nonneg_direct _).trans
        (tangent_le index 0 (by decide) (by decide))
      exact Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
        (Arithmetic.add_le_add_direct
          (Arithmetic.mul_nonneg_direct tangentNonnegative referenceProgram.errorScale_nonneg)
          (Cell.Oriented.primitive (word.step index)).program.errorScale_nonneg)))
  have nonnegative : 0 ≤ payment := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2)
    (Arithmetic.add_le_add_direct cellNonnegative (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct _) referenceProgram.errorScale_nonneg)
        intervalProgram.errorScale_nonneg)))
  have programs : path.programs =
      word.readSteps (fun cell => (Cell.Oriented.primitive cell).program) :=
    (congrArg PrimitivePath.programs pathOriginal).trans (primitiveTo_programs word (terminal word) rfl)
  have samples (stage : Nat) : Norm.Basic.normSq (projected.sample stage - intervalGeometric.sample stage) ≤
      quarterRadius payment stage := by
    rewrite [projectionOriginal, GeometricApproximation.mul_sample, GeometricApproximation.exact_sample,
      GeometricApproximation.sub_sample, GeometricApproximation.conj_sample,
      Gaussian.Constants.inverseTwoI_conjugate_difference]
    have sourceSample : sourceGeometric.sample stage = Norm.Sum.Basic.gaussianSum (word.readSteps
        (fun cell => ((Cell.Oriented.primitive cell).program.model stage).integralSample)) := by
      rewrite [sourceOriginal, RefinementProgram.geometricSum_sample_eq_gaussianSum, programs]
      exact congrArg Norm.Sum.Basic.gaussianSum
        (word.map_readSteps (fun cell => (Cell.Oriented.primitive cell).program)
          (fun program => (program.model stage).integralSample))
    rewrite [sourceSample, intervalGeometricOriginal]
    have initialInside : 0 ≤ factor * (first.time - start) ∧ factor * (first.time - start) ≤ 1 :=
      Eq.mp (congrArg (fun value : Rational => 0 ≤ value ∧ value ≤ 1) initialOriginal) firstInside
    have finishInside : 0 ≤ factor * ((terminal word).time - start) ∧ factor * ((terminal word).time - start) ≤ 1 :=
      Eq.mp (congrArg (fun value : Rational => 0 ≤ value ∧ value ≤ 1) finishOriginal) lastInside
    have estimate := imaginary_interval_sample_le prepared word partials partialsOriginal raw rawOriginal
      referenceLower referenceUpper referenceBound reference defined singletons
      intervalLower intervalUpper intervalBound interval factor factorOriginal spanNonzero
      initialInside finishInside parameter tangent parameterOriginal tangentOriginal inside tangentBound
      displacementBound remainderBound tangent_le displacement remainder stage
    rewrite [← positionsOriginal, ← initialOriginal, ← finishOriginal] at estimate
    exact (Norm.Bounds.normSq_sub_symm _ _).trans_le estimate
  let compared := Comparison.geometricNamed_equivalent_of_samples_close
    projected intervalGeometric payment nonnegative samples
  let adopted := Comparison.output_equivalent_geometric_ofObservations intervalProgram intervalOutput
    intervalGeometric intervalOutputOriginal intervalGeometricOriginal
  exact ⟨sourceComparison, compared.trans adopted.symm⟩

/-- Compare an original signed word with its same retained whole affine source.

The actual first and terminal physical parameters must be the enclosing
source endpoints, and its span must be nonzero. Endpoint index transport
preserves the whole source programme and all saved observations; genuine
map and C1 evidence pays the original imaginary primitive telescope.
No second endpoint source, programme, head, whole fold or FTC is prepared.
Closed nonconstant words are not identified by coincident physical values.
-/
def imaginary_whole_outputs_ofObservations (prepared : Turning.Prepared curve start stop)
    (word : Oriented prepared.differential first targets)
    (positions : List (Fin targets.length)) (positionsOriginal : positions = word.positions)
    (partials : Data.Vector (DensePolynomial Rational) 2)
    (partialsOriginal : partials = prepared.edge.derivatives)
    (raw : RationalPolynomial) (rawOriginal : raw = prepared.turningExpression partials 1)
    (referenceLower referenceUpper referenceBound : Rational)
    (reference : RefinementProgram.AffineSource raw ⟨start, stop⟩ referenceLower referenceUpper referenceBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt (start + (stop - start) * time) ≠ 0)
    (singletons : ∀ index : Fin targets.length, ∀ stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (firstOriginal : first.time = start) (lastOriginal : (terminal word).time = stop)
    (factor : Rational) (factorOriginal : factor = (stop - start)⁻¹) (spanNonzero : stop - start ≠ 0)
    (parameter tangent : Fin targets.length → Rational → Rational)
    (parameterOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → parameter index time =
      factor * (((Cell.Oriented.map (word.step index)).eval (Gaussian.Cast.Path.ofCoordinate time)).re - start))
    (tangentOriginal : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time =
      factor * ((Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time)).re)
    (inside : ∀ index time, 0 ≤ time → time ≤ 1 → 0 ≤ parameter index time ∧ parameter index time ≤ 1)
    (tangentBound displacementBound remainderBound : Fin targets.length → Rational)
    (tangent_le : ∀ index time, 0 ≤ time → time ≤ 1 → tangent index time ^ 2 ≤ tangentBound index)
    (displacement : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y) ^ 2 ≤ displacementBound index * (x - y) ^ 2)
    (remainder : ∀ index x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      (parameter index x - parameter index y - tangent index y * (x - y)) ^ 2 ≤
        remainderBound index * (x - y) ^ 4)
    (path : PrimitivePath (BranchAt.output first) (BranchAt.output (terminal word)))
    (pathOriginal : path = primitiveTo word (terminal word) rfl) (integral : PrimitivePath.Integral path)
    (sourceGeometric referenceGeometric projected : GeometricApproximation)
    (sourceOriginal : sourceGeometric = RefinementProgram.geometricSum path.programs)
    (sourceComparison : Equivalence.NamedEquivalent integral.output.name
      (PeriodMatrix.geometricNamed sourceGeometric).name)
    (comparisonOriginal : sourceComparison = integral.geometricComparison sourceGeometric sourceOriginal)
    (projectionOriginal : projected = (GeometricApproximation.exact Gaussian.Constants.inverseTwoI).mul
      (sourceGeometric.sub sourceGeometric.conj))
    (referenceOutput : CoherentNamed) (referenceOutputOriginal : referenceOutput = reference.program.output)
    (referenceGeometricOriginal : referenceGeometric = reference.program.geometric) :
    Equivalence.NamedEquivalent integral.output.name (PeriodMatrix.geometricNamed sourceGeometric).name ×
      Equivalence.NamedEquivalent (PeriodMatrix.geometricNamed projected).name referenceOutput.name := by
  have intervalOriginal : (⟨start, stop⟩ : Interval) =
      ⟨first.time, (terminal word).time⟩ :=
    congrArg₂ Interval.mk firstOriginal.symm lastOriginal.symm
  let endpoint : RefinementProgram.AffineSource raw ⟨first.time, (terminal word).time⟩
      referenceLower referenceUpper referenceBound := reference.cast rfl intervalOriginal
  have programOriginal : endpoint.program = reference.program := reference.cast_program rfl intervalOriginal
  have initialOriginal : (0 : Rational) = factor * (first.time - start) := by
    rewrite [firstOriginal]
    ring1
  have terminalOriginal : (1 : Rational) = factor * ((terminal word).time - start) := by
    rewrite [lastOriginal, factorOriginal]
    exact (Rat.Fraction.Field.inv_mul_cancel _ spanNonzero).symm
  exact imaginary_interval_outputs_ofObservations prepared word positions positionsOriginal partials partialsOriginal
    raw rawOriginal referenceLower referenceUpper referenceBound reference defined singletons
    referenceLower referenceUpper referenceBound endpoint factor factorOriginal spanNonzero
    0 1 initialOriginal terminalOriginal (by decide) (by decide)
    parameter tangent parameterOriginal tangentOriginal inside tangentBound displacementBound remainderBound
    tangent_le displacement remainder path pathOriginal integral sourceGeometric referenceGeometric projected
    sourceOriginal sourceComparison comparisonOriginal projectionOriginal referenceOutput
    (referenceOutputOriginal.trans (congrArg RefinementProgram.output programOriginal).symm)
    (referenceGeometricOriginal.trans (congrArg RefinementProgram.geometric programOriginal).symm)

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

end

end
