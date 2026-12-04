module
import Purelib.Polynomial.Dense.Gaussian.NonzeroEvaluation.Interval

import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Extensionality
import Purelib.Data.List.Map
import Purelib.Data.List.Range.Basic
import Purelib.Data.Gaussian.Cast

import Purelib.RationalFunctions.Curve.Basic
public import Purelib.RationalFunctions.Curve.Substitution
public import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Gaussian.Substitution.Composition
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Cached original rational-curve differentials

The actual numerator and denominator formal derivatives are retained once for
the original rational curve. Every tangent reading consumes those same caches
at the same original rational parameter, with the original squared denominator.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Field
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Substitution

set_option genInjectivity false in
/-- Original numerator and denominator derivative caches indexed by their actual original rational curve.

The two finite formal derivative constructors run once. The source curve
remains an index; pointwise tangent readers use these exact retained results.
-/
structure Differential (curve : RationalCurve) where
  /-- The retained actual original numerator derivative polynomial. -/
  numeratorDerivative : DensePolynomial Canonical
  /-- This cache comes from the same original numerator polynomial. -/
  numeratorDerivative_eq : numeratorDerivative = Gaussian.Derivative.derivative curve.numerator
  /-- The retained actual original denominator derivative polynomial. -/
  denominatorDerivative : DensePolynomial Canonical
  /-- This cache comes from the same original denominator polynomial. -/
  denominatorDerivative_eq : denominatorDerivative = Gaussian.Derivative.derivative curve.denominator

constructive_injectivity Differential

namespace Differential

/-- Compute both original rational-curve polynomial derivatives once and retain their original source identities. -/
@[expose] def ofCurve (curve : RationalCurve) : Differential curve :=
  let numeratorDerivative := Gaussian.Derivative.derivative curve.numerator
  let denominatorDerivative := Gaussian.Derivative.derivative curve.denominator
  ⟨numeratorDerivative, rfl, denominatorDerivative, rfl⟩

/-- Adopt the complete original derivative cache under a proved equality of its original curve index. -/
@[expose] def cast {curve target : RationalCurve} (differential : Differential curve) (same : curve = target) :
    Differential target := same ▸ differential

/-- Curve-index adoption retains the complete original derivative record. -/
theorem cast_original {curve target : RationalCurve} (differential : Differential curve) (same : curve = target) :
    HEq (differential.cast same) differential := by
  cases same
  rfl

/-- Curve-index adoption retains the exact original numerator derivative table. -/
theorem cast_numeratorDerivative {curve target : RationalCurve} (differential : Differential curve)
    (same : curve = target) : (differential.cast same).numeratorDerivative = differential.numeratorDerivative := by
  cases same
  rfl

/-- Curve-index adoption retains the exact original denominator derivative table. -/
theorem cast_denominatorDerivative {curve target : RationalCurve} (differential : Differential curve)
    (same : curve = target) : (differential.cast same).denominatorDerivative = differential.denominatorDerivative := by
  cases same
  rfl

/-- Read the original quotient-rule tangent from the same retained derivative polynomials and parameter. -/
@[expose] def tangent {curve : RationalCurve} (differential : Differential curve) (parameter : Rational) : Canonical :=
  let point := Gaussian.Cast.Path.ofCoordinate parameter
  let numerator := curve.numeratorAt parameter
  let denominator := curve.denominatorAt parameter
  let numeratorDerivative := differential.numeratorDerivative.eval point
  let denominatorDerivative := differential.denominatorDerivative.eval point
  (numeratorDerivative * denominator - numerator * denominatorDerivative) / (denominator * denominator)

/-- Materialize the actual quotient-rule tangent curve from the same supplied derivative caches.

The numerator products consume the retained numerator and denominator
partials. The denominator is the original denominator squared; no new
formal derivative is computed. Later point and domain readings use these
same finite polynomial tables.
-/
@[expose] def tangentCurve {curve : RationalCurve} (differential : Differential curve) : RationalCurve :=
  let numerator := differential.numeratorDerivative * curve.denominator -
    curve.numerator * differential.denominatorDerivative
  let denominator := curve.denominator * curve.denominator
  ⟨numerator, denominator⟩

/-- The original tangent-curve numerator evaluates to the actual cached quotient-rule numerator. -/
theorem tangentCurve_numeratorAt {curve : RationalCurve} (differential : Differential curve) (time : Rational) :
    differential.tangentCurve.numeratorAt time =
      differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) * curve.denominatorAt time -
        curve.numeratorAt time * differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) := by
  change ((_ * _ - _ * _) : DensePolynomial Canonical).eval _ = _
  rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  rfl

/-- The original tangent-curve denominator is the same original denominator squared at each actual parameter. -/
theorem tangentCurve_denominatorAt {curve : RationalCurve} (differential : Differential curve) (time : Rational) :
    differential.tangentCurve.denominatorAt time = curve.denominatorAt time * curve.denominatorAt time :=
  DensePolynomial.eval_mul _ _ _

/-- The actual tangent curve reads the supplied original differential at every original parameter. -/
theorem tangentCurve_point {curve : RationalCurve} (differential : Differential curve) (time : Rational) :
    differential.tangentCurve.point time = differential.tangent time := by
  change differential.tangentCurve.numeratorAt time / differential.tangentCurve.denominatorAt time = _
  rewrite [differential.tangentCurve_numeratorAt, differential.tangentCurve_denominatorAt]
  rfl

/-- The original curve's denominator witness gives the actual tangent curve's same-domain witness. -/
theorem tangentCurve_defined {curve : RationalCurve} (differential : Differential curve) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : differential.tangentCurve.denominatorAt time ≠ 0 := by
  rewrite [differential.tangentCurve_denominatorAt]
  exact Gaussian.Field.mul_ne_zero_direct defined defined

/-- Curve-index adoption reads the same actual original tangent without rebuilding either retained derivative table. -/
theorem cast_tangent {curve target : RationalCurve} (differential : Differential curve)
    (same : curve = target) (parameter : Rational) :
    (differential.cast same).tangent parameter = differential.tangent parameter := by
  cases same
  rfl

/-- The same retained tangent reads the original curve's actual formal quotient-rule differential. -/
theorem tangent_readback {curve : RationalCurve} (differential : Differential curve) (parameter : Rational) :
    differential.tangent parameter =
      ((Gaussian.Derivative.derivative curve.numerator).eval (Gaussian.Cast.Path.ofCoordinate parameter) *
          curve.denominatorAt parameter -
        curve.numeratorAt parameter *
          (Gaussian.Derivative.derivative curve.denominator).eval (Gaussian.Cast.Path.ofCoordinate parameter)) /
        (curve.denominatorAt parameter * curve.denominatorAt parameter) := by
  dsimp only [tangent]
  rewrite [differential.numeratorDerivative_eq, differential.denominatorDerivative_eq]
  rfl

/-- The actual squared tangent denominator stays nonzero on the original curve denominator domain. -/
theorem tangent_denominator_nonzero (curve : RationalCurve) (parameter : Rational)
    (defined : curve.denominatorAt parameter ≠ 0) :
    curve.denominatorAt parameter * curve.denominatorAt parameter ≠ 0 :=
  Gaussian.Field.mul_ne_zero_direct defined defined

/-- Multiplying the original tangent by its original denominator gives the checked quotient-rule remainder.

The original point and both retained derivative caches are used at the same
parameter. Cancellation requires the original curve denominator to be nonzero.
-/
theorem tangent_mul_denominator {curve : RationalCurve} (differential : Differential curve)
    (parameter : Rational) (defined : curve.denominatorAt parameter ≠ 0) :
    differential.tangent parameter * curve.denominatorAt parameter =
      differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) -
        curve.point parameter *
          differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) := by
  apply Gaussian.Field.mul_right_cancel_of_ne defined
  rewrite [Gaussian.Basic.mul_assoc]
  have cancelled := ExplicitField.div_mul_cancel
    (differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) * curve.denominatorAt parameter -
      curve.numeratorAt parameter *
        differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter))
    (tangent_denominator_nonzero curve parameter defined)
  change ((differential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter) *
      curve.denominatorAt parameter - curve.numeratorAt parameter *
      differential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate parameter)) /
      (curve.denominatorAt parameter * curve.denominatorAt parameter)) *
      (curve.denominatorAt parameter * curve.denominatorAt parameter) = _
  rewrite [cancelled, curve.numeratorAt_eq_point_mul_denominatorAt parameter defined]
  ring1

/-- The actual composed numerator derivative cache reads the original retained derivative times the actual map
derivative. -/
theorem numerator_precompose {curve : RationalCurve} (source : Differential curve)
    (map : DensePolynomial Canonical) (target : Differential (curve.precompose map)) (time mappedTime : Rational)
    (mapped : map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate mappedTime) :
    target.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      source.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) *
        (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time) := by
  rewrite [target.numeratorDerivative_eq, source.numeratorDerivative_eq]
  exact (Composition.derivative_compose curve.numerator map (Gaussian.Cast.Path.ofCoordinate time)).trans
    (congrArg (fun point => (Gaussian.Derivative.derivative curve.numerator).eval point *
      (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time)) mapped)

/-- The actual composed denominator derivative cache reads the original retained derivative times the same map
derivative. -/
theorem denominator_precompose {curve : RationalCurve} (source : Differential curve)
    (map : DensePolynomial Canonical) (target : Differential (curve.precompose map)) (time mappedTime : Rational)
    (mapped : map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate mappedTime) :
    target.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) *
        (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time) := by
  rewrite [target.denominatorDerivative_eq, source.denominatorDerivative_eq]
  exact (Composition.derivative_compose curve.denominator map (Gaussian.Cast.Path.ofCoordinate time)).trans
    (congrArg (fun point => (Gaussian.Derivative.derivative curve.denominator).eval point *
      (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time)) mapped)

/-- Original quotient-curve tangents obey polynomial reparameterization on the original mapped denominator domain.

Both original differential caches and the actual composed curve remain in
the inputs. The actual map derivative multiplies the original tangent; no
unproved tangent relation or proposed winding is an input.
-/
theorem tangent_precompose {curve : RationalCurve} (source : Differential curve)
    (map : DensePolynomial Canonical) (target : Differential (curve.precompose map)) (time mappedTime : Rational)
    (mapped : map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate mappedTime)
    (defined : curve.denominatorAt mappedTime ≠ 0) :
    target.tangent time = source.tangent mappedTime *
      (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time) := by
  have targetDomain := curve.denominatorAt_precompose_ne map time mappedTime mapped defined
  have targetReading := target.tangent_mul_denominator time targetDomain
  rewrite [curve.denominatorAt_precompose map time mappedTime mapped,
    source.numerator_precompose map target time mappedTime mapped,
    source.denominator_precompose map target time mappedTime mapped,
    curve.point_precompose map time mappedTime mapped] at targetReading
  apply Gaussian.Field.mul_right_cancel_of_ne defined
  calc
    _ = source.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) *
        (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time) -
        curve.point mappedTime * (source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) *
          (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time)) := targetReading
    _ = (source.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) -
        curve.point mappedTime * source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime)) *
        (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time) := by ring1
    _ = (source.tangent mappedTime * curve.denominatorAt mappedTime) *
        (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time) :=
      congrArg (fun value => value * (Gaussian.Derivative.derivative map).eval (Gaussian.Cast.Path.ofCoordinate time))
        (source.tangent_mul_denominator mappedTime defined).symm
    _ = _ := by ring1

/-- A finite cross-product identity and its formal first jet identify both original quotient jets. -/
private theorem quotient_cross_jet (a b c d da db dc dd speed : Canonical)
    (bNonzero : b ≠ 0) (dNonzero : d ≠ 0)
    (cross : c * b = a * d)
    (jet : dc * b + c * (db * speed) = da * speed * d + a * dd) :
    c / d = a / b ∧
      (dc * d - c * dd) / (d * d) = (da * b - a * db) / (b * b) * speed := by
  have productNonzero := Gaussian.Field.mul_ne_zero_direct bNonzero dNonzero
  have value : c / d = a / b := by
    apply Gaussian.Field.mul_right_cancel_of_ne productNonzero
    calc
      _ = (c / d * d) * b := by ring1
      _ = c * b := by rewrite [ExplicitField.div_mul_cancel _ dNonzero]; rfl
      _ = a * d := cross
      _ = (a / b * b) * d := by rewrite [ExplicitField.div_mul_cancel _ bNonzero]; rfl
      _ = _ := by ring1
  let q := a / b
  have firstValue : a = q * b := (ExplicitField.div_mul_cancel _ bNonzero).symm
  have lastValue : c = q * d := by
    have actual := ExplicitField.div_mul_cancel c dNonzero
    rewrite [value] at actual
    exact actual.symm
  have actualJet : dc * b + (q * d) * (db * speed) = da * speed * d + (q * b) * dd := by
    rewrite [← firstValue, ← lastValue]
    exact jet
  have remainder : (dc - q * dd) * b = (da - q * db) * speed * d := by
    calc
      _ = (dc * b + (q * d) * (db * speed)) - q * db * speed * d - q * dd * b := by ring1
      _ = (da * speed * d + (q * b) * dd) - q * db * speed * d - q * dd * b := by
        rewrite [actualJet]
        rfl
      _ = _ := by ring1
  have lastScaled : (dc * d - c * dd) / (d * d) * d = dc - q * dd := by
    apply Gaussian.Field.mul_right_cancel_of_ne dNonzero
    calc
      _ = (dc * d - c * dd) / (d * d) * (d * d) := by ring1
      _ = dc * d - c * dd := ExplicitField.div_mul_cancel _
        (Gaussian.Field.mul_ne_zero_direct dNonzero dNonzero)
      _ = _ := by rewrite [lastValue]; ring1
  have firstScaled : (da * b - a * db) / (b * b) * b = da - q * db := by
    apply Gaussian.Field.mul_right_cancel_of_ne bNonzero
    calc
      _ = (da * b - a * db) / (b * b) * (b * b) := by ring1
      _ = da * b - a * db := ExplicitField.div_mul_cancel _
        (Gaussian.Field.mul_ne_zero_direct bNonzero bNonzero)
      _ = _ := by rewrite [firstValue]; ring1
  refine ⟨value, ?_⟩
  apply Gaussian.Field.mul_right_cancel_of_ne productNonzero
  calc
    _ = ((dc * d - c * dd) / (d * d) * d) * b := by ring1
    _ = (dc - q * dd) * b := by rewrite [lastScaled]; rfl
    _ = (da - q * db) * speed * d := remainder
    _ = ((da * b - a * db) / (b * b) * b) * speed * d := by rewrite [firstScaled]; rfl
    _ = _ := by ring1

/-- Original cross-product tables derive point and signed tangent correspondence on the actual quotient domains.

The supplied composition tables retain the original source numerator and
its denominator under the same polynomial parameter. Differentiating their
finite cross-polynomial identity gives the first-jet relation from the
actual two differential caches. Both original denominator exclusions remain
explicit; no pointwise equality is differentiated or curve reconstructed.
-/
theorem point_tangent_of_cross {source target : RationalCurve}
    (sourceDifferential : Differential source) (targetDifferential : Differential target)
    (parameter numerator denominator : DensePolynomial Canonical)
    (numeratorOriginal : numerator = Composition.compose source.numerator parameter)
    (denominatorOriginal : denominator = Composition.compose source.denominator parameter)
    (agreement : target.numerator * denominator = numerator * target.denominator)
    (time mappedTime speed : Rational)
    (mapped : parameter.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate mappedTime)
    (velocity : (Gaussian.Derivative.derivative parameter).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨speed, 0⟩ : Canonical))
    (sourceDefined : source.denominatorAt mappedTime ≠ 0) (targetDefined : target.denominatorAt time ≠ 0) :
    target.point time = source.point mappedTime ∧
      targetDifferential.tangent time = sourceDifferential.tangent mappedTime * (⟨speed, 0⟩ : Canonical) := by
  let point := Gaussian.Cast.Path.ofCoordinate time
  have numeratorValue : numerator.eval point = source.numeratorAt mappedTime := by
    rewrite [numeratorOriginal, Composition.eval_compose, mapped]
    rfl
  have denominatorValue : denominator.eval point = source.denominatorAt mappedTime := by
    rewrite [denominatorOriginal, Composition.eval_compose, mapped]
    rfl
  have actualVelocity : (Derivative.derivative parameter).eval point = (⟨speed, 0⟩ : Canonical) := velocity
  have numeratorJet : (Gaussian.Derivative.derivative numerator).eval point =
      sourceDifferential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) *
        (⟨speed, 0⟩ : Canonical) := by
    rewrite [numeratorOriginal]
    change (Derivative.derivative (Composition.compose source.numerator parameter)).eval point = _
    rewrite [Composition.derivative_compose, mapped]
    have original : (Derivative.derivative source.numerator).eval
        (Gaussian.Cast.Path.ofCoordinate mappedTime) =
        sourceDifferential.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) :=
      congrArg (fun polynomial : DensePolynomial Canonical =>
        polynomial.eval (Gaussian.Cast.Path.ofCoordinate mappedTime)) sourceDifferential.numeratorDerivative_eq.symm
    rewrite [original, actualVelocity]
    rfl
  have denominatorJet : (Gaussian.Derivative.derivative denominator).eval point =
      sourceDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) *
        (⟨speed, 0⟩ : Canonical) := by
    rewrite [denominatorOriginal]
    change (Derivative.derivative (Composition.compose source.denominator parameter)).eval point = _
    rewrite [Composition.derivative_compose, mapped]
    have original : (Derivative.derivative source.denominator).eval
        (Gaussian.Cast.Path.ofCoordinate mappedTime) =
        sourceDifferential.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate mappedTime) :=
      congrArg (fun polynomial : DensePolynomial Canonical =>
        polynomial.eval (Gaussian.Cast.Path.ofCoordinate mappedTime)) sourceDifferential.denominatorDerivative_eq.symm
    rewrite [original, actualVelocity]
    rfl
  have cross := congrArg (fun polynomial : DensePolynomial Canonical => polynomial.eval point) agreement
  rewrite [DensePolynomial.eval_mul, DensePolynomial.eval_mul, numeratorValue, denominatorValue] at cross
  have jet := congrArg (fun polynomial : DensePolynomial Canonical =>
    (Gaussian.Derivative.derivative polynomial).eval point) agreement
  have productJet (first last : DensePolynomial Canonical) :
      (Gaussian.Derivative.derivative (first * last)).eval point =
        (Gaussian.Derivative.derivative first).eval point * last.eval point +
          first.eval point * (Gaussian.Derivative.derivative last).eval point :=
    Derivative.eval_derivative_mul first last point
  rewrite [productJet, productJet, numeratorJet, denominatorJet, numeratorValue, denominatorValue,
    ← targetDifferential.numeratorDerivative_eq, ← targetDifferential.denominatorDerivative_eq] at jet
  exact quotient_cross_jet _ _ _ _ _ _ _ _ _ sourceDefined targetDefined cross jet

end Differential

end Purelib.RationalFunctions.Curve.RationalCurve

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Differential

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Finite actual rational-curve samples retain both original denominator exclusions and point readings.

The probe count is the coefficient count of the actual cross-table
difference. Every retained index selects its same natural real-axis
parameter, with no changed probe, budget or curve representation.
-/
abbrev ProbeAgreement (source target : RationalCurve) : Prop :=
  ∀ index : Fin ((target.numerator * source.denominator - source.numerator * target.denominator).degreeCount),
    source.denominatorAt (index.val : Rational) ≠ 0 ∧ target.denominatorAt (index.val : Rational) ≠ 0 ∧
      target.point (index.val : Rational) = source.point (index.val : Rational)

/-- The finite sample bank identifies both original normalized cross-product tables.

The coefficient-count grid belongs to the actual cross-table difference.
Both denominator exclusions justify its point-to-numerator readings at
each original probe, and finite extensionality identifies the tables.
-/
private theorem cross_of_probes {source target : RationalCurve} (samples : ProbeAgreement source target) :
    target.numerator * source.denominator = source.numerator * target.denominator := by
  apply Dense.Extensionality.normalized_eq_of_sub_isZero (DensePolynomial.normalize_mul _ _)
    (DensePolynomial.normalize_mul _ _)
  apply Dense.Gaussian.Extensionality.isZero_of_grid_zero
  intro point member
  change point ∈ (List.range _).map (fun value : Nat => (value : Canonical)) at member
  rcases List.Map.mem_map.mp member with ⟨value, member, pointOriginal⟩
  have sample := samples ⟨value, List.Range.Basic.mem_range.mp member⟩
  have scalar : (value : Canonical) = (⟨(value : Rational), 0⟩ : Canonical) :=
    Gaussian.Basic.ext (Gaussian.Cast.natCast_re value) (Gaussian.Cast.natCast_im value)
  rewrite [← pointOriginal, scalar, DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  change target.numeratorAt (value : Rational) * source.denominatorAt (value : Rational) -
    source.numeratorAt (value : Rational) * target.denominatorAt (value : Rational) = 0
  rewrite [target.numeratorAt_eq_point_mul_denominatorAt _ sample.2.1,
    source.numeratorAt_eq_point_mul_denominatorAt _ sample.1, sample.2.2]
  ring1

/-- A degree-bounded bank of genuine curve samples identifies their two retained formal quotient jets.

Finite polynomial extensionality first proves the original cross-table
identity. The original formal product derivative and quotient-jet law then
compare both supplied derivative caches at the same actual parameter;
no pointwise equality is differentiated or preparation reconstructed.
-/
theorem tangent_eq_of_probes {source target : RationalCurve}
    (sourceDifferential : Differential source) (targetDifferential : Differential target)
    (samples : ProbeAgreement source target) (time : Rational)
    (sourceDefined : source.denominatorAt time ≠ 0) (targetDefined : target.denominatorAt time ≠ 0) :
    targetDifferential.tangent time = sourceDifferential.tangent time := by
  have original := cross_of_probes samples
  let point := Gaussian.Cast.Path.ofCoordinate time
  have cross := congrArg (fun polynomial : DensePolynomial Canonical => polynomial.eval point) original
  rewrite [DensePolynomial.eval_mul, DensePolynomial.eval_mul] at cross
  have jet := congrArg (fun polynomial : DensePolynomial Canonical =>
    (Gaussian.Derivative.derivative polynomial).eval point) original
  have productJet (first last : DensePolynomial Canonical) :
      (Gaussian.Derivative.derivative (first * last)).eval point =
        (Gaussian.Derivative.derivative first).eval point * last.eval point +
          first.eval point * (Gaussian.Derivative.derivative last).eval point :=
    Derivative.eval_derivative_mul first last point
  rewrite [productJet, productJet, ← sourceDifferential.numeratorDerivative_eq,
    ← sourceDifferential.denominatorDerivative_eq, ← targetDifferential.numeratorDerivative_eq,
    ← targetDifferential.denominatorDerivative_eq] at jet
  have scaledJet : targetDifferential.numeratorDerivative.eval point * source.denominator.eval point +
      target.numerator.eval point * (sourceDifferential.denominatorDerivative.eval point * 1) =
      sourceDifferential.numeratorDerivative.eval point * 1 * target.denominator.eval point +
        source.numerator.eval point * targetDifferential.denominatorDerivative.eval point := by
    rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.mul_one]
    exact jet
  have actual := quotient_cross_jet _ _ _ _ _ _ _ _ 1 sourceDefined targetDefined cross scaledJet
  exact actual.2.trans (Gaussian.Basic.mul_one _)

end Purelib.RationalFunctions.Curve.RationalCurve.Differential

end

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Differential

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Read the genuine second quotient jet through its original first and supplied second derivative caches.

The acceleration differential belongs to the same original tangent curve.
The two supplied second tables are formal derivatives of the retained first
tables. Finite product differentiation gives the displayed fourth-power
denominator without reconstructing any curve or derivative cache. Geometric
use retains the original nonzero denominator; the total quotient readback
itself holds at every rational parameter.
-/
theorem acceleration_readback {curve : RationalCurve} (source : Differential curve)
    (acceleration : Differential source.tangentCurve)
    (numeratorSecond denominatorSecond : DensePolynomial Canonical)
    (numeratorOriginal : numeratorSecond = Gaussian.Derivative.derivative source.numeratorDerivative)
    (denominatorOriginal : denominatorSecond = Gaussian.Derivative.derivative source.denominatorDerivative)
    (time : Rational) :
    acceleration.tangent time =
      ((numeratorSecond.eval (Gaussian.Cast.Path.ofCoordinate time) * curve.denominatorAt time -
          curve.numeratorAt time * denominatorSecond.eval (Gaussian.Cast.Path.ofCoordinate time)) *
        (curve.denominatorAt time * curve.denominatorAt time) -
        (source.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) * curve.denominatorAt time -
          curve.numeratorAt time * source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) *
        (source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) * curve.denominatorAt time +
          curve.denominatorAt time * source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time))) /
      ((curve.denominatorAt time * curve.denominatorAt time) *
        (curve.denominatorAt time * curve.denominatorAt time)) := by
  have first : (Gaussian.Derivative.derivative source.tangentCurve.numerator).eval
      (Gaussian.Cast.Path.ofCoordinate time) =
        numeratorSecond.eval (Gaussian.Cast.Path.ofCoordinate time) * curve.denominatorAt time -
          curve.numeratorAt time * denominatorSecond.eval (Gaussian.Cast.Path.ofCoordinate time) := by
    dsimp only [tangentCurve, Gaussian.Derivative.derivative]
    rewrite [Derivative.eval_derivative_sub, Derivative.eval_derivative_mul, Derivative.eval_derivative_mul]
    have numerator := congrArg (fun polynomial : DensePolynomial Canonical =>
      polynomial.eval (Gaussian.Cast.Path.ofCoordinate time)) numeratorOriginal
    have denominator := congrArg (fun polynomial : DensePolynomial Canonical =>
      polynomial.eval (Gaussian.Cast.Path.ofCoordinate time)) denominatorOriginal
    have sourceNumerator := congrArg (fun polynomial : DensePolynomial Canonical =>
      polynomial.eval (Gaussian.Cast.Path.ofCoordinate time)) source.numeratorDerivative_eq
    have sourceDenominator := congrArg (fun polynomial : DensePolynomial Canonical =>
      polynomial.eval (Gaussian.Cast.Path.ofCoordinate time)) source.denominatorDerivative_eq
    change numeratorSecond.eval _ = (Derivative.derivative source.numeratorDerivative).eval _ at numerator
    change denominatorSecond.eval _ = (Derivative.derivative source.denominatorDerivative).eval _ at denominator
    change source.numeratorDerivative.eval _ = (Derivative.derivative curve.numerator).eval _ at sourceNumerator
    change source.denominatorDerivative.eval _ = (Derivative.derivative curve.denominator).eval _ at sourceDenominator
    rewrite [← numerator, ← denominator, ← sourceNumerator, ← sourceDenominator]
    dsimp only [numeratorAt, denominatorAt]
    ring1
  have second : (Gaussian.Derivative.derivative source.tangentCurve.denominator).eval
      (Gaussian.Cast.Path.ofCoordinate time) =
        source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) * curve.denominatorAt time +
          curve.denominatorAt time * source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) := by
    dsimp only [tangentCurve, Gaussian.Derivative.derivative]
    rewrite [Derivative.eval_derivative_mul]
    have original := congrArg (fun polynomial : DensePolynomial Canonical =>
      polynomial.eval (Gaussian.Cast.Path.ofCoordinate time)) source.denominatorDerivative_eq
    change source.denominatorDerivative.eval _ = (Derivative.derivative curve.denominator).eval _ at original
    rewrite [← original]
    rfl
  rewrite [acceleration.tangent_readback, first, second,
    source.tangentCurve_numeratorAt, source.tangentCurve_denominatorAt]
  rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Differential

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Differential

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Original quotient curves agreeing on a proper interval have equal supplied tangents on their actual domains.

The finite interior nonzero search for the cross polynomial either already
reads zero or supplies a displayed nonzero value inside that interval.
The latter contradicts the genuine quotient readbacks there. Its finite
coefficient identity is then formally differentiated; no pointwise equality
is differentiated and no denominator evidence is extrapolated.
-/
theorem tangent_eq_of_interval {source target : RationalCurve}
    (sourceDifferential : Differential source) (targetDifferential : Differential target)
    (first last : Rational) (proper : first < last)
    (samples : ∀ time, first ≤ time → time ≤ last →
      source.denominatorAt time ≠ 0 ∧ target.denominatorAt time ≠ 0 ∧
        target.point time = source.point time)
    (time : Rational) (sourceDefined : source.denominatorAt time ≠ 0)
    (targetDefined : target.denominatorAt time ≠ 0) :
    targetDifferential.tangent time = sourceDifferential.tangent time := by
  have original : target.numerator * source.denominator = source.numerator * target.denominator := by
    apply Dense.Extensionality.normalized_eq_of_sub_isZero (DensePolynomial.normalize_mul _ _)
      (DensePolynomial.normalize_mul _ _)
    let difference := target.numerator * source.denominator - source.numerator * target.denominator
    cases zero : difference.isZero with
    | true => rfl
    | false =>
      have selected := Dense.Gaussian.NonzeroEvaluation.Interval.parameter_spec difference zero proper
      have sample := samples _ selected.2.1.le selected.2.2.le
      apply False.elim
      apply selected.1
      dsimp only [difference]
      rewrite [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
      change target.numeratorAt _ * source.denominatorAt _ - source.numeratorAt _ * target.denominatorAt _ = 0
      rewrite [target.numeratorAt_eq_point_mul_denominatorAt _ sample.2.1,
        source.numeratorAt_eq_point_mul_denominatorAt _ sample.1, sample.2.2]
      ring1
  let point := Gaussian.Cast.Path.ofCoordinate time
  have cross := congrArg (fun polynomial : DensePolynomial Canonical => polynomial.eval point) original
  rewrite [DensePolynomial.eval_mul, DensePolynomial.eval_mul] at cross
  have jet := congrArg (fun polynomial : DensePolynomial Canonical =>
    (Gaussian.Derivative.derivative polynomial).eval point) original
  have productJet (left right : DensePolynomial Canonical) :
      (Gaussian.Derivative.derivative (left * right)).eval point =
        (Gaussian.Derivative.derivative left).eval point * right.eval point +
          left.eval point * (Gaussian.Derivative.derivative right).eval point :=
    Derivative.eval_derivative_mul left right point
  rewrite [productJet, productJet, ← sourceDifferential.numeratorDerivative_eq,
    ← sourceDifferential.denominatorDerivative_eq, ← targetDifferential.numeratorDerivative_eq,
    ← targetDifferential.denominatorDerivative_eq] at jet
  have scaledJet : targetDifferential.numeratorDerivative.eval point * source.denominator.eval point +
      target.numerator.eval point * (sourceDifferential.denominatorDerivative.eval point * 1) =
      sourceDifferential.numeratorDerivative.eval point * 1 * target.denominator.eval point +
        source.numerator.eval point * targetDifferential.denominatorDerivative.eval point := by
    rewrite [Gaussian.Basic.mul_one, Gaussian.Basic.mul_one]
    exact jet
  exact (quotient_cross_jet _ _ _ _ _ _ _ _ 1 sourceDefined targetDefined cross scaledJet).2.trans
    (Gaussian.Basic.mul_one _)

/-- Genuine interval agreement derives the signed tangent of a polynomial reparameterization.

The original curves and differential caches remain inputs. A finite cross-polynomial identity
is derived from actual position and denominator readings throughout a proper interval; formal
polynomial differentiation supplies the tangent relation at the selected parameter.
-/
theorem tangent_of_interval_reparameterization {source target : RationalCurve}
    (sourceDifferential : Differential source) (targetDifferential : Differential target)
    (parameter : DensePolynomial Canonical) (mappedTime : Rational → Rational)
    (first last : Rational) (proper : first < last)
    (mapped : ∀ time, first ≤ time → time ≤ last →
      parameter.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate (mappedTime time))
    (samples : ∀ time, first ≤ time → time ≤ last →
      source.denominatorAt (mappedTime time) ≠ 0 ∧ target.denominatorAt time ≠ 0 ∧
      target.point time = source.point (mappedTime time))
    (time : Rational) (above : first ≤ time) (below : time ≤ last) (speed : Rational)
    (velocity : (Gaussian.Derivative.derivative parameter).eval (Gaussian.Cast.Path.ofCoordinate time) =
      (⟨speed, 0⟩ : Canonical)) :
    targetDifferential.tangent time = sourceDifferential.tangent (mappedTime time) * (⟨speed, 0⟩ : Canonical) := by
  let composed := source.precompose parameter
  let composedDifferential := Differential.ofCurve composed
  have agreement (input : Rational) (lower : first ≤ input) (upper : input ≤ last) :
      composed.denominatorAt input ≠ 0 ∧ target.denominatorAt input ≠ 0 ∧
        target.point input = composed.point input := by
    have actual := samples input lower upper
    refine ⟨source.denominatorAt_precompose_ne parameter input (mappedTime input) (mapped input lower upper) actual.1,
      actual.2.1, ?_⟩
    exact actual.2.2.trans (source.point_precompose parameter input (mappedTime input) (mapped input lower upper)).symm
  have sourceDefined := (samples time above below).1
  have targetDefined := (samples time above below).2.1
  have composedDefined := (agreement time above below).1
  have same := tangent_eq_of_interval composedDifferential targetDifferential first last proper agreement
    time composedDefined targetDefined
  have chain := sourceDifferential.tangent_precompose parameter composedDifferential time (mappedTime time)
    (mapped time above below) sourceDefined
  rewrite [velocity] at chain
  exact same.trans chain

end Purelib.RationalFunctions.Curve.RationalCurve.Differential
