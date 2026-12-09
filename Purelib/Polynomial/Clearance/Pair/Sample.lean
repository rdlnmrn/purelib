module

public import Purelib.Data.Rat.Interval.Radius
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Dense.Rational.Basic
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Rational.Bounds

/-!
# Cached polynomial pair sample bounds

A lower-endpoint Gaussian observation and two finite Lipschitz bounds determine a proposed quadrance floor. The sample,
variation budget and radius remain cached for the same polynomial pair and interval.
-/

namespace Purelib.Polynomial.Clearance.Pair.Sample

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial

set_option genInjectivity false in
/-- Exact construction equalities for cached polynomial pair sample-and-variation bounds. -/
public structure CertificateLaws (realPolynomial imagPolynomial : Dense.Rational.Basic.CoordinatePolynomial)
    (parameters : Interval.Bounds) (sample : Gaussian.Basic.Canonical)
    (slopeBound radiusSq normFloor : Fraction.Rational) : Prop where
  /-- The sample contains exactly the two lower-endpoint evaluations. -/
  sample_eq : sample = ⟨realPolynomial.eval parameters.lower, imagPolynomial.eval parameters.lower⟩
  /-- The slope bound is the sum of both polynomial Lipschitz bounds. -/
  slopeBound_eq : slopeBound =
    Lipschitz.denseEvalSqLipschitzBound realPolynomial parameters +
    Lipschitz.denseEvalSqLipschitzBound imagPolynomial parameters
  /-- The radius is exactly the interval's lower-endpoint sample radius. -/
  radiusSq_eq : radiusSq = Interval.Radius.sampleRadiusSq parameters parameters.lower
  /-- The floor is half the sample quadrance minus the bounded variation. -/
  normFloor_eq : normFloor = Gaussian.Norm.Basic.normSq sample / 2 - slopeBound * radiusSq

set_option genInjectivity false in
/-- Cached sample-and-variation data for two rational polynomials on an interval.

The lower-endpoint sample, combined squared Lipschitz bound, squared radius and proposed quadrance floor retain their
exact construction equalities. A nonpositive floor supplies no positive clearance. -/
public structure Certificate (realPolynomial imagPolynomial : Dense.Rational.Basic.CoordinatePolynomial)
    (parameters : Interval.Bounds) where
  /-- The retained Gaussian value of the pair at the lower endpoint. -/
  sample : Gaussian.Basic.Canonical
  /-- The retained combined squared Lipschitz coefficient. -/
  slopeBound : Fraction.Rational
  /-- The retained squared parameter radius about the lower endpoint. -/
  radiusSq : Fraction.Rational
  /-- The proposed uniform lower bound on pair evaluation quadrance. -/
  normFloor : Fraction.Rational
  /-- Exact construction equalities for the cached sample and variation bounds. -/
  laws : CertificateLaws realPolynomial imagPolynomial parameters sample slopeBound radiusSq normFloor

constructive_injectivity Certificate

/-- Compute the lower-endpoint sample and retain its variation-based quadrance floor.

The initial leaf is constructed for the supplied source and interval. Refinement then consumes the fixed depth budget
and retains its actual certificate tree. -/
@[expose] public def prepare (realPolynomial imagPolynomial : Dense.Rational.Basic.CoordinatePolynomial)
    (parameters : Interval.Bounds) :
    Certificate realPolynomial imagPolynomial parameters :=
  let sample : Gaussian.Basic.Canonical := ⟨realPolynomial.eval parameters.lower, imagPolynomial.eval parameters.lower⟩
  let slopeBound := Lipschitz.denseEvalSqLipschitzBound realPolynomial parameters +
    Lipschitz.denseEvalSqLipschitzBound imagPolynomial parameters
  let radiusSq := Interval.Radius.sampleRadiusSq parameters parameters.lower
  { sample, slopeBound, radiusSq
    normFloor := Gaussian.Norm.Basic.normSq sample / 2 - slopeBound * radiusSq
    laws := by
      exact {
        sample_eq := rfl
        slopeBound_eq := rfl
        radiusSq_eq := rfl
        normFloor_eq := rfl
      } }

namespace Certificate

variable {realPolynomial imagPolynomial : Dense.Rational.Basic.CoordinatePolynomial} {parameters :
  Interval.Bounds}

/-- The sample contains exactly the two lower-endpoint evaluations. -/
public theorem sample_eq (certificate : Certificate realPolynomial imagPolynomial parameters) :
    certificate.sample = ⟨realPolynomial.eval parameters.lower, imagPolynomial.eval parameters.lower⟩ :=
  certificate.laws.sample_eq

/-- The slope bound is the sum of both polynomial Lipschitz bounds. -/
public theorem slopeBound_eq (certificate : Certificate realPolynomial imagPolynomial parameters) :
    certificate.slopeBound =
      Lipschitz.denseEvalSqLipschitzBound realPolynomial parameters +
      Lipschitz.denseEvalSqLipschitzBound imagPolynomial parameters :=
  certificate.laws.slopeBound_eq

/-- The radius is exactly the interval's lower-endpoint sample radius. -/
public theorem radiusSq_eq (certificate : Certificate realPolynomial imagPolynomial parameters) :
    certificate.radiusSq = Interval.Radius.sampleRadiusSq parameters parameters.lower :=
  certificate.laws.radiusSq_eq

/-- The floor is half the sample quadrance minus the bounded variation. -/
public theorem normFloor_eq (certificate : Certificate realPolynomial imagPolynomial parameters) :
    certificate.normFloor =
      Gaussian.Norm.Basic.normSq certificate.sample / 2 - certificate.slopeBound * certificate.radiusSq :=
  certificate.laws.normFloor_eq

/-- The combined squared Lipschitz bound is nonnegative.

Both finite squared-Lipschitz bounds are nonnegative. The retained combined slope is their exact sum. -/
public theorem slopeBound_nonnegative (certificate : Certificate realPolynomial imagPolynomial
  parameters) :
    0 ≤ certificate.slopeBound := by
  rw [certificate.slopeBound_eq]
  exact add_nonneg (Lipschitz.denseHornerSqBounds_nonneg _ _).2
    (Lipschitz.denseHornerSqBounds_nonneg _ _).2

/-- The cached sample-and-variation floor bounds pair evaluation quadrance throughout the interval.

The enclosure or sample certificates bound the same two polynomial values on the supplied interval. The retained floor
readback combines those bounds without changing either coordinate. -/
public theorem normFloor_le (certificate : Certificate realPolynomial imagPolynomial parameters)
    {parameter : Fraction.Rational} (inside : parameters.Contains parameter) :
    certificate.normFloor ≤ realPolynomial.eval parameter ^ 2 + imagPolynomial.eval parameter ^ 2 := by
  let value : Gaussian.Basic.Canonical := ⟨realPolynomial.eval parameter, imagPolynomial.eval parameter⟩
  have startInside : parameters.Contains parameters.lower := ⟨le_rfl, parameters.valid⟩
  have difference : Gaussian.Norm.Basic.normSq (certificate.sample - value) ≤
      certificate.slopeBound * (parameters.lower - parameter) ^ 2 := by
    rw [certificate.sample_eq, certificate.slopeBound_eq]
    have bound := add_le_add
      (Lipschitz.eval_sub_sq_le realPolynomial parameters startInside inside)
      (Lipschitz.eval_sub_sq_le imagPolynomial parameters startInside inside)
    calc
      _ ≤ _ := bound
      _ = _ := by ring1
  have radius : (parameters.lower - parameter) ^ 2 ≤ certificate.radiusSq := by
    rw [certificate.radiusSq_eq]
    calc
      _ = (parameter - parameters.lower) ^ 2 := by ring1
      _ ≤ _ := Interval.Radius.sub_sq_le_sampleRadiusSq parameters inside
  have movement := difference.trans
    (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct radius certificate.slopeBound_nonnegative)
  have lower := Gaussian.Norm.Bounds.half_normSq_sub_le_normSq_sub certificate.sample (certificate.sample - value)
  have cancel : certificate.sample - (certificate.sample - value) = value := by ring1
  rw [cancel] at lower
  rw [certificate.normFloor_eq]
  exact (Fraction.Order.Arithmetic.sub_le_sub_left_direct movement _).trans lower

end Certificate

/-- Read a retained sample floor, using zero when no sample certificate is supplied.

An absent certificate reads zero. A present certificate projects its retained quadrance floor, without rebuilding its
source or cached observations. -/
@[expose] public def optionalNorm {realPolynomial imagPolynomial : Dense.Rational.Basic.CoordinatePolynomial}
  {parameters : Interval.Bounds} :
    Option (Certificate realPolynomial imagPolynomial parameters) → Fraction.Rational
  | none => 0
  | some certificate => certificate.normFloor

/-- The optional sample floor bounds pair evaluation quadrance even when the certificate is absent.

Zero is bounded by the two nonnegative coordinate squares when no certificate is supplied. A present result transports
its retained uniform quadrance bound. -/
public theorem optionalNorm_le {realPolynomial imagPolynomial : Dense.Rational.Basic.CoordinatePolynomial}
  {parameters : Interval.Bounds}
    (certificate : Option (Certificate realPolynomial imagPolynomial parameters))
    {parameter : Fraction.Rational} (inside : parameters.Contains parameter) :
    optionalNorm certificate ≤ realPolynomial.eval parameter ^ 2 + imagPolynomial.eval parameter ^
      2 := by
  cases certificate with
  | none =>
    exact add_nonneg (Fraction.Order.Arithmetic.sq_nonneg_direct _) (Fraction.Order.Arithmetic.sq_nonneg_direct _)
  | some certificate => exact certificate.normFloor_le inside

end Purelib.Polynomial.Clearance.Pair.Sample
