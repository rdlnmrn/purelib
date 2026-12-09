module
import Purelib.Data.Gaussian.Conjugate.Arithmetic

public import Purelib.RationalFunctions.Curve.Product
import Purelib.Polynomial.Dense.Gaussian.Conjugate
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring

/-!
# Conjugation and positive norm-radius curves

The original rational curve keeps its finite numerator, denominator and
supplied differential. Coefficient conjugation constructs its genuine
conjugate, and their actual product is a real squared-norm curve. The
quotient-rule and product laws derive its logarithmic derivative without
an integral, branch or winding assumption.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense

/-- Gaussian conjugation fixes the original embedded rational parameter. -/
private theorem conjugate_coordinate (time : Rational) :
    Canonical.conj (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate time := by
  apply Canonical.ext
  · rfl
  · change -(0 : Rational) = 0
    decide

/-- Conjugate both actual original coefficient tables once, preserving the original rational-curve representation. -/
def conjugate (curve : RationalCurve) : RationalCurve :=
  let numerator := Gaussian.Conjugate.polynomial curve.numerator
  let denominator := Gaussian.Conjugate.polynomial curve.denominator
  ⟨numerator, denominator⟩

/-- The retained conjugate numerator reads the conjugate of the actual original numerator. -/
theorem numeratorAt_conjugate (curve : RationalCurve) (time : Rational) :
    curve.conjugate.numeratorAt time = Canonical.conj (curve.numeratorAt time) := by
  change (Gaussian.Conjugate.polynomial curve.numerator).eval _ = _
  rewrite [Gaussian.Conjugate.eval, conjugate_coordinate]
  rfl

/-- The retained conjugate denominator reads the conjugate of the same original denominator. -/
theorem denominatorAt_conjugate (curve : RationalCurve) (time : Rational) :
    curve.conjugate.denominatorAt time = Canonical.conj (curve.denominatorAt time) := by
  change (Gaussian.Conjugate.polynomial curve.denominator).eval _ = _
  rewrite [Gaussian.Conjugate.eval, conjugate_coordinate]
  rfl

/-- The original denominator witness certifies the actual conjugate curve at the same parameter. -/
theorem denominatorAt_conjugate_ne (curve : RationalCurve) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : curve.conjugate.denominatorAt time ≠ 0 := by
  rewrite [denominatorAt_conjugate]
  exact Canonical.conj_ne_zero defined

/-- The actual conjugate curve reads conjugation of the original point, including the total zero-denominator reading. -/
theorem point_conjugate (curve : RationalCurve) (time : Rational) :
    curve.conjugate.point time = Canonical.conj (curve.point time) := by
  change curve.conjugate.numeratorAt time * (curve.conjugate.denominatorAt time)⁻¹ =
    Canonical.conj (curve.numeratorAt time * (curve.denominatorAt time)⁻¹)
  rewrite [numeratorAt_conjugate, denominatorAt_conjugate, Canonical.conj_mul, Canonical.conj_inv]
  rfl

namespace Differential

/-- The actual supplied conjugate numerator derivative reads the original derivative's conjugate. -/
theorem numerator_conjugate {curve : RationalCurve} (source : Differential curve)
    (target : Differential curve.conjugate) (time : Rational) :
    target.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      Canonical.conj (source.numeratorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) := by
  rewrite [target.numeratorDerivative_eq, source.numeratorDerivative_eq]
  change (Gaussian.Derivative.derivative (Gaussian.Conjugate.polynomial curve.numerator)).eval _ = _
  rewrite [Gaussian.Conjugate.derivative_eval, conjugate_coordinate]
  rfl

/-- The supplied conjugate denominator derivative retains the same original derivative relation. -/
theorem denominator_conjugate {curve : RationalCurve} (source : Differential curve)
    (target : Differential curve.conjugate) (time : Rational) :
    target.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time) =
      Canonical.conj (source.denominatorDerivative.eval (Gaussian.Cast.Path.ofCoordinate time)) := by
  rewrite [target.denominatorDerivative_eq, source.denominatorDerivative_eq]
  change (Gaussian.Derivative.derivative (Gaussian.Conjugate.polynomial curve.denominator)).eval _ = _
  rewrite [Gaussian.Conjugate.derivative_eval, conjugate_coordinate]
  rfl

/-- Original supplied quotient-rule derivative banks commute with actual coefficient conjugation. -/
theorem tangent_conjugate {curve : RationalCurve} (source : Differential curve)
    (target : Differential curve.conjugate) (time : Rational) :
    target.tangent time = Canonical.conj (source.tangent time) := by
  dsimp only [tangent]
  rewrite [source.numerator_conjugate target time, source.denominator_conjugate target time,
    numeratorAt_conjugate, denominatorAt_conjugate]
  change _ * (_ * _)⁻¹ = Canonical.conj (_ * (_ * _)⁻¹)
  rewrite [Canonical.conj_mul, Canonical.conj_sub, Canonical.conj_mul, Canonical.conj_mul,
    Canonical.conj_inv, Canonical.conj_mul]
  rfl

end Differential

/-- Construct the actual real squared-norm curve from the original numerator and denominator products.

The coefficient conjugations and two products run once. The original curve
remains the source index for every point, domain and differential law.
-/
def normSq (curve : RationalCurve) : RationalCurve :=
  let conjugated := curve.conjugate
  curve.mul conjugated

/-- A supplied original conjugate cache produces the same actual squared-norm curve without recomputing that cache. -/
theorem normSq_of_conjugate (curve conjugated : RationalCurve) (original : conjugated = curve.conjugate) :
    curve.mul conjugated = curve.normSq := by
  cases original
  rfl

/-- The genuine original denominator domain certifies the same actual norm-radius curve. -/
theorem denominatorAt_normSq_ne (curve : RationalCurve) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) : curve.normSq.denominatorAt time ≠ 0 :=
  denominatorAt_mul_ne curve curve.conjugate time defined (denominatorAt_conjugate_ne curve time defined)

/-- The actual radius curve reads exactly the original point's squared norm with zero imaginary part. -/
theorem point_normSq (curve : RationalCurve) (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    curve.normSq.point time = ⟨Gaussian.Norm.Basic.normSq (curve.point time), 0⟩ :=
  (point_mul curve curve.conjugate time defined (denominatorAt_conjugate_ne curve time defined)).trans
    ((congrArg (fun point => curve.point time * point) (point_conjugate curve time)).trans
      (by
        rewrite [Gaussian.Norm.Basic.normSq_eq_canonical]
        exact Canonical.mul_conj _))

/-- Original point zero exclusion gives a genuine positive real radius at the same actual parameter. -/
theorem normSq_positive (curve : RationalCurve) (time : Rational) (defined : curve.denominatorAt time ≠ 0)
    (nonzero : curve.point time ≠ 0) : 0 < (curve.normSq.point time).re := by
  rewrite [point_normSq curve time defined]
  exact Gaussian.Norm.Basic.normSq_pos nonzero

namespace Differential

/-- The true norm-radius logarithmic coefficient is twice the real part of the original dz/z coefficient.

All three inputs are supplied original differential banks. Original
denominator and point zero exclusions justify the product-law cancellation;
coefficient conjugation supplies the genuine second tangent. No source
integral, logarithm output or desired radial cancellation is a premise.
-/
theorem logarithmic_normSq {curve : RationalCurve} (source : Differential curve)
    (conjugated : Differential curve.conjugate) (radius : Differential curve.normSq) (time : Rational)
    (defined : curve.denominatorAt time ≠ 0) (nonzero : curve.point time ≠ 0) :
    radius.tangent time / curve.normSq.point time =
      ⟨2 * (source.tangent time / curve.point time).re, 0⟩ := by
  have conjugateNonzero : curve.conjugate.point time ≠ 0 :=
    (point_conjugate curve time).symm ▸ Canonical.conj_ne_zero nonzero
  have actual := source.logarithmic_mul conjugated radius time defined
    (denominatorAt_conjugate_ne curve time defined) nonzero conjugateNonzero
  have quotient : conjugated.tangent time / curve.conjugate.point time =
      Canonical.conj (source.tangent time / curve.point time) := by
    rewrite [source.tangent_conjugate conjugated time, point_conjugate]
    change _ * _⁻¹ = Canonical.conj (_ * _⁻¹)
    rewrite [Canonical.conj_mul, Canonical.conj_inv]
    rfl
  rewrite [quotient] at actual
  refine actual.trans ?_
  apply Canonical.ext
  · change (source.tangent time / curve.point time).re +
      (source.tangent time / curve.point time).re =
      2 * (source.tangent time / curve.point time).re
    ring1
  · change (source.tangent time / curve.point time).im +
      -(source.tangent time / curve.point time).im = 0
    ring1

/-- The three actual squared-norm logarithmic differentials obey the genuine physical product rule.

All complex, conjugate and norm-radius derivatives remain supplied original
caches. The two denominator domains and point exclusions derive the product
ones internally. Each radius differential retains its factor two relative
to the real part of dz/z; no source, integral or endpoint relation is used.
-/
theorem logarithmic_normSq_mul {left right : RationalCurve}
    (leftSource : Differential left) (rightSource : Differential right)
    (productSource : Differential (left.mul right))
    (leftConjugated : Differential left.conjugate) (rightConjugated : Differential right.conjugate)
    (productConjugated : Differential (left.mul right).conjugate)
    (leftRadius : Differential left.normSq) (rightRadius : Differential right.normSq)
    (productRadius : Differential (left.mul right).normSq) (time : Rational)
    (leftDefined : left.denominatorAt time ≠ 0) (rightDefined : right.denominatorAt time ≠ 0)
    (leftNonzero : left.point time ≠ 0) (rightNonzero : right.point time ≠ 0) :
    productRadius.tangent time / (left.mul right).normSq.point time =
      leftRadius.tangent time / left.normSq.point time + rightRadius.tangent time / right.normSq.point time := by
  have productDefined := denominatorAt_mul_ne left right time leftDefined rightDefined
  have productNonzero := point_mul_ne left right time leftDefined rightDefined leftNonzero rightNonzero
  rewrite [productSource.logarithmic_normSq productConjugated productRadius time productDefined productNonzero,
    leftSource.logarithmic_normSq leftConjugated leftRadius time leftDefined leftNonzero,
    rightSource.logarithmic_normSq rightConjugated rightRadius time rightDefined rightNonzero,
    leftSource.logarithmic_mul rightSource productSource time leftDefined rightDefined leftNonzero rightNonzero]
  apply Canonical.ext
  · change 2 * (leftSource.tangent time / left.point time +
      rightSource.tangent time / right.point time).re =
        2 * (leftSource.tangent time / left.point time).re + 2 * (rightSource.tangent time / right.point time).re
    rewrite [Gaussian.Basic.add_re]
    ring1
  · change (0 : Rational) = 0 + 0
    ring1

end Differential

end Purelib.RationalFunctions.Curve.RationalCurve

end
