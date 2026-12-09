module

public import Purelib.Geometry.Rational.Affine.ReciprocalRadial
public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Calculus.Jet.Multivariable.First.Directional
import Purelib.Calculus.Jet.First.Arithmetic
import Purelib.Calculus.Jet.Multivariable.First.Arithmetic
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.LinearAlgebra.List.Gaussian.Dot
import Purelib.Data.List.Gaussian.Arithmetic
import Purelib.Calculus.Secant.Gaussian.Arithmetic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Quotient
import Purelib.Approximation.Rational.Budget.Quotient
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Spatial bounds and exact partial jets of the original reciprocal-radial map

The same positive source floor bounds joint radial and tangential displacement.
Original finite jet arithmetic shares one source reciprocal across both
partial columns. Exact radial and tangential difference identities identify
their diagonal secant coefficients before the actual coefficient determinant
is computed. Nonzero source data pays the reciprocal identities; no completed
function, atlas or generic differentiability certificate is introduced.
-/

public section

namespace Purelib.Geometry.Rational.Affine.ReciprocalRadial

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Affine
open Purelib.Calculus.Jet.First.Basic (FirstJet)
open Purelib.Calculus.Jet.Multivariable.First.Basic (MultivariableFirstJet)
open Purelib.Data.Gaussian
open Purelib.Data.List.Gaussian
open Purelib.LinearAlgebra.List.Gaussian

section SpatialBounds

open Purelib.Data.Gaussian.Norm.Quotient
open Purelib.Approximation.Rational.Budget

/-- The radial reading is the quotient with its actual real-axis radial numerator. -/
private theorem point_quotient (first last parameter : Canonical) :
    point first last parameter = (⟨parameter.re, 0⟩ : Canonical) / source first last parameter.im := by
  change Scale.scale parameter.re (source first last parameter.im)⁻¹ =
    (⟨parameter.re, 0⟩ : Canonical) * (source first last parameter.im)⁻¹
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im, Basic.mul_re, Basic.mul_im] <;> ring1

/-- A common source margin bounds both clock displacements of the actual reciprocal-radial map.

The right radial coordinate lies in the unit interval. Both actual source
quadrances meet the supplied positive floor; the right source and original
side displacement meet the same upper bound. The squared spatial bound
controls radial and tangential movement together, including radial zero.
-/
theorem point_quadrance_bound (first last left right : Canonical) (lower upper : Rational)
    (lowerPositive : 0 < lower) (rightRadial : 0 ≤ right.re ∧ right.re ≤ 1)
    (leftLower : lower ≤ Norm.Basic.normSq (source first last left.im))
    (rightLower : lower ≤ Norm.Basic.normSq (source first last right.im))
    (rightBound : Norm.Basic.normSq (source first last right.im) ≤ upper)
    (sideBound : Norm.Basic.normSq (last - first) ≤ upper) :
    Norm.Basic.normSq (point first last left - point first last right) ≤
      (2 * upper / (lower * lower)) * Norm.Basic.normSq (left - right) := by
  have numeratorDifference : Norm.Basic.normSq
      ((⟨left.re, 0⟩ : Canonical) - ⟨right.re, 0⟩) ≤ 1 * (left.re - right.re) ^ 2 := by
    apply Eq.le
    rewrite [Norm.Basic.normSq_eq_canonical]
    change (left.re - right.re) * (left.re - right.re) + (0 - 0) * (0 - 0) = _
    ring1
  have numeratorScalar : Norm.Basic.normSq (⟨right.re, 0⟩ : Canonical) = right.re ^ 2 := by
    rewrite [Norm.Basic.normSq_eq_canonical]
    change right.re * right.re + 0 * 0 = _
    ring1
  have rightNumerator : Norm.Basic.normSq (⟨right.re, 0⟩ : Canonical) ≤ 1 :=
    numeratorScalar.trans_le
      ((Fraction.Order.Arithmetic.pow_le_pow_direct rightRadial.1 rightRadial.2 2).trans_eq
        (by decide : (1 : Rational) ^ 2 = 1))
  have sourceScalar := (congrArg Norm.Basic.normSq (source_difference first last right.im left.im)).trans
    (Scale.normSq_scale (right.im - left.im) (last - first))
  have rearranged : (right.im - left.im) ^ 2 * Norm.Basic.normSq (last - first) =
      Norm.Basic.normSq (last - first) * (left.im - right.im) ^ 2 := by ring1
  have sourceDifference : Norm.Basic.normSq (source first last right.im - source first last left.im) ≤
      upper * (left.im - right.im) ^ 2 :=
    sourceScalar.trans_le (rearranged.trans_le
      (Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct sideBound
        (Fraction.Order.Arithmetic.sq_nonneg_direct (left.im - right.im))))
  have variation := ApproximationQuotientVariation.normSq_div_sub_div_le
    (leftNumerator := (⟨left.re, 0⟩ : Canonical)) (rightNumerator := (⟨right.re, 0⟩ : Canonical))
    (leftDenominator := source first last left.im) (rightDenominator := source first last right.im)
    (numeratorSlope := 1) (numeratorBound := 1) (denominatorBound := upper) (lowerSq := lower)
    (pointMovement := (left.re - right.re) ^ 2) (rootMovement := upper * (left.im - right.im) ^ 2)
    lowerPositive numeratorDifference rightNumerator rightBound sourceDifference leftLower rightLower
  have scalar : Quotient.quotientBound 1 1 upper lower
      ((left.re - right.re) ^ 2) (upper * (left.im - right.im) ^ 2) =
        (2 * upper / (lower * lower)) * Norm.Basic.normSq (left - right) := by
    rewrite [Norm.Basic.normSq_eq_canonical]
    change (2 * (1 * (left.re - right.re) ^ 2 * upper + 1 * (upper * (left.im - right.im) ^ 2))) /
        (lower * lower) = (2 * upper / (lower * lower)) *
          ((left.re - right.re) * (left.re - right.re) + (left.im - right.im) * (left.im - right.im))
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have actual : Norm.Basic.normSq (point first last left - point first last right) =
      Norm.Basic.normSq ((⟨left.re, 0⟩ : Canonical) / source first last left.im -
        (⟨right.re, 0⟩ : Canonical) / source first last right.im) :=
    congrArg₂ (fun firstValue lastValue : Canonical => Norm.Basic.normSq (firstValue - lastValue))
      (point_quotient first last left) (point_quotient first last right)
  exact actual.trans_le (variation.trans_eq scalar)

end SpatialBounds

/-- Radial displacement factors through the same non-interpolated reciprocal source. -/
theorem radial_difference (first last : Canonical) (left right time : Rational) :
    point first last ⟨left, time⟩ - point first last ⟨right, time⟩ =
      Scale.scale (left - right) (source first last time)⁻¹ := by
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, point, Basic.sub_re, Basic.sub_im,
      Scale.scale_re, Scale.scale_im] <;> ring1

/-- Tangential displacement factors through its actual two-source reciprocal kernel.

The original sources at both parameters are nonzero. The coefficient uses
both of their actual inverses; its diagonal is the tangential first-order
coefficient of the same reciprocal-radial expression.
-/
theorem tangential_difference (first last : Canonical) (radial left right : Rational)
    (leftNonzero : source first last left ≠ 0) (rightNonzero : source first last right ≠ 0) :
    point first last ⟨radial, left⟩ - point first last ⟨radial, right⟩ =
      Scale.scale (left - right)
        (-(Scale.scale radial (last - first) *
          ((source first last left)⁻¹ * (source first last right)⁻¹))) := by
  have factor : source first last left - source first last right =
      ((⟨left, 0⟩ : Canonical) - ⟨right, 0⟩) * (last - first) :=
    (source_difference first last left right).trans (by
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im,
          Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im] <;> ring1)
  have reciprocal := Purelib.Calculus.Secant.Gaussian.Arithmetic.reciprocal_kernel_factor
    (⟨left, 0⟩ : Canonical) (⟨right, 0⟩ : Canonical)
    (source first last left) (source first last right) (last - first) leftNonzero rightNonzero factor
  calc
    point first last ⟨radial, left⟩ - point first last ⟨radial, right⟩ =
        Scale.scale radial ((source first last left)⁻¹ - (source first last right)⁻¹) :=
      (Scale.scale_sub radial _ _).symm
    _ = Scale.scale radial (((⟨left, 0⟩ : Canonical) - ⟨right, 0⟩) *
        (-((last - first) * ((source first last left)⁻¹ * (source first last right)⁻¹)))) :=
      congrArg (Scale.scale radial) reciprocal
    _ = _ := by
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im,
          Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
          Basic.neg_re, Basic.neg_im] <;> ring1

/-- The original affine source expression evaluated by finite two-coordinate jet arithmetic. -/
private def sourceJet (first last : Canonical) (time : Rational) : MultivariableFirstJet :=
  let clockJet : MultivariableFirstJet := ⟨⟨time, 0⟩, [0, 1]⟩
  (MultivariableFirstJet.constant 2 first).add
    (clockJet.mul (MultivariableFirstJet.constant 2 (last - first)))

/-- The finite source jet retains the original actual affine source value. -/
private theorem sourceJet_value (first last : Canonical) (time : Rational) :
    (sourceJet first last time).value = source first last time := by
  change first + (⟨time, 0⟩ : Canonical) * (last - first) = source first last time
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, source, Scale.scale_re, Scale.scale_im,
      Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im] <;> ring1

/-- The ordered source coefficients are zero in the radial direction and the original side displacement. -/
private theorem sourceJet_partials (first last : Canonical) (time : Rational) :
    (sourceJet first last time).partials = [0, last - first] := by
  change [0 + ((last - first) * 0 + (⟨time, 0⟩ : Canonical) * 0),
    0 + ((last - first) * 1 + (⟨time, 0⟩ : Canonical) * 0)] = [0, last - first]
  simp only [-eq_self, -iff_self, Basic.mul_zero, Basic.mul_one,
    Basic.zero_add, Basic.add_zero]
  rfl

/-- Compute the original point and both ordered partials with one retained source reciprocal.

The two original clock variables feed the existing multivariable arithmetic.
The original univariate reciprocal jet supplies its one inverse value and
coefficient to the source composition, then the radial product is formed.
The reciprocal operation is total; its geometric interpretation uses the
actual nonzero-source laws below.
-/
def pointJet (first last parameter : Canonical) : MultivariableFirstJet :=
  let radial : MultivariableFirstJet := ⟨⟨parameter.re, 0⟩, [1, 0]⟩
  let actualSource := sourceJet first last parameter.im
  let inverse := FirstJet.reciprocal (FirstJet.independent actualSource.value)
  radial.mul (MultivariableFirstJet.compose inverse.value inverse.slope actualSource)

/-- The joint finite jet reads the same original reciprocal-radial point. -/
theorem pointJet_value (first last parameter : Canonical) :
    (pointJet first last parameter).value = point first last parameter := by
  change (⟨parameter.re, 0⟩ : Canonical) * (sourceJet first last parameter.im).value⁻¹ = _
  rewrite [sourceJet_value]
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, point, Scale.scale_re, Scale.scale_im,
      Basic.mul_re, Basic.mul_im] <;> ring1

/-- The complete ordered partial table retains the actual radial and diagonal tangential secant coefficients. -/
theorem pointJet_partials (first last parameter : Canonical) :
    (pointJet first last parameter).partials =
      [(source first last parameter.im)⁻¹,
        -(Scale.scale parameter.re (last - first) *
          ((source first last parameter.im)⁻¹ * (source first last parameter.im)⁻¹))] := by
  change Arithmetic.addCoefficients
    (Arithmetic.scalePartials
      (FirstJet.reciprocal (FirstJet.independent (sourceJet first last parameter.im).value)).value [1, 0])
    (Arithmetic.scalePartials (⟨parameter.re, 0⟩ : Canonical)
      (Arithmetic.scalePartials
        (FirstJet.reciprocal (FirstJet.independent (sourceJet first last parameter.im).value)).slope
        (sourceJet first last parameter.im).partials)) = _
  rewrite [sourceJet_value, sourceJet_partials]
  change [(source first last parameter.im)⁻¹ * 1 + (⟨parameter.re, 0⟩ : Canonical) *
      ((-(1 * ((source first last parameter.im)⁻¹ * (source first last parameter.im)⁻¹))) * 0),
    (source first last parameter.im)⁻¹ * 0 + (⟨parameter.re, 0⟩ : Canonical) *
      ((-(1 * ((source first last parameter.im)⁻¹ * (source first last parameter.im)⁻¹))) * (last - first))] = _
  apply congrArg₂ (fun radial tangent : Canonical => [radial, tangent])
  · rewrite [Basic.mul_one, Basic.mul_zero, Basic.mul_zero, Basic.add_zero]
    rfl
  · apply Basic.ext <;>
      simp only [-eq_self, -iff_self, Scale.scale_re, Scale.scale_im,
        Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
        Basic.neg_re, Basic.neg_im, Basic.one_re, Basic.one_im,
        Basic.zero_re, Basic.zero_im] <;> ring1

/-- The original two directional operations read those same ordered partial coefficients. -/
theorem pointJet_columns (first last parameter : Canonical) :
    (pointJet first last parameter).directional [1, 0] = (source first last parameter.im)⁻¹ ∧
      (pointJet first last parameter).directional [0, 1] =
        -(Scale.scale parameter.re (last - first) *
          ((source first last parameter.im)⁻¹ * (source first last parameter.im)⁻¹)) := by
  have table := pointJet_partials first last parameter
  constructor
  · change Dot.dot (pointJet first last parameter).partials [1, 0] = _
    rewrite [table]
    change (source first last parameter.im)⁻¹ * 1 +
      ((-(Scale.scale parameter.re (last - first) *
        ((source first last parameter.im)⁻¹ * (source first last parameter.im)⁻¹))) * 0 + 0) = _
    rewrite [Basic.mul_one, Basic.mul_zero, Basic.zero_add, Basic.add_zero]
    rfl
  · change Dot.dot (pointJet first last parameter).partials [0, 1] = _
    rewrite [table]
    change (source first last parameter.im)⁻¹ * 0 +
      ((-(Scale.scale parameter.re (last - first) *
        ((source first last parameter.im)⁻¹ * (source first last parameter.im)⁻¹))) * 1 + 0) = _
    rewrite [Basic.mul_zero, Basic.mul_one, Basic.add_zero, Basic.zero_add]
    rfl

/-- The actual finite coefficient matrix has the reciprocal-radial determinant on its nonzero-source domain.

Multiplying both columns by the same source square clears the original
reciprocal coefficients. Their signed determinant is the original endpoint
determinant scaled by minus the actual radial coordinate. No rank is
asserted when that radial coordinate is zero.
-/
theorem pointJet_jacobian (first last parameter : Canonical)
    (nonzero : source first last parameter.im ≠ 0) :
    (pointJet first last parameter).jacobian.determinant =
      (-parameter.re * Triangle.determinant 0 first last) /
        (Norm.Basic.normSq (source first last parameter.im)) ^ 2 := by
  let actualSource := source first last parameter.im
  let inverse := actualSource⁻¹
  let radial := inverse
  let tangent := -(Scale.scale parameter.re (last - first) * (inverse * inverse))
  have inverseCancel : inverse * actualSource = 1 :=
    (congrArg (fun value : Canonical => value * actualSource) (Field.inv_eq actualSource)).trans
      (Field.inv_mul actualSource nonzero)
  have reciprocalCancel : (-(inverse * inverse)) * (actualSource * actualSource) = -1 := by
    have actual := FirstJet.reciprocal_slope_mul_square (FirstJet.independent actualSource) nonzero
    change (-(1 * (inverse * inverse))) * actualSource ^ 2 = -1 at actual
    rewrite [Basic.one_mul, _root_.pow_two] at actual
    exact actual
  have radialCancel : radial * (actualSource * actualSource) = actualSource :=
    (Basic.mul_assoc inverse actualSource actualSource).symm.trans
      ((congrArg (fun value : Canonical => value * actualSource) inverseCancel).trans
        (Basic.one_mul actualSource))
  have tangentCancel : tangent * (actualSource * actualSource) =
      -(Scale.scale parameter.re (last - first)) := by
    calc
      tangent * (actualSource * actualSource) = Scale.scale parameter.re (last - first) *
          ((-(inverse * inverse)) * (actualSource * actualSource)) := by
        apply Basic.ext <;>
          simp only [-eq_self, -iff_self, tangent, Basic.mul_re, Basic.mul_im,
            Basic.neg_re, Basic.neg_im] <;> ring1
      _ = Scale.scale parameter.re (last - first) * (-1) :=
        congrArg (fun value : Canonical => Scale.scale parameter.re (last - first) * value) reciprocalCancel
      _ = _ := by
        apply Basic.ext <;>
          simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
            Basic.neg_re, Basic.neg_im, Basic.one_re, Basic.one_im] <;> ring1
  have scaled : Triangle.determinant 0 radial tangent * (Norm.Basic.normSq actualSource) ^ 2 =
      Triangle.determinant 0 (radial * (actualSource * actualSource))
        (tangent * (actualSource * actualSource)) := by
    rewrite [Norm.Basic.normSq_eq_canonical]
    change ((radial.re - 0) * (tangent.im - 0) - (radial.im - 0) * (tangent.re - 0)) *
      (actualSource.re * actualSource.re + actualSource.im * actualSource.im) ^ 2 = _
    simp only [-eq_self, -iff_self, Triangle.determinant, Basic.zero_re, Basic.zero_im,
      Basic.mul_re, Basic.mul_im]
    ring1
  have oriented : Triangle.determinant 0 actualSource (-(Scale.scale parameter.re (last - first))) =
      -parameter.re * Triangle.determinant 0 first last := by
    change Triangle.determinant 0 (source first last parameter.im)
      (-(Scale.scale parameter.re (last - first))) = _
    simp only [-eq_self, -iff_self, Triangle.determinant, source,
      Basic.zero_re, Basic.zero_im, Basic.add_re, Basic.add_im,
      Basic.sub_re, Basic.sub_im, Basic.neg_re, Basic.neg_im,
      Scale.scale_re, Scale.scale_im]
    ring1
  have cleared : Triangle.determinant 0 radial tangent * (Norm.Basic.normSq actualSource) ^ 2 =
      -parameter.re * Triangle.determinant 0 first last :=
    scaled.trans ((congrArg₂ (fun left right : Canonical => Triangle.determinant 0 left right)
      radialCancel tangentCancel).trans oriented)
  have denominatorPositive : 0 < (Norm.Basic.normSq actualSource) ^ 2 :=
    Fraction.Order.Arithmetic.pow_pos_direct (Norm.Basic.normSq_pos nonzero) 2
  have divided : Triangle.determinant 0 radial tangent = (-parameter.re * Triangle.determinant 0 first last) /
      (Norm.Basic.normSq actualSource) ^ 2 := by
    apply Fraction.Field.mul_right_cancel_of_ne (c := (Norm.Basic.normSq actualSource) ^ 2)
      denominatorPositive.ne'
    exact cleared.trans (Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne').symm
  have columns := pointJet_columns first last parameter
  have actual : (pointJet first last parameter).jacobian.determinant = Triangle.determinant 0 radial tangent := by
    rewrite [MultivariableFirstJet.jacobian_determinant, columns.1, columns.2]
    change radial.re * tangent.im - tangent.re * radial.im = _
    simp only [-eq_self, -iff_self, Triangle.determinant, Basic.zero_re, Basic.zero_im]
    ring1
  exact actual.trans divided

end Purelib.Geometry.Rational.Affine.ReciprocalRadial
