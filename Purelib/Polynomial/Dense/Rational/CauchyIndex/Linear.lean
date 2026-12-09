module

public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Rational.Linear
import Purelib.Polynomial.Dense.Rational.Constants.RawLinear
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Basic
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Variation
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Sign.Variation

/-!
# Exact Cauchy indices of rational affine pairs

The original linear coefficient tables have at most one division step
before their scalar remainder. Their signed-chain readings therefore give
finite endpoint sign formulas, including endpoint coordinate zeros.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.Linear

open Purelib.Data.Rat
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- A nonzero linear second member and nonzero scalar remainder determine the exact original signed chain.

The original division output supplies the retained third polynomial.
Its constant degree makes the next signed step terminate, preserving both
input tables and the sign of their actual remainder.
-/
private theorem chain {realSlope realOrigin imagSlope imagOrigin : Fraction.Rational}
    (slopeNonzero : realSlope ≠ 0)
    (remainderNonzero : imagOrigin - (imagSlope / realSlope) * realOrigin ≠ 0) :
    SignedRemainder.Basic.Sturm.signedRemainderChain
        (⟨[imagSlope, imagOrigin]⟩ : CoordinatePolynomial) (⟨[realSlope, realOrigin]⟩ : CoordinatePolynomial) =
      [⟨[imagSlope, imagOrigin]⟩, ⟨[realSlope, realOrigin]⟩,
        -(DensePolynomial.constant (imagOrigin - (imagSlope / realSlope) * realOrigin))] := by
  have step := SignedRemainder.Basic.signedRemainderChain_step_of_second_nonzero
    (⟨[imagSlope, imagOrigin]⟩ : CoordinatePolynomial) (⟨[realSlope, realOrigin]⟩ : CoordinatePolynomial)
    (Rational.Linear.isZero_false slopeNonzero)
  rewrite [Rational.Linear.remainder _ _ _ _ slopeNonzero,
    DensePolynomial.normalize_constant_of_ne remainderNonzero] at step
  have nonzero : (-(DensePolynomial.constant (imagOrigin - (imagSlope / realSlope) * realOrigin))).isZero = false := by
    rewrite [DensePolynomial.isZero_neg]
    change (DensePolynomial.constant
      (imagOrigin - (imagSlope / realSlope) * realOrigin)).normalize.coeffs.isEmpty = false
    rewrite [DensePolynomial.normalize_constant_of_ne remainderNonzero]
    rfl
  have count : (-(DensePolynomial.constant (imagOrigin - (imagSlope / realSlope) * realOrigin))).degreeCount = 1 := by
    rewrite [DensePolynomial.degreeCount_neg]
    change (DensePolynomial.constant (imagOrigin - (imagSlope / realSlope) * realOrigin)).normalize.coeffs.length = 1
    rewrite [DensePolynomial.normalize_constant_of_ne remainderNonzero]
    rfl
  rewrite [SignedRemainder.Basic.signedRemainderChain_eq_pair_of_second_degreeCount_one nonzero count] at step
  exact step

/-- A linear numerator with nonzero slope has the exact three-sign endpoint variation formula.

The scalar remainder of the original denominator by numerator is nonzero.
Both retained endpoint evaluations and the same negated remainder enter
the original signed chain. Endpoints may lie on either coordinate axis.
-/
theorem index_of_nonzero_slope {realSlope realOrigin imagSlope imagOrigin : Fraction.Rational}
    (slopeNonzero : realSlope ≠ 0)
    (remainderNonzero : imagOrigin - (imagSlope / realSlope) * realOrigin ≠ 0)
    (lower upper : Fraction.Rational) :
    Basic.Sturm.cauchyIndex2 (⟨[realSlope, realOrigin]⟩ : CoordinatePolynomial)
        (⟨[imagSlope, imagOrigin]⟩ : CoordinatePolynomial) lower upper =
      (Sign.Variation.variation2 [imagSlope * lower + imagOrigin, realSlope * lower + realOrigin,
        -(imagOrigin - (imagSlope / realSlope) * realOrigin)] : Int) -
      (Sign.Variation.variation2 [imagSlope * upper + imagOrigin, realSlope * upper + realOrigin,
        -(imagOrigin - (imagSlope / realSlope) * realOrigin)] : Int) := by
  unfold Basic.Sturm.cauchyIndex2
  rewrite [chain slopeNonzero remainderNonzero]
  simp only [-eq_self, -iff_self, SignedRemainder.Variation.Sturm.endpointVariation2_readback,
    List.map_cons, List.map_nil, Rational.Linear.eval, DensePolynomial.eval_neg, DensePolynomial.eval_constant]
  rfl

/-- A nonzero constant numerator gives the original two-sign endpoint variation formula.

The constant numerator ends the signed chain immediately after the
original affine denominator. The denominator may be constant or vanish,
and either retained endpoint may be a denominator zero.
-/
theorem index_of_constant_real (realValue imagSlope imagOrigin lower upper : Fraction.Rational)
    (nonzero : realValue ≠ 0) :
    Basic.Sturm.cauchyIndex2 (⟨[0, realValue]⟩ : CoordinatePolynomial)
        (⟨[imagSlope, imagOrigin]⟩ : CoordinatePolynomial) lower upper =
      (Sign.Variation.variation2 [imagSlope * lower + imagOrigin, realValue] : Int) -
      (Sign.Variation.variation2 [imagSlope * upper + imagOrigin, realValue] : Int) := by
  change Basic.Sturm.cauchyIndex2 (Constants.RawLinear.rawConstant realValue)
    (⟨[imagSlope, imagOrigin]⟩ : CoordinatePolynomial) lower upper = _
  unfold Basic.Sturm.cauchyIndex2
  rewrite [SignedRemainder.Basic.signedRemainderChain_eq_pair_of_second_degreeCount_one
    (Constants.RawLinear.rawConstant_isZero_false nonzero) (Constants.RawLinear.rawConstant_degreeCount nonzero)]
  simp only [-eq_self, -iff_self, SignedRemainder.Variation.Sturm.endpointVariation2_readback,
    List.map_cons, List.map_nil, Constants.RawLinear.rawConstant_eval, Rational.Linear.eval]
  rfl

/-- A nonzero real slope and zero scalar remainder give the original two-sign endpoint formula.

The exact first remainder vanishes, so the retained signed chain ends
with the original affine denominator and numerator. The formula includes
endpoints at their common zero without cancelling either input table.
-/
theorem index_of_zero_remainder {realSlope realOrigin imagSlope imagOrigin : Fraction.Rational}
    (slopeNonzero : realSlope ≠ 0)
    (remainderZero : imagOrigin - (imagSlope / realSlope) * realOrigin = 0)
    (lower upper : Fraction.Rational) :
    Basic.Sturm.cauchyIndex2 (⟨[realSlope, realOrigin]⟩ : CoordinatePolynomial)
        (⟨[imagSlope, imagOrigin]⟩ : CoordinatePolynomial) lower upper =
      (Sign.Variation.variation2 [imagSlope * lower + imagOrigin, realSlope * lower + realOrigin] : Int) -
        (Sign.Variation.variation2 [imagSlope * upper + imagOrigin, realSlope * upper + realOrigin] : Int) := by
  have realNonzero := Rational.Linear.isZero_false (intercept := realOrigin) slopeNonzero
  have notZero : (⟨[realSlope, realOrigin]⟩ : CoordinatePolynomial).isZero ≠ true := by
    intro zero
    exact Bool.noConfusion (realNonzero.symm.trans zero)
  have remainderIsZero : (DensePolynomial.divMod (⟨[imagSlope, imagOrigin]⟩ : CoordinatePolynomial)
      (⟨[realSlope, realOrigin]⟩ : CoordinatePolynomial)).remainder.isZero = true := by
    rewrite [Rational.Linear.remainder _ _ _ _ slopeNonzero, remainderZero,
      DensePolynomial.normalize_constant_zero]
    rfl
  unfold Basic.Sturm.cauchyIndex2
  rewrite [SignedRemainder.Basic.Sturm.signedRemainderChain,
    SignedRemainder.Basic.Sturm.signedRemainderChainWF_eq, ite_eq_right notZero, ite_eq_left remainderIsZero]
  simp only [-eq_self, -iff_self, SignedRemainder.Variation.Sturm.endpointVariation2_readback,
    List.map_cons, List.map_nil, Rational.Linear.eval]
  rfl

/-- An identically zero real numerator has zero original doubled Cauchy index.

The signed chain retains only its original affine imaginary denominator.
Both endpoint variations are therefore singleton variations, including
when either or both input evaluations vanish.
-/
theorem index_of_zero_real (imagSlope imagOrigin lower upper : Fraction.Rational) :
    Basic.Sturm.cauchyIndex2 (⟨[0, 0]⟩ : CoordinatePolynomial)
      (⟨[imagSlope, imagOrigin]⟩ : CoordinatePolynomial) lower upper = 0 := by
  have realZero : (⟨[0, 0]⟩ : CoordinatePolynomial).isZero = true := by decide
  unfold Basic.Sturm.cauchyIndex2
  rewrite [SignedRemainder.Basic.Sturm.signedRemainderChain,
    SignedRemainder.Basic.Sturm.signedRemainderChainWF_eq, ite_eq_left realZero]
  simp only [-eq_self, -iff_self, SignedRemainder.Variation.Sturm.endpointVariation2_readback,
    List.map_cons, List.map_nil, Sign.Variation.variation2_singleton]
  rfl

end Purelib.Polynomial.Dense.Rational.CauchyIndex.Linear
