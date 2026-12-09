module

public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Polynomial.Dense.Rational.Pair.ConjugateProduct
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Tactic.Ring

/-! The retained Rouché formulas admit affine parameter changes through
pointwise coordinate readbacks. Negative slopes preserve the same two
finite index formulas with their corresponding endpoint corrections.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic.LineData

open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.CauchyIndex
open Purelib.Polynomial.Dense.Rational.Pair.ConjugateProduct

/-- Affine coordinate readbacks transport both original finite Rouché formulas and their endpoint corrections.

The nonzero slope identifies each transformed coordinate with the original
coordinate at its affine parameter. The same readbacks identify the
conjugate product and both retained endpoint corrections.
-/
theorem affine {A B U V transformedA transformedB transformedU transformedV : CoordinatePolynomial}
    {origin slope left right : Fraction.Rational}
    (data : LineData A B U V (origin + slope * left) (origin + slope * right)) (nonzero : slope ≠ 0)
    (realSource : ∀ point, transformedA.eval point = A.eval (origin + slope * point))
    (imagSource : ∀ point, transformedB.eval point = B.eval (origin + slope * point))
    (realTarget : ∀ point, transformedU.eval point = U.eval (origin + slope * point))
    (imagTarget : ∀ point, transformedV.eval point = V.eval (origin + slope * point)) :
    LineData transformedA transformedB transformedU transformedV left right := by
  have realProduct (point : Fraction.Rational) :
      (roucheReal transformedA transformedB transformedU transformedV).eval point =
        (roucheReal A B U V).eval (origin + slope * point) := by
    simp only [-eq_self, -iff_self, eval_roucheReal, realSource point, imagSource point,
      realTarget point, imagTarget point]
    rfl
  have imagProduct (point : Fraction.Rational) :
      (roucheImag transformedA transformedB transformedU transformedV).eval point =
        (roucheImag A B U V).eval (origin + slope * point) := by
    simp only [-eq_self, -iff_self, eval_roucheImag, realSource point, imagSource point,
      realTarget point, imagTarget point]
    rfl
  have productIndex := Affine.cauchyIndex2_affine_of_evaluations _ _ _ _ origin slope left right nonzero
    realProduct imagProduct
  refine ⟨?_, ?_⟩
  · unfold HalfPlane.Formula
    rewrite [productIndex, realProduct left, imagProduct left, realProduct right, imagProduct right]
    exact data.halfPlane
  · have conjugateIndex := Affine.cauchyIndex2_affine_of_evaluations A (-B) transformedA (-transformedB)
      origin slope left right nonzero realSource (by
        intro point
        rewrite [Dense.Basic.DensePolynomial.eval_neg, Dense.Basic.DensePolynomial.eval_neg, imagSource point]
        rfl)
    have targetIndex := Affine.cauchyIndex2_affine_of_evaluations U V transformedU transformedV
      origin slope left right nonzero realTarget imagTarget
    unfold Product.Basic.AuxiliaryProductFormula
    rewrite [productIndex, conjugateIndex, targetIndex]
    unfold Product.Basic.auxiliaryEndpointCorrection2
    have formula := data.product
    unfold Product.Basic.AuxiliaryProductFormula Product.Basic.auxiliaryEndpointCorrection2 at formula
    simp only [-eq_self, -iff_self, Dense.Basic.DensePolynomial.eval_neg,
      imagSource left, imagTarget left, imagProduct left, imagSource right, imagTarget right, imagProduct right]
    simp only [-eq_self, -iff_self, Dense.Basic.DensePolynomial.eval_neg] at formula
    exact formula

/-- Reversed coordinate readbacks reverse the parameter while retaining the same original finite Rouché data.

The affine map is exactly one minus the parameter. Both original formulas
first reverse their endpoints and then transport through that same map.
-/
theorem reverseParameter {A B U V transformedA transformedB transformedU transformedV : CoordinatePolynomial}
    (data : LineData A B U V 0 1)
    (realSource : ∀ point, transformedA.eval point = A.eval (1 - point))
    (imagSource : ∀ point, transformedB.eval point = B.eval (1 - point))
    (realTarget : ∀ point, transformedU.eval point = U.eval (1 - point))
    (imagTarget : ∀ point, transformedV.eval point = V.eval (1 - point)) :
    LineData transformedA transformedB transformedU transformedV 0 1 := by
  have original : LineData A B U V (1 + (-1 : Fraction.Rational) * 0) (1 + (-1 : Fraction.Rational) * 1) := by
    rewrite [show (1 : Fraction.Rational) + -1 * 0 = 1 by ring1,
      show (1 : Fraction.Rational) + -1 * 1 = 0 by ring1]
    exact data.reverse
  apply original.affine (by decide : (-1 : Fraction.Rational) ≠ 0)
  · intro point
    exact (realSource point).trans (congrArg A.eval (by ring1))
  · intro point
    exact (imagSource point).trans (congrArg B.eval (by ring1))
  · intro point
    exact (realTarget point).trans (congrArg U.eval (by ring1))
  · intro point
    exact (imagTarget point).trans (congrArg V.eval (by ring1))

end Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic.LineData
