module
import Purelib.Data.Rat.Sign.Basic
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction
public import Purelib.Data.Gaussian.Sign.CauchyComparison
import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.HalfPlane
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.Product.Basic
public import Purelib.Polynomial.Dense.Rational.Pair.ConjugateProduct
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Product.Assembly
import Purelib.Polynomial.Clearance.Pair.Product
import Purelib.Tactic.Ring

open Purelib.Data.Rat
open Purelib.Data.Gaussian.Sign

open Purelib.Polynomial

section
@[expose] public section

/-!
# Choice-free finite winding transfer under boundary dominance

The pointwise conjugate of a polynomial value is represented only along one
displayed affine path, as the coordinate pair `(A,-B)`.  It is never promoted
to a global polynomial in the complex variable.  Finite Cauchy-product cells
then compare that conjugate path with the sum path, while the constructive
half-plane theorem makes their product contribution telescope on a box.
-/

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic

open Purelib.Polynomial.Dense.Rational.Pair

/-- The two finite formulas attached to one oriented Rouché edge. -/
structure LineData
    (A B U V : Dense.Rational.Basic.CoordinatePolynomial) (a b : Fraction.Rational) : Prop where
  /-- The endpoint-jump identity for the real and imaginary coordinates of the conjugate product. -/ halfPlane :
    Dense.Rational.CauchyIndex.HalfPlane.Formula
    (ConjugateProduct.roucheReal A B U V) (ConjugateProduct.roucheImag A B U V)
      a b
  /-- The auxiliary product formula relating the conjugated first pair, second pair and their displayed product
    coordinates. -/ product : Dense.Rational.CauchyIndex.Product.Basic.AuxiliaryProductFormula A (-B) U V
    (ConjugateProduct.roucheReal A B U V) (ConjugateProduct.roucheImag A B U V)
      a b

/-- A positive conjugate dot product gives the original complete comparison formulas.

Both actual coordinate-pair margins are retained. The conjugate product
uses the existing dense tables and original auxiliary-product procedure;
its positive real coordinate supplies the original half-plane formula.
-/
theorem LineData.of_positiveDot
    {A B U V : Dense.Rational.Basic.CoordinatePolynomial} {root : Purelib.Data.Rat.Interval.Bounds}
    (source : Purelib.Polynomial.Clearance.Pair.Basic.Certificate A B root)
    (target : Purelib.Polynomial.Clearance.Pair.Basic.Certificate U V root)
    (proper : root.lower < root.upper)
    (positive : ∀ point : Fraction.Rational, root.Contains point →
      0 < A.eval point * U.eval point + B.eval point * V.eval point) :
    LineData A B U V root.lower root.upper := by
  let E := ConjugateProduct.roucheReal A B U V
  let H := ConjugateProduct.roucheImag A B U V
  have realIdentity (point : Fraction.Rational) :
      E.eval point = A.eval point * U.eval point - (-B).eval point * V.eval point := by
    rw [ConjugateProduct.eval_roucheReal, Dense.Basic.DensePolynomial.eval_neg]
    ring1
  have imagIdentity (point : Fraction.Rational) :
      H.eval point = A.eval point * V.eval point + (-B).eval point * U.eval point := by
    rw [ConjugateProduct.eval_roucheImag, Dense.Basic.DensePolynomial.eval_neg]
    ring1
  let productClearance := source.negSecond.complexProduct target realIdentity imagIdentity
  refine ⟨HalfPlane.formula_of_positive_real productClearance proper ?_,
    Product.Assembly.auxiliaryProductFormula_of_clearances proper source.negSecond target
      realIdentity imagIdentity⟩
  intro point inside
  change 0 < E.eval point
  rw [ConjugateProduct.eval_roucheReal]
  exact positive point inside

/-- Reverse both finite formulas while preserving their exact polynomial coordinate pairs. -/
theorem LineData.reverse
    {A B U V : Dense.Rational.Basic.CoordinatePolynomial} {a b : Fraction.Rational}
    (data : LineData A B U V a b) :
      LineData A B U V b a where
  halfPlane := data.halfPlane.reverse
  product := data.product.reverse

/-- A retained comparison changes the index only by its two endpoint corrections.

The source coordinate pair is nonzero at both displayed endpoints. The same
original conjugate-product and half-plane formulas then give the target index
with the uncancelled signed correction at each endpoint.
-/
theorem LineData.index_eq
    {A B U V : Dense.Rational.Basic.CoordinatePolynomial} {a b : Fraction.Rational}
    (data : LineData A B U V a b)
    (sourceAtA : A.eval a ≠ 0 ∨ B.eval a ≠ 0)
    (sourceAtB : A.eval b ≠ 0 ∨ B.eval b ≠ 0) :
    Basic.Sturm.cauchyIndex2 U V a b = Basic.Sturm.cauchyIndex2 A B a b +
      CauchyComparison.vertexHomotopyCorrection2
        ⟨A.eval a, B.eval a⟩ ⟨U.eval a, V.eval a⟩ -
      CauchyComparison.vertexHomotopyCorrection2
        ⟨A.eval b, B.eval b⟩ ⟨U.eval b, V.eval b⟩ := by
  have conjugate := Basic.cauchyIndex2_neg_denominator sourceAtA sourceAtB
  have half := data.halfPlane
  have product := data.product
  unfold HalfPlane.Formula at half
  unfold Product.Basic.AuxiliaryProductFormula Product.Basic.auxiliaryEndpointCorrection2 at product
  simp only [ConjugateProduct.eval_roucheReal,
    ConjugateProduct.eval_roucheImag, Dense.Basic.DensePolynomial.eval_neg] at half product
  rw [conjugate] at product
  unfold CauchyComparison.vertexHomotopyCorrection2
  dsimp only
  calc
    Basic.Sturm.cauchyIndex2 U V a b = Basic.Sturm.cauchyIndex2 A B a b +
        Basic.Sturm.cauchyIndex2 (ConjugateProduct.roucheReal A B U V)
          (ConjugateProduct.roucheImag A B U V) a b +
        (Purelib.Data.Rat.Sign.Jump.signJump 1
          ((A.eval a * V.eval a - B.eval a * U.eval a) * (-B.eval a * V.eval a)) : Int) -
        Purelib.Data.Rat.Sign.Jump.signJump 1
          ((A.eval b * V.eval b - B.eval b * U.eval b) * (-B.eval b * V.eval b)) := by
      rw [product]
      ring1
    _ = _ := by rw [half]; ring1
end Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic

end

public section

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Algebra

/-- A positive-dot comparison with a positive imaginary-coordinate scale has its exact original correction two. -/
private theorem imaginary_scale_correction (a b u v k : Fraction.Rational)
    (positive : 0 < k) (scaled : v = k * b) (dot : 0 < a * u + b * v) :
    CauchyComparison.vertexHomotopyCorrection2 ⟨a, b⟩ ⟨u, v⟩ = 2 := by
  by_cases zero : b = 0
  · have target : v = 0 := scaled.trans (zero ▸ Fraction.Field.mul_zero_direct k)
    have cross : a * v - b * u = 0 := by rewrite [zero, target]; ring1
    dsimp only [CauchyComparison.vertexHomotopyCorrection2]
    rewrite [cross, Fraction.Field.mul_zero_direct, Fraction.Field.zero_mul_direct]
    decide
  · have imagPositive : 0 < b * v := by
      exact (Arithmetic.mul_pos_direct positive (Arithmetic.exact_rational_sq_pos zero)).trans_eq (by
        rewrite [scaled]
        ring1)
    let real := a * u + b * v
    let imaginary := a * v - b * u
    let negative := (-b) * v
    have negativeSign : negative < 0 := by
      exact (show negative = -(b * v) by dsimp only [negative]; ring1).trans_lt
        ((Arithmetic.neg_lt_neg_direct imagPositive).trans_eq (by decide : -(0 : Fraction.Rational) = 0))
    have total := Sign.Jump.signJump_add_signJump_mul_of_mul_neg
      (Arithmetic.mul_neg_of_pos_of_neg_direct dot negativeSign)
      (x := (1 : Fraction.Rational)) (y := imaginary) (Or.inl (by decide))
    have realScale (x : Fraction.Rational) : Sign.Basic.sign (real * x) = Sign.Basic.sign x := by
      rewrite [Sign.Basic.sign_mul, Sign.Basic.sign_of_pos dot, Int.one_mul]
      rfl
    have first := Sign.Jump.signJump_congr (Eq.refl (Sign.Basic.sign (1 : Fraction.Rational)))
      (realScale imaginary)
    have second := Sign.Jump.signJump_congr
      ((realScale 1).trans rfl) (congrArg Sign.Basic.sign (Fraction.Field.mul_comm negative imaginary))
    have totalInt := congrArg (fun count : Nat => (count : Int)) total
    rewrite [NatCast.add] at totalInt
    dsimp only [CauchyComparison.vertexHomotopyCorrection2]
    change (Sign.Jump.signJump 1 (real * imaginary) : Int) + Sign.Jump.signJump 1 (imaginary * negative) = 2
    rewrite [first, ← second]
    exact totalInt

/-- Four positive weighted square terms retain strict positivity whenever both original coordinate pairs are nonzero. -/
private theorem weighted_product_dot_pos (d k a b c e : Fraction.Rational)
    (dPositive : 0 < d) (kPositive : 0 < k) (kOriginal : 2 * k = d + 1)
    (left : a ≠ 0 ∨ b ≠ 0) (right : c ≠ 0 ∨ e ≠ 0) :
    0 < (a * c - b * e) * (a * c - d * b * e) + k * (a * e + b * c) ^ 2 := by
  have identity : (a * c - b * e) * (a * c - d * b * e) + k * (a * e + b * c) ^ 2 =
      (a * c) ^ 2 + d * (b * e) ^ 2 + k * (a * e) ^ 2 + k * (b * c) ^ 2 := by
    have scalar : ∀ a b c e d k : Fraction.Rational,
        (a * c - b * e) * (a * c - d * b * e) + k * (a * e + b * c) ^ 2 =
          (a * c) ^ 2 + d * (b * e) ^ 2 + k * (a * e) ^ 2 + k * (b * c) ^ 2 +
            (2 * k - (d + 1)) * a * b * c * e := by
      intro a b c e d k
      ring1
    exact (scalar a b c e d k).trans (by rewrite [kOriginal]; ring1)
  have first := Arithmetic.sq_nonneg_direct (a * c)
  have second := Arithmetic.mul_nonneg_direct dPositive.le (Arithmetic.sq_nonneg_direct (b * e))
  have third := Arithmetic.mul_nonneg_direct kPositive.le (Arithmetic.sq_nonneg_direct (a * e))
  have fourth := Arithmetic.mul_nonneg_direct kPositive.le (Arithmetic.sq_nonneg_direct (b * c))
  apply (show 0 < (a * c) ^ 2 + d * (b * e) ^ 2 + k * (a * e) ^ 2 + k * (b * c) ^ 2 from ?_).trans_eq
    identity.symm
  rcases left with left | left <;> rcases right with right | right
  · exact Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.add_pos_of_pos_of_nonneg_direct
          (Arithmetic.exact_rational_sq_pos (Fraction.Field.mul_ne_zero_direct left right)) second) third) fourth
  · have positive := Arithmetic.mul_pos_direct kPositive
      (Arithmetic.exact_rational_sq_pos (Fraction.Field.mul_ne_zero_direct left right))
    exact (Arithmetic.add_pos_of_pos_of_nonneg_direct positive
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct first second) fourth)).trans_eq (by ring1)
  · have positive := Arithmetic.mul_pos_direct kPositive
      (Arithmetic.exact_rational_sq_pos (Fraction.Field.mul_ne_zero_direct left right))
    exact (Arithmetic.add_pos_of_pos_of_nonneg_direct positive
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct first second) third)).trans_eq (by ring1)
  · have positive := Arithmetic.mul_pos_direct dPositive
      (Arithmetic.exact_rational_sq_pos (Fraction.Field.mul_ne_zero_direct left right))
    exact (Arithmetic.add_pos_of_pos_of_nonneg_direct positive
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct first third) fourth)).trans_eq (by ring1)

/-- Positive-dot geometry with a positive imaginary scale preserves the exact raw indices of the supplied pairs. -/
private theorem raw_eq_of_imaginary_scale
    {A B U V : CoordinatePolynomial} {root : Interval.Bounds}
    (source : Clearance.Pair.Basic.Certificate A B root)
    (target : Clearance.Pair.Basic.Certificate U V root) (proper : root.lower < root.upper)
    (k : Fraction.Rational) (positive : 0 < k)
    (scaled : ∀ time, root.Contains time → V.eval time = k * B.eval time)
    (dot : ∀ time, root.Contains time → 0 < A.eval time * U.eval time + B.eval time * V.eval time) :
    Basic.Sturm.cauchyIndex2 U V root.lower root.upper =
      Basic.Sturm.cauchyIndex2 A B root.lower root.upper := by
  have comparison := LineData.of_positiveDot source target proper dot
  have actual := comparison.index_eq
    (source.eval_ne_zero ⟨Basic.le_refl _, root.valid⟩)
    (source.eval_ne_zero ⟨root.valid, Basic.le_refl _⟩)
  rewrite [imaginary_scale_correction _ _ _ _ k positive (scaled _ ⟨Basic.le_refl _, root.valid⟩)
      (dot _ ⟨Basic.le_refl _, root.valid⟩),
    imaginary_scale_correction _ _ _ _ k positive (scaled _ ⟨root.valid, Basic.le_refl _⟩)
      (dot _ ⟨root.valid, Basic.le_refl _⟩)] at actual
  exact actual.trans (by ring1)

/-- Positive weighted coordinate multiplication derives the original raw product formula from three genuine clearances.

The same six coordinate polynomials remain supplied. Their whole-interval
relations use the retained positive quadratic parameter and an arbitrary
positive output scale. A rational imaginary weight makes the actual dot
comparison strictly positive; its exact endpoint sign and axis corrections
preserve both original raw indices before the existing product formula is used.
-/
theorem auxiliaryProductFormula_of_positive_parameter
    {A B C D E H : CoordinatePolynomial} {root : Interval.Bounds}
    (parameter : Fraction.Rational) (parameterPositive : 0 < parameter)
    (proper : root.lower < root.upper)
    (left : Clearance.Pair.Basic.Certificate A B root)
    (right : Clearance.Pair.Basic.Certificate C D root)
    (image : Clearance.Pair.Basic.Certificate E H root)
    (factor : Fraction.Rational → Fraction.Rational)
    (factorPositive : ∀ time, root.Contains time → 0 < factor time)
    (real : ∀ time, root.Contains time → E.eval time =
      factor time * (A.eval time * C.eval time - parameter * B.eval time * D.eval time))
    (imaginary : ∀ time, root.Contains time → H.eval time =
      factor time * (A.eval time * D.eval time + B.eval time * C.eval time)) :
    Product.Basic.AuxiliaryProductFormula A B C D E H root.lower root.upper := by
  let P := Pair.Product.productReal A B C D
  let Q := Pair.Product.productImag A B C D
  let k := (parameter + 1) / 2
  have kPositive : 0 < k := Field.div_pos_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct parameterPositive (by decide)) (by decide)
  have kOriginal : 2 * k = parameter + 1 := by
    exact (Fraction.Field.mul_comm 2 k).trans (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  let J := DensePolynomial.constant k * H
  have jValue (time : Fraction.Rational) : J.eval time = k * H.eval time := by
    dsimp only [J]
    rewrite [DensePolynomial.eval_mul, DensePolynomial.eval_constant]
    rfl
  let minimum := min (1 : Fraction.Rational) (k ^ 2)
  have minimumPositive : 0 < minimum := Basic.lt_min (by decide)
    (Arithmetic.exact_rational_sq_pos kPositive.ne')
  let imageScaled : Clearance.Pair.Basic.Certificate E J root :=
    ⟨minimum * image.bound, Arithmetic.mul_pos_direct minimumPositive image.positive, by
      intro time inside
      have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct (image.lower time inside) minimumPositive.le
      have first := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Basic.min_le_left 1 (k ^ 2)) (Arithmetic.sq_nonneg_direct (E.eval time))
      have second := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Basic.min_le_right 1 (k ^ 2)) (Arithmetic.sq_nonneg_direct (H.eval time))
      exact lower.trans ((show minimum * (E.eval time ^ 2 + H.eval time ^ 2) =
        minimum * E.eval time ^ 2 + minimum * H.eval time ^ 2 by ring1).trans_le
          ((Arithmetic.add_le_add_direct first second).trans_eq (by rewrite [jValue]; ring1)))⟩
  have ordinaryReal (time : Fraction.Rational) := Pair.Product.eval_productReal A B C D time
  have ordinaryImag (time : Fraction.Rational) := Pair.Product.eval_productImag A B C D time
  let ordinary : Clearance.Pair.Basic.Certificate P Q root := left.complexProduct right ordinaryReal ordinaryImag
  have scaledReading := raw_eq_of_imaginary_scale image imageScaled proper k kPositive
    (fun time _ => jValue time) (by
      intro time inside
      have norm := image.positive.trans_le (image.lower time inside)
      have nonzero := image.eval_ne_zero inside
      have first := Arithmetic.sq_nonneg_direct (E.eval time)
      have second := Arithmetic.mul_nonneg_direct kPositive.le (Arithmetic.sq_nonneg_direct (H.eval time))
      have positive : 0 < E.eval time ^ 2 + k * H.eval time ^ 2 := by
        rcases nonzero with realNonzero | imaginaryNonzero
        · exact Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.exact_rational_sq_pos realNonzero) second
        · exact (Arithmetic.add_pos_of_pos_of_nonneg_direct
            (Arithmetic.mul_pos_direct kPositive (Arithmetic.exact_rational_sq_pos imaginaryNonzero)) first).trans_eq
              (Fraction.Field.add_comm _ _)
      exact positive.trans_eq (by rewrite [jValue]; ring1))
  have weighted := LineData.of_positiveDot ordinary imageScaled proper (by
    intro time inside
    have positive := weighted_product_dot_pos parameter k (A.eval time) (B.eval time) (C.eval time) (D.eval time)
      parameterPositive kPositive kOriginal (left.eval_ne_zero inside) (right.eval_ne_zero inside)
    exact (Arithmetic.mul_pos_direct (factorPositive time inside) positive).trans_eq (by
      rewrite [jValue, real time inside, imaginary time inside, ordinaryReal time, ordinaryImag time]
      ring1))
  have weightedRaw := weighted.index_eq
    (ordinary.eval_ne_zero ⟨Basic.le_refl _, root.valid⟩)
    (ordinary.eval_ne_zero ⟨root.valid, Basic.le_refl _⟩)
  have correction (time : Fraction.Rational) (inside : root.Contains time) :
      CauchyComparison.vertexHomotopyCorrection2
        ⟨P.eval time, Q.eval time⟩ ⟨E.eval time, J.eval time⟩ = 2 := by
    have positive := Arithmetic.mul_pos_direct kPositive (factorPositive time inside)
    have scaled : J.eval time = (k * factor time) * Q.eval time := by
      rewrite [jValue, imaginary time inside, ordinaryImag time]
      ring1
    apply imaginary_scale_correction _ _ _ _ _ positive scaled
    have dot := weighted_product_dot_pos parameter k (A.eval time) (B.eval time) (C.eval time) (D.eval time)
      parameterPositive kPositive kOriginal (left.eval_ne_zero inside) (right.eval_ne_zero inside)
    exact (Arithmetic.mul_pos_direct (factorPositive time inside) dot).trans_eq (by
      rewrite [jValue, real time inside, imaginary time inside, ordinaryReal time, ordinaryImag time]
      ring1)
  rewrite [correction _ ⟨Basic.le_refl _, root.valid⟩,
    correction _ ⟨root.valid, Basic.le_refl _⟩] at weightedRaw
  have index : Basic.Sturm.cauchyIndex2 E H root.lower root.upper =
      Basic.Sturm.cauchyIndex2 P Q root.lower root.upper :=
    scaledReading.symm.trans (weightedRaw.trans (by ring1))
  have original := Product.Assembly.auxiliaryProductFormula_of_clearances proper left right ordinaryReal ordinaryImag
  have correctionOriginal (time : Fraction.Rational) (inside : root.Contains time) :
      Product.Basic.auxiliaryEndpointCorrection2 B D H time =
        Product.Basic.auxiliaryEndpointCorrection2 B D Q time := by
    dsimp only [Product.Basic.auxiliaryEndpointCorrection2]
    apply Sign.Jump.signJump_congr rfl
    have actual : H.eval time * (B.eval time * D.eval time) =
        factor time * (Q.eval time * (B.eval time * D.eval time)) := by
      rewrite [imaginary time inside, ordinaryImag time]
      ring1
    exact (congrArg Sign.Basic.sign actual).trans (by
      rewrite [Sign.Basic.sign_mul, Sign.Basic.sign_of_pos (factorPositive time inside), Int.one_mul]
      rfl)
  dsimp only [Product.Basic.AuxiliaryProductFormula] at original ⊢
  rewrite [index, correctionOriginal _ ⟨Basic.le_refl _, root.valid⟩,
    correctionOriginal _ ⟨root.valid, Basic.le_refl _⟩]
  exact original

end Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic

end

public section

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic

open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- A retained positive diagonal floor and mixed-entry bound give a positive weighted triangular dot product. -/
private theorem triangular_dot_positive (a b d x y lowerA lowerD ceiling weight : Fraction.Rational)
    (positiveA : 0 < lowerA) (ceilingNonnegative : 0 ≤ ceiling)
    (firstLower : lowerA ≤ a) (lastLower : lowerD ≤ d) (mixedBound : b ^ 2 ≤ ceiling)
    (weightPositive : 0 < weight) (weightOriginal : weight * (lowerA * lowerD) = ceiling + 1)
    (nonzero : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + b * x * y + weight * d * y ^ 2 := by
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct lastLower
    (Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 2 by decide)
      (Arithmetic.mul_pos_direct positiveA weightPositive)).le
  have payment : 2 * (ceiling + 1) ≤ 2 * lowerA * weight * d := by
    have paymentOriginal : 2 * (ceiling + 1) = (2 * (lowerA * weight)) * lowerD :=
      (congrArg (fun value : Fraction.Rational => 2 * value) weightOriginal).symm.trans (by ring1)
    exact paymentOriginal.trans_le (paid.trans_eq
      (show 2 * (lowerA * weight) * d = 2 * lowerA * weight * d by ring1))
  have strict : ceiling < 2 * (ceiling + 1) := by
    have positive := Arithmetic.add_pos_of_pos_of_nonneg_direct
      (show (0 : Fraction.Rational) < 2 by decide) ceilingNonnegative
    have added := Arithmetic.add_lt_add_right_direct positive ceiling
    exact (show ceiling = 0 + ceiling by ring1).trans_lt (added.trans_eq (by ring1))
  have residue : 0 < 2 * lowerA * weight * d - b ^ 2 :=
    Arithmetic.sub_pos_direct (mixedBound.trans_lt (strict.trans_le payment))
  have first := Arithmetic.sq_nonneg_direct (lowerA * x)
  have second := Arithmetic.sq_nonneg_direct (lowerA * x + b * y)
  have third := Arithmetic.mul_nonneg_direct residue.le (Arithmetic.sq_nonneg_direct y)
  have fourth := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 2 by decide) positiveA).le
      (Arithmetic.sub_nonneg_direct firstLower)) (Arithmetic.sq_nonneg_direct x)
  have total : 0 < (lowerA * x) ^ 2 + (lowerA * x + b * y) ^ 2 +
      (2 * lowerA * weight * d - b ^ 2) * y ^ 2 + 2 * lowerA * (a - lowerA) * x ^ 2 := by
    rcases nonzero with nonzero | nonzero
    · have positive := Arithmetic.exact_rational_sq_pos
        (Fraction.Field.mul_ne_zero_direct positiveA.ne' nonzero)
      exact Arithmetic.add_pos_of_pos_of_nonneg_direct
        (Arithmetic.add_pos_of_pos_of_nonneg_direct
          (Arithmetic.add_pos_of_pos_of_nonneg_direct positive second) third) fourth
    · have positive := Arithmetic.mul_pos_direct residue (Arithmetic.exact_rational_sq_pos nonzero)
      exact (Arithmetic.add_pos_of_pos_of_nonneg_direct positive
        (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct first second) fourth)).trans_eq (by ring1)
  have scaled : 0 < (2 * lowerA) * (a * x ^ 2 + b * x * y + weight * d * y ^ 2) :=
    total.trans_eq (by ring1)
  exact Arithmetic.pos_of_mul_pos_right_direct scaled
    (Arithmetic.mul_pos_direct (show (0 : Fraction.Rational) < 2 by decide) positiveA).le

/-- Genuine positive triangular coordinate action preserves the original finite raw Cauchy index.

Both original coordinate pairs retain their supplied whole-interval
clearances. Positive diagonal floors and the actual mixed-entry bound
choose one finite vertical weight. The original positive-dot product engine
then supplies its two exact endpoint corrections, including axes; no new
scan, interpolation path, index balance or square-root normalization is used.
-/
theorem raw_eq_of_positive_triangular
    {A B U V : CoordinatePolynomial} {root : Interval.Bounds}
    (source : Clearance.Pair.Basic.Certificate A B root)
    (target : Clearance.Pair.Basic.Certificate U V root) (proper : root.lower < root.upper)
    (first mixed last factor : Fraction.Rational → Fraction.Rational)
    (lowerA lowerD ceiling : Fraction.Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (ceilingNonnegative : 0 ≤ ceiling)
    (bounds : ∀ time, root.Contains time →
      lowerA ≤ first time ∧ lowerD ≤ last time ∧ (mixed time) ^ 2 ≤ ceiling)
    (factorPositive : ∀ time, root.Contains time → 0 < factor time)
    (real : ∀ time, root.Contains time → U.eval time =
      factor time * (first time * A.eval time + mixed time * B.eval time))
    (imaginary : ∀ time, root.Contains time → V.eval time = factor time * last time * B.eval time) :
    Basic.Sturm.cauchyIndex2 U V root.lower root.upper =
      Basic.Sturm.cauchyIndex2 A B root.lower root.upper := by
  let weight := (ceiling + 1) / (lowerA * lowerD)
  have numeratorPositive : 0 < ceiling + 1 :=
    (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Fraction.Rational) < 1)
      ceilingNonnegative).trans_eq (by ring1)
  have weightPositive : 0 < weight := Field.div_pos_direct numeratorPositive
    (Arithmetic.mul_pos_direct positiveA positiveD)
  have weightOriginal : weight * (lowerA * lowerD) = ceiling + 1 :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (Arithmetic.mul_pos_direct positiveA positiveD).ne'
  let J : CoordinatePolynomial := DensePolynomial.constant weight * V
  have jValue (time : Fraction.Rational) : J.eval time = weight * V.eval time := by
    dsimp only [J]
    rewrite [DensePolynomial.eval_mul, DensePolynomial.eval_constant]
    rfl
  let minimum := min (1 : Fraction.Rational) (weight ^ 2)
  have minimumPositive : 0 < minimum := Basic.lt_min (by decide)
    (Arithmetic.exact_rational_sq_pos weightPositive.ne')
  let scaledTarget : Clearance.Pair.Basic.Certificate U J root :=
    ⟨minimum * target.bound, Arithmetic.mul_pos_direct minimumPositive target.positive, by
      intro time inside
      have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct (target.lower time inside) minimumPositive.le
      have first := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Basic.min_le_left 1 (weight ^ 2)) (Arithmetic.sq_nonneg_direct (U.eval time))
      have second := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Basic.min_le_right 1 (weight ^ 2)) (Arithmetic.sq_nonneg_direct (V.eval time))
      apply lower.trans
      rewrite [jValue]
      exact (show minimum * (U.eval time ^ 2 + V.eval time ^ 2) =
        minimum * U.eval time ^ 2 + minimum * V.eval time ^ 2 by ring1).trans_le
          ((Arithmetic.add_le_add_direct first second).trans_eq (by ring1))⟩
  have targetRaw := raw_eq_of_imaginary_scale target scaledTarget proper weight weightPositive
    (fun time _ => jValue time) (by
      intro time inside
      have nonzero := target.eval_ne_zero inside
      have positive : 0 < U.eval time ^ 2 + weight * V.eval time ^ 2 := by
        rcases nonzero with nonzero | nonzero
        · exact Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.exact_rational_sq_pos nonzero)
            (Arithmetic.mul_nonneg_direct weightPositive.le (Arithmetic.sq_nonneg_direct (V.eval time)))
        · exact (Arithmetic.add_pos_of_pos_of_nonneg_direct
            (Arithmetic.mul_pos_direct weightPositive (Arithmetic.exact_rational_sq_pos nonzero))
            (Arithmetic.sq_nonneg_direct (U.eval time))).trans_eq (by ring1)
      exact positive.trans_eq (by rewrite [jValue]; ring1))
  have dot (time : Fraction.Rational) (inside : root.Contains time) :
      0 < A.eval time * U.eval time + B.eval time * J.eval time := by
    have localBounds := bounds time inside
    have positive := triangular_dot_positive (first time) (mixed time) (last time)
      (A.eval time) (B.eval time) lowerA lowerD ceiling weight positiveA ceilingNonnegative
      localBounds.1 localBounds.2.1 localBounds.2.2 weightPositive weightOriginal (source.eval_ne_zero inside)
    exact (Arithmetic.mul_pos_direct (factorPositive time inside) positive).trans_eq (by
      rewrite [real time inside, jValue, imaginary time inside]
      ring1)
  have comparison := LineData.of_positiveDot source scaledTarget proper dot
  have original := comparison.index_eq
    (source.eval_ne_zero ⟨Basic.le_refl _, root.valid⟩)
    (source.eval_ne_zero ⟨root.valid, Basic.le_refl _⟩)
  have correction (time : Fraction.Rational) (inside : root.Contains time) :
      CauchyComparison.vertexHomotopyCorrection2
        ⟨A.eval time, B.eval time⟩ ⟨U.eval time, J.eval time⟩ = 2 := by
    have positive := Arithmetic.mul_pos_direct weightPositive
      (Arithmetic.mul_pos_direct (factorPositive time inside)
        (positiveD.trans_le (bounds time inside).2.1))
    apply imaginary_scale_correction _ _ _ _ (weight * (factor time * last time)) positive _ (dot time inside)
    exact (jValue time).trans (by rewrite [imaginary time inside]; ring1)
  rewrite [correction _ ⟨Basic.le_refl _, root.valid⟩,
    correction _ ⟨root.valid, Basic.le_refl _⟩] at original
  exact targetRaw.symm.trans (original.trans (by ring1))

end Purelib.Polynomial.Dense.Rational.CauchyIndex.Comparison.Basic
