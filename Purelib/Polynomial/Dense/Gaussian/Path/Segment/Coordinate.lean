module

public import Purelib.Polynomial.Dense.Gaussian.Path.Segment
public import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
public import Purelib.Polynomial.Clearance.Pair.Bezout
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Bounds.Square
import Purelib.Tactic.Ring

/-!
# Clearance of original coordinate segments

The original coordinate polynomial and affine segment retain both endpoint
owners. Constant Bezout cofactors or genuine same-sign coordinate floors
construct quantitative clearance for their actual coordinate polynomials
without a search or endpoint-only zero test.
-/

public section

namespace Purelib.Polynomial.Dense.Gaussian.Path.Segment

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Geometry.Rational
open Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)
open Purelib.Polynomial

/-- Actual affine coordinate readbacks give constant Bezout cofactors for the same original polynomial edge.

The certificate retains the supplied edge's coordinate polynomials. Its
constant cofactors use the actual nonzero endpoint determinant, so no
polynomial replacement or inferred coefficient extensionality is needed.
-/
@[expose] def affine_coprime (edge : Dense.Rational.Pair.Path.Basic.PolynomialEdge) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    Dense.Rational.Bezout.Basic.CoprimeCertificate edge.realPart edge.imagPart :=
  let determinant := start.re * finish.im - start.im * finish.re
  let left := DensePolynomial.constant ((finish.im - start.im) / determinant)
  let right := DensePolynomial.constant ((start.re - finish.re) / determinant)
  { left := left
    right := right
    identity := by
      intro time
      rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant, real, imaginary]
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      have cancel : determinant⁻¹ * determinant = 1 := Fraction.Field.inv_mul_cancel determinant noncollinear
      calc
        1 = determinant⁻¹ * determinant := cancel.symm
        _ = _ := by dsimp only [determinant]; ring1 }

/-- Actual affine coordinate readbacks construct uniform clearance for the same edge on its interval. -/
@[expose] def affine_clearance (edge : Dense.Rational.Pair.Path.Basic.PolynomialEdge)
    (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) (interval : Interval.Bounds) :
    Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval :=
  let coprime := affine_coprime edge start finish real imaginary noncollinear
  Clearance.Pair.Bezout.certificateOfCoprime coprime interval

/-- Actual constant coordinate readbacks construct whole-interval clearance from the same nonzero original point.

The original polynomials, point and interval remain supplied. Their genuine
coordinate readings identify the sum of squares at every original parameter;
the retained positive floor is this same point's rational squared norm.
-/
def constant_clearance (edge : Dense.Rational.Pair.Path.Basic.PolynomialEdge) (point : Canonical)
    (real : ∀ time, edge.realPart.eval time = point.re)
    (imaginary : ∀ time, edge.imagPart.eval time = point.im)
    (nonzero : point ≠ 0) (interval : Interval.Bounds) :
    Clearance.Pair.Basic.Certificate edge.realPart edge.imagPart interval :=
  ⟨point.re * point.re + point.im * point.im,
    (Data.Gaussian.Norm.Basic.normSq_pos nonzero).trans_eq
      (Data.Gaussian.Norm.Basic.normSq_eq_canonical point), by
    intro time _inside
    rewrite [real time, imaginary time]
    exact (show point.re * point.re + point.im * point.im = point.re ^ 2 + point.im ^ 2 by ring1).le⟩

/-- Projection proof for the same retained constant-point norm floor. -/
private theorem constant_clearance_bound_proof (edge : Dense.Rational.Pair.Path.Basic.PolynomialEdge)
    (point : Canonical)
    (real : ∀ time, edge.realPart.eval time = point.re)
    (imaginary : ∀ time, edge.imagPart.eval time = point.im)
    (nonzero : point ≠ 0) (interval : Interval.Bounds) :
    (constant_clearance edge point real imaginary nonzero interval).bound =
      point.re * point.re + point.im * point.im := rfl

/-- The retained constant-path clearance floor is the same original point's exact sum of coordinate squares. -/
theorem constant_clearance_bound (edge : Dense.Rational.Pair.Path.Basic.PolynomialEdge) (point : Canonical)
    (real : ∀ time, edge.realPart.eval time = point.re)
    (imaginary : ∀ time, edge.imagPart.eval time = point.im)
    (nonzero : point ≠ 0) (interval : Interval.Bounds) :
    (constant_clearance edge point real imaginary nonzero interval).bound =
      point.re * point.re + point.im * point.im :=
  constant_clearance_bound_proof edge point real imaginary nonzero interval

/-- The original coordinate segment's real value is its retained affine endpoint combination. -/
theorem coordinate_real (start finish : Canonical) (time : Rational) :
    (segment coordinatePolynomial start finish).realPart.eval time =
      start.re + time * (finish.re - start.re) := by
  change (Components.pathReal coordinatePolynomial start (finish - start)).eval time = _
  rewrite [Components.eval_pathReal, coordinatePolynomial_eval]
  simp only [Affine.line, Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.mul_re,
    Data.Gaussian.Basic.sub_re, Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im]
  ring1

/-- The original coordinate segment's imaginary value is its retained affine endpoint combination. -/
theorem coordinate_imaginary (start finish : Canonical) (time : Rational) :
    (segment coordinatePolynomial start finish).imagPart.eval time =
      start.im + time * (finish.im - start.im) := by
  change (Components.pathImag coordinatePolynomial start (finish - start)).eval time = _
  rewrite [Components.eval_pathImag, coordinatePolynomial_eval]
  simp only [Affine.line, Data.Gaussian.Basic.add_im, Data.Gaussian.Basic.mul_im,
    Data.Gaussian.Basic.sub_im, Data.Gaussian.Cast.ofCoordinate_re, Data.Gaussian.Cast.ofCoordinate_im]
  ring1

/-- Construct constant cofactors for the same original noncollinear affine coordinate segment. -/
@[expose] def coordinate_coprime (start finish : Canonical)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) :
    Dense.Rational.Bezout.Basic.CoprimeCertificate
      (segment coordinatePolynomial start finish).realPart (segment coordinatePolynomial start finish).imagPart :=
  let determinant := start.re * finish.im - start.im * finish.re
  let left := DensePolynomial.constant ((finish.im - start.im) / determinant)
  let right := DensePolynomial.constant ((start.re - finish.re) / determinant)
  { left := left
    right := right
    identity := by
      intro time
      rewrite [DensePolynomial.eval_constant, DensePolynomial.eval_constant, coordinate_real, coordinate_imaginary]
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      have cancel : determinant⁻¹ * determinant = 1 := Fraction.Field.inv_mul_cancel determinant noncollinear
      calc
        1 = determinant⁻¹ * determinant := cancel.symm
        _ = _ := by dsimp only [determinant]; ring1 }

/-- Construct whole-interval positive clearance from the same original segment's retained constant cofactors. -/
@[expose] def coordinate_clearance (start finish : Canonical)
    (noncollinear : start.re * finish.im - start.im * finish.re ≠ 0) (interval : Interval.Bounds) :
    Clearance.Pair.Basic.Certificate (segment coordinatePolynomial start finish).realPart
      (segment coordinatePolynomial start finish).imagPart interval :=
  let coprime := coordinate_coprime start finish noncollinear
  Clearance.Pair.Bezout.certificateOfCoprime coprime interval

/-- A genuine common squared coordinate floor supplies clearance for the original unit segment.

The selected actual endpoint coordinates have the same weak sign and each
exceeds the supplied positive squared floor. Affine interpolation preserves
that floor, including collinear and identical endpoints. The other original
coordinate contributes its nonnegative square.
-/
@[expose] def coordinate_pivot_clearance (start finish : Canonical) (imaginary : Bool)
    (floor : Rational) (positive : 0 < floor)
    (initial : floor ≤ (if imaginary then start.im else start.re) ^ 2)
    (terminal : floor ≤ (if imaginary then finish.im else finish.re) ^ 2)
    (sameSign : 0 ≤ (if imaginary then start.im else start.re) *
      (if imaginary then finish.im else finish.re)) :
    Clearance.Pair.Basic.Certificate (segment coordinatePolynomial start finish).realPart
      (segment coordinatePolynomial start finish).imagPart ⟨0, 1, by decide⟩ where
  bound := floor
  positive := positive
  lower := by
    intro time inside
    cases imaginary with
    | false =>
        have retained := Bounds.Square.le_affine_sq_of_same_sign start.re finish.re floor time
          positive.le initial terminal sameSign inside.1 inside.2
        rewrite [coordinate_real, coordinate_imaginary]
        exact retained.trans (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct _))
    | true =>
        have retained := Bounds.Square.le_affine_sq_of_same_sign start.im finish.im floor time
          positive.le initial terminal sameSign inside.1 inside.2
        rewrite [coordinate_real, coordinate_imaginary]
        exact retained.trans (le_add_of_nonneg_left (Arithmetic.sq_nonneg_direct _))

/-- The segment pivot certificate retains the supplied squared floor without replacing its value. -/
theorem coordinate_pivot_clearance_bound (start finish : Canonical) (imaginary : Bool)
    (floor : Rational) (positive : 0 < floor)
    (initial : floor ≤ (if imaginary then start.im else start.re) ^ 2)
    (terminal : floor ≤ (if imaginary then finish.im else finish.re) ^ 2)
    (sameSign : 0 ≤ (if imaginary then start.im else start.re) *
      (if imaginary then finish.im else finish.re)) :
    (coordinate_pivot_clearance start finish imaginary floor positive initial terminal sameSign).bound = floor := rfl

/-- The original unit segment stays in the same actual open coordinate half-plane as its first endpoint.

The actual endpoint product is strictly positive. The original affine
coordinate formula writes its product with the initial coordinate as a
nonnegative weighted sum of the endpoint products, with a positive term.
No conservative strict-sign checker is required.
-/
theorem coordinate_product_pos (start finish : Canonical) (imaginary : Bool)
    (sameSign : 0 < (if imaginary then start.im else start.re) *
      (if imaginary then finish.im else finish.re)) (time : Rational)
    (inside : (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time) :
    0 < (if imaginary then start.im else start.re) *
      (if imaginary then (segment coordinatePolynomial start finish).imagPart
        else (segment coordinatePolynomial start finish).realPart).eval time := by
  have scalar : ∀ first last : Rational, 0 < first * last →
      0 < first * (first + time * (last - first)) := by
    intro first last productPositive
    have nonzero : first ≠ 0 := by
      intro zero
      rewrite [zero, zero_mul] at productPositive
      exact (not_lt_of_ge (Fraction.Order.Basic.le_refl 0)) productPositive
    have firstPositive := Arithmetic.exact_rational_sq_pos nonzero
    have complement := Arithmetic.sub_nonneg_direct inside.2
    have identity : first * (first + time * (last - first)) =
        (1 - time) * first ^ 2 + time * (first * last) := by ring1
    rewrite [identity]
    rcases lt_trichotomy 0 time with positive | zero | negative
    · exact Arithmetic.add_pos_of_nonneg_of_pos_direct
        (Arithmetic.mul_nonneg_direct complement firstPositive.le)
        (Arithmetic.mul_pos_direct positive productPositive)
    · rewrite [← zero]
      exact firstPositive.trans_eq (by ring1)
    · exact False.elim (negative.not_ge inside.1)
  cases imaginary with
  | false =>
      change 0 < start.re * (segment coordinatePolynomial start finish).realPart.eval time
      rewrite [coordinate_real]
      exact scalar start.re finish.re sameSign
  | true =>
      change 0 < start.im * (segment coordinatePolynomial start finish).imagPart.eval time
      rewrite [coordinate_imaginary]
      exact scalar start.im finish.im sameSign

/-- The original coordinate segment retains its actual unit parameter endpoints. -/
theorem coordinate_parameters (start finish : Canonical) :
    (segment coordinatePolynomial start finish).start = 0 ∧
      (segment coordinatePolynomial start finish).stop = 1 := ⟨rfl, rfl⟩

end Purelib.Polynomial.Dense.Gaussian.Path.Segment
