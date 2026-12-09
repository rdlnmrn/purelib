module
public import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Data.Sign.CauchyIndex.Linear
import Purelib.Data.Rat.Sign.Order
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Affine
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Linear
import Purelib.Polynomial.Dense.Rational.Linear
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Sign.Variation
import Purelib.Tactic.Ring
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Sign.Basic
import Purelib.Data.Rat.Sign.Jump
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Components
public import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Dense.Gaussian.Path.Pair
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Polynomial.Dense.Gaussian.Substitution.Affine
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Basic
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Variation
public import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Data.Int.Arithmetic
import Mathlib.Algebra.GroupWithZero.NeZero

open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Monomial

/-!
# Stationary coordinate segments in polygonal chains

A coordinate polynomial along a repeated endpoint becomes a constant
polynomial pair. Its retained endpoint variations agree, so the integer winding
vanishes and consecutive copies of the current vertex can be removed.
-/

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib
open Purelib.Data
open Purelib.Polynomial

/-- A stationary coordinate segment contributes no Cauchy index.

The affine substitution has zero direction at a repeated endpoint. Its constant real and imaginary coefficient lists
give equal endpoint variation readings, including zero real or Gaussian coordinates. -/
@[simp] public theorem coordinate_segment_self_doubledWinding
    (point : Gaussian.Basic.Canonical) :
    (Gaussian.Path.Segment.segment Coordinate.coordinatePolynomial point
      point).doubledWinding =
      0 := by
  unfold Gaussian.Path.Segment.segment Rational.Pair.Path.Basic.PolynomialEdge.doubledWinding
    Rational.Pair.Path.Basic.PolynomialEdge.ofLine
  simp only [Gaussian.Path.Components.pathParts_eq]
  unfold Gaussian.Path.Components.pathReal Gaussian.Path.Components.pathImag Gaussian.Components.realPart
      Gaussian.Components.imagPart Gaussian.Substitution.Affine.composeLine
      Gaussian.Substitution.Affine.composeLineCoeffs
    Coordinate.coordinatePolynomial Gaussian.Substitution.Affine.mulLine
  simp only [List.foldl_cons, List.foldl_nil,
    Basic.DensePolynomial.scale_zero_right, Basic.DensePolynomial.shift_zero,
      Basic.DensePolynomial.zero_add_normalize,
    Basic.DensePolynomial.normalize_zero]
  rw [Gaussian.Basic.sub_self]
  rw [Basic.DensePolynomial.normalize_constant_of_ne one_ne_zero]
  simp only [Basic.DensePolynomial.scale_constant,
    Gaussian.Basic.mul_one,
    Basic.DensePolynomial.shift_zero, Basic.DensePolynomial.add_zero_normalize,
      Basic.DensePolynomial.normalize_constant_zero]
  rw [Basic.DensePolynomial.normalize_normalize, Basic.DensePolynomial.add_constant_zero,
    Basic.DensePolynomial.normalize_normalize]
  by_cases pointZero : point = 0
  · subst point
    rw [Basic.DensePolynomial.normalize_constant_zero]
    rfl
  · rw [Basic.DensePolynomial.normalize_constant_of_ne pointZero]
    change Rational.CauchyIndex.Basic.Sturm.cauchyIndex2 (Basic.DensePolynomial.constant point.re)
      (Basic.DensePolynomial.constant point.im) 0 1 = 0
    by_cases realZero : point.re = 0
    · have secondZero : (Basic.DensePolynomial.constant point.re).isZero = true := by
        change (Basic.DensePolynomial.constant point.re).normalize.coeffs.isEmpty = true
        rw [realZero, Basic.DensePolynomial.normalize_constant_zero]
        exact Eq.refl _
      unfold Rational.CauchyIndex.Basic.Sturm.cauchyIndex2
      have secondCount := Basic.DensePolynomial.degreeCount_eq_zero_of_isZero secondZero
      rw [Rational.SignedRemainder.Basic.Sturm.signedRemainderChain,
        Rational.SignedRemainder.Basic.Sturm.signedRemainderChainWF, secondCount]
      simp only [Rational.SignedRemainder.Basic.Sturm.signedRemainderChainFuel_zero,
        Rational.SignedRemainder.Variation.Sturm.endpointVariation2_readback,
        List.map_cons, List.map_nil, Basic.DensePolynomial.eval_constant]
      exact Data.Int.Arithmetic.sub_eq_zero_of_eq rfl
    · have secondNonzero : (Basic.DensePolynomial.constant point.re).isZero = false := by
        change (Basic.DensePolynomial.constant point.re).normalize.coeffs.isEmpty = false
        rw [Basic.DensePolynomial.normalize_constant_of_ne realZero]
        exact Eq.refl _
      have secondCount : (Basic.DensePolynomial.constant point.re).degreeCount = 1 := by
        change (Basic.DensePolynomial.constant point.re).normalize.coeffs.length = 1
        rw [Basic.DensePolynomial.normalize_constant_of_ne realZero]
        exact Eq.refl _
      rw [Rational.CauchyIndex.Basic.Sturm.cauchyIndex2,
        Rational.SignedRemainder.Basic.signedRemainderChain_eq_pair_of_second_degreeCount_one
          secondNonzero secondCount]
      simp only [Rational.SignedRemainder.Variation.Sturm.endpointVariation2_readback, List.map_cons, List.map_nil,
        Basic.DensePolynomial.eval_constant]
      exact Data.Int.Arithmetic.sub_eq_zero_of_eq rfl

/-- Consecutive copies of the current vertex are semantically stationary
and can be removed from an open polygonal chain.

The first segment has the same source and target coordinate and therefore contributes zero. The remaining chain keeps
its original ordered vertices and source. -/
@[simp] public theorem coordinate_chainRaw_cons_self
    (point : Gaussian.Basic.Canonical)
    (remaining : List Gaussian.Basic.Canonical) :
    Basic.chainRaw Coordinate.coordinatePolynomial point
        (point :: remaining) =
      Basic.chainRaw Coordinate.coordinatePolynomial point remaining := by
  change
    (Gaussian.Path.Segment.segment Coordinate.coordinatePolynomial point
      point).doubledWinding +
      Basic.chainRaw Coordinate.coordinatePolynomial point remaining = _
  rw [coordinate_segment_self_doubledWinding, Data.Int.Arithmetic.zero_add]

section

open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical ext add_re add_im mul_re mul_im sub_re sub_im zero_re zero_im)
open Purelib.Data.Gaussian.Cast (ofCoordinate_re ofCoordinate_im)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_pos)
open Purelib.Geometry.Rational.Affine (line)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- The coordinate segment reads the exact affine rational pair at both original parameter endpoints.

Pointwise evaluation identifies the original path components with their
linear coefficient tables. The finite affine index transport preserves
those same polynomials even for stationary segments and coordinate zeros.
-/
private theorem segment_index (first last : Canonical) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first last).doubledWinding =
      CauchyIndex.Basic.Sturm.cauchyIndex2
        (⟨[last.re - first.re, first.re]⟩ : CoordinatePolynomial)
        (⟨[last.im - first.im, first.im]⟩ : CoordinatePolynomial) 0 1 := by
  have realRead (point : Fraction.Rational) :
      (Path.Components.pathReal Coordinate.coordinatePolynomial first (last - first)).eval point =
        (⟨[last.re - first.re, first.re]⟩ : CoordinatePolynomial).eval (0 + 1 * point) := by
    rewrite [Path.Components.eval_pathReal, Coordinate.coordinatePolynomial_eval, Linear.eval]
    simp only [-eq_self, -iff_self, line, add_re, mul_re, ofCoordinate_re, ofCoordinate_im, sub_re, sub_im]
    ring1
  have imagRead (point : Fraction.Rational) :
      (Path.Components.pathImag Coordinate.coordinatePolynomial first (last - first)).eval point =
        (⟨[last.im - first.im, first.im]⟩ : CoordinatePolynomial).eval (0 + 1 * point) := by
    rewrite [Path.Components.eval_pathImag, Coordinate.coordinatePolynomial_eval, Linear.eval]
    simp only [-eq_self, -iff_self, line, add_im, mul_im, ofCoordinate_re, ofCoordinate_im, sub_re, sub_im]
    ring1
  have formula := CauchyIndex.Affine.cauchyIndex2_affine_of_evaluations
    (⟨[last.re - first.re, first.re]⟩ : CoordinatePolynomial)
    (⟨[last.im - first.im, first.im]⟩ : CoordinatePolynomial)
    (Path.Components.pathReal Coordinate.coordinatePolynomial first (last - first))
    (Path.Components.pathImag Coordinate.coordinatePolynomial first (last - first))
    0 1 0 1 (by decide) realRead imagRead
  rewrite [(show (0 : Fraction.Rational) + 1 * 0 = 0 by decide),
    (show (0 : Fraction.Rational) + 1 * 1 = 1 by decide)] at formula
  exact formula

/-- A segment with nonzero real slope has its exact three-sign coordinate winding formula.

The nonzero scalar remainder is the original affine pair's cross reading
at its real-coordinate zero. Both endpoint coordinates and that same
negated reading determine the finite index, including axis contacts.
-/
public theorem segment_winding_of_nonzero_real_slope (first last : Canonical)
    (slopeNonzero : last.re - first.re ≠ 0)
    (remainderNonzero : first.im - ((last.im - first.im) / (last.re - first.re)) * first.re ≠ 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first last).doubledWinding =
      (Sign.Variation.variation2 [first.im, first.re,
        -(first.im - ((last.im - first.im) / (last.re - first.re)) * first.re)] : Int) -
      (Sign.Variation.variation2 [last.im, last.re,
        -(first.im - ((last.im - first.im) / (last.re - first.re)) * first.re)] : Int) := by
  have formula := CauchyIndex.Linear.index_of_nonzero_slope slopeNonzero remainderNonzero 0 1
  rewrite [(show (last.im - first.im) * (0 : Fraction.Rational) + first.im = first.im by ring1),
    (show (last.re - first.re) * (0 : Fraction.Rational) + first.re = first.re by ring1),
    (show (last.im - first.im) * (1 : Fraction.Rational) + first.im = last.im by ring1),
    (show (last.re - first.re) * (1 : Fraction.Rational) + first.re = last.re by ring1)] at formula
  exact (segment_index first last).trans formula

/-- A segment on a nonzero vertical line has its exact two-sign coordinate winding formula.

The original endpoints retain the same nonzero real coordinate. Their
imaginary coordinates may coincide or vanish; the same formula therefore
also includes stationary edges and either direction of traversal.
-/
public theorem segment_winding_of_constant_real (first last : Canonical)
    (sameReal : last.re = first.re) (nonzero : first.re ≠ 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first last).doubledWinding =
      (Sign.Variation.variation2 [first.im, first.re] : Int) -
        (Sign.Variation.variation2 [last.im, first.re] : Int) := by
  have slopeZero : last.re - first.re = 0 := by
    rewrite [sameReal]
    ring1
  have reading := segment_index first last
  rewrite [slopeZero] at reading
  have formula := CauchyIndex.Linear.index_of_constant_real first.re (last.im - first.im) first.im 0 1 nonzero
  rewrite [(show (last.im - first.im) * (0 : Fraction.Rational) + first.im = first.im by ring1),
    (show (last.im - first.im) * (1 : Fraction.Rational) + first.im = last.im by ring1)] at formula
  exact reading.trans formula

open _root_.Purelib.Data renaming Sign → FiniteSign
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Winding.Polygon.Basic (segmentRaw_reverse)

/-- A positive cross reading and nonzero real slope give the original imaginary-coordinate jump.

The retained negated remainder times that slope is the same cross
reading. Its finite sign therefore orders the real endpoint signs; the
positive cross reading supplies the finite orientation condition.
-/
private theorem segment_positive_sloping (first last : Canonical)
    (positive : 0 < first.re * last.im - first.im * last.re) (slopeNonzero : last.re - first.re ≠ 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first last).doubledWinding =
      (Sign.Jump.signJump first.im last.im : Int) := by
  let slope := last.re - first.re
  let remainder := first.im - ((last.im - first.im) / slope) * first.re
  let tail := -remainder
  have product : tail * slope = first.re * last.im - first.im * last.re := by
    have cancel := Fraction.Field.div_mul_cancel_of_ne (last.im - first.im) slope slopeNonzero
    calc
      _ = (((last.im - first.im) / slope) * slope) * first.re - first.im * slope := by
        dsimp only [tail, remainder]
        ring1
      _ = _ := by
        rewrite [cancel]
        dsimp only [slope]
        ring1
  have productPositive : 0 < tail * slope := positive.trans_eq product.symm
  have remainderNonzero : remainder ≠ 0 := by
    intro zero
    have vanished : tail * slope = 0 := by
      dsimp only [tail]
      rewrite [zero]
      ring1
    exact positive.ne' (product.symm.trans vanished)
  have crossSigns :
      FiniteSign.mul (FiniteSign.ofCoordinate first.re) (FiniteSign.ofCoordinate last.im) = .positive ∨
      FiniteSign.mul (FiniteSign.ofCoordinate first.im) (FiniteSign.ofCoordinate last.re) = .negative := by
    by_cases firstPositive : 0 < first.re * last.im
    · exact .inl ((FiniteSign.ofCoordinate_mul _ _).symm.trans (FiniteSign.ofCoordinate_of_pos firstPositive))
    · have negative := (Arithmetic.lt_of_sub_pos_direct positive).trans_le
        (Arithmetic.le_of_not_gt_direct firstPositive)
      exact .inr ((FiniteSign.ofCoordinate_mul _ _).symm.trans (FiniteSign.ofCoordinate_of_neg negative))
  have slopeSigns :
      (FiniteSign.ofCoordinate tail = .positive ∧
        (FiniteSign.ofCoordinate first.re).value ≤ (FiniteSign.ofCoordinate last.re).value) ∨
      (FiniteSign.ofCoordinate tail = .negative ∧
        (FiniteSign.ofCoordinate last.re).value ≤ (FiniteSign.ofCoordinate first.re).value) := by
    rcases lt_trichotomy slope 0 with negative | zero | above
    · have tailNegative := Arithmetic.negative_of_mul_pos_right_neg productPositive negative
      have ordered := Arithmetic.lt_of_sub_neg_direct negative
      exact .inr ⟨FiniteSign.ofCoordinate_of_neg tailNegative, FiniteSign.value_ofCoordinate_mono ordered.1⟩
    · exact (slopeNonzero zero).elim
    · have tailPositive := Arithmetic.positive_of_mul_pos_right_pos productPositive above
      have ordered := Arithmetic.lt_of_sub_pos_direct above
      exact .inl ⟨FiniteSign.ofCoordinate_of_pos tailPositive, FiniteSign.value_ofCoordinate_mono ordered.1⟩
  have table := FiniteSign.linear_variation_difference
    (FiniteSign.ofCoordinate first.re) (FiniteSign.ofCoordinate first.im)
    (FiniteSign.ofCoordinate last.re) (FiniteSign.ofCoordinate last.im) (FiniteSign.ofCoordinate tail)
    crossSigns slopeSigns
  simp only [-eq_self, -iff_self, FiniteSign.jump_ofCoordinate] at table
  exact (segment_winding_of_nonzero_real_slope first last slopeNonzero remainderNonzero).trans table

/-- Positive coordinate cross reading makes the segment index the imaginary endpoint sign jump.

Sloping edges use the same retained three-sign formula. Constant real
edges use its two-sign formula and the original positive cross product.
The result includes either coordinate-axis endpoint.
-/
private theorem segment_positive (first last : Canonical)
    (positive : 0 < first.re * last.im - first.im * last.re) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first last).doubledWinding =
      (Sign.Jump.signJump first.im last.im : Int) := by
  by_cases sameReal : last.re = first.re
  · have productPositive : 0 < first.re * (last.im - first.im) := positive.trans_eq (by
      rewrite [sameReal]
      ring1)
    have nonzero : first.re ≠ 0 := by
      intro zero
      rewrite [zero, Fraction.Field.zero_mul_direct] at productPositive
      exact productPositive.ne' rfl
    have orderSigns :
        (FiniteSign.ofCoordinate first.re = .positive ∧
          (FiniteSign.ofCoordinate first.im).value ≤ (FiniteSign.ofCoordinate last.im).value) ∨
        (FiniteSign.ofCoordinate first.re = .negative ∧
          (FiniteSign.ofCoordinate last.im).value ≤ (FiniteSign.ofCoordinate first.im).value) := by
      have swapped := productPositive.trans_eq (Fraction.Field.mul_comm _ _)
      rcases lt_trichotomy first.re 0 with negative | zero | above
      · have imagNegative := Arithmetic.negative_of_mul_pos_right_neg swapped negative
        have ordered := Arithmetic.lt_of_sub_neg_direct imagNegative
        exact .inr ⟨FiniteSign.ofCoordinate_of_neg negative, FiniteSign.value_ofCoordinate_mono ordered.1⟩
      · exact (nonzero zero).elim
      · have imagPositive := Arithmetic.positive_of_mul_pos_right_pos swapped above
        have ordered := Arithmetic.lt_of_sub_pos_direct imagPositive
        exact .inl ⟨FiniteSign.ofCoordinate_of_pos above, FiniteSign.value_ofCoordinate_mono ordered.1⟩
    have table := FiniteSign.constant_variation_difference
      (FiniteSign.ofCoordinate first.re) (FiniteSign.ofCoordinate first.im) (FiniteSign.ofCoordinate last.im) orderSigns
    simp only [-eq_self, -iff_self, FiniteSign.jump_ofCoordinate] at table
    exact (segment_winding_of_constant_real first last sameReal nonzero).trans table
  · have slopeNonzero : last.re - first.re ≠ 0 := by
      intro zero
      apply sameReal
      calc
        _ = (last.re - first.re) + first.re := by ring1
        _ = first.re := by
          rewrite [zero]
          ring1
    exact segment_positive_sloping first last positive slopeNonzero

/-- A nonzero coordinate cross reading gives the exact signed imaginary-endpoint jump.

Positive orientation gives the natural sign distance. Reversing the same
original edge treats negative orientation and negates its retained index.
No additional segment certificate or polynomial scan is supplied.
-/
public theorem segment_winding_of_nonzero_cross (first last : Canonical)
    (nonzero : first.re * last.im - first.im * last.re ≠ 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first last).doubledWinding =
      Sign.Basic.sign (first.re * last.im - first.im * last.re) * (Sign.Jump.signJump first.im last.im : Int) := by
  rcases lt_trichotomy (first.re * last.im - first.im * last.re) 0 with negative | zero | positive
  · have reversePositive : 0 < last.re * first.im - last.im * first.re :=
      (Arithmetic.sub_pos_direct negative).trans_eq (by ring1)
    have reverse := segment_positive last first reversePositive
    calc
      _ = -(Path.Segment.segment Coordinate.coordinatePolynomial last first).doubledWinding :=
        segmentRaw_reverse Coordinate.coordinatePolynomial last first
      _ = -(Sign.Jump.signJump last.im first.im : Int) := congrArg Neg.neg reverse
      _ = _ := by
        rewrite [Sign.Basic.sign_of_neg negative, Sign.Jump.signJump_comm last.im first.im]
        ring1
  · exact (nonzero zero).elim
  · exact (segment_positive first last positive).trans (by
      rewrite [Sign.Basic.sign_of_pos positive]
      ring1)

/-- A radial segment between nonzero original endpoints has zero coordinate winding.

Its vanishing cross product makes the exact scalar remainder zero. The
original endpoint sign pairs have equal internal variation, even when
both coordinates reverse sign or one coordinate axis contains the edge.
No cancellation or replacement of the original polynomial pair is used.
-/
public theorem segment_winding_of_zero_cross (first last : Canonical)
    (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0)
    (crossZero : first.re * last.im - first.im * last.re = 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first last).doubledWinding = 0 := by
  have coordinate_nonzero (point : Canonical) (nonzero : point ≠ 0) :
      point.re ≠ 0 ∨ point.im ≠ 0 := by
    by_cases realZero : point.re = 0
    · right
      intro imagZero
      exact nonzero (ext realZero imagZero)
    · exact .inl realZero
  have finite_nonzero (point : Canonical) (nonzero : point ≠ 0) :
      FiniteSign.ofCoordinate point.re ≠ .zero ∨ FiniteSign.ofCoordinate point.im ≠ .zero := by
    rcases coordinate_nonzero point nonzero with realNonzero | imagNonzero
    · exact .inl (fun zero => realNonzero (FiniteSign.ofCoordinate_eq_zero_iff.mp zero))
    · exact .inr (fun zero => imagNonzero (FiniteSign.ofCoordinate_eq_zero_iff.mp zero))
  have crossProducts : first.re * last.im = first.im * last.re := by
    calc
      _ = (first.re * last.im - first.im * last.re) + first.im * last.re := by ring1
      _ = _ := by
        rewrite [crossZero]
        ring1
  have signedProducts := congrArg FiniteSign.ofCoordinate crossProducts
  rewrite [FiniteSign.ofCoordinate_mul, FiniteSign.ofCoordinate_mul] at signedProducts
  have jumps := FiniteSign.radial_variation_eq (FiniteSign.ofCoordinate first.re)
    (FiniteSign.ofCoordinate first.im) (FiniteSign.ofCoordinate last.re) (FiniteSign.ofCoordinate last.im)
    (finite_nonzero first firstNonzero) (finite_nonzero last lastNonzero) signedProducts
  simp only [-eq_self, -iff_self, FiniteSign.jump_ofCoordinate] at jumps
  by_cases slopeZero : last.re - first.re = 0
  · have sameReal : last.re = first.re := by
      calc
        _ = (last.re - first.re) + first.re := by ring1
        _ = first.re := by
          rewrite [slopeZero]
          ring1
    by_cases realZero : first.re = 0
    · have reading := segment_index first last
      rewrite [slopeZero, realZero] at reading
      exact reading.trans (CauchyIndex.Linear.index_of_zero_real _ _ _ _)
    · have formula := segment_winding_of_constant_real first last sameReal realZero
      have variations : Sign.Variation.variation2 [first.im, first.re] =
          Sign.Variation.variation2 [last.im, last.re] := by
        change Sign.Jump.signJump first.im first.re + 0 = Sign.Jump.signJump last.im last.re + 0
        exact congrArg (· + 0) jumps
      calc
        _ = (Sign.Variation.variation2 [first.im, first.re] : Int) -
            (Sign.Variation.variation2 [last.im, last.re] : Int) := by
          rewrite [sameReal]
          exact formula
        _ = 0 := by
          rewrite [variations]
          ring1
  · let slope := last.re - first.re
    let remainder := first.im - ((last.im - first.im) / slope) * first.re
    have product : remainder * slope = 0 * slope := by
      have cancel := Fraction.Field.div_mul_cancel_of_ne (last.im - first.im) slope slopeZero
      calc
        _ = first.im * slope - (((last.im - first.im) / slope) * slope) * first.re := by
          dsimp only [remainder]
          ring1
        _ = -(first.re * last.im - first.im * last.re) := by
          rewrite [cancel]
          dsimp only [slope]
          ring1
        _ = 0 * slope := by
          rewrite [crossZero]
          ring1
    have remainderZero : remainder = 0 := Fraction.Field.mul_right_cancel_of_ne slopeZero product
    have formula := CauchyIndex.Linear.index_of_zero_remainder slopeZero remainderZero 0 1
    rewrite [(show (last.im - first.im) * (0 : Fraction.Rational) + first.im = first.im by ring1),
      (show (last.re - first.re) * (0 : Fraction.Rational) + first.re = first.re by ring1),
      (show (last.im - first.im) * (1 : Fraction.Rational) + first.im = last.im by ring1),
      (show (last.re - first.re) * (1 : Fraction.Rational) + first.re = last.re by ring1)] at formula
    have variations : Sign.Variation.variation2 [first.im, first.re] =
        Sign.Variation.variation2 [last.im, last.re] := by
      change Sign.Jump.signJump first.im first.re + 0 = Sign.Jump.signJump last.im last.re + 0
      exact congrArg (· + 0) jumps
    calc
      _ = (Sign.Variation.variation2 [first.im, first.re] : Int) -
          (Sign.Variation.variation2 [last.im, last.re] : Int) := (segment_index first last).trans formula
      _ = 0 := by
        rewrite [variations]
        ring1

/-- Reciprocal endpoints negate the exact raw coordinate winding of their original affine chord.

Both endpoint values are nonzero. Their positive original quadrances
reverse the cross sign and negate both imaginary signs. The comparison is
between the two endpoint chords; it asserts no equality with the rational
curve obtained by pointwise inversion of the original affine segment.
-/
public theorem segment_winding_inv (first last : Canonical)
    (firstNonzero : first ≠ 0) (lastNonzero : last ≠ 0) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first⁻¹ last⁻¹).doubledWinding =
      -(Path.Segment.segment Coordinate.coordinatePolynomial first last).doubledWinding := by
  have coordinates (point : Canonical) :
      (point⁻¹).re = point.re * (normSq point)⁻¹ ∧
        (point⁻¹).im = -point.im * (normSq point)⁻¹ := by
    constructor
    · exact (congrArg (fun value : Canonical => value.re) (Gaussian.Field.inv_eq point)).trans
        (Fraction.Field.div_eq_mul_inv_direct _ _)
    · exact (congrArg (fun value : Canonical => value.im) (Gaussian.Field.inv_eq point)).trans
        (Fraction.Field.div_eq_mul_inv_direct _ _)
  let firstScale := (normSq first)⁻¹
  let lastScale := (normSq last)⁻¹
  have firstPositive : 0 < firstScale := Field.inv_pos_direct (normSq_pos firstNonzero)
  have lastPositive : 0 < lastScale := Field.inv_pos_direct (normSq_pos lastNonzero)
  have scalePositive : 0 < firstScale * lastScale := Arithmetic.mul_pos_direct firstPositive lastPositive
  have crossRead : (first⁻¹).re * (last⁻¹).im - (first⁻¹).im * (last⁻¹).re =
      (firstScale * lastScale) * -(first.re * last.im - first.im * last.re) := by
    rewrite [(coordinates first).1, (coordinates first).2, (coordinates last).1, (coordinates last).2]
    change (first.re * firstScale) * (-last.im * lastScale) -
      (-first.im * firstScale) * (last.re * lastScale) = _
    ring1
  have firstInverseNonzero : first⁻¹ ≠ 0 := Gaussian.Field.inv_ne_zero_direct firstNonzero
  have lastInverseNonzero : last⁻¹ ≠ 0 := Gaussian.Field.inv_ne_zero_direct lastNonzero
  by_cases radial : first.re * last.im - first.im * last.re = 0
  · have inverseRadial : (first⁻¹).re * (last⁻¹).im - (first⁻¹).im * (last⁻¹).re = 0 :=
      crossRead.trans (by rewrite [radial]; ring1)
    rewrite [segment_winding_of_zero_cross first⁻¹ last⁻¹ firstInverseNonzero lastInverseNonzero inverseRadial,
      segment_winding_of_zero_cross first last firstNonzero lastNonzero radial]
    rfl
  · have negatedNonzero : -(first.re * last.im - first.im * last.re) ≠ 0 := by
      intro zero
      apply radial
      calc
        first.re * last.im - first.im * last.re = -(-(first.re * last.im - first.im * last.re)) := by ring1
        _ = -(0 : Fraction.Rational) := congrArg Neg.neg zero
        _ = 0 := by decide
    have inverseCrossNonzero : (first⁻¹).re * (last⁻¹).im - (first⁻¹).im * (last⁻¹).re ≠ 0 := by
      intro zero
      exact (Fraction.Field.mul_ne_zero_direct scalePositive.ne' negatedNonzero) (crossRead.symm.trans zero)
    have crossSign : Sign.Basic.sign ((first⁻¹).re * (last⁻¹).im - (first⁻¹).im * (last⁻¹).re) =
        -Sign.Basic.sign (first.re * last.im - first.im * last.re) := by
      rewrite [crossRead, Sign.Basic.sign_mul, Sign.Basic.sign_of_pos scalePositive, Sign.Basic.sign_neg]
      ring1
    have imagSigns (point : Canonical) (nonzero : point ≠ 0) :
        Sign.Basic.sign (point⁻¹).im = Sign.Basic.sign (-point.im) := by
      have positive : 0 < (normSq point)⁻¹ := Field.inv_pos_direct (normSq_pos nonzero)
      rewrite [(coordinates point).2, Sign.Basic.sign_mul, Sign.Basic.sign_of_pos positive]
      ring1
    have jumps : Sign.Jump.signJump (first⁻¹).im (last⁻¹).im = Sign.Jump.signJump first.im last.im := by
      calc
        _ = Sign.Jump.signJump (-first.im) (-last.im) := by
          change (Sign.Basic.sign (first⁻¹).im - Sign.Basic.sign (last⁻¹).im).natAbs =
            (Sign.Basic.sign (-first.im) - Sign.Basic.sign (-last.im)).natAbs
          exact congrArg₂ (fun left right : Int => (left - right).natAbs)
            (imagSigns first firstNonzero) (imagSigns last lastNonzero)
        _ = _ := Sign.Jump.signJump_neg_neg first.im last.im
    rewrite [segment_winding_of_nonzero_cross first⁻¹ last⁻¹ inverseCrossNonzero,
      segment_winding_of_nonzero_cross first last radial, crossSign, jumps]
    ring1

/-- A coordinate segment starting at the origin retains its exact principal endpoint contribution.

A zero real coordinate gives the original singleton chain and zero index.
Otherwise the zero scalar remainder retains the original two-polynomial
chain, with zero variation at the origin and the endpoint's sign jump.
-/
public theorem segment_winding_from_zero (last : Canonical) :
    (Path.Segment.segment Coordinate.coordinatePolynomial 0 last).doubledWinding =
      if last.re = 0 then 0 else -(Sign.Jump.signJump last.im last.re : Int) := by
  have reading := segment_index 0 last
  simp only [-eq_self, -iff_self, zero_re, zero_im] at reading
  rewrite [(show last.re - (0 : Fraction.Rational) = last.re by ring1),
    (show last.im - (0 : Fraction.Rational) = last.im by ring1)] at reading
  by_cases realZero : last.re = 0
  · rewrite [ite_eq_left realZero]
    rewrite [realZero] at reading
    exact reading.trans (CauchyIndex.Linear.index_of_zero_real _ _ _ _)
  · rewrite [ite_eq_right realZero]
    have formula := CauchyIndex.Linear.index_of_zero_remainder
      (realSlope := last.re) (realOrigin := 0) (imagSlope := last.im) (imagOrigin := 0)
      realZero (by ring1) 0 1
    rewrite [(show last.im * (0 : Fraction.Rational) + 0 = 0 by ring1),
      (show last.re * (0 : Fraction.Rational) + 0 = 0 by ring1),
      (show last.im * (1 : Fraction.Rational) + 0 = last.im by ring1),
      (show last.re * (1 : Fraction.Rational) + 0 = last.re by ring1)] at formula
    change CauchyIndex.Basic.Sturm.cauchyIndex2 (⟨[last.re, 0]⟩ : CoordinatePolynomial)
      (⟨[last.im, 0]⟩ : CoordinatePolynomial) 0 1 = 0 - (Sign.Jump.signJump last.im last.re : Int) at formula
    exact reading.trans (formula.trans (by ring1))

/-- A coordinate segment ending at the origin retains its exact principal endpoint contribution.

Reversing the same original edge negates the starting-origin index. The
real-zero branch remains zero and the original endpoint sign jump is
positive in the other branch; no polynomial cancellation is performed.
-/
public theorem segment_winding_to_zero (first : Canonical) :
    (Path.Segment.segment Coordinate.coordinatePolynomial first 0).doubledWinding =
      if first.re = 0 then 0 else (Sign.Jump.signJump first.im first.re : Int) := by
  have reverse := segmentRaw_reverse Coordinate.coordinatePolynomial 0 first
  rewrite [segment_winding_from_zero] at reverse
  by_cases realZero : first.re = 0
  · rewrite [ite_eq_left realZero] at reverse ⊢
    exact reverse.trans (by decide)
  · rewrite [ite_eq_right realZero] at reverse ⊢
    exact reverse.trans (by ring1)

/-- The original translated-coordinate segment has the coordinate index of its two translated endpoints.

The same unit parameter reads equal real and imaginary values on both
original affine paths. Exact finite Cauchy-index transport preserves their
signed chains and endpoint readings, including stationary edges, common
zeros and principal boundary contributions.
-/
public theorem segment_winding_translated (center first last : Canonical) :
    (Path.Segment.segment (Translated.translatedCoordinate center) first last).doubledWinding =
      (Path.Segment.segment Coordinate.coordinatePolynomial (first - center) (last - center)).doubledWinding := by
  have realRead (point : Fraction.Rational) :
      (Path.Components.pathReal (Translated.translatedCoordinate center) first (last - first)).eval point =
        (Path.Components.pathReal Coordinate.coordinatePolynomial (first - center)
          ((last - center) - (first - center))).eval (0 + 1 * point) := by
    rewrite [Path.Components.eval_pathReal, Translated.translatedCoordinate_eval,
      Path.Components.eval_pathReal, Coordinate.coordinatePolynomial_eval]
    simp only [-eq_self, -iff_self, line, add_re, mul_re, ofCoordinate_re, ofCoordinate_im, sub_re, sub_im]
    ring1
  have imagRead (point : Fraction.Rational) :
      (Path.Components.pathImag (Translated.translatedCoordinate center) first (last - first)).eval point =
        (Path.Components.pathImag Coordinate.coordinatePolynomial (first - center)
          ((last - center) - (first - center))).eval (0 + 1 * point) := by
    rewrite [Path.Components.eval_pathImag, Translated.translatedCoordinate_eval,
      Path.Components.eval_pathImag, Coordinate.coordinatePolynomial_eval]
    simp only [-eq_self, -iff_self, line, add_im, mul_im, ofCoordinate_re, ofCoordinate_im, sub_re, sub_im]
    ring1
  have formula := CauchyIndex.Affine.cauchyIndex2_affine_of_evaluations
    (Path.Components.pathReal Coordinate.coordinatePolynomial (first - center) ((last - center) - (first - center)))
    (Path.Components.pathImag Coordinate.coordinatePolynomial (first - center) ((last - center) - (first - center)))
    (Path.Components.pathReal (Translated.translatedCoordinate center) first (last - first))
    (Path.Components.pathImag (Translated.translatedCoordinate center) first (last - first))
    0 1 0 1 (by decide) realRead imagRead
  rewrite [(show (0 : Fraction.Rational) + 1 * 0 = 0 by decide),
    (show (0 : Fraction.Rational) + 1 * 1 = 1 by decide)] at formula
  exact formula

end

end Purelib.Polynomial.Winding.Polygon.Coordinate
