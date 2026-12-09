module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
public import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
import Purelib.Data.Fin.Sum
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Projective variation on the original six linear chart faces

The original finite triangle is controlled by its square corner
displacements. The reciprocal fan uses the original radial inverse
quadrance. A common rational bound controls the physical squared chordal
distance on each face, including the genuine apex.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Data
open Purelib.Data.Fin (addCasesDependent)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Projective
open Purelib.Geometry.Projective.Line (GaussianLine Proj)
open Purelib.Geometry.Projective.Chordal.Basic (chordalSq)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- Squared distance between the original two rational clocks of a face. -/
@[expose] def clockQuadrance (first last : UnitParameter × UnitParameter) : Rational :=
  (first.1.val - last.1.val) ^ 2 + (first.2.val - last.2.val) ^ 2

/-- The same two clocks read this quadrance in the retained Gaussian coordinate pair. -/
theorem clockQuadrance_eq_normSq (first last : UnitParameter × UnitParameter) :
    clockQuadrance first last = normSq
      ((⟨first.1.val, first.2.val⟩ : Canonical) - ⟨last.1.val, last.2.val⟩) := by
  rw [normSq, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
  unfold clockQuadrance
  ring1

/-- Both summands of the original clock quadrance are nonnegative. -/
theorem clockQuadrance_nonneg (first last : UnitParameter × UnitParameter) : 0 ≤ clockQuadrance first last :=
  add_nonneg (sq_nonneg_direct _) (sq_nonneg_direct _)

/-- The actual displacement of two original square corners is bounded by the saved radius. -/
private theorem squareCornerDifference (saved : LinearCharts curve degree) (first last : Fin 4) :
    normSq (corner saved.radius first - corner saved.radius last) ≤ 8 * saved.radius ^ 2 := by
  have cornerBound (index : Fin 4) : normSq (corner saved.radius index) ≤ 2 * saved.radius ^ 2 :=
    (Symmetric.Norm.symmetric_boundary_norm_bounds saved.radius_positive.le
      (corner_onBoundary saved.radius saved.radius_positive.le index)).2
  exact (Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct (cornerBound first) (cornerBound last))
      (by decide : 0 ≤ (2 : Rational))).trans_eq (by ring1))

/-- The original finite face has a common quadrance bound for both native clocks. -/
theorem finitePoint_quadrance_bound (saved : LinearCharts curve degree) (half : Fin 2)
    (first last : UnitParameter × UnitParameter) :
    normSq (saved.finitePoint half first.1 first.2 - saved.finitePoint half last.1 last.2) ≤
      (16 * saved.radius ^ 2) * clockQuadrance first last := by
  let positions := Box.Square.face half
  let a := corner saved.radius positions.first
  let b := corner saved.radius positions.second
  let c := corner saved.radius positions.third
  let cross := fun time : UnitParameter => Affine.line b (c - b) time.val
  let mid := saved.finitePoint half last.1 first.2
  let bound := 8 * saved.radius ^ 2
  let outerDelta := first.1.val - last.1.val
  let innerDelta := first.2.val - last.2.val
  have crossBound : normSq (cross first.2 - a) ≤ bound := by
    have same := Affine.Segment.normSq_line_sub_line_le_of_endpoint_bounds b c a a
      (squareCornerDifference saved positions.second positions.first)
      (squareCornerDifference saved positions.third positions.first) first.2.property
    exact (congrArg (fun point => normSq (cross first.2 - point))
      (Affine.Segment.line_self a first.2.val)).symm.trans_le same
  have outer : normSq (saved.finitePoint half first.1 first.2 - mid) ≤ bound * outerDelta ^ 2 :=
    (Affine.normSq_line_sub a (cross first.2 - a) first.1.val last.1.val).trans_le
      (mul_le_mul_of_nonneg_right_direct crossBound (sq_nonneg_direct outerDelta))
  have crossDiff : normSq (cross first.2 - cross last.2) ≤ bound * innerDelta ^ 2 :=
    (Affine.normSq_line_sub b (c - b) first.2.val last.2.val).trans_le
      (mul_le_mul_of_nonneg_right_direct (squareCornerDifference saved positions.third positions.second)
        (sq_nonneg_direct innerDelta))
  have pointDiff : mid - saved.finitePoint half last.1 last.2 =
      Gaussian.Scale.scale last.1.val (cross first.2 - cross last.2) := by
    change Affine.line a (cross first.2 - a) last.1.val - Affine.line a (cross last.2 - a) last.1.val = _
    apply Gaussian.Basic.ext
    · simp only [Affine.line, Gaussian.Scale.scale_re, Gaussian.Basic.add_re, Gaussian.Basic.sub_re,
        Gaussian.Basic.mul_re, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
      ring1
    · simp only [Affine.line, Gaussian.Scale.scale_im, Gaussian.Basic.add_im, Gaussian.Basic.sub_im,
        Gaussian.Basic.mul_im, Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im]
      ring1
  have outerUnit : last.1.val ^ 2 ≤ 1 :=
    (pow_le_pow_direct last.1.property.1 last.1.property.2 2).trans_eq (by decide)
  have inner : normSq (mid - saved.finitePoint half last.1 last.2) ≤ bound * innerDelta ^ 2 := by
    rw [pointDiff, Gaussian.Scale.normSq_scale]
    exact ((mul_le_mul_of_nonneg_right_direct outerUnit (Gaussian.Norm.Basic.normSq_nonneg _)).trans_eq
      (Fraction.Field.one_mul _)).trans crossDiff
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ mid _).trans
    ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct outer inner) (by decide : 0 ≤ (2 : Rational))).trans_eq (by
      unfold clockQuadrance bound outerDelta innerDelta
      ring1))

/-- The true reciprocal chart's chordal distance is at most its displayed coordinate quadrance.

Swapping homogeneous coordinates preserves the alternating-product
quadrance and its weight. The zero reciprocal point is included.
-/
private theorem chordalSq_reciprocal_le (first last : Canonical) :
    chordalSq (⟨1, first⟩ : GaussianLine) ⟨1, last⟩ ≤ normSq (first - last) := by
  have swapped : chordalSq (⟨1, first⟩ : GaussianLine) ⟨1, last⟩ =
      chordalSq (Proj.affine last) (Proj.affine first) := by
    change normSq (1 * last - 1 * first) / ((normSq 1 + normSq first) * (normSq 1 + normSq last)) =
      normSq (last * 1 - first * 1) / ((normSq last + normSq 1) * (normSq first + normSq 1))
    rewrite [Gaussian.Basic.one_mul, Gaussian.Basic.one_mul, Gaussian.Basic.mul_one, Gaussian.Basic.mul_one]
    exact congrArg (fun denominator => normSq (last - first) / denominator) (by ring1)
  exact (swapped.trans_le (Chordal.Affine.chordalSq_affine_le_normSq last first)).trans_eq
    (Gaussian.Norm.Bounds.normSq_sub_symm last first)

/-- A common finite rational ordinate bound for the six original faces. -/
def ordinateCoefficient (saved : LinearCharts curve degree) : Rational :=
  max (16 * saved.radius ^ 2) (16 / saved.radius ^ 2)

/-- The common ordinate coefficient is nonnegative. -/
theorem ordinateCoefficient_nonneg (saved : LinearCharts curve degree) : 0 ≤ saved.ordinateCoefficient :=
  (mul_nonneg_direct (by decide : 0 ≤ (16 : Rational))
    (pow_nonneg_direct saved.radius_positive.le 2)).trans (Fraction.Order.Basic.le_max_left _ _)

/-- The original physical ordinate has a uniform squared chordal bound in its same two chart clocks. -/
theorem faceOrdinate_chordal_le (saved : LinearCharts curve degree) (face : Fin 6)
    (first last : UnitParameter × UnitParameter) :
    chordalSq (saved.faceOrdinate face first) (saved.faceOrdinate face last) ≤
      saved.ordinateCoefficient * clockQuadrance first last := by
  refine addCasesDependent (leftSize := 2) (rightSize := 4) (motive := fun index =>
    chordalSq (saved.faceOrdinate index first) (saved.faceOrdinate index last) ≤
      saved.ordinateCoefficient * clockQuadrance first last) ?_ ?_ face
  · intro half
    let index := Sphere.finiteIndex half
    change chordalSq (saved.faceOrdinate index first) (saved.faceOrdinate index last) ≤ _
    rewrite [saved.faceOrdinate_finite half first, saved.faceOrdinate_finite half last]
    exact (Chordal.Affine.chordalSq_affine_le_normSq _ _).trans
      ((finitePoint_quadrance_bound saved half first last).trans
        (mul_le_mul_of_nonneg_right_direct (Fraction.Order.Basic.le_max_left _ _) (clockQuadrance_nonneg _ _)))
  · intro side
    let index := Sphere.infinityIndex side
    change chordalSq (saved.faceOrdinate index first) (saved.faceOrdinate index last) ≤ _
    rewrite [saved.faceOrdinate_fan side first, saved.faceOrdinate_fan side last]
    have bound := saved.fanPoint_quadrance_bound side first.1 first.2 last.1 last.2
    rewrite [← clockQuadrance_eq_normSq first last] at bound
    exact (chordalSq_reciprocal_le _ _).trans (bound.trans
      (mul_le_mul_of_nonneg_right_direct (Fraction.Order.Basic.le_max_right _ _) (clockQuadrance_nonneg _ _)))

/-- Independently retained queries on the same original face obey its physical clock bound. -/
theorem FaceQuery.ordinate_chordal_le {saved : LinearCharts curve degree} {face : Fin 6}
    {first last : UnitParameter × UnitParameter}
    (left : saved.FaceQuery face first.1 first.2) (right : saved.FaceQuery face last.1 last.2) :
    chordalSq left.ordinate right.ordinate ≤ saved.ordinateCoefficient * clockQuadrance first last := by
  rewrite [left.ordinate_eq, right.ordinate_eq]
  exact saved.faceOrdinate_chordal_le face first last

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
