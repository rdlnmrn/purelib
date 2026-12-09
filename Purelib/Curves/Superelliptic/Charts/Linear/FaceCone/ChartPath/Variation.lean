module

public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.Deformation
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidenceOrdinate.Bounds
import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath.Affine
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Physical variation of a retained native chart path

The original time bound and the unit interpolation of each deformed
clock give rational squared chordal bounds on the actual original face
queries. They hold also for the reciprocal fan at its collapsed apex.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath.Piece

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via)
open Purelib.Geometry.Projective.Chordal.Basic (chordalSq)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Contact}

/-- A rational clock distance bound squares without changing its original retained slope. -/
private theorem sq_le_of_abs_le {difference time slope : Rational}
    (bound : Fraction.abs difference ≤ slope * Fraction.abs time) :
    difference ^ 2 ≤ slope ^ 2 * time ^ 2 := by
  have squared := pow_le_pow_direct (abs_nonneg_direct difference) bound 2
  have product : (slope * Fraction.abs time) ^ 2 = slope ^ 2 * Fraction.abs time ^ 2 := by ring1
  rewrite [Bounds.Abs.abs_sq_direct difference, product, Bounds.Abs.abs_sq_direct time] at squared
  exact squared

/-- Two actual readings of the original piece obey its retained native time bound in physical chordal distance. -/
theorem reading_time_chordal_le (piece : Piece saved first last) (earlier later : UnitParameter) :
    chordalSq (piece.reading earlier).ordinate (piece.reading later).ordinate ≤
      (2 * saved.ordinateCoefficient * piece.clockBounds.val ^ 2) * (earlier.val - later.val) ^ 2 := by
  have coordinates := piece.clockBounds.property.2 earlier later
  have bounded : clockQuadrance (piece.clocks earlier) (piece.clocks later) ≤
      2 * (piece.clockBounds.val ^ 2 * (earlier.val - later.val) ^ 2) :=
    (add_le_add_direct (sq_le_of_abs_le coordinates.1) (sq_le_of_abs_le coordinates.2)).trans_eq (by ring1)
  have measured := FaceQuery.ordinate_chordal_le (first := piece.clocks earlier) (last := piece.clocks later)
    (piece.reading earlier) (piece.reading later)
  exact measured.trans ((mul_le_mul_of_nonneg_left_direct bounded saved.ordinateCoefficient_nonneg).trans_eq (by ring1))

/-- At fixed time both deformed coordinates have unit variation in scale. -/
private theorem deformedClocks_scale_le (piece : Piece saved first last) (part : Fin 3)
    (earlier later time : UnitParameter) :
    clockQuadrance (piece.deformedClocks part earlier time) (piece.deformedClocks part later time) ≤
      2 * (earlier.val - later.val) ^ 2 := by
  let model := piece.modelClocks part time
  let actual := piece.clocks (sourceTime part time)
  rewrite [piece.deformedClocks_eq part earlier time, piece.deformedClocks_eq part later time]
  exact (add_le_add_direct (ContactSlide.interpolate_sub_sq_le model.1 actual.1 earlier later)
    (ContactSlide.interpolate_sub_sq_le model.2 actual.2 earlier later)).trans_eq (by ring1)

/-- A common coordinate difference bound persists across synchronized native interpolations. -/
private theorem interpolate_abs_le (first next otherFirst otherNext scale : UnitParameter) {error : Rational}
    (fixed : Fraction.abs (first.val - otherFirst.val) ≤ error)
    (moved : Fraction.abs (next.val - otherNext.val) ≤ error) :
    Fraction.abs ((ContactSlide.interpolate first next scale).val -
      (ContactSlide.interpolate otherFirst otherNext scale).val) ≤ error := by
  let left := first.val - otherFirst.val
  let right := next.val - otherNext.val
  let weight := scale.val
  have complementNonneg := sub_nonneg_direct scale.property.2
  have difference : (ContactSlide.interpolate first next scale).val -
      (ContactSlide.interpolate otherFirst otherNext scale).val = (1 - weight) * left + weight * right := by
    change first.val + weight * (next.val - first.val) -
      (otherFirst.val + weight * (otherNext.val - otherFirst.val)) = (1 - weight) * left + weight * right
    unfold left right
    ring1
  rewrite [difference]
  calc
    _ ≤ Fraction.abs ((1 - weight) * left) + Fraction.abs (weight * right) := Bounds.Abs.abs_add_le_direct _ _
    _ = (1 - weight) * Fraction.abs left + weight * Fraction.abs right := by
      rewrite [Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_mul_direct,
        Bounds.Abs.abs_of_nonnegative complementNonneg, Bounds.Abs.abs_of_nonnegative scale.property.1]
      rfl
    _ ≤ (1 - weight) * error + weight * error := add_le_add_direct
      (mul_le_mul_of_nonneg_left_direct fixed complementNonneg)
      (mul_le_mul_of_nonneg_left_direct moved scale.property.1)
    _ = error := by ring1

/-- Restaging into one actual source interval is nonexpanding in the local time. -/
private theorem sourceTime_abs_le (part : Fin 3) (earlier later : UnitParameter) :
    Fraction.abs ((sourceTime part earlier).val - (sourceTime part later).val) ≤
      Fraction.abs (earlier.val - later.val) := by
  rewrite [sourceTime_affine part earlier, sourceTime_affine part later]
  exact ContactSlide.interpolate_abs_sub_le _ _ earlier later

/-- At fixed scale both deformed coordinates retain the original piece's time slope plus one. -/
private theorem deformedClocks_time_le (piece : Piece saved first last) (part : Fin 3)
    (scale earlier later : UnitParameter) :
    clockQuadrance (piece.deformedClocks part scale earlier) (piece.deformedClocks part scale later) ≤
      2 * ((1 + piece.clockBounds.val) ^ 2 * (earlier.val - later.val) ^ 2) := by
  let slope := piece.clockBounds.val
  let difference := earlier.val - later.val
  let error := (1 + slope) * Fraction.abs difference
  let sourceFirst := piece.clocks (sourceTime part earlier)
  let sourceLast := piece.clocks (sourceTime part later)
  let modelFirst := piece.modelClocks part earlier
  let modelLast := piece.modelClocks part later
  have nonnegative : 0 ≤ slope := piece.clockBounds.property.1
  have modelFactor : Fraction.abs difference ≤ error := by
    have one : (1 : Rational) ≤ 1 + slope :=
      (show (1 : Rational) = 1 + 0 by ring1).trans_le (add_le_add_direct (Fraction.Order.Basic.le_refl _) nonnegative)
    exact (Fraction.Field.one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right_direct one (abs_nonneg_direct difference))
  have sourceFactor : slope * Fraction.abs ((sourceTime part earlier).val - (sourceTime part later).val) ≤ error := by
    have unit : slope ≤ 1 + slope :=
      (show slope = 0 + slope by ring1).trans_le
        (add_le_add_direct (by decide : 0 ≤ (1 : Rational)) (Fraction.Order.Basic.le_refl _))
    exact (mul_le_mul_of_nonneg_left_direct (sourceTime_abs_le part earlier later) nonnegative).trans
      (mul_le_mul_of_nonneg_right_direct unit (abs_nonneg_direct difference))
  have sourceBound : Fraction.abs (sourceFirst.1.val - sourceLast.1.val) ≤ error ∧
      Fraction.abs (sourceFirst.2.val - sourceLast.2.val) ≤ error :=
    let actual := piece.clockBounds.property.2 (sourceTime part earlier) (sourceTime part later)
    ⟨actual.1.trans sourceFactor, actual.2.trans sourceFactor⟩
  have modelBound : Fraction.abs (modelFirst.1.val - modelLast.1.val) ≤ error ∧
      Fraction.abs (modelFirst.2.val - modelLast.2.val) ≤ error := by
    change Fraction.abs ((piece.modelClocks part earlier).1.val - (piece.modelClocks part later).1.val) ≤ error ∧
      Fraction.abs ((piece.modelClocks part earlier).2.val - (piece.modelClocks part later).2.val) ≤ error
    rewrite [piece.modelClocks_affine part earlier, piece.modelClocks_affine part later]
    exact ⟨(ContactSlide.interpolate_abs_sub_le _ _ earlier later).trans modelFactor,
      (ContactSlide.interpolate_abs_sub_le _ _ earlier later).trans modelFactor⟩
  rewrite [piece.deformedClocks_eq part scale earlier, piece.deformedClocks_eq part scale later]
  have upper := add_le_add_direct
    (sq_le_of_abs_le (interpolate_abs_le modelFirst.1 sourceFirst.1 modelLast.1 sourceLast.1 scale
      modelBound.1 sourceBound.1))
    (sq_le_of_abs_le (interpolate_abs_le modelFirst.2 sourceFirst.2 modelLast.2 sourceLast.2 scale
      modelBound.2 sourceBound.2))
  exact upper.trans_eq (by unfold slope difference; ring1)

/-- Two actual deformed readings obey one joint physical chordal bound on each original restriction.

The same finite face and its actual queries determine the chordal
distance. The retained clock slope controls time, and the unit domain
controls scale. The estimate includes the original reciprocal apex.
-/
theorem prepareDeformed_chordal_le (piece : Piece saved first last) (part : Fin 3)
    (oldScale newScale oldTime newTime : UnitParameter) :
    chordalSq (prepareDeformed saved piece part oldScale oldTime).ordinate
      (prepareDeformed saved piece part newScale newTime).ordinate ≤
        (4 * saved.ordinateCoefficient) * ((oldScale.val - newScale.val) ^ 2 +
          (1 + piece.clockBounds.val) ^ 2 * (oldTime.val - newTime.val) ^ 2) := by
  let first := piece.deformedClocks part oldScale oldTime
  let middle := piece.deformedClocks part newScale oldTime
  let last := piece.deformedClocks part newScale newTime
  have via : clockQuadrance first last ≤ 2 * (clockQuadrance first middle + clockQuadrance middle last) := by
    rewrite [clockQuadrance_eq_normSq first last, clockQuadrance_eq_normSq first middle,
      clockQuadrance_eq_normSq middle last]
    exact normSq_sub_le_via _ _ _
  have clocks := via.trans (mul_le_mul_of_nonneg_left_direct
    (add_le_add_direct (deformedClocks_scale_le piece part oldScale newScale oldTime)
      (deformedClocks_time_le piece part newScale oldTime newTime)) (by decide : 0 ≤ (2 : Rational)))
  have bound := FaceQuery.ordinate_chordal_le (first := first) (last := last)
    (prepareDeformed saved piece part oldScale oldTime) (prepareDeformed saved piece part newScale newTime)
  exact bound.trans ((mul_le_mul_of_nonneg_left_direct clocks saved.ordinateCoefficient_nonneg).trans_eq (by ring1))

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath.Piece
