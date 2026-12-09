module

public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ChartPath
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Tactic.Ring

/-!
# Affine paths in the original native clock rectangle

The piece interpolates the two selected contacts' own chart clocks.
Every reading uses the original face map. In a fan the varying source
side is inverted before radial scaling, including the zero radial clock.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

namespace ContactSlide

/-- Two bounded unit coordinates are at most one apart. -/
private theorem abs_unit_sub_le (first last : UnitParameter) : Fraction.abs (first.val - last.val) ≤ 1 := by
  have upper (left right : UnitParameter) : left.val - right.val ≤ 1 :=
    (sub_le_sub_direct left.property.2 right.property.1).trans_eq (by ring1)
  change max (first.val - last.val) (-(first.val - last.val)) ≤ 1
  have reversed : -(first.val - last.val) = last.val - first.val := by ring1
  exact Fraction.Order.Basic.max_le (upper first last) (reversed.trans_le (upper last first))

/-- Native interpolation on a unit coordinate is nonexpanding in its supplied time. -/
theorem interpolate_abs_sub_le (first last earlier later : UnitParameter) :
    Fraction.abs ((interpolate first last earlier).val - (interpolate first last later).val) ≤
      Fraction.abs (earlier.val - later.val) := by
  have difference : (interpolate first last earlier).val - (interpolate first last later).val =
      (earlier.val - later.val) * (last.val - first.val) := by
    change (first.val + earlier.val * (last.val - first.val)) -
      (first.val + later.val * (last.val - first.val)) = _
    ring1
  rewrite [difference, Bounds.Abs.abs_mul_direct]
  exact (mul_le_mul_of_nonneg_left_direct (abs_unit_sub_le last first) (abs_nonneg_direct _)).trans_eq
    (Fraction.Field.mul_one_direct _)

/-- The same unit interpolation bounds squared clock variation by squared time variation. -/
theorem interpolate_sub_sq_le (first last earlier later : UnitParameter) :
    ((interpolate first last earlier).val - (interpolate first last later).val) ^ 2 ≤
      (earlier.val - later.val) ^ 2 := by
  let difference := (interpolate first last earlier).val - (interpolate first last later).val
  have squared := pow_le_pow_direct (abs_nonneg_direct difference)
    (interpolate_abs_sub_le first last earlier later) 2
  rewrite [Bounds.Abs.abs_sq_direct difference, Bounds.Abs.abs_sq_direct (earlier.val - later.val)] at squared
  exact squared

end ContactSlide

namespace ChartPath.Piece

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- Prepare a whole face path between the two original directed contacts by interpolating their own clock pairs.

The face comes from the first retained occurrence. The other occurrence
has that same face by the supplied incidence equality. The unit bound is
proved for the original native clock program and every query reads that
same original face, including nonlinear reciprocal fan readings.
-/
def affine (saved : LinearCharts curve degree) (first last : Contact) (entering leaving : Bool)
    (sameFace : (Sphere.pairOccurrence last.1 leaving).1 = (Sphere.pairOccurrence first.1 entering).1) :
    Piece saved first last :=
  let face := (Sphere.pairOccurrence first.1 entering).1
  let start := pairClocks first.1 entering first.2
  let finish := pairClocks last.1 leaving last.2
  let clocks := ContactSlide.interpolateClocks start finish
  have bound : ClockBounds clocks := ⟨1, by
    refine ⟨by decide, ?_⟩
    intro earlier later
    have firstBound := ContactSlide.interpolate_abs_sub_le start.1 finish.1 earlier later
    have secondBound := ContactSlide.interpolate_abs_sub_le start.2 finish.2 earlier later
    exact ⟨firstBound.trans_eq (Fraction.Field.one_mul _).symm,
      secondBound.trans_eq (Fraction.Field.one_mul _).symm⟩⟩
  Piece.prepare saved first last face entering leaving rfl sameFace clocks bound
    (ContactSlide.interpolateClocks_zero start finish) (ContactSlide.interpolateClocks_one start finish)

/-- The affine piece retains the original incoming and outgoing occurrence signs. -/
theorem affine_signs (saved : LinearCharts curve degree) (first last : Contact) (entering leaving : Bool)
    (sameFace : (Sphere.pairOccurrence last.1 leaving).1 = (Sphere.pairOccurrence first.1 entering).1) :
    let piece := affine saved first last entering leaving sameFace
    (piece.entering, piece.leaving) = (entering, leaving) :=
  Piece.prepare_signs saved first last entering leaving _ _ _ _ _ _ _

end ChartPath.Piece

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
