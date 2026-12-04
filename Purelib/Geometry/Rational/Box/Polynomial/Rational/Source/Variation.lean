module

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Curve
public import Purelib.Geometry.Rational.Box.Polynomial.Variation
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Plane.RationalForm
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Absolute secants for the original signed side coefficients -/

namespace Purelib.Geometry.Rational.Box

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data renaming Vector → VectorData

/-- The same affine side clock has a coordinate-distance bound computed from its actual displacement. -/
private theorem line_displacement_le (origin direction : Canonical) (first last : Rational) :
    max (Fraction.abs ((Affine.line origin direction first).re - (Affine.line origin direction last).re))
      (Fraction.abs ((Affine.line origin direction first).im - (Affine.line origin direction last).im)) ≤
    (Fraction.abs direction.re + Fraction.abs direction.im) * Fraction.abs (first - last) := by
  have real : (Affine.line origin direction first).re - (Affine.line origin direction last).re =
      direction.re * (first - last) := by
    simp only [Affine.line, Basic.add_re, Basic.mul_re, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have imaginary : (Affine.line origin direction first).im - (Affine.line origin direction last).im =
      direction.im * (first - last) := by
    simp only [Affine.line, Basic.add_im, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
    ring1
  have firstLe : Fraction.abs direction.re ≤ Fraction.abs direction.re + Fraction.abs direction.im := by
    have paid := Arithmetic.add_le_add_direct (Basic.le_refl (Fraction.abs direction.re))
      (Arithmetic.abs_nonneg_direct direction.im)
    rw [show Fraction.abs direction.re + 0 = Fraction.abs direction.re by ring1] at paid
    exact paid
  have lastLe : Fraction.abs direction.im ≤ Fraction.abs direction.re + Fraction.abs direction.im := by
    have paid := Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct direction.re)
      (Basic.le_refl (Fraction.abs direction.im))
    rw [show (0 : Rational) + Fraction.abs direction.im = Fraction.abs direction.im by ring1] at paid
    exact paid
  rw [real, imaginary, abs_mul_direct, abs_mul_direct]
  exact Basic.max_le
    (Arithmetic.mul_le_mul_of_nonneg_right_direct firstLe (Arithmetic.abs_nonneg_direct _))
    (Arithmetic.mul_le_mul_of_nonneg_right_direct lastLe (Arithmetic.abs_nonneg_direct _))

/-- Evaluate the original rational form on the directed affine chord at its actual tag. -/
@[expose] public def affineCoefficient (forms : VectorData (RationalFunction 2) 2)
    (origin finish : Canonical)
    (time : Rational) : Rational :=
  let direction := finish - origin
  let tag := Affine.line origin direction time
  RationalForm.value forms ⟨tag.re, tag.im⟩ ⟨direction.re, direction.im⟩

/-- The first chord tag contracts the same displacement at the exact starting point. -/
public theorem affineCoefficient_zero (forms : VectorData (RationalFunction 2) 2) (origin finish : Canonical) :
    affineCoefficient forms origin finish 0 =
      RationalForm.value forms ⟨origin.re, origin.im⟩ ⟨(finish - origin).re, (finish - origin).im⟩ := by
  dsimp only [affineCoefficient]
  rw [show Affine.line origin (finish - origin) 0 = origin by
    apply Basic.ext <;>
      simp only [Affine.line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1]

/-- The two coefficient slopes give the displacement-weighted rate of a directed affine chord. -/
public def affineCoefficientSlope (direction : Canonical) (horizontal vertical : Rational) : Rational :=
  (Fraction.abs direction.re * horizontal + Fraction.abs direction.im * vertical) *
    (Fraction.abs direction.re + Fraction.abs direction.im)

/-- Bound the directed affine coefficient by the original two form-component slopes.

Both endpoint witnesses belong to the same original box. The chord uses
those exact coordinates and its signed displacement in every evaluation.
-/
public def affineCoefficientLipschitz (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (origin finish : Canonical) (originInside : box.Contains origin) (finishInside : box.Contains finish)
    (horizontal : AbsoluteBounds box
      (fun tag => (forms.get 0).eval (environment (⟨tag.re, tag.im⟩ : Point Rational))))
    (vertical : AbsoluteBounds box
      (fun tag => (forms.get 1).eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))) :
    {slope : Rational // 0 ≤ slope ∧ ∀ first last : Rational, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      Fraction.abs (affineCoefficient forms origin finish first - affineCoefficient forms origin finish last) ≤
        slope * Fraction.abs (first - last)} := by
  let direction := finish - origin
  let width := Fraction.abs direction.re + Fraction.abs direction.im
  let rate := Fraction.abs direction.re * horizontal.val.slope + Fraction.abs direction.im * vertical.val.slope
  have widthNonnegative : 0 ≤ width := by
    change 0 + 0 ≤ Fraction.abs direction.re + Fraction.abs direction.im
    exact Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _)
  have rateNonnegative : 0 ≤ rate := by
    change 0 + 0 ≤ Fraction.abs direction.re * horizontal.val.slope + Fraction.abs direction.im * vertical.val.slope
    exact Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) horizontal.property.2.1)
      (Arithmetic.mul_nonneg_direct (Arithmetic.abs_nonneg_direct _) vertical.property.2.1)
  refine ⟨affineCoefficientSlope direction horizontal.val.slope vertical.val.slope,
    Arithmetic.mul_nonneg_direct rateNonnegative widthNonnegative, ?_⟩
  intro first last firstNonnegative firstLe lastNonnegative lastLe
  let firstPoint := Affine.line origin direction first
  let lastPoint := Affine.line origin direction last
  have firstInside : box.Contains firstPoint := Box.contains_line originInside finishInside ⟨firstNonnegative, firstLe⟩
  have lastInside : box.Contains lastPoint := Box.contains_line originInside finishInside ⟨lastNonnegative, lastLe⟩
  let pointTag (position : Canonical) : Point Rational := ⟨position.re, position.im⟩
  let firstRead (coordinate : Fin 2) := (forms.get coordinate).eval (environment (pointTag firstPoint))
  let lastRead (coordinate : Fin 2) := (forms.get coordinate).eval (environment (pointTag lastPoint))
  have firstRead_eq : affineCoefficient forms origin finish first =
      direction.re * firstRead 0 + direction.im * firstRead 1 := rfl
  have lastRead_eq : affineCoefficient forms origin finish last =
      direction.re * lastRead 0 + direction.im * lastRead 1 := rfl
  have distance := line_displacement_le origin direction first last
  have horizontalPaid := (horizontal.secant firstPoint lastPoint firstInside lastInside).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct distance horizontal.property.2.1)
  have verticalPaid := (vertical.secant firstPoint lastPoint firstInside lastInside).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct distance vertical.property.2.1)
  rw [firstRead_eq, lastRead_eq, show
    (direction.re * firstRead 0 + direction.im * firstRead 1) -
      (direction.re * lastRead 0 + direction.im * lastRead 1) =
      direction.re * (firstRead 0 - lastRead 0) + direction.im * (firstRead 1 - lastRead 1) by ring1]
  refine (abs_add_le_direct _ _).trans ?_
  rw [abs_mul_direct, abs_mul_direct]
  exact (Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct horizontalPaid (Arithmetic.abs_nonneg_direct _))
    (Arithmetic.mul_le_mul_of_nonneg_left_direct verticalPaid (Arithmetic.abs_nonneg_direct _))).trans_eq
      (by unfold affineCoefficientSlope; ring1)

/-- The retained affine slope uses exactly the displayed numeric rate, independent of endpoint proofs. -/
public theorem affineCoefficientLipschitz_val (box : Box) (forms : VectorData (RationalFunction 2) 2)
    (origin finish : Canonical) (originInside : box.Contains origin) (finishInside : box.Contains finish)
    (horizontal : AbsoluteBounds box
      (fun tag => (forms.get 0).eval (environment (⟨tag.re, tag.im⟩ : Point Rational))))
    (vertical : AbsoluteBounds box
      (fun tag => (forms.get 1).eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))) :
    (affineCoefficientLipschitz box forms origin finish originInside finishInside horizontal vertical).val =
      affineCoefficientSlope (finish - origin) horizontal.val.slope vertical.val.slope := by
  unfold affineCoefficientLipschitz
  rfl

/-- Bound an original directed side's coefficient by the original two pulled form component slopes.

The original two side endpoints supply the affine coefficient and the
same displacement-based rate in both orientations. -/
public def sideCoefficientLipschitz (box : Box) (forms : VectorData (RationalFunction 2) 2) (side : Fin 4)
    (horizontal : AbsoluteBounds box
      (fun tag => (forms.get 0).eval (environment (⟨tag.re, tag.im⟩ : Point Rational))))
    (vertical : AbsoluteBounds box
      (fun tag => (forms.get 1).eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))) :
    {slope : Rational // 0 ≤ slope ∧ ∀ first last : Rational, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      Fraction.abs ((sideCoefficient box forms side first).re - (sideCoefficient box forms side last).re) ≤
        slope * Fraction.abs (first - last)} := by
  let origin := Corners.sideStart box side
  let finish := Corners.sideFinish box side
  let computed := affineCoefficientLipschitz box forms origin finish
    (Corners.sideStart_inside box side) (Corners.sideFinish_inside box side) horizontal vertical
  refine ⟨computed.val, computed.property.1, ?_⟩
  intro first last firstNonnegative firstLe lastNonnegative lastLe
  rw [sideCoefficient_value, sideCoefficient_value]
  exact computed.property.2 first last firstNonnegative firstLe lastNonnegative lastLe

end Purelib.Geometry.Rational.Box
