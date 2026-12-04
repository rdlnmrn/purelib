module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber.Linearization
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # First-order bounds for original rational quotients on a polynomial fiber box -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FiberRanges

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Contract the original displayed quotient's partials with a supplied physical increment. -/
@[expose] public def quotientDifferential (input : RationalFunction 2) (tag : Canonical)
    (dx dy : Rational) : Rational :=
  let point : Point Rational := ⟨tag.re, tag.im⟩
  dx * (input.derivative 0).eval point.environment + dy * (input.derivative 1).eval point.environment

/-- The two original coordinate secant widths bound the same polynomial's first-order defect. -/
@[expose] public def affineFee (model : Sparse Rational 2) (box : Box) (first last : Canonical) : Rational :=
  Fraction.abs (last.re - first.re) * (ofBox model box .x).secants.width +
    Fraction.abs (last.im - first.im) * (ofBox model box .y).secants.width

/-- Pay the original numerator and denominator remainders and the change of the literal denominator.

Both secant width banks are computed on the supplied physical box. The
exact denominator change multiplies the actual first-order increment,
and the same original terminal denominator sets the final divisor.
-/
public def quotientAffineFee (input : RationalFunction 2) (box : Box) (first last : Canonical) : Rational :=
  let origin : Point Rational := ⟨first.re, first.im⟩
  let finish : Point Rational := ⟨last.re, last.im⟩
  let a := input.denominator.eval origin.environment
  let b := input.denominator.eval finish.environment
  let linear := quotientDifferential input first (last.re - first.re) (last.im - first.im)
  (affineFee input.numerator box first last +
    Fraction.abs (input.eval origin.environment) * affineFee input.denominator box first last +
    Fraction.abs (a - b) * Fraction.abs linear) / Fraction.abs b

/-- The one-coordinate quotient rule multiplied by its same original denominator. -/
private theorem quotientRule_affine (n d nd dd : Rational) (defined : d ≠ 0) :
    ((nd * d - n * dd) / (d * d)) * d = nd - (n / d) * dd := by
  apply Fraction.Field.mul_right_cancel_of_ne defined
  calc
    _ = ((nd * d - n * dd) / (d * d)) * (d * d) := by ring1
    _ = nd * d - n * dd :=
      Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.mul_ne_zero_direct defined defined)
    _ = nd * d - ((n / d) * d) * dd := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ defined]
    _ = _ := by ring1

/-- The original denominator transports the contracted derivative into its two polynomial partial increments. -/
private theorem quotientDifferential_mul_denominator (input : RationalFunction 2)
    (tag : Canonical) (dx dy : Rational)
    (defined : input.Defined (⟨tag.re, tag.im⟩ : Point Rational).environment) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    quotientDifferential input tag dx dy * input.denominator.eval point.environment =
      (dx * clipDerivative input.numerator .x tag + dy * clipDerivative input.numerator .y tag) -
        input.eval point.environment *
          (dx * clipDerivative input.denominator .x tag + dy * clipDerivative input.denominator .y tag) := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let den := input.denominator.eval point.environment
  let num := input.numerator.eval point.environment
  have nonzero : den ≠ 0 := defined
  have partialRead (axis : Fin 2) : (input.derivative axis).eval point.environment * den =
      (input.numerator.derivative axis).eval point.environment -
        input.eval point.environment * (input.denominator.derivative axis).eval point.environment := by
    rw [RationalFunction.eval_derivative]
    exact quotientRule_affine num den _ _ nonzero
  dsimp only [quotientDifferential]
  rw [show _ * den = dx * ((input.derivative 0).eval point.environment * den) +
      dy * ((input.derivative 1).eval point.environment * den) by ring1,
    partialRead 0, partialRead 1]
  dsimp only [clipDerivative, axisIndex]
  simp only [-eq_self, -iff_self, Sparse.coordinateDerivative_plane]
  change _ =
    (dx * (input.numerator.derivative 0).eval point.environment +
      dy * (input.numerator.derivative 1).eval point.environment) -
    input.eval point.environment * (dx * (input.denominator.derivative 0).eval point.environment +
      dy * (input.denominator.derivative 1).eval point.environment)
  ring1

/-- The rational remainder uses the two original polynomial remainders and exact denominator motion. -/
private theorem quotientRemainder_law (n0 n1 d0 d1 v0 v1 linear numStep denStep : Rational)
    (first : n0 = v0 * d0) (last : n1 = v1 * d1) (defined : d1 ≠ 0)
    (step : linear * d0 = numStep - v0 * denStep) :
    v1 - v0 - linear =
      ((n1 - n0 - numStep) - v0 * (d1 - d0 - denStep) + (d0 - d1) * linear) / d1 := by
  apply Fraction.Field.mul_right_cancel_of_ne defined
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ defined, first, last]
  calc
    _ = v1 * d1 - v0 * d0 - (linear * d0) - v0 * (d1 - d0) + (d0 - d1) * linear := by ring1
    _ = _ := by rw [step]; ring1

/-- Actual original rational quotient increments pay the finite first-order allowance on their physical box.

Only endpoint evaluation and the actual original polynomial secant banks
are used. The statement retains both original quotient denominator
witnesses and does not assume a continuous completion of either function.
-/
public theorem quotientAffineResidual_le (input : RationalFunction 2) (box : Box) {first last : Canonical}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (firstDefined : input.Defined (⟨first.re, first.im⟩ : Point Rational).environment)
    (lastDefined : input.Defined (⟨last.re, last.im⟩ : Point Rational).environment) :
    let origin : Point Rational := ⟨first.re, first.im⟩
    let finish : Point Rational := ⟨last.re, last.im⟩
    Fraction.abs (input.eval finish.environment - input.eval origin.environment -
      quotientDifferential input first (last.re - first.re) (last.im - first.im)) ≤
        quotientAffineFee input box first last := by
  let origin : Point Rational := ⟨first.re, first.im⟩
  let finish : Point Rational := ⟨last.re, last.im⟩
  let x := last.re - first.re
  let y := last.im - first.im
  let n0 := input.numerator.eval origin.environment
  let n1 := input.numerator.eval finish.environment
  let d0 := input.denominator.eval origin.environment
  let d1 := input.denominator.eval finish.environment
  let v0 := input.eval origin.environment
  let v1 := input.eval finish.environment
  let linear := quotientDifferential input first x y
  let nStep := x * clipDerivative input.numerator .x first + y * clipDerivative input.numerator .y first
  let dStep := x * clipDerivative input.denominator .x first + y * clipDerivative input.denominator .y first
  let numeratorDefect := n1 - n0 - nStep
  let denominatorDefect := d1 - d0 - dStep
  let residual := numeratorDefect - v0 * denominatorDefect + (d0 - d1) * linear
  have nFirst : n0 = v0 * d0 := input.numerator_eval origin.environment firstDefined
  have nLast : n1 = v1 * d1 := input.numerator_eval finish.environment lastDefined
  have nonzero : d1 ≠ 0 := lastDefined
  have formula : v1 - v0 - linear = residual / d1 :=
    quotientRemainder_law n0 n1 d0 d1 v0 v1 linear nStep dStep nFirst nLast nonzero
      (quotientDifferential_mul_denominator input first x y firstDefined)
  have nBound : Fraction.abs numeratorDefect ≤ affineFee input.numerator box first last :=
    affineResidual_le input.numerator box firstInside lastInside
  have dBound : Fraction.abs denominatorDefect ≤ affineFee input.denominator box first last :=
    affineResidual_le input.denominator box firstInside lastInside
  change Fraction.abs (v1 - v0 - linear) ≤
    (affineFee input.numerator box first last + Fraction.abs v0 * affineFee input.denominator box first last +
      Fraction.abs (d0 - d1) * Fraction.abs linear) / Fraction.abs d1
  rw [formula]
  apply (Field.le_div_iff_pos (abs_pos_direct nonzero)).mpr
  rw [← abs_mul_direct, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  unfold residual
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct (d0 - d1) linear]
  apply Arithmetic.add_le_add_right_direct
  have inner := abs_add_le_direct numeratorDefect (-(v0 * denominatorDefect))
  rw [abs_neg_direct, abs_mul_direct] at inner
  exact inner.trans (Arithmetic.add_le_add_direct nBound
    (Arithmetic.mul_le_mul_of_nonneg_left_direct dBound (Arithmetic.abs_nonneg_direct _)))

/-- A common-width coefficient for the original normalized quotient's affine error.

The two polynomial secant coefficients use the common physical radius.
The original function value, derivative and terminal denominator remain
at their actual sampled input points.
-/
public def quotientAffineWidthCoefficient (input : RationalFunction 2) (radius : Rational)
    (first last : Canonical) : Rational :=
  let origin : Point Rational := ⟨first.re, first.im⟩
  let finish : Point Rational := ⟨last.re, last.im⟩
  let secant (table : Sparse Rational 2) :=
    table.secantWidthCoefficient radius 0 + table.secantWidthCoefficient radius 1
  let derivative := Fraction.abs ((input.derivative 0).eval origin.environment) +
    Fraction.abs ((input.derivative 1).eval origin.environment)
  (secant input.numerator + Fraction.abs (input.eval origin.environment) * secant input.denominator +
    input.denominator.widthCoefficient radius * derivative) /
      Fraction.abs (input.denominator.eval finish.environment)

/-- The literal polynomial affine fee has two factors of the original input width. -/
public theorem affineFee_le_width (model : Sparse Rational 2) (box : Box) {first last : Canonical}
    (radius width : Rational) (widthNonneg : 0 ≤ width)
    (magnitudes : ∀ axis, (clipCoordinates box axis).magnitude ≤ radius)
    (widths : ∀ axis, (clipCoordinates box axis).width ≤ width)
    (horizontal : Fraction.abs (last.re - first.re) ≤ width)
    (vertical : Fraction.abs (last.im - first.im) ≤ width) :
    affineFee model box first last ≤
      (model.secantWidthCoefficient radius 0 + model.secantWidthCoefficient radius 1) * width ^ 2 := by
  let x := (ofBox model box .x).secants
  let y := (ofBox model box .y).secants
  have xPaid : x.width ≤ model.secantWidthCoefficient radius 0 * width := by
    change (ofBox model box .x).secants.width ≤ _
    rw [(ofBox model box .x).secants_eq]
    exact model.encloseSecant_width_le (clipCoordinates box) 0 magnitudes widths
  have yPaid : y.width ≤ model.secantWidthCoefficient radius 1 * width := by
    change (ofBox model box .y).secants.width ≤ _
    rw [(ofBox model box .y).secants_eq]
    exact model.encloseSecant_width_le (clipCoordinates box) 1 magnitudes widths
  exact (Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_direct horizontal xPaid x.width_nonneg widthNonneg)
    (Arithmetic.mul_le_mul_direct vertical yPaid y.width_nonneg widthNonneg)).trans_eq (by ring1)

/-- The actual quotient allowance is quadratic in the original box's common coordinate width. -/
public theorem quotientAffineFee_le_width (input : RationalFunction 2) (box : Box) {first last : Canonical}
    (radius width : Rational) (widthNonneg : 0 ≤ width)
    (magnitudes : ∀ axis, (clipCoordinates box axis).magnitude ≤ radius)
    (widths : ∀ axis, (clipCoordinates box axis).width ≤ width)
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (lastDefined : input.Defined (⟨last.re, last.im⟩ : Point Rational).environment) :
    quotientAffineFee input box first last ≤ quotientAffineWidthCoefficient input radius first last * width ^ 2 := by
  let origin : Point Rational := ⟨first.re, first.im⟩
  let finish : Point Rational := ⟨last.re, last.im⟩
  let value := input.eval origin.environment
  let firstDen := input.denominator.eval origin.environment
  let lastDen := input.denominator.eval finish.environment
  let secant (table : Sparse Rational 2) :=
    table.secantWidthCoefficient radius 0 + table.secantWidthCoefficient radius 1
  let rx := (input.derivative 0).eval origin.environment
  let ry := (input.derivative 1).eval origin.environment
  let linear := quotientDifferential input first (last.re - first.re) (last.im - first.im)
  have x : Fraction.abs (last.re - first.re) ≤ width :=
    (Interval.Bounds.abs_sub_le_width (clipCoordinates_mem lastInside 0)
      (clipCoordinates_mem firstInside 0)).trans (widths 0)
  have y : Fraction.abs (last.im - first.im) ≤ width :=
    (Interval.Bounds.abs_sub_le_width (clipCoordinates_mem lastInside 1)
      (clipCoordinates_mem firstInside 1)).trans (widths 1)
  have firstFee := affineFee_le_width input.numerator box radius width widthNonneg magnitudes widths x y
  have lastFee := affineFee_le_width input.denominator box radius width widthNonneg magnitudes widths x y
  have denominator : Fraction.abs (firstDen - lastDen) ≤ input.denominator.widthCoefficient radius * width := by
    have fit := Interval.Bounds.abs_sub_le_width
      (input.denominator.eval_mem_enclose (clipCoordinates box) origin.environment (clipCoordinates_mem firstInside))
      (input.denominator.eval_mem_enclose (clipCoordinates box) finish.environment (clipCoordinates_mem lastInside))
    exact fit.trans (input.denominator.enclose_width_le _ magnitudes widths)
  have derivative : Fraction.abs linear ≤ width * (Fraction.abs rx + Fraction.abs ry) := by
    change Fraction.abs ((last.re - first.re) * rx + (last.im - first.im) * ry) ≤ _
    apply (abs_add_le_direct _ _).trans
    rw [abs_mul_direct, abs_mul_direct]
    exact (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct x (Arithmetic.abs_nonneg_direct rx))
      (Arithmetic.mul_le_mul_of_nonneg_right_direct y (Arithmetic.abs_nonneg_direct ry))).trans_eq (by ring1)
  have other : Fraction.abs (firstDen - lastDen) * Fraction.abs linear ≤
      (input.denominator.widthCoefficient radius * width) * (width * (Fraction.abs rx + Fraction.abs ry)) :=
    Arithmetic.mul_le_mul_direct denominator derivative (Arithmetic.abs_nonneg_direct _)
      ((Arithmetic.abs_nonneg_direct _).trans denominator)
  have nonzero : lastDen ≠ 0 := lastDefined
  have positive := abs_pos_direct nonzero
  change (affineFee input.numerator box first last + Fraction.abs value * affineFee input.denominator box first last +
      Fraction.abs (firstDen - lastDen) * Fraction.abs linear) / Fraction.abs lastDen ≤ _
  rw [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ ≤ (secant input.numerator * width ^ 2 + Fraction.abs value * (secant input.denominator * width ^ 2) +
        (input.denominator.widthCoefficient radius * width) * (width * (Fraction.abs rx + Fraction.abs ry))) *
          (Fraction.abs lastDen)⁻¹ :=
      Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct firstFee
          (Arithmetic.mul_le_mul_of_nonneg_left_direct lastFee (Arithmetic.abs_nonneg_direct value))) other)
        (Field.inv_pos_direct positive).le
    _ = _ := by
      dsimp only [quotientAffineWidthCoefficient, secant, value, rx, ry, origin, finish, lastDen]
      rw [Fraction.Field.div_eq_mul_inv_direct]
      ring1

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FiberRanges
