module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Legendre.Degeneration
import Purelib.Polynomial.Quadratic.Split
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Parallelogram
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Tactic.Ring

/-! Exact product conic points over a labelled Legendre collision. -/

public section

namespace Purelib.Curves.Legendre.Degeneration.Conic

open Purelib
open Purelib.Algebra.Field
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational
open Purelib.Polynomial.Quadratic

/-- The computed half-width-one-eighth square for each original conic coordinate. -/
@[expose] def coordinateBox : Box :=
  Box.Square.Centered.Affine.centeredSquare 0 (1 / 8) (by decide +kernel)

/-- Bounds on the original four summands bound their half-sum with the same center. -/
private theorem halfSum_bounds (center parameter first last value : Fraction.Rational)
    (equation : value * 2 = (center + parameter) + (first + last))
    (parameterBounds : center - 1 / 4 ≤ parameter ∧ parameter ≤ center + 1 / 4)
    (firstBounds : -(1 / 8) ≤ first ∧ first ≤ 1 / 8)
    (lastBounds : -(1 / 8) ≤ last ∧ last ≤ 1 / 8) :
    center - 1 / 4 ≤ value ∧ value ≤ center + 1 / 4 := by
  have lower := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl center) parameterBounds.1)
    (Order.Arithmetic.add_le_add_direct firstBounds.1 lastBounds.1)
  have upper := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl center) parameterBounds.2)
    (Order.Arithmetic.add_le_add_direct firstBounds.2 lastBounds.2)
  have lowerIdentity : (center + (center - 1 / 4)) + (-(1 / 8) + -(1 / 8)) =
      (center - 1 / 4) * 2 := by
    rewrite [show (-(1 / 8) + -(1 / 8) : Fraction.Rational) = -(1 / 4) by decide +kernel]
    ring1
  have upperIdentity : (center + (center + 1 / 4)) + (1 / 8 + 1 / 8) =
      (center + 1 / 4) * 2 := by
    rewrite [show (1 / 8 + 1 / 8 : Fraction.Rational) = 1 / 4 by decide +kernel]
    ring1
  rewrite [lowerIdentity, ← equation] at lower
  rewrite [upperIdentity, ← equation] at upper
  exact ⟨Order.Arithmetic.le_of_mul_le_mul_right_direct lower (by decide +kernel),
    Order.Arithmetic.le_of_mul_le_mul_right_direct upper (by decide +kernel)⟩

set_option genInjectivity false in
/-- An exact Gaussian point on the original computed nodal conic.

The ordered coordinates retain their defining product at the same original
Legendre parameter and collision site. They need not be apart or distinct;
the singular conic and the two zero-ordinate branch points are included.
-/
structure Point (site : Fin 2) (parameter : Canonical) where
  /-- The original first conic coordinate. -/ plus : Canonical
  /-- The original second conic coordinate. -/ minus : Canonical
  /-- Their exact product is the original smoothing parameter. -/ equation : plus * minus = smoothing site parameter

constructive_injectivity Point

namespace Point

variable {site : Fin 2} {parameter : Canonical}

/-- Equality of the two original conic coordinate readings identifies their complete point owners. -/
theorem coordinates_eq {site : Fin 2} {parameter : Canonical} {first last : Point site parameter}
    (plus : first.plus = last.plus) (minus : first.minus = last.minus) : first = last := by
  cases first with
  | mk firstPlus firstMinus firstEquation =>
    cases last with
    | mk lastPlus lastMinus lastEquation =>
      change firstPlus = lastPlus at plus
      change firstMinus = lastMinus at minus
      cases plus
      cases minus
      rfl

/-- Construct the exact conic point from its nonzero first coordinate and the original smoothing value. -/
def ofPlus (site : Fin 2) (parameter plus : Canonical) (nonzero : plus ≠ 0) : Point site parameter :=
  { plus := plus
    minus := smoothing site parameter / plus
    equation := (Data.Gaussian.Basic.mul_comm _ _).trans
      (ExplicitField.div_mul_cancel _ nonzero) }

/-- The parametrized conic retains the original first coordinate. -/
theorem ofPlus_plus (site : Fin 2) (parameter plus : Canonical) (nonzero : plus ≠ 0) :
    (ofPlus site parameter plus nonzero).plus = plus := by rfl

/-- The parametrized conic uses the exact quotient of the original smoothing by that same first coordinate. -/
theorem ofPlus_minus (site : Fin 2) (parameter plus : Canonical) (nonzero : plus ≠ 0) :
    (ofPlus site parameter plus nonzero).minus = smoothing site parameter / plus := by rfl

/-- Every conic point on a regular labelled fibre has a nonzero first coordinate. -/
theorem plus_ne_zero (point : Point site parameter) (regular : parameter ≠ criticalValue site) : point.plus ≠ 0 := by
  intro zero
  have equation := point.equation.symm
  rewrite [zero, Data.Gaussian.Basic.zero_mul] at equation
  exact (smoothing_ne_zero site parameter).mpr regular equation

/-- Every conic point on a regular labelled fibre has a nonzero second coordinate. -/
theorem minus_ne_zero (point : Point site parameter) (regular : parameter ≠ criticalValue site) : point.minus ≠ 0 := by
  intro zero
  have equation := point.equation.symm
  rewrite [zero, Data.Gaussian.Basic.mul_zero] at equation
  exact (smoothing_ne_zero site parameter).mpr regular equation

/-- The original conic product determines its second coordinate from its supplied nonzero first coordinate. -/
theorem minus_eq_div (point : Point site parameter) (nonzero : point.plus ≠ 0) :
    point.minus = smoothing site parameter / point.plus := by
  apply ExplicitField.eq_of_mul_eq_mul_right nonzero
  exact ((Data.Gaussian.Basic.mul_comm _ _).trans point.equation).trans
    (ExplicitField.div_mul_cancel _ nonzero).symm

/-- Reconstructing an original conic point from its first coordinate preserves that full exact point. -/
theorem ofPlus_original (point : Point site parameter) (nonzero : point.plus ≠ 0) :
    ofPlus site parameter point.plus nonzero = point := by
  exact coordinates_eq
    (ofPlus_plus site parameter point.plus nonzero)
    ((ofPlus_minus site parameter point.plus nonzero).trans
      (point.minus_eq_div nonzero).symm)

/-- Exchange the original conic coordinates, retaining the same labelled fibre and product. -/
@[expose] def exchange (point : Point site parameter) : Point site parameter :=
  { plus := point.minus
    minus := point.plus
    equation := (Data.Gaussian.Basic.mul_comm _ _).trans point.equation }

/-- Two exchanges return the complete original exact conic point. -/
theorem exchange_exchange (point : Point site parameter) : point.exchange.exchange = point := by
  cases point
  rfl

/-- The centered base coordinate computed from the same ordered conic inputs. -/
@[expose] def abscissa (point : Point site parameter) : Canonical := Split.center point.minus point.plus

/-- A common quadrance bound on both original conic coordinates bounds their recovered centered base.

The exact half-sum identity retains both inputs. Dropping its nonnegative
half-difference term gives the same bound without choosing a square root
or comparing any sheet Owners.
-/
theorem abscissa_normSq_le (point : Point site parameter) (bound : Fraction.Rational)
    (plusBound : Norm.Basic.normSq point.plus ≤ bound)
    (minusBound : Norm.Basic.normSq point.minus ≤ bound) :
    Norm.Basic.normSq point.abscissa ≤ bound := by
  have midpoint : point.abscissa = (1 / 2 : Canonical) * (point.minus + point.plus) := by
    calc
      _ = (point.minus + point.plus) * (2 : Canonical)⁻¹ :=
        Algebra.Field.ExplicitField.div_eq_mul_inv _ _
      _ = ((1 : Canonical) * (2 : Canonical)⁻¹) * (point.minus + point.plus) := by ring1
      _ = _ := congrArg (fun value : Canonical => value * (point.minus + point.plus))
        (Algebra.Field.ExplicitField.div_eq_mul_inv (1 : Canonical) 2).symm
  have nonnegative := Fraction.Order.Arithmetic.add_le_add_direct
    (Fraction.Order.Basic.le_refl
      (Norm.Basic.normSq ((1 / 2 : Canonical) * (point.minus + point.plus))))
    (Norm.Basic.normSq_nonneg ((1 / 2 : Canonical) * (point.minus - point.plus)))
  have first := (show Norm.Basic.normSq ((1 / 2 : Canonical) * (point.minus + point.plus)) =
      Norm.Basic.normSq ((1 / 2 : Canonical) * (point.minus + point.plus)) + 0 by ring1).trans_le
    (nonnegative.trans_eq (Norm.Parallelogram.half_sum_difference point.minus point.plus))
  have last := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Fraction.Order.Arithmetic.add_le_add_direct minusBound plusBound)
    (by decide +kernel : (0 : Fraction.Rational) ≤ 1 / 2)
  have final : (1 / 2 : Fraction.Rational) * (bound + bound) = bound := by
    calc
      _ = ((1 / 2 : Fraction.Rational) * 2) * bound := by ring1
      _ = 1 * bound := congrArg (fun value : Fraction.Rational => value * bound)
        (by decide +kernel : (1 / 2 : Fraction.Rational) * 2 = 1)
      _ = bound := Fraction.Field.one_mul _
  exact (congrArg Norm.Basic.normSq midpoint).trans_le
    (first.trans (last.trans_eq final))

/-- The normalized ordinate computed from the same ordered conic inputs. -/
@[expose] def ordinate (point : Point site parameter) : Canonical := Split.halfGap point.minus point.plus

/-- The original cubic base coordinate recovered using the same collision midpoint. -/
@[expose] def base (point : Point site parameter) : Canonical := center site parameter + point.abscissa

/-- Exchanging the conic coordinates preserves the original cubic base coordinate exactly. -/
theorem exchange_base (point : Point site parameter) : point.exchange.base = point.base := by
  unfold base abscissa Split.center exchange
  rewrite [Data.Gaussian.Basic.add_comm point.plus point.minus]
  rfl

/-- Exchanging the conic coordinates reverses the exact normalized cubic ordinate. -/
theorem exchange_ordinate (point : Point site parameter) : point.exchange.ordinate = -point.ordinate := by
  apply ExplicitField.eq_of_mul_eq_mul_right Data.Gaussian.Basic.two_ne_zero
  have original : point.ordinate * 2 = point.plus - point.minus :=
    Split.halfGap_mul_two _ _ Data.Gaussian.Basic.two_ne_zero
  calc
    point.exchange.ordinate * 2 = point.minus - point.plus :=
      Split.halfGap_mul_two _ _ Data.Gaussian.Basic.two_ne_zero
    _ = -(point.plus - point.minus) := by ring1
    _ = -point.ordinate * 2 := by
      rewrite [← original]
      ring1

/-- Twice the recovered base is the sum of the original root and conic coordinate pairs. -/
theorem base_mul_two (point : Point site parameter) :
    point.base * 2 = (criticalValue site + parameter) + (point.minus + point.plus) := by
  unfold base center abscissa Split.center
  calc
    _ = (criticalValue site + parameter) / 2 * 2 + (point.minus + point.plus) / 2 * 2 := by ring1
    _ = _ := by
      rewrite [ExplicitField.div_mul_cancel _ Data.Gaussian.Basic.two_ne_zero,
        ExplicitField.div_mul_cancel _ Data.Gaussian.Basic.two_ne_zero]
      rfl

/-- Bounded original conic coordinates recover a base in the smaller original parameter square.

The bounds use both coordinates over the whole displayed square. The computed
half-sum leaves a quarter-width margin before the remaining-factor boundary;
no root search or supplied cofactor-clearance certificate is needed.
-/
theorem base_parameter_inside (point : Point site parameter)
    (parameterInside : (parameterBox site).Contains parameter)
    (plusInside : coordinateBox.Contains point.plus) (minusInside : coordinateBox.Contains point.minus) :
    (parameterBox site).Contains point.base := by
  change (criticalValue site).re - 1 / 4 ≤ parameter.re ∧ parameter.re ≤ (criticalValue site).re + 1 / 4 ∧
    (criticalValue site).im - 1 / 4 ≤ parameter.im ∧ parameter.im ≤ (criticalValue site).im + 1 / 4 at parameterInside
  change (0 : Fraction.Rational) - 1 / 8 ≤ point.plus.re ∧ point.plus.re ≤ 0 + 1 / 8 ∧
    (0 : Fraction.Rational) - 1 / 8 ≤ point.plus.im ∧ point.plus.im ≤ 0 + 1 / 8 at plusInside
  change (0 : Fraction.Rational) - 1 / 8 ≤ point.minus.re ∧ point.minus.re ≤ 0 + 1 / 8 ∧
    (0 : Fraction.Rational) - 1 / 8 ≤ point.minus.im ∧ point.minus.im ≤ 0 + 1 / 8 at minusInside
  have zeroSub : (0 : Fraction.Rational) - 1 / 8 = -(1 / 8) := by ring1
  rewrite [zeroSub, Fraction.Field.zero_add] at plusInside minusInside
  have twoReal : (2 : Canonical).re = 2 := by decide +kernel
  have twoImaginary : (2 : Canonical).im = 0 := by decide +kernel
  have real := congrArg (fun value : Canonical => value.re) point.base_mul_two
  rewrite [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.add_re, Data.Gaussian.Basic.add_re,
    Data.Gaussian.Basic.add_re, twoReal, twoImaginary, Fraction.Field.mul_zero_direct] at real
  have realEquation : point.base.re * 2 =
      ((criticalValue site).re + parameter.re) + (point.minus.re + point.plus.re) := by
    calc
      point.base.re * 2 = point.base.re * 2 - 0 := by ring1
      _ = _ := real
  have imaginary := congrArg (fun value : Canonical => value.im) point.base_mul_two
  rewrite [Data.Gaussian.Basic.mul_im, Data.Gaussian.Basic.add_im, Data.Gaussian.Basic.add_im,
    Data.Gaussian.Basic.add_im, twoReal, twoImaginary, Fraction.Field.mul_zero_direct,
    Fraction.Field.zero_add] at imaginary
  have realBounds := halfSum_bounds (criticalValue site).re parameter.re point.minus.re point.plus.re point.base.re
    realEquation ⟨parameterInside.1, parameterInside.2.1⟩ ⟨minusInside.1, minusInside.2.1⟩
    ⟨plusInside.1, plusInside.2.1⟩
  have imaginaryBounds := halfSum_bounds (criticalValue site).im parameter.im point.minus.im point.plus.im point.base.im
    imaginary ⟨parameterInside.2.2.1, parameterInside.2.2.2⟩ ⟨minusInside.2.2.1, minusInside.2.2.2⟩
    ⟨plusInside.2.2.1, plusInside.2.2.2⟩
  exact ⟨realBounds.1, realBounds.2, imaginaryBounds.1, imaginaryBounds.2⟩

/-- Bounded conic inputs internally admit their original cubic base to the signed cofactor patch. -/
theorem base_inside (point : Point site parameter) (parameterInside : (parameterBox site).Contains parameter)
    (plusInside : coordinateBox.Contains point.plus) (minusInside : coordinateBox.Contains point.minus) :
    (spatialBox site).Contains point.base := by
  have strict := moving_strictContains site (point.base_parameter_inside parameterInside plusInside minusInside)
  exact ⟨strict.1.le, strict.2.1.le, strict.2.2.1.le, strict.2.2.2.le⟩

/-- The recovered cubic point has the same original centered base coordinate. -/
theorem coordinate_base (point : Point site parameter) : coordinate site parameter point.base = point.abscissa := by
  unfold coordinate base
  ring1

/-- The computed centered base and ordinate recover the original first conic input exactly. -/
theorem plus_eq (point : Point site parameter) : point.abscissa + point.ordinate = point.plus :=
  Split.center_add_halfGap _ _ Data.Gaussian.Basic.two_ne_zero

/-- The computed centered base and ordinate recover the original second conic input exactly. -/
theorem minus_eq (point : Point site parameter) : point.abscissa - point.ordinate = point.minus :=
  Split.center_sub_halfGap _ _ Data.Gaussian.Basic.two_ne_zero

/-- The recovered normalized ordinate satisfies the original quadratic nodal equation. -/
theorem quadratic (point : Point site parameter) :
    point.ordinate ^ 2 = point.abscissa ^ 2 - smoothing site parameter := by
  have product : (point.abscissa + point.ordinate) * (point.abscissa - point.ordinate) =
      smoothing site parameter := by
    rewrite [point.plus_eq, point.minus_eq]
    exact point.equation
  calc
    point.ordinate ^ 2 = point.abscissa ^ 2 -
        (point.abscissa + point.ordinate) * (point.abscissa - point.ordinate) := by ring1
    _ = point.abscissa ^ 2 - smoothing site parameter :=
      congrArg (fun value => point.abscissa ^ 2 - value) product

/-- The original cubic value is the same signed cofactor times the exact conic ordinate squared. -/
theorem cubic (point : Point site parameter) :
    (unitPolynomial site).eval point.base * point.ordinate ^ 2 = (Paths.polynomial parameter).eval point.base := by
  rewrite [polynomial_centered, point.coordinate_base, ← point.quadratic]
  exact Data.Gaussian.Basic.mul_comm _ _

/-- A displayed cofactor reading has exactly the scaled original cubic square residual. -/
theorem product_residual (point : Point site parameter) (root : Canonical) :
    Norm.Basic.normSq ((root * point.ordinate) * (root * point.ordinate) -
        (Paths.polynomial parameter).eval point.base) =
      Norm.Basic.normSq (root * root - (unitPolynomial site).eval point.base) *
        Norm.Basic.normSq point.ordinate ^ 2 := by
  have identity : (root * point.ordinate) * (root * point.ordinate) -
      (Paths.polynomial parameter).eval point.base =
      (root * root - (unitPolynomial site).eval point.base) * (point.ordinate * point.ordinate) := by
    rewrite [← point.cubic, pow_two]
    ring1
  rewrite [identity, Norm.Basic.normSq_mul, Norm.Basic.normSq_mul, pow_two]
  rfl

end Point

end Purelib.Curves.Legendre.Degeneration.Conic

end
