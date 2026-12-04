module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
public import Purelib.RationalFunctions.Ascending.Rational.Substitution
import Purelib.Polynomial.Ascending.Rational.GaussianEvaluation
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-!
# Fractional circle parameter changes

The relative stereographic parameter and its inverse are original rational
polynomial expressions. Their actual quotient-rule derivatives preserve the
same original circle turning kernel on the proved denominator domain.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Ascending.Rational
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

/-- The original rational expression for the circle parameter relative to its supplied anchor parameter. -/
@[expose] def relative (anchor : Rational) : RationalPolynomial := ⟨⟨[-anchor, 1]⟩, ⟨[1, anchor]⟩⟩

/-- The original rational expression restoring the global circle parameter from its relative parameter. -/
@[expose] def restore (anchor : Rational) : RationalPolynomial := ⟨⟨[anchor, 1]⟩, ⟨[1, -anchor]⟩⟩

/-- The actual linear table reads its original rational intercept and slope. -/
private theorem linear_eval (intercept slope time : Rational) :
    GaussianEvaluation.eval (Basic.linear intercept slope) (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (intercept + slope * time) := by
  change GaussianEvaluation.eval (Basic.linear intercept slope) (ComplexLog.scalar time) = _
  rw [GaussianEvaluation.eval_scalar]
  apply Gaussian.Basic.ext
  · change intercept + time * (slope + time * 0) = intercept + slope * time
    ring1
  · rfl

/-- The stored restoring numerator reads the original anchor plus the original relative parameter. -/
theorem restore_numerator (anchor time : Rational) :
    GaussianEvaluation.eval (restore anchor).numerator (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (anchor + time) := by
  change GaussianEvaluation.eval (Basic.linear anchor 1) _ = _
  rw [linear_eval, Rat.Fraction.Field.one_mul]

/-- The stored restoring denominator reads one minus the original anchor times its relative parameter. -/
theorem restore_denominator (anchor time : Rational) :
    GaussianEvaluation.eval (restore anchor).denominator (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (1 - anchor * time) := by
  change GaussianEvaluation.eval (Basic.linear 1 (-anchor)) _ = _
  rw [linear_eval]
  apply congrArg coordinate
  ring1

/-- The actual restoring expression is defined at the same original parameter under its explicit denominator guard. -/
theorem restore_defined (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  dsimp only [RationalPolynomial.Defined]
  rw [restore_denominator]
  intro zero
  exact nonzero (congrArg Gaussian.Basic.re zero)

/-- The original restoring expression evaluates to its actual fractional parameter change. -/
theorem restore_eval (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (restore anchor).eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate ((anchor + time) / (1 - anchor * time)) := by
  dsimp only [RationalPolynomial.eval]
  rw [restore_numerator, restore_denominator]
  exact (coordinate_div _ _ nonzero).symm

/-- The stored relative numerator reads the actual parameter minus its original anchor. -/
theorem relative_numerator (anchor time : Rational) :
    GaussianEvaluation.eval (relative anchor).numerator (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (time - anchor) := by
  change GaussianEvaluation.eval (Basic.linear (-anchor) 1) _ = _
  rw [linear_eval]
  apply congrArg coordinate
  ring1

/-- The stored relative denominator reads one plus the original anchor times its actual parameter. -/
theorem relative_denominator (anchor time : Rational) :
    GaussianEvaluation.eval (relative anchor).denominator (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate (1 + anchor * time) :=
  linear_eval 1 anchor time

/-- The original relative expression is defined under its same actual denominator guard. -/
theorem relative_defined (anchor time : Rational) (nonzero : 1 + anchor * time ≠ 0) :
    (relative anchor).Defined (Gaussian.Cast.Path.ofCoordinate time) := by
  dsimp only [RationalPolynomial.Defined]
  rw [relative_denominator]
  intro zero
  exact nonzero (congrArg Gaussian.Basic.re zero)

/-- The original relative expression evaluates to its actual fractional change of parameter. -/
theorem relative_eval (anchor time : Rational) (nonzero : 1 + anchor * time ≠ 0) :
    (relative anchor).eval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate ((time - anchor) / (1 + anchor * time)) := by
  dsimp only [RationalPolynomial.eval]
  rw [relative_numerator, relative_denominator]
  exact (coordinate_div _ _ nonzero).symm

/-- The restored parameter retains the actual relative-expression denominator domain. -/
theorem relative_restore_denominator (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    1 + anchor * ((anchor + time) / (1 - anchor * time)) ≠ 0 := by
  have cancel := Rat.Fraction.Field.div_mul_cancel_of_ne (anchor + time) (1 - anchor * time) nonzero
  have identity : (1 + anchor * ((anchor + time) / (1 - anchor * time))) * (1 - anchor * time) =
      1 + anchor ^ 2 := by
    calc
      _ = (1 - anchor * time) + anchor * (((anchor + time) / (1 - anchor * time)) *
          (1 - anchor * time)) := by ring1
      _ = (1 - anchor * time) + anchor * (anchor + time) := by rw [cancel]
      _ = _ := by ring1
  intro zero
  rw [zero, Rat.Fraction.Field.zero_mul_direct] at identity
  exact kernel_scalar_denominator_nonzero anchor identity.symm

/-- Restoring and then reading the original relative parameter recovers the same source parameter. -/
private theorem relative_restore_scalar (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (((anchor + time) / (1 - anchor * time)) - anchor) /
      (1 + anchor * ((anchor + time) / (1 - anchor * time))) = time := by
  let mapped := (anchor + time) / (1 - anchor * time)
  let denominator := 1 - anchor * time
  have cancel : mapped * denominator = anchor + time := Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  apply Rat.Fraction.Field.mul_right_cancel_of_ne (relative_restore_denominator anchor time nonzero)
  rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (relative_restore_denominator anchor time nonzero)]
  apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
  change (mapped - anchor) * denominator = (time * (1 + anchor * mapped)) * denominator
  calc
    _ = mapped * denominator - anchor * denominator := by ring1
    _ = (anchor + time) - anchor * denominator := by rw [cancel]
    _ = time * denominator + time * anchor * (anchor + time) := by dsimp only [denominator]; ring1
    _ = time * denominator + time * anchor * (mapped * denominator) := by rw [cancel]
    _ = _ := by ring1

/-- The actual composed original rational expressions recover the same retained source parameter. -/
theorem relative_restore (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (RationalPolynomial.compose (relative anchor) (restore anchor)).eval (Gaussian.Cast.Path.ofCoordinate time) =
      Gaussian.Cast.Path.ofCoordinate time := by
  have mapped := restore_eval anchor time nonzero
  have mappedDefined : (relative anchor).Defined ((restore anchor).eval (Gaussian.Cast.Path.ofCoordinate time)) := by
    rw [mapped]
    exact relative_defined _ _ (relative_restore_denominator anchor time nonzero)
  rw [RationalPolynomial.compose_eval _ _ _ (restore_defined anchor time nonzero) mappedDefined, mapped]
  change (relative anchor).eval
    (Gaussian.Cast.Path.ofCoordinate ((anchor + time) / (1 - anchor * time))) = Gaussian.Cast.Path.ofCoordinate time
  rw [relative_eval _ _ (relative_restore_denominator anchor time nonzero), relative_restore_scalar anchor time nonzero]
  rfl

/-- A unit-interval anchor and a relative parameter at most one third give a strictly positive restoring denominator.

The original denominator is bounded below by two thirds. This is a
whole-interval domain proof for each guarded source arc. -/
theorem restore_denominator_pos {anchor time : Rational} (anchorLower : 0 ≤ anchor) (anchorUpper : anchor ≤ 1)
    (timeUpper : time ≤ 1 / 3) : 0 < 1 - anchor * time := by
  have product : anchor * time ≤ (1 / 3 : Rational) := by
    calc
      _ ≤ anchor * (1 / 3 : Rational) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct timeUpper anchorLower
      _ ≤ 1 * (1 / 3 : Rational) :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct anchorUpper (by decide)
      _ = _ := Rat.Fraction.Field.one_mul _
  have lower := Arithmetic.sub_le_sub_left_direct product (1 : Rational)
  exact (show (0 : Rational) < 1 - 1 / 3 by decide).trans_le lower

/-- Two actual restoring parameters have the exact positive-denominator difference formula. -/
theorem restore_difference (anchor first second : Rational)
    (firstNonzero : 1 - anchor * first ≠ 0) (secondNonzero : 1 - anchor * second ≠ 0) :
    (anchor + second) / (1 - anchor * second) - (anchor + first) / (1 - anchor * first) =
      (1 + anchor ^ 2) * (second - first) / ((1 - anchor * second) * (1 - anchor * first)) := by
  let left := (anchor + first) / (1 - anchor * first)
  let right := (anchor + second) / (1 - anchor * second)
  have leftCancel : left * (1 - anchor * first) = anchor + first :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ firstNonzero
  have rightCancel : right * (1 - anchor * second) = anchor + second :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ secondNonzero
  apply Rat.Fraction.Field.mul_right_cancel_of_ne
    (Rat.Fraction.Field.mul_ne_zero_direct secondNonzero firstNonzero)
  rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _
    (Rat.Fraction.Field.mul_ne_zero_direct secondNonzero firstNonzero)]
  change (right - left) * ((1 - anchor * second) * (1 - anchor * first)) = _
  calc
    _ = (right * (1 - anchor * second)) * (1 - anchor * first) -
        (left * (1 - anchor * first)) * (1 - anchor * second) := by ring1
    _ = (anchor + second) * (1 - anchor * first) -
        (anchor + first) * (1 - anchor * second) := by rw [leftCancel, rightCancel]
    _ = _ := by ring1

/-- Increasing the source parameter increases the restoring map on its actual positive-denominator domain. -/
theorem restore_mono {anchor first second : Rational} (order : first ≤ second)
    (firstPositive : 0 < 1 - anchor * first) (secondPositive : 0 < 1 - anchor * second) :
    (anchor + first) / (1 - anchor * first) ≤ (anchor + second) / (1 - anchor * second) := by
  apply Arithmetic.le_of_sub_nonneg_direct
  rw [restore_difference anchor first second firstPositive.ne' secondPositive.ne']
  exact Rat.Fraction.Order.Field.div_nonneg_direct
    (Arithmetic.mul_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
        (Arithmetic.sq_nonneg_direct anchor)).le
      (Arithmetic.sub_nonneg_direct order))
    (Arithmetic.mul_nonneg_direct secondPositive.le firstPositive.le)

/-- Nonnegative original anchor and target parameters keep the actual relative denominator strictly positive. -/
theorem relative_denominator_pos {anchor time : Rational} (anchorLower : 0 ≤ anchor) (timeLower : 0 ≤ time) :
    0 < 1 + anchor * time := by
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
    (Arithmetic.mul_nonneg_direct anchorLower timeLower)

/-- The relative map is increasing on nonnegative original parameters and a nonnegative anchor. -/
theorem relative_mono {anchor first second : Rational} (anchorLower : 0 ≤ anchor)
    (firstLower : 0 ≤ first) (order : first ≤ second) :
    (first - anchor) / (1 + anchor * first) ≤ (second - anchor) / (1 + anchor * second) := by
  have firstPositive := relative_denominator_pos anchorLower firstLower
  have secondPositive := relative_denominator_pos anchorLower (firstLower.trans order)
  have firstDenominator : 1 - (-anchor) * first = 1 + anchor * first := by ring1
  have secondDenominator : 1 - (-anchor) * second = 1 + anchor * second := by ring1
  have restored := restore_mono (anchor := -anchor) order
    (firstDenominator.symm ▸ firstPositive) (secondDenominator.symm ▸ secondPositive)
  rw [firstDenominator, secondDenominator,
    show -anchor + first = first - anchor by ring1,
    show -anchor + second = second - anchor by ring1] at restored
  exact restored

/-- Reading and then restoring an original parameter recovers that same parameter with a proved actual domain. -/
theorem restore_relative_scalar (anchor time : Rational) (nonzero : 1 + anchor * time ≠ 0) :
    1 - anchor * ((time - anchor) / (1 + anchor * time)) ≠ 0 ∧
    (anchor + ((time - anchor) / (1 + anchor * time))) /
      (1 - anchor * ((time - anchor) / (1 + anchor * time))) = time := by
  let mapped := (time - anchor) / (1 + anchor * time)
  have cancel : mapped * (1 + anchor * time) = time - anchor :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  have product : (1 - anchor * mapped) * (1 + anchor * time) = 1 + anchor ^ 2 := by
    calc
      _ = (1 + anchor * time) - anchor * (mapped * (1 + anchor * time)) := by ring1
      _ = (1 + anchor * time) - anchor * (time - anchor) := by rw [cancel]
      _ = _ := by ring1
  have defined : 1 - anchor * mapped ≠ 0 := by
    intro zero
    rw [zero, Rat.Fraction.Field.zero_mul_direct] at product
    exact kernel_scalar_denominator_nonzero anchor product.symm
  refine ⟨defined, ?_⟩
  apply Rat.Fraction.Field.mul_right_cancel_of_ne defined
  rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ defined]
  apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
  change (anchor + mapped) * (1 + anchor * time) =
    (time * (1 - anchor * mapped)) * (1 + anchor * time)
  calc
    _ = anchor * (1 + anchor * time) + mapped * (1 + anchor * time) := by ring1
    _ = anchor * (1 + anchor * time) + (time - anchor) := by rw [cancel]
    _ = time * (1 + anchor * time) - time * anchor * (time - anchor) := by ring1
    _ = time * (1 + anchor * time) - time * anchor * (mapped * (1 + anchor * time)) := by
      rw [cancel]
    _ = _ := by ring1

/-- Every point of an original nonnegative parameter interval has an explicitly bounded restoring preimage.

The witness is the actual relative parameter of that same original point.
Its denominator and the original restoring expression's domain are proved;
the conclusion is not merely forward coverage by a chosen parameterization. -/
theorem restore_covers {anchor stop time : Rational} (anchorLower : 0 ≤ anchor)
    (afterStart : anchor ≤ time) (beforeStop : time ≤ stop) :
    ∃ source : Rational, 0 ≤ source ∧ source ≤ (stop - anchor) / (1 + anchor * stop) ∧
      (restore anchor).Defined (Gaussian.Cast.Path.ofCoordinate source) ∧
      (restore anchor).eval (Gaussian.Cast.Path.ofCoordinate source) = Gaussian.Cast.Path.ofCoordinate time := by
  let source := (time - anchor) / (1 + anchor * time)
  have positive := relative_denominator_pos anchorLower (anchorLower.trans afterStart)
  have inverse := restore_relative_scalar anchor time positive.ne'
  refine ⟨source, ?_, relative_mono anchorLower (anchorLower.trans afterStart) beforeStop,
    restore_defined anchor source inverse.1, ?_⟩
  · exact Rat.Fraction.Order.Field.div_nonneg_direct
      (Arithmetic.sub_nonneg_direct afterStart) positive.le
  · rw [restore_eval anchor source inverse.1, inverse.2]
    rfl

/-- Every point of a proper original nonnegative interval has a unit-coordinate restoring preimage.

The witness normalizes the actual relative parameter by the original
interval's relative endpoint. Both the restoring domain and its reading
remain those of the same retained rational map.
-/
theorem restore_unit_covers {anchor stop time : Rational} (anchorLower : 0 ≤ anchor)
    (proper : anchor < stop) (afterStart : anchor ≤ time) (beforeStop : time ≤ stop) :
    ∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (restore anchor).Defined
        (Gaussian.Cast.Path.ofCoordinate (parameter * ((stop - anchor) / (1 + anchor * stop)))) ∧
      (restore anchor).eval
        (Gaussian.Cast.Path.ofCoordinate (parameter * ((stop - anchor) / (1 + anchor * stop)))) =
          Gaussian.Cast.Path.ofCoordinate time := by
  obtain ⟨source, lower, upper, domain, reading⟩ := restore_covers anchorLower afterStart beforeStop
  let cap := (stop - anchor) / (1 + anchor * stop)
  have positive : 0 < cap := Rat.Fraction.Order.Field.div_pos_direct (Arithmetic.sub_pos_direct proper)
    (relative_denominator_pos anchorLower (anchorLower.trans proper.le))
  have normalized : (source / cap) * cap = source :=
    Rat.Fraction.Field.div_mul_cancel_of_ne source cap positive.ne'
  refine ⟨source / cap, Rat.Fraction.Order.Field.div_nonneg_direct lower positive.le, ?_, ?_, ?_⟩
  · apply (Rat.Fraction.Order.Field.div_le_iff_pos positive).mpr
    exact upper.trans_eq (Rat.Fraction.Field.one_mul cap).symm
  · exact normalized.symm ▸ domain
  · exact normalized.symm ▸ reading

/-- The actual restoring numerator derivative is the constant table one. -/
private theorem restore_numeratorDerivative (anchor : Rational) :
    Derivative.derivative (restore anchor).numerator = Basic.constant 1 := by
  change (⟨[(1 : Rational) * 1]⟩ : Basic.CoefficientPolynomial) = ⟨[1]⟩
  rw [Rat.Fraction.Field.one_mul]

/-- The actual restoring denominator derivative retains the original negative anchor coefficient. -/
private theorem restore_denominatorDerivative (anchor : Rational) :
    Derivative.derivative (restore anchor).denominator = Basic.constant (-anchor) := by
  change (⟨[(1 : Rational) * (-anchor)]⟩ : Basic.CoefficientPolynomial) = ⟨[-anchor]⟩
  rw [Rat.Fraction.Field.one_mul]

/-- The actual derivative constructor reads the original restoring parameter Jacobian. -/
theorem restore_derivative (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (restore anchor).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      coordinate
        ((1 + anchor ^ 2) / (1 - anchor * time) ^ 2) := by
  dsimp only [RationalPolynomial.derivativeEval]
  rw [restore_numeratorDerivative, restore_denominatorDerivative, restore_numerator, restore_denominator]
  have constant (value : Rational) :
      GaussianEvaluation.eval (Basic.constant value) (Gaussian.Cast.Path.ofCoordinate time) =
        coordinate value := by
    change Gaussian.Scale.scale value 1 + _ * 0 = _
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    exact (Gaussian.Scale.coordinate_scale_one value).symm
  have subtract (first second : Rational) :
      coordinate first -
        coordinate second =
      coordinate (first - second) :=
    (Gaussian.Cast.ofCoordinate_sub first second).symm
  rw [constant 1, constant (-anchor), ← coordinate_mul,
    ← coordinate_mul, subtract,
    ← coordinate_mul]
  have numerator : 1 * (1 - anchor * time) - (anchor + time) * (-anchor) = 1 + anchor ^ 2 := by ring1
  rw [numerator, ← pow_two]
  have squareNonzero : (1 - anchor * time) ^ 2 ≠ 0 := by
    rw [pow_two]
    exact Rat.Fraction.Field.mul_ne_zero_direct nonzero nonzero
  exact (coordinate_div _ _ squareNonzero).symm

/-- Restoring the original relative parameter gives the exact denominator-scaled circle radius identity. -/
theorem restore_radius (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (1 + ((anchor + time) / (1 - anchor * time)) ^ 2) * (1 - anchor * time) ^ 2 =
      (1 + anchor ^ 2) * (1 + time ^ 2) := by
  have cancel := Rat.Fraction.Field.div_mul_cancel_of_ne (anchor + time) (1 - anchor * time) nonzero
  calc
    _ = (1 - anchor * time) ^ 2 +
        (((anchor + time) / (1 - anchor * time)) * (1 - anchor * time)) ^ 2 := by ring1
    _ = (1 - anchor * time) ^ 2 + (anchor + time) ^ 2 := by rw [cancel]
    _ = _ := by ring1

/-- Multiplication by an original real scalar reads the same two original coordinates. -/
private theorem mul_coordinate (point : Canonical) (factor : Rational) :
    (point * coordinate factor).re = point.re * factor ∧ (point * coordinate factor).im = point.im * factor := by
  constructor
  · change point.re * factor - point.im * 0 = _
    ring1
  · change point.re * 0 + point.im * factor = _
    ring1

/-- Original scaled circle-coordinate equations determine their actual product at the restored parameter. -/
private theorem point_product (anchor time mapped : Rational)
    (cancel : mapped * (1 - anchor * time) = anchor + time)
    (radius : (1 + mapped ^ 2) * (1 - anchor * time) ^ 2 = (1 + anchor ^ 2) * (1 + time ^ 2))
    (first second result : Canonical)
    (first_eq : first * coordinate (1 + anchor ^ 2) = ⟨1 - anchor ^ 2, 2 * anchor⟩)
    (second_eq : second * coordinate (1 + time ^ 2) = ⟨1 - time ^ 2, 2 * time⟩)
    (result_eq : result * coordinate (1 + mapped ^ 2) = ⟨1 - mapped ^ 2, 2 * mapped⟩) :
    first * second = result := by
  have firstRe := (mul_coordinate first (1 + anchor ^ 2)).1.symm.trans (congrArg Gaussian.Basic.re first_eq)
  have firstIm := (mul_coordinate first (1 + anchor ^ 2)).2.symm.trans (congrArg Gaussian.Basic.im first_eq)
  have secondRe := (mul_coordinate second (1 + time ^ 2)).1.symm.trans (congrArg Gaussian.Basic.re second_eq)
  have secondIm := (mul_coordinate second (1 + time ^ 2)).2.symm.trans (congrArg Gaussian.Basic.im second_eq)
  have resultRe := (mul_coordinate result (1 + mapped ^ 2)).1.symm.trans (congrArg Gaussian.Basic.re result_eq)
  have resultIm := (mul_coordinate result (1 + mapped ^ 2)).2.symm.trans (congrArg Gaussian.Basic.im result_eq)
  have nonzero : coordinate ((1 + anchor ^ 2) * (1 + time ^ 2)) ≠ 0 := by
    intro zero
    exact Rat.Fraction.Field.mul_ne_zero_direct (kernel_scalar_denominator_nonzero anchor)
      (kernel_scalar_denominator_nonzero time) (congrArg Gaussian.Basic.re zero)
  apply Gaussian.Field.mul_right_cancel_of_ne nonzero
  apply Gaussian.Basic.ext
  · rw [(mul_coordinate (first * second) _).1, (mul_coordinate result _).1]
    change (first.re * second.re - first.im * second.im) * ((1 + anchor ^ 2) * (1 + time ^ 2)) = _
    calc
      _ = (first.re * (1 + anchor ^ 2)) * (second.re * (1 + time ^ 2)) -
          (first.im * (1 + anchor ^ 2)) * (second.im * (1 + time ^ 2)) := by ring1
      _ = (1 - anchor ^ 2) * (1 - time ^ 2) - (2 * anchor) * (2 * time) := by
        rw [firstRe, firstIm, secondRe, secondIm]
      _ = (1 - anchor * time) ^ 2 - (anchor + time) ^ 2 := by ring1
      _ = (1 - anchor * time) ^ 2 - (mapped * (1 - anchor * time)) ^ 2 := by rw [cancel]
      _ = (1 - mapped ^ 2) * (1 - anchor * time) ^ 2 := by ring1
      _ = (result.re * (1 + mapped ^ 2)) * (1 - anchor * time) ^ 2 := by rw [resultRe]
      _ = _ := by rw [Rat.Fraction.Field.mul_assoc, radius]
  · rw [(mul_coordinate (first * second) _).2, (mul_coordinate result _).2]
    change (first.re * second.im + first.im * second.re) * ((1 + anchor ^ 2) * (1 + time ^ 2)) = _
    calc
      _ = (first.re * (1 + anchor ^ 2)) * (second.im * (1 + time ^ 2)) +
          (first.im * (1 + anchor ^ 2)) * (second.re * (1 + time ^ 2)) := by ring1
      _ = (1 - anchor ^ 2) * (2 * time) + (2 * anchor) * (1 - time ^ 2) := by
        rw [firstRe, firstIm, secondRe, secondIm]
      _ = 2 * (anchor + time) * (1 - anchor * time) := by ring1
      _ = 2 * (mapped * (1 - anchor * time)) * (1 - anchor * time) := by rw [cancel]
      _ = (2 * mapped) * (1 - anchor * time) ^ 2 := by ring1
      _ = (result.im * (1 + mapped ^ 2)) * (1 - anchor * time) ^ 2 := by rw [resultIm]
      _ = _ := by rw [Rat.Fraction.Field.mul_assoc, radius]

/-- The actual original unit-circle points multiply according to the same restoring parameter map. -/
theorem point_restore (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (circle 1).point ((anchor + time) / (1 - anchor * time)) =
      (circle 1).point anchor * (circle 1).point time := by
  have equation (parameter : Rational) :
      (circle 1).point parameter * coordinate (1 + parameter ^ 2) = ⟨1 - parameter ^ 2, 2 * parameter⟩ := by
    have source := (circle 1).numeratorAt_eq_point_mul_denominatorAt parameter (circle_denominator_ne 1 parameter)
    rw [circle_numeratorAt, circle_denominatorAt, Gaussian.Basic.one_mul,
      show parameter ^ 2 + 1 = 1 + parameter ^ 2 from Rat.Fraction.Field.add_comm _ _] at source
    exact source.symm
  exact (point_product anchor time _
    (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero) (restore_radius anchor time nonzero)
    _ _ _ (equation anchor) (equation time) (equation _)).symm

/-- The same actual parameter relation retains the original supplied circle base. -/
theorem point_restore_base (base : Canonical) (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (circle base).point ((anchor + time) / (1 - anchor * time)) =
      (circle base).point anchor * (circle 1).point time := by
  rw [circle_point_scale base ((anchor + time) / (1 - anchor * time)), circle_point_scale base anchor,
    point_restore anchor time nonzero]
  exact (Gaussian.Basic.mul_assoc _ _ _).symm

/-- Restoring a relative parameter preserves the scalar circle kernel with its actual Jacobian. -/
theorem kernel_restore (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    ((1 + anchor ^ 2) / (1 - anchor * time) ^ 2) *
      (2 / (1 + ((anchor + time) / (1 - anchor * time)) ^ 2)) = 2 / (1 + time ^ 2) := by
  let denominator := 1 - anchor * time
  let mapped := (anchor + time) / denominator
  have mapped_cancel : mapped * denominator = anchor + time :=
    Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  have identity : denominator ^ 2 * (1 + mapped ^ 2) = (1 + anchor ^ 2) * (1 + time ^ 2) := by
    calc
      _ = denominator ^ 2 + (mapped * denominator) ^ 2 := by ring1
      _ = denominator ^ 2 + (anchor + time) ^ 2 := by rw [mapped_cancel]
      _ = _ := by dsimp only [denominator]; ring1
  change ((1 + anchor ^ 2) / denominator ^ 2) * (2 / (1 + mapped ^ 2)) = _
  rw [Rat.Fraction.Field.div_mul_div_direct, identity]
  apply Rat.Fraction.Field.div_eq_div_of_cross_mul
    (Rat.Fraction.Field.mul_ne_zero_direct (kernel_scalar_denominator_nonzero anchor)
      (kernel_scalar_denominator_nonzero time)) (kernel_scalar_denominator_nonzero time)
  ring1

/-- The actual original rational pullback preserves the same stored circle kernel on the proved source domain.

The actual rational substitution and quotient-rule derivative are consumed
from their original owners. This is a differential identity on the same
parameter; it assigns neither an integral nor a winding value. -/
theorem restore_pullback (anchor time : Rational) (nonzero : 1 - anchor * time ≠ 0) :
    (RationalPolynomial.pullback kernel (restore anchor)).eval (Gaussian.Cast.Path.ofCoordinate time) =
      kernel.eval (Gaussian.Cast.Path.ofCoordinate time) := by
  have mapped := restore_eval anchor time nonzero
  have mappedDefined : kernel.Defined ((restore anchor).eval (Gaussian.Cast.Path.ofCoordinate time)) := by
    rw [mapped]
    exact kernel_defined _
  rw [RationalPolynomial.pullback_eval _ _ _ (restore_defined anchor time nonzero) mappedDefined,
    restore_derivative anchor time nonzero, mapped]
  change coordinate
      ((1 + anchor ^ 2) / (1 - anchor * time) ^ 2) *
    kernel.eval (Gaussian.Cast.Path.ofCoordinate ((anchor + time) / (1 - anchor * time))) =
      kernel.eval (Gaussian.Cast.Path.ofCoordinate time)
  rw [kernel_eval, kernel_eval, ← coordinate_mul, kernel_restore anchor time nonzero]

/-- The actual original restoring window traversed from its terminal parameter back to its anchor.

The two retained linear tables substitute `stop * (1 - parameter)` into the
original restoring numerator and denominator. The same original anchor and
window endpoint determine both tables.
-/
@[expose] def restoreReverse (anchor stop : Rational) : RationalPolynomial :=
  ⟨⟨[anchor + stop, -stop]⟩, ⟨[1 - anchor * stop, anchor * stop]⟩⟩

/-- The descending window numerator reads the same original restoring numerator at the complementary parameter. -/
theorem restoreReverse_numerator (anchor stop parameter : Rational) :
    GaussianEvaluation.eval (restoreReverse anchor stop).numerator (Gaussian.Cast.Path.ofCoordinate parameter) =
      coordinate (anchor + (1 - parameter) * stop) := by
  change GaussianEvaluation.eval (Basic.linear (anchor + stop) (-stop)) _ = _
  rw [linear_eval]
  apply congrArg coordinate
  ring1

/-- The descending window denominator is the same original restoring denominator at the complementary parameter. -/
theorem restoreReverse_denominator (anchor stop parameter : Rational) :
    GaussianEvaluation.eval (restoreReverse anchor stop).denominator (Gaussian.Cast.Path.ofCoordinate parameter) =
      coordinate (1 - anchor * ((1 - parameter) * stop)) := by
  change GaussianEvaluation.eval (Basic.linear (1 - anchor * stop) (anchor * stop)) _ = _
  rw [linear_eval]
  apply congrArg coordinate
  ring1

/-- The genuine descending window retains the original restoring domain at the same complementary source point. -/
theorem restoreReverse_defined (anchor stop parameter : Rational)
    (guard : 1 - anchor * ((1 - parameter) * stop) ≠ 0) :
    (restoreReverse anchor stop).Defined (Gaussian.Cast.Path.ofCoordinate parameter) := by
  dsimp only [RationalPolynomial.Defined]
  rw [restoreReverse_denominator]
  intro zero
  exact guard (congrArg Gaussian.Basic.re zero)

/-- The actual descending window evaluates the original restoring expression at its reversed original unit parameter. -/
theorem restoreReverse_eval (anchor stop parameter : Rational)
    (guard : 1 - anchor * ((1 - parameter) * stop) ≠ 0) :
    (restoreReverse anchor stop).eval (Gaussian.Cast.Path.ofCoordinate parameter) =
      (restore anchor).eval (Gaussian.Cast.Path.ofCoordinate ((1 - parameter) * stop)) := by
  rw [restore_eval anchor _ guard]
  dsimp only [RationalPolynomial.eval]
  rw [restoreReverse_numerator, restoreReverse_denominator]
  exact (coordinate_div _ _ guard).symm

/-- The genuine quotient derivative of the descending restoring window includes its actual negative affine Jacobian. -/
theorem restoreReverse_derivative (anchor stop parameter : Rational)
    (guard : 1 - anchor * ((1 - parameter) * stop) ≠ 0) :
    (restoreReverse anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter) =
      coordinate ((-stop) * ((1 + anchor ^ 2) / (1 - anchor * ((1 - parameter) * stop)) ^ 2)) := by
  have numeratorDerivative : Derivative.derivative (restoreReverse anchor stop).numerator = Basic.constant (-stop) := by
    change (⟨[(1 : Rational) * (-stop)]⟩ : Basic.CoefficientPolynomial) = ⟨[-stop]⟩
    rw [Rat.Fraction.Field.one_mul]
  have denominatorDerivative : Derivative.derivative (restoreReverse anchor stop).denominator =
      Basic.constant (anchor * stop) := by
    change (⟨[(1 : Rational) * (anchor * stop)]⟩ : Basic.CoefficientPolynomial) = ⟨[anchor * stop]⟩
    rw [Rat.Fraction.Field.one_mul]
  have constant (value : Rational) :
      GaussianEvaluation.eval (Basic.constant value) (Gaussian.Cast.Path.ofCoordinate parameter) =
        coordinate value := by
    change Gaussian.Scale.scale value 1 + _ * 0 = _
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.add_zero]
    exact (Gaussian.Scale.coordinate_scale_one value).symm
  have subtract (first second : Rational) : coordinate first - coordinate second = coordinate (first - second) :=
    (Gaussian.Cast.ofCoordinate_sub first second).symm
  dsimp only [RationalPolynomial.derivativeEval]
  rw [numeratorDerivative, denominatorDerivative, restoreReverse_numerator, restoreReverse_denominator,
    constant, constant, ← coordinate_mul, ← coordinate_mul, subtract,
    ← coordinate_mul]
  have numerator : (-stop) * (1 - anchor * ((1 - parameter) * stop)) -
      (anchor + (1 - parameter) * stop) * (anchor * stop) = (-stop) * (1 + anchor ^ 2) := by ring1
  rw [numerator, ← pow_two]
  have squareNonzero : (1 - anchor * ((1 - parameter) * stop)) ^ 2 ≠ 0 := by
    rw [pow_two]
    exact Rat.Fraction.Field.mul_ne_zero_direct guard guard
  rw [← coordinate_div _ _ squareNonzero]
  apply congrArg coordinate
  simp only [Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The descending map's actual derivative is the original restoring derivative times minus the original stop. -/
theorem restoreReverse_derivative_original (anchor stop parameter : Rational)
    (guard : 1 - anchor * ((1 - parameter) * stop) ≠ 0) :
    (restoreReverse anchor stop).derivativeEval (Gaussian.Cast.Path.ofCoordinate parameter) =
      coordinate (-stop) *
        (restore anchor).derivativeEval (Gaussian.Cast.Path.ofCoordinate ((1 - parameter) * stop)) := by
  rw [restoreReverse_derivative anchor stop parameter guard, restore_derivative anchor _ guard, ← coordinate_mul]

section DescendingCoverage

open Purelib.Data.Rat

/-- Descending nonpositive circle parameters retain the original restoring map's unit cover. -/
theorem restore_unit_covers_negative {anchor stop time : Rational} (anchorUpper : anchor ≤ 0)
    (proper : stop < anchor) (afterStop : stop ≤ time) (beforeStart : time ≤ anchor) :
    ∃ parameter : Rational, 0 ≤ parameter ∧ parameter ≤ 1 ∧
      (restore anchor).Defined
        (Gaussian.Cast.Path.ofCoordinate
          (parameter * ((stop - anchor) / (1 + anchor * stop)))) ∧
      (restore anchor).eval
        (Gaussian.Cast.Path.ofCoordinate
          (parameter * ((stop - anchor) / (1 + anchor * stop)))) =
            Gaussian.Cast.Path.ofCoordinate time := by
  have nonnegative : 0 ≤ -anchor := Arithmetic.neg_le_neg_direct anchorUpper
  obtain ⟨parameter, lower, upper, domain, reading⟩ := restore_unit_covers nonnegative
    (Arithmetic.neg_lt_neg_direct proper) (Arithmetic.neg_le_neg_direct beforeStart)
      (Arithmetic.neg_le_neg_direct afterStop)
  let cap := (stop - anchor) / (1 + anchor * stop)
  let positiveCap := (-stop - -anchor) / (1 + (-anchor) * (-stop))
  have cap_eq : cap = -positiveCap := by
    dsimp only [cap, positiveCap]
    have denominator : 1 + (-anchor) * (-stop) = 1 + anchor * stop := by ring1
    rewrite [denominator]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change (restore (-anchor)).Defined
    (Gaussian.Cast.Path.ofCoordinate (parameter * positiveCap)) at domain
  change (restore (-anchor)).eval
    (Gaussian.Cast.Path.ofCoordinate (parameter * positiveCap)) =
      Gaussian.Cast.Path.ofCoordinate (-time) at reading
  have positiveGuard : 1 - (-anchor) * (parameter * positiveCap) ≠ 0 := by
    intro zero
    apply domain
    rewrite [restore_denominator, zero]
    rfl
  have denominators : 1 - anchor * (parameter * cap) = 1 - (-anchor) * (parameter * positiveCap) := by
    rewrite [cap_eq]
    ring1
  have negativeGuard : 1 - anchor * (parameter * cap) ≠ 0 :=
    fun zero => positiveGuard (denominators.symm.trans zero)
  have scalar := congrArg Canonical.re
    ((restore_eval (-anchor) (parameter * positiveCap) positiveGuard).symm.trans reading)
  change (-anchor + parameter * positiveCap) / (1 - (-anchor) * (parameter * positiveCap)) = -time at scalar
  have ratio : (anchor + parameter * cap) / (1 - anchor * (parameter * cap)) = time := by
    have numerator : anchor + parameter * cap = -(-anchor + parameter * positiveCap) := by
      rewrite [cap_eq]
      ring1
    calc
      _ = -((-anchor + parameter * positiveCap) / (1 - (-anchor) * (parameter * positiveCap))) := by
        rewrite [numerator, denominators]
        simp only [Fraction.Field.div_eq_mul_inv_direct]
        ring1
      _ = -(-time) := congrArg (fun value : Rational => -value) scalar
      _ = time := by ring1
  refine ⟨parameter, lower, upper, restore_defined anchor _ negativeGuard, ?_⟩
  exact (restore_eval anchor _ negativeGuard).trans
    (congrArg Gaussian.Cast.Path.ofCoordinate ratio)

end DescendingCoverage

end Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter

end
