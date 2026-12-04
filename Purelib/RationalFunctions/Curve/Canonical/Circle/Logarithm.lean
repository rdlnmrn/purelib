module

public import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Primitive
import Purelib.Data.Gaussian.Division
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Tactic.Ring

/-!
# Original circle admission to the anchored logarithm source

The actual unit-circle quotient has Cayley coordinate equal to its original
parameter on the imaginary axis. The retained logarithm-stage coefficient
derivative therefore admits precisely the supplied original circle turning
kernel, with the finite source remainder bound.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Circle

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

attribute [local irreducible] RationalCurve.point

/-- The actual original finite unit-circle chart excludes its opposite Cayley denominator. -/
private theorem add_one_nonzero_of_equation (point : Canonical) (time : Rational)
    (source : (⟨1 - time ^ 2, 2 * time⟩ : Canonical) = point * ⟨time ^ 2 + 1, 0⟩) : point + 1 ≠ 0 := by
  have sourceRe := congrArg Gaussian.Basic.re source
  change 1 - time ^ 2 = point.re * (time ^ 2 + 1) - point.im * 0 at sourceRe
  intro zero
  have realZero := congrArg Gaussian.Basic.re zero
  change point.re + 1 = 0 at realZero
  have real : point.re = -1 := by
    calc
      _ = point.re + 1 - 1 := by ring1
      _ = (0 : Rational) - 1 := congrArg (fun value : Rational => value - 1) realZero
      _ = _ := by decide
  rw [real] at sourceRe
  have impossible : (2 : Rational) = 0 := by
    calc
      _ = (1 - time ^ 2) + (time ^ 2 + 1) := by ring1
      _ = ((-1) * (time ^ 2 + 1) - point.im * 0) + (time ^ 2 + 1) :=
        congrArg (fun value : Rational => value + (time ^ 2 + 1)) sourceRe
      _ = _ := by ring1
  exact (show (2 : Rational) ≠ 0 by decide) impossible

/-- The original circle's actual Cayley quotient is the same original rational parameter on the imaginary axis. -/
private theorem cayley_of_equation (point : Canonical) (time : Rational)
    (source : (⟨1 - time ^ 2, 2 * time⟩ : Canonical) = point * ⟨time ^ 2 + 1, 0⟩) :
    (point - 1) / (point + 1) = (⟨0, time⟩ : Canonical) := by
  have sourceRe := congrArg Gaussian.Basic.re source
  have sourceIm := congrArg Gaussian.Basic.im source
  change 1 - time ^ 2 = point.re * (time ^ 2 + 1) - point.im * 0 at sourceRe
  change 2 * time = point.re * 0 + point.im * (time ^ 2 + 1) at sourceIm
  apply Gaussian.Field.mul_right_cancel_of_ne (add_one_nonzero_of_equation point time source)
  rw [Gaussian.Division.gaussian_div_mul_cancel _ _ (add_one_nonzero_of_equation point time source)]
  have nonzero : (⟨time ^ 2 + 1, 0⟩ : Canonical) ≠ 0 := by
    intro zero
    exact denominator_real_nonzero time (congrArg Gaussian.Basic.re zero)
  apply Gaussian.Field.mul_right_cancel_of_ne nonzero
  apply Gaussian.Basic.ext
  · change (point.re - 1) * (time ^ 2 + 1) - (point.im - 0) * 0 =
      (0 * (point.re + 1) - time * (point.im + 0)) * (time ^ 2 + 1) -
        (0 * (point.im + 0) + time * (point.re + 1)) * 0
    calc
      _ = (point.re * (time ^ 2 + 1) - point.im * 0) - (time ^ 2 + 1) := by ring1
      _ = (1 - time ^ 2) - (time ^ 2 + 1) :=
        congrArg (fun value : Rational => value - (time ^ 2 + 1)) sourceRe.symm
      _ = -time * (2 * time) := by ring1
      _ = -time * (point.re * 0 + point.im * (time ^ 2 + 1)) :=
        congrArg (fun value : Rational => -time * value) sourceIm
      _ = _ := by ring1
  · change (point.re - 1) * 0 + (point.im - 0) * (time ^ 2 + 1) =
      (0 * (point.re + 1) - time * (point.im + 0)) * 0 +
        (0 * (point.im + 0) + time * (point.re + 1)) * (time ^ 2 + 1)
    calc
      _ = point.re * 0 + point.im * (time ^ 2 + 1) := by ring1
      _ = 2 * time := sourceIm.symm
      _ = time * ((1 - time ^ 2) + (time ^ 2 + 1)) := by ring1
      _ = time * ((point.re * (time ^ 2 + 1) - point.im * 0) + (time ^ 2 + 1)) :=
        congrArg (fun value : Rational => time * (value + (time ^ 2 + 1))) sourceRe
      _ = _ := by ring1

/-- The actual original finite unit-circle chart excludes its opposite Cayley denominator. -/
theorem point_add_one_nonzero (time : Rational) : (circle 1).point time + 1 ≠ 0 := by
  have source := (circle 1).numeratorAt_eq_point_mul_denominatorAt time (circle_denominator_ne 1 time)
  rw [circle_numeratorAt, circle_denominatorAt, Gaussian.Basic.one_mul] at source
  exact add_one_nonzero_of_equation _ time source

/-- The original circle's actual Cayley quotient is the same original rational parameter on the imaginary axis. -/
theorem cayley_coordinate (time : Rational) :
    ((circle 1).point time - 1) / ((circle 1).point time + 1) = (⟨0, time⟩ : Canonical) := by
  have source := (circle 1).numeratorAt_eq_point_mul_denominatorAt time (circle_denominator_ne 1 time)
  rw [circle_numeratorAt, circle_denominatorAt, Gaussian.Basic.one_mul] at source
  exact cayley_of_equation _ time source

/-- A supplied unit-factor chart retains the original circle's actual computed reduced coordinate. -/
theorem exactReducedValue (time : Rational) (chart : Chart (Approximation.Gaussian.Name.Basic.Named.exact
      ((circle 1).point time)))
    (factor_eq : chart.factor = 1) :
    Chart.Exact.Reconstruction.exactReducedValue ((circle 1).point time) chart = (⟨0, time⟩ : Canonical) := by
  unfold Chart.Exact.Reconstruction.exactReducedValue
  rw [factor_eq, Gaussian.Basic.one_mul]
  exact cayley_coordinate time

/-- The actual Cayley differential kernel reads the original circle's retained rational kernel value. -/
theorem cayley_kernel (time : Rational) :
    2 / (1 - (⟨0, time⟩ : Canonical) ^ 2) =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate (2 / (1 + time ^ 2)) := by
  have denominator : 1 - (⟨0, time⟩ : Canonical) ^ 2 =
      Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate (1 + time ^ 2) := by
    rw [pow_two]
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Basic.one_re, Gaussian.Basic.one_im,
        Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate] <;> ring1
  rw [denominator, ← show Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate 2 = (2 : Canonical) by decide,
    ← Gaussian.RationalEmbedding.coordinate_div 2 _ (kernel_scalar_denominator_nonzero time)]

/-- The exact source differential times the actual imaginary coordinate derivative reads the original circle kernel. -/
theorem cayley_differential (time : Rational) :
    (2 / (1 - (⟨0, time⟩ : Canonical) ^ 2)) * Gaussian.Constants.imaginaryUnit =
      (⟨0, 2 / (1 + time ^ 2)⟩ : Canonical) := by
  rw [cayley_kernel]
  apply Gaussian.Basic.ext <;>
    simp only [Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate, Gaussian.Constants.imaginaryUnit,
      Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The actual source coefficient derivative admits the supplied original circle tangent's turning form.

The same retained source stage is read at the actual computed Cayley point.
Its multiplier is the imaginary-coordinate derivative. The target uses the
supplied original circle differential and its original quotient tangent;
there is no candidate winding or assigned boundary charge. -/
theorem source_derivative_eta {start finish : Canonical} {coordinate : Spatial.Coordinate start finish} {depth : Nat}
    (stage : Local.Primitive.Stage coordinate depth) (differential : RationalCurve.Differential (circle 1))
    (time : Rational) (bound : Gaussian.Norm.Basic.normSq (⟨0, time⟩ : Canonical) ≤ 1 / 9) :
    Gaussian.Norm.Basic.normSq
      (stage.derivative.eval (⟨0, time⟩ : Canonical) * Gaussian.Constants.imaginaryUnit -
        (⟨0, Differential.eta
          (⟨((circle 1).point time).re, ((circle 1).point time).im⟩ : Pair Rational 1)
          ⟨(differential.tangent time).re, (differential.tangent time).im⟩⟩ : Canonical)) ≤ quarterRadius 9 depth := by
  rw [unit_turning_pullback differential time, ← cayley_differential time]
  have factor :
      stage.derivative.eval (⟨0, time⟩ : Canonical) * Gaussian.Constants.imaginaryUnit -
        (2 / (1 - (⟨0, time⟩ : Canonical) ^ 2)) * Gaussian.Constants.imaginaryUnit =
      (stage.derivative.eval (⟨0, time⟩ : Canonical) - 2 / (1 - (⟨0, time⟩ : Canonical) ^ 2)) *
        Gaussian.Constants.imaginaryUnit := by ring1
  rw [factor, Gaussian.Norm.Basic.normSq_mul,
    show Gaussian.Norm.Basic.normSq Gaussian.Constants.imaginaryUnit = (1 : Rational) by decide,
    Rat.Fraction.Field.mul_one_direct]
  exact stage.derivative_error_le bound

/-- An actual retained source cell admits the original circle differential under its same affine parameter map.

The original endpoint relations identify the cached reduced coordinates.
The source cell reads its own composed derivative table and its original
ordered displacement. Its finite error pays the actual parameter Jacobian
squared, including reversed or stationary endpoint choices. -/
theorem source_cell_eta {first last : Canonical} {coordinate : Spatial.Coordinate first last} {depth : Nat}
    (stage : Local.Primitive.Stage coordinate depth) (differential : RationalCurve.Differential (circle 1))
    (start stop parameter : Rational) (start_eq : first = ⟨0, start⟩) (stop_eq : last = ⟨0, stop⟩)
    (bound : Gaussian.Norm.Basic.normSq (⟨0, start + parameter * (stop - start)⟩ : Canonical) ≤ 1 / 9) :
    Gaussian.Norm.Basic.normSq
      (stage.pullback.model.displacement *
        Polynomial.Ascending.Gaussian.Evaluation.eval stage.pullback.model.polynomial
          (Gaussian.Cast.Path.ofCoordinate parameter) -
        (⟨0, (stop - start) * Differential.eta
          (⟨((circle 1).point (start + parameter * (stop - start))).re,
            ((circle 1).point (start + parameter * (stop - start))).im⟩ : Pair Rational 1)
          ⟨(differential.tangent (start + parameter * (stop - start))).re,
            (differential.tangent (start + parameter * (stop - start))).im⟩⟩ : Canonical)) ≤
      (stop - start) ^ 2 * quarterRadius 9 depth := by
  have actualPoint : first + Gaussian.Cast.Path.ofCoordinate parameter * (last - first) =
      (⟨0, start + parameter * (stop - start)⟩ : Canonical) := by
    rw [start_eq, stop_eq]
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Cast.Path.ofCoordinate, Gaussian.Basic.add_re, Gaussian.Basic.add_im,
        Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  have value := stage.pullback.eval_local (Gaussian.Cast.Path.ofCoordinate parameter)
  rw [actualPoint] at value
  have displacement : stage.pullback.model.displacement = (⟨0, stop - start⟩ : Canonical) := by
    rw [stage.pullback.displacement_eq, coordinate.displacement_eq, start_eq, stop_eq]
    apply Gaussian.Basic.ext
    · exact show (0 : Rational) - 0 = 0 by decide
    · rfl
  have admission := source_derivative_eta stage differential (start + parameter * (stop - start)) bound
  rw [unit_turning_pullback] at admission
  rw [value, displacement, unit_turning_pullback]
  have factor : (⟨0, stop - start⟩ : Canonical) *
        stage.derivative.eval (⟨0, start + parameter * (stop - start)⟩ : Canonical) -
      (⟨0, (stop - start) * (2 / (1 + (start + parameter * (stop - start)) ^ 2))⟩ : Canonical) =
      Gaussian.Scale.scale (stop - start)
        (stage.derivative.eval (⟨0, start + parameter * (stop - start)⟩ : Canonical) *
          Gaussian.Constants.imaginaryUnit -
          (⟨0, 2 / (1 + (start + parameter * (stop - start)) ^ 2)⟩ : Canonical)) := by
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Scale.scale_re, Gaussian.Scale.scale_im, Gaussian.Basic.sub_re,
        Gaussian.Basic.sub_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Constants.imaginaryUnit] <;> ring1
  rw [factor, Gaussian.Scale.normSq_scale]
  exact Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct admission
    (Rat.Fraction.Order.Arithmetic.sq_nonneg_direct (stop - start))

end Purelib.RationalFunctions.Curve.Canonical.Circle

end
