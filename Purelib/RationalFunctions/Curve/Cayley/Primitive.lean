module

public import Purelib.RationalFunctions.Curve.Cayley
public import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
import Purelib.Tactic.Ring

/-!
# Original local primitive programs on affine Cayley curves

The original shared spatial coordinate polynomial is also the reduced
polynomial of the actual physical Cayley curve. Its supplied quotient
differential gives the genuine logarithmic coefficient. The original
finite source stages pay that coefficient on the complete unit cell,
including the actual complex displacement and retained model allowances.
-/

public section

namespace Purelib.RationalFunctions.Curve.Cayley.Primitive

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Polynomial.Dense
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.Geometry.Rational

variable {start finish : Canonical} {coordinate : Spatial.Coordinate start finish}

/-- The actual retained coordinate polynomial reads the same original affine reduced segment. -/
theorem reduced_value (coordinate : Spatial.Coordinate start finish) (time : Rational) :
    coordinate.polynomial.eval (Cast.Path.ofCoordinate time) =
      Affine.line start (finish - start) time := coordinate.eval _

/-- The true coefficient derivative of the retained original coordinate has its original displacement value. -/
theorem reduced_derivative (coordinate : Spatial.Coordinate start finish) (time : Rational) :
    (Derivative.derivative coordinate.polynomial).eval (Cast.Path.ofCoordinate time) = finish - start := by
  rewrite [coordinate.polynomial_eq, Derivative.eval_derivative]
  change (0 * Cast.Path.ofCoordinate time + 0) * Cast.Path.ofCoordinate time +
    (0 * Cast.Path.ofCoordinate time + coordinate.displacement) = _
  rewrite [coordinate.displacement_eq]
  ring1

/-- Swapped original coordinate caches give the actual reversed physical Cayley curve. -/
theorem reverse_point (forward : Spatial.Coordinate start finish)
    (backward : Spatial.Coordinate finish start) (time : Rational) :
    (Cayley.curve backward.polynomial).point time = (Cayley.curve forward.polynomial).point (1 - time) := by
  rewrite [Cayley.point, Cayley.point, backward.eval, forward.eval]
  have same : finish + Cast.Path.ofCoordinate time * (start - finish) =
      start + Cast.Path.ofCoordinate (1 - time) * (finish - start) := by
    apply Basic.ext <;>
      simp only [Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
        Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  rewrite [same]
  rfl

/-- The whole original reduced segment stays in its actual guarded source disk. -/
theorem guard (coordinate : Spatial.Coordinate start finish)
    (first : Norm.Basic.normSq start ≤ 1 / 9) (last : Norm.Basic.normSq finish ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq (coordinate.polynomial.eval (Cast.Path.ofCoordinate time)) ≤ 1 / 9 := by
  rewrite [reduced_value]
  exact Affine.normSq_line_le first last lower upper

/-- The actual quotient tangent reads the displaced local logarithmic kernel on the original physical curve. -/
theorem logarithmic_derivative (coordinate : Spatial.Coordinate start finish)
    (differential : Differential (Cayley.curve coordinate.polynomial))
    (first : Norm.Basic.normSq start ≤ 1 / 9) (last : Norm.Basic.normSq finish ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    differential.tangent time / (Cayley.curve coordinate.polynomial).point time =
      (finish - start) *
        (2 / (1 - (Affine.line start (finish - start) time) ^ 2)) := by
  have original := Cayley.logarithmic_derivative coordinate.polynomial
    (Derivative.derivative coordinate.polynomial) rfl differential time (guard coordinate first last time lower upper)
  rewrite [reduced_derivative, reduced_value] at original
  exact original.trans (Basic.mul_comm _ _)

/-- Original reverse physical coefficients have the actual minus sign from their reversed parameter derivative. -/
theorem reverse_coefficient (forward : Spatial.Coordinate start finish)
    (backward : Spatial.Coordinate finish start)
    (forwardDifferential : Differential (Cayley.curve forward.polynomial))
    (backwardDifferential : Differential (Cayley.curve backward.polynomial))
    (first : Norm.Basic.normSq start ≤ 1 / 9) (last : Norm.Basic.normSq finish ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    backwardDifferential.tangent time / (Cayley.curve backward.polynomial).point time =
      -(forwardDifferential.tangent (1 - time) / (Cayley.curve forward.polynomial).point (1 - time)) := by
  have reverseLower : (0 : Rational) ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have reverseUpper : 1 - time ≤ (1 : Rational) := by
    have reading := Arithmetic.sub_le_sub_left_direct lower 1
    rewrite [show (1 : Rational) - 0 = 1 by ring1] at reading
    exact reading
  rewrite [logarithmic_derivative backward backwardDifferential last first time lower upper,
    logarithmic_derivative forward forwardDifferential first last (1 - time) reverseLower reverseUpper]
  have same : Affine.line finish (start - finish) time =
      Affine.line start (finish - start) (1 - time) := by
    apply Basic.ext <;>
      simp only [Affine.line, Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im,
        Basic.sub_re, Basic.sub_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  rewrite [same]
  ring1

/-- Each actual source-stage cell pays its genuine physical logarithmic differential on the complete unit cell. -/
theorem stage_error_le {depth : Nat} (stage : Local.Primitive.Stage coordinate depth)
    (differential : Differential (Cayley.curve coordinate.polynomial))
    (first : Norm.Basic.normSq start ≤ 1 / 9) (last : Norm.Basic.normSq finish ≤ 1 / 9)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Norm.Basic.normSq (stage.pullback.model.displacement *
      Polynomial.Ascending.Gaussian.Evaluation.eval stage.pullback.model.polynomial (Cast.Path.ofCoordinate time) -
        differential.tangent time / (Cayley.curve coordinate.polynomial).point time) ≤
      stage.pullback.model.weightedAllowance := by
  rewrite [logarithmic_derivative coordinate differential first last time lower upper]
  exact stage.weighted_cell_differential_error_le first last time lower upper

/-- A supplied original program with the same retained source-stage cells has the actual whole-cell physical admission.

The model equation adopts its original stages. Domain and zero exclusion
come from the same guarded reduced curve; each original cell's own weighted
allowance pays the true quotient tangent divided by its physical point.
-/
theorem program_admission (stages : ∀ depth, Local.Primitive.Stage coordinate depth)
    (program : RefinementProgram) (models : ∀ depth, program.model depth = (stages depth).path)
    (differential : Differential (Cayley.curve coordinate.polynomial))
    (first : Norm.Basic.normSq start ≤ 1 / 9) (last : Norm.Basic.normSq finish ≤ 1 / 9)
    (depth : Nat) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Cayley.curve coordinate.polynomial).denominatorAt time ≠ 0 ∧
      (Cayley.curve coordinate.polynomial).point time ≠ 0 ∧
      ∀ cell ∈ (program.model depth).cells,
        Norm.Basic.normSq (cell.displacement * Polynomial.Ascending.Gaussian.Evaluation.eval cell.polynomial
          (Cast.Path.ofCoordinate time) - differential.tangent time /
            (Cayley.curve coordinate.polynomial).point time) ≤ cell.weightedAllowance := by
  have bounded := guard coordinate first last time lower upper
  refine ⟨Cayley.defined _ _ bounded, Cayley.nonzero _ _ bounded, ?_⟩
  intro cell member
  rewrite [models depth] at member
  change cell ∈ [(stages depth).pullback.model] at member
  cases member with
  | head => exact stage_error_le (stages depth) differential first last time lower upper
  | tail _ absent => cases absent

end Purelib.RationalFunctions.Curve.Cayley.Primitive
