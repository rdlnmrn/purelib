module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages
public import Purelib.Polynomial.Dense.Rational.Bounds.Taylor.Zero
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial.Line
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Original normal residuals in the affine height variation -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.NormalEquations

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Bounds.Taylor.Zero (cubicRemainderBound cubic_remainder_abs_le)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}

/-- The cleared normal residuals are the actual error in the original height derivative.

The retained third partial scales the height in the projective ray
direction. The first two residual rows supply the remaining linear
terms in the same chosen physical displacement.
-/
public theorem lineDerivative_sub_height (system : NormalEquations equation ray)
    (first : DerivativeRanges equation box) (origin step : Fin 3 → Rational) :
    (Derivative.derivative (equation.restrictLine origin step)).eval 0 -
      system.pivot.eval origin * (ray.x * step 0 + ray.y * step 1 + step 2) =
      system.rows.r.eval origin * step 0 + system.rows.s.eval origin * step 1 := by
  let atZero := fun axis => origin axis + (0 : Rational) * step axis
  have same (axis : Fin 3) : atZero axis = origin axis := by
    change origin axis + 0 * step axis = origin axis
    ring1
  have read (axis : Fin 3) :
      (equation.coordinateDerivative axis).eval atZero = (equation.coordinateDerivative axis).eval origin :=
    (equation.coordinateDerivative axis).eval_congr _ _ same
  rw [PolynomialJet.restrictLine_derivative first, PolynomialJet.gradient_original]
  have firstAxis : (graphAxes 2).t = 0 := rfl
  have secondAxis : (graphAxes 2).r = 1 := rfl
  rw [firstAxis, secondAxis]
  dsimp only [Vector3.dot]
  change (equation.coordinateDerivative 0).eval atZero * step 0 +
    (equation.coordinateDerivative 1).eval atZero * step 1 +
    (equation.coordinateDerivative 2).eval atZero * step 2 - _ = _
  rw [read 0, read 1, read 2, system.first_eq, system.second_eq,
    Sparse.eval_sub, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_mul,
    Sparse.eval_constant, Sparse.eval_constant, system.pivot_eq]
  ring1

/-- Pay the deviation from the original height derivative using the two retained normal residuals. -/
private theorem abs_lineDerivative_sub_height_le (system : NormalEquations equation ray)
    (first : DerivativeRanges equation box) (origin step : Fin 3 → Rational) :
    ratAbs ((Derivative.derivative (equation.restrictLine origin step)).eval 0 -
      system.pivot.eval origin * (ray.x * step 0 + ray.y * step 1 + step 2)) ≤
      ratAbs (system.rows.r.eval origin) * ratAbs (step 0) +
        ratAbs (system.rows.s.eval origin) * ratAbs (step 1) := by
  rw [system.lineDerivative_sub_height first origin step]
  exact (abs_add_le_direct _ _).trans_eq
    (congrArg₂ (· + ·) (abs_mul_direct _ _) (abs_mul_direct _ _))

/-- A paid original polynomial remainder gives the height error at an actual displaced observation.

The first and last values are the original equation on the retained
physical line. The other terms pay the original normal residual at
the center and the supplied second-order polynomial remainder.
-/
private theorem abs_height_add_quadratic_le (system : NormalEquations equation ray)
    (first : DerivativeRanges equation box) (origin step : Fin 3 → Rational) (clock : Rational)
    {remainder : Rational}
    (paid :
      let line := equation.restrictLine origin step
      ratAbs (line.eval clock - line.eval 0 - (Derivative.derivative line).eval 0 * clock -
        (Derivative.derivative (Derivative.derivative line)).eval 0 * clock ^ 2 / 2) ≤ remainder) :
    let line := equation.restrictLine origin step
    ratAbs (system.pivot.eval origin * (ray.x * step 0 + ray.y * step 1 + step 2) * clock +
      (Derivative.derivative (Derivative.derivative line)).eval 0 * clock ^ 2 / 2) ≤
      ratAbs (line.eval clock) + ratAbs (line.eval 0) +
        (ratAbs (system.rows.r.eval origin) * ratAbs (step 0) +
          ratAbs (system.rows.s.eval origin) * ratAbs (step 1)) * ratAbs clock + remainder := by
  let line := equation.restrictLine origin step
  let linear := (Derivative.derivative line).eval 0
  let quadratic := (Derivative.derivative (Derivative.derivative line)).eval 0 * clock ^ 2 / 2
  let height := system.pivot.eval origin * (ray.x * step 0 + ray.y * step 1 + step 2)
  let regularity := line.eval clock - line.eval 0 - linear * clock - quadratic
  have identity : height * clock + quadratic =
      ((line.eval clock + -line.eval 0) + -((linear - height) * clock)) + -regularity := by
    dsimp only [regularity]
    ring1
  have normalPart := system.abs_lineDerivative_sub_height_le first origin step
  change ratAbs (height * clock + quadratic) ≤ _
  rw [identity]
  calc
    _ ≤ (ratAbs (line.eval clock) + ratAbs (line.eval 0) +
          ratAbs (linear - height) * ratAbs clock) + ratAbs regularity := by
      have opposite := abs_add_le_direct (line.eval clock) (-line.eval 0)
      rw [abs_neg_direct] at opposite
      have joined := abs_add_le_direct (line.eval clock + -line.eval 0) (-((linear - height) * clock))
      rw [abs_neg_direct, abs_mul_direct] at joined
      have total := abs_add_le_direct ((line.eval clock + -line.eval 0) + -((linear - height) * clock)) (-regularity)
      rw [abs_neg_direct] at total
      exact total.trans (Arithmetic.add_le_add_direct
        (joined.trans (Arithmetic.add_le_add_direct opposite le_rfl)) le_rfl)
    _ ≤ _ := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct le_rfl
        (Arithmetic.mul_le_mul_of_nonneg_right_direct normalPart (Arithmetic.abs_nonneg_direct clock))) paid

/-- The zero clock reads the original Hessian at the supplied line origin. -/
private theorem lineHessian_zero {first : DerivativeRanges equation box} (saved : PolynomialJet first)
    (origin step : Fin 3 → Rational) :
    let line := equation.restrictLine origin step
    let direction : Vector3 Rational := ⟨step 0, step 1, step 2⟩
    (Derivative.derivative (Derivative.derivative line)).eval 0 =
      Graph.pairing (saved.hessian 2 origin) direction direction := by
  let atZero := fun axis => origin axis + (0 : Rational) * step axis
  let direction : Vector3 Rational := ⟨step 0, step 1, step 2⟩
  have same (axis : Fin 3) : atZero axis = origin axis := by
    change origin axis + 0 * step axis = origin axis
    ring1
  have row (left right : Fin 3) :
      ((equation.coordinateDerivative left).coordinateDerivative right).eval atZero =
        ((equation.coordinateDerivative left).coordinateDerivative right).eval origin :=
    ((equation.coordinateDerivative left).coordinateDerivative right).eval_congr _ _ same
  have cache : saved.hessian 2 atZero = saved.hessian 2 origin := by
    rw [saved.hessian_original 2 atZero, saved.hessian_original 2 origin]
    exact Matrix3.ext (row _ _) (row _ _) (row _ _) (row _ _) (row _ _)
      (row _ _) (row _ _) (row _ _) (row _ _)
  exact (saved.restrictLine_secondDerivative origin step 0).trans
    (congrArg (fun matrix => Graph.pairing matrix direction direction) cache)

/-- Pay the height error from the original equation, original normal residuals, and original Hessian.

The actual displaced point has a rational clock of absolute value at most
one. The finite coefficient bound pays the cubic error on that same line.
-/
public theorem abs_height_add_hessian_le (system : NormalEquations equation ray)
    {first : DerivativeRanges equation box} (saved : PolynomialJet first)
    (origin step : Fin 3 → Rational) (clock : Rational) (within : ratAbs clock ≤ 1) :
    let line := equation.restrictLine origin step
    let direction : Vector3 Rational := ⟨step 0, step 1, step 2⟩
    ratAbs (system.pivot.eval origin * (ray.x * step 0 + ray.y * step 1 + step 2) * clock +
      Graph.pairing (saved.hessian 2 origin) direction direction * clock ^ 2 / 2) ≤
      ratAbs (equation.eval (fun axis => origin axis + clock * step axis)) + ratAbs (equation.eval origin) +
        (ratAbs (system.rows.r.eval origin) * ratAbs (step 0) +
          ratAbs (system.rows.s.eval origin) * ratAbs (step 1)) * ratAbs clock +
        cubicRemainderBound line * ratAbs clock ^ 3 := by
  let line := equation.restrictLine origin step
  let atZero := fun axis => origin axis + (0 : Rational) * step axis
  have same (axis : Fin 3) : atZero axis = origin axis := by
    change origin axis + 0 * step axis = origin axis
    ring1
  have hessian := lineHessian_zero saved origin step
  have start : line.eval 0 = equation.eval origin :=
    (equation.restrictLine_eval origin step 0).trans (equation.eval_congr _ _ same)
  have finish : line.eval clock = equation.eval (fun axis => origin axis + clock * step axis) :=
    equation.restrictLine_eval origin step clock
  have cubic := cubic_remainder_abs_le line within
  let second := (Derivative.derivative (Derivative.derivative line)).eval 0
  have order : second / 2 * clock ^ 2 = second * clock ^ 2 / 2 := by
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change ratAbs (line.eval clock - line.eval 0 - (Derivative.derivative line).eval 0 * clock -
    second / 2 * clock ^ 2) ≤ _ at cubic
  rw [order] at cubic
  have bound := system.abs_height_add_quadratic_le first origin step clock
    (remainder := cubicRemainderBound line * ratAbs clock ^ 3) cubic
  have left := congrArg (fun value => ratAbs
    (system.pivot.eval origin * (ray.x * step 0 + ray.y * step 1 + step 2) * clock + value * clock ^ 2 / 2))
      hessian.symm
  have right := congrArg₂ (fun first last => ratAbs last + ratAbs first +
    (ratAbs (system.rows.r.eval origin) * ratAbs (step 0) +
      ratAbs (system.rows.s.eval origin) * ratAbs (step 1)) * ratAbs clock +
    cubicRemainderBound line * ratAbs clock ^ 3) start finish
  exact left.trans_le (bound.trans_eq right)

end Purelib.Geometry.Surfaces.Implicit.GaussMap.NormalEquations
