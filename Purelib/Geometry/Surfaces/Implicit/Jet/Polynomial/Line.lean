module

public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Polynomial.Multivariate.Rational.Dense.Line
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Exact first and second derivatives along an original polynomial line -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialJet

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {equation : Sparse Rational 3} {first : DerivativeRanges equation box}

/-- Read all three original slots of a rational finite sum in their original order. -/
private theorem sum_three (values : Fin 3 → Rational) : sumFin values = values 0 + values 1 + values 2 := by
  rw [sumFin_succ, sumFin_succ, sumFin_succ]
  have empty (slots : Fin 0 → Rational) : sumFin slots = 0 := rfl
  rw [empty, add_zero, show (0 : Fin 2).succ = (1 : Fin 3) by decide +kernel,
    show (0 : Fin 1).succ.succ = (2 : Fin 3) by decide +kernel]
  ring1

/-- The original affine restriction's derivative pairs its gradient with the exact ambient direction. -/
public theorem restrictLine_derivative (first : DerivativeRanges equation box)
    (origin step : Fin 3 → Rational) (clock : Rational) :
    (Derivative.derivative (equation.restrictLine origin step)).eval clock =
      (gradient first 2 (fun axis => origin axis + clock * step axis)).dot ⟨step 0, step 1, step 2⟩ := by
  rw [equation.restrictLine_derivative, sum_three, gradient_original]
  have firstAxis : (graphAxes 2).t = 0 := rfl
  have secondAxis : (graphAxes 2).r = 1 := rfl
  rw [firstAxis, secondAxis]
  rfl

/-- The second derivative on the original line is the ambient Hessian evaluated on that same direction.

Both ordered Hessian indices remain those of the original equation.
The first and second line derivatives use the same actual finite
coefficient restriction, including when the line joins near-zero samples.
-/
public theorem restrictLine_secondDerivative (saved : PolynomialJet first)
    (origin step : Fin 3 → Rational) (clock : Rational) :
    (Derivative.derivative (Derivative.derivative (equation.restrictLine origin step))).eval clock =
      Graph.pairing (saved.hessian 2 (fun axis => origin axis + clock * step axis))
        ⟨step 0, step 1, step 2⟩ ⟨step 0, step 1, step 2⟩ := by
  rw [equation.restrictLine_secondDerivative, sum_three, sum_three, sum_three, sum_three, saved.hessian_original]
  have firstAxis : (graphAxes 2).t = 0 := rfl
  have secondAxis : (graphAxes 2).r = 1 := rfl
  rw [firstAxis, secondAxis]
  dsimp only [Graph.pairing, Matrix3.rowMul, Vector3.dot]
  ring1

end Purelib.Geometry.Surfaces.Implicit.PolynomialJet
