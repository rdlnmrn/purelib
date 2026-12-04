module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Bracket
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Polynomial.Dense.Rational.Evaluation
import Purelib.Tactic.Ring

/-! # Dense evaluation of the original polynomial on a tetrahedral fiber -/

namespace Purelib.Geometry.Space.Tetrahedron.Fiber

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Surfaces.Implicit (spatialCoordinate spatialEval spatialEval_coordinates)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Evaluation (prepare)
open Purelib.Polynomial.Multivariate (Sparse)

variable {labels : Fin 4 → Bool}

/-- The dense clock substitution is the restriction of the original spatial polynomial. -/
private def restrictPolynomial (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (equation : Sparse Rational 3) : DensePolynomial Rational :=
  let first := spatialCoordinate (fiber.first.position vertices)
  let last := spatialCoordinate (fiber.last.position vertices)
  equation.restrictLine first (fun axis => last axis - first axis)

/-- The dense restriction has the exact original polynomial value at every retained affine clock. -/
private theorem restrictPolynomial_eval (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (equation : Sparse Rational 3) (time : Rational) :
    (fiber.restrictPolynomial vertices equation).eval time = fiber.restrict vertices (spatialEval equation) time := by
  unfold restrictPolynomial
  rw [Sparse.restrictLine_eval]
  let position := Vector3.add (Vector3.scale (1 - time) (fiber.first.position vertices))
    (Vector3.scale time (fiber.last.position vertices))
  let coordinates := spatialCoordinate position
  have point : (⟨coordinates 0, coordinates 1, coordinates 2⟩ : Vector3 Rational) = position :=
    Vector3.ext rfl rfl rfl
  have readback := (congrArg (spatialEval equation) point.symm).trans (spatialEval_coordinates equation coordinates)
  refine (equation.eval_congr _ coordinates (fun axis => ?_)).trans
    (readback.symm.trans (fiber.restrict_eq_affine vertices (spatialEval equation) time).symm)
  have clock (start finish : Rational) :
      start + time * (finish - start) = (1 - time) * start + time * finish := by ring1
  refine (clock _ _).trans ?_
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => empty.elim0))) axis <;> rfl

/-- Clear the fiber's dense coefficients once for subsequent exact clock evaluations.

Each query uses one homogeneous integer evaluation and recovers the
canonical rational value belonging to the original affine fiber.
-/
public def prepareRestriction (fiber : Fiber labels) (vertices : Fin 4 → Vector3 Rational)
    (equation : Sparse Rational 3) :
    {evaluate : Rational → Rational // ∀ time, evaluate time = fiber.restrict vertices (spatialEval equation) time} :=
  let polynomial := fiber.restrictPolynomial vertices equation
  let saved := prepare polynomial.coeffs
  ⟨saved.evaluate, fun time => (saved.evaluate_eq time).trans (fiber.restrictPolynomial_eval vertices equation time)⟩

end Purelib.Geometry.Space.Tetrahedron.Fiber
