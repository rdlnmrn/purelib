module

public import Purelib.Examples.Geometry.Paraboloid.Triangle.Chart
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Quarter
import Purelib.Data.Fin.Cases
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative
import Purelib.Tactic.Ring

/-! # Exact normal and curvature data of the original trimmed paraboloid -/

namespace Purelib.Examples.Geometry.Paraboloid.Triangle

open Purelib.Data.Rat
open Purelib.Data.Fin
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces
open Purelib.Geometry.Surfaces.Implicit
open GaussMap
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The equation's original ambient gradient depends only on the two transverse coordinates. -/
public theorem equation_gradient {box : Box} (first : DerivativeRanges equation box) (env : Fin 3 → Rational) :
    PolynomialJet.gradient first 2 env = ⟨-2 * env 0, -2 * env 1, 1⟩ := by
  rw [PolynomialJet.gradient_original]
  apply Vector3.ext
  · change (equation.coordinateDerivative 0).eval env = _
    rw [equation_eq_terms, Sparse.eval_coordinateDerivative_ofTerms]
    change (Terms.eval env [⟨.cons 0 (.cons 0 (.cons 1 .nil)), 0⟩,
      ⟨.cons 0 (.cons 2 (.cons 0 .nil)), 0⟩, ⟨Monomial.atom 3 0, -2⟩]) = _
    simp only [-eq_self, -iff_self, Terms.eval, Term.eval, Monomial.eval_atom]
    ring1
  · change (equation.coordinateDerivative 1).eval env = _
    rw [equation_eq_terms, Sparse.eval_coordinateDerivative_ofTerms]
    change (Terms.eval env [⟨.cons 0 (.cons 0 (.cons 1 .nil)), 0⟩,
      ⟨Monomial.atom 3 1, -2⟩, ⟨.cons 2 (.cons 0 (.cons 0 .nil)), 0⟩]) = _
    simp only [-eq_self, -iff_self, Terms.eval, Term.eval, Monomial.eval_atom]
    ring1
  · change (equation.coordinateDerivative 2).eval env = _
    rw [equation_eq_terms, Sparse.eval_coordinateDerivative_ofTerms]
    change (Terms.eval env [⟨.cons 0 (.cons 0 (.cons 0 .nil)), 1⟩,
      ⟨.cons 0 (.cons 2 (.cons 0 .nil)), 0⟩, ⟨.cons 2 (.cons 0 (.cons 0 .nil)), 0⟩]) = _
    simp only [-eq_self, -iff_self, Terms.eval, Term.eval, Monomial.eval]
    ring1

private def levelTerm : Term Rational 3 :=
  ⟨.cons 0 (.cons 0 (.cons 1 .nil)), 1⟩

private def firstSquare : Term Rational 3 :=
  ⟨.cons 2 (.cons 0 (.cons 0 .nil)), -1⟩

private def lastSquare : Term Rational 3 :=
  ⟨.cons 0 (.cons 2 (.cons 0 .nil)), -1⟩

private theorem zero_term {term : Term Rational 3} (env : Fin 3 → Rational)
    (zero : term.coefficient = 0) : term.eval env = 0 := by
  rw [Term.eval, zero, Fraction.Field.zero_mul_direct]

private theorem constant_term (env : Fin 3 → Rational) :
    (⟨.cons 0 (.cons 0 (.cons 0 .nil)), -2⟩ : Term Rational 3).eval env = -2 := by
  change (-2 : Rational) * (env 0 ^ (0 : Nat) * (env 1 ^ (0 : Nat) * (env 2 ^ (0 : Nat) * 1))) = -2
  ring1

private theorem level_second (env : Fin 3 → Rational) (first last : Fin 3) :
    ((levelTerm.coordinateDerivative first).coordinateDerivative last).eval env = 0 := by
  apply zero_term
  rcases Cases.three first with rfl | rfl | rfl <;>
    rcases Cases.three last with rfl | rfl | rfl <;> rfl

private theorem square_second_x (env : Fin 3 → Rational) (first last : Fin 3) :
    ((firstSquare.coordinateDerivative first).coordinateDerivative last).eval env =
      if first.val = 0 ∧ last.val = 0 then -2 else 0 := by
  rcases Cases.three first with rfl | rfl | rfl <;>
    rcases Cases.three last with rfl | rfl | rfl <;>
    first | exact zero_term env rfl | exact constant_term env

private theorem square_second_y (env : Fin 3 → Rational) (first last : Fin 3) :
    ((lastSquare.coordinateDerivative first).coordinateDerivative last).eval env =
      if first.val = 1 ∧ last.val = 1 then -2 else 0 := by
  rcases Cases.three first with rfl | rfl | rfl <;>
    rcases Cases.three last with rfl | rfl | rfl <;>
    first | exact zero_term env rfl | exact constant_term env

/-- The original equation has constant horizontal second derivatives and zero mixed derivatives. -/
public theorem equation_second (env : Fin 3 → Rational) (first last : Fin 3) :
    ((equation.coordinateDerivative first).coordinateDerivative last).eval env =
      if first.val = last.val then (if first.val = 2 then 0 else -2) else 0 := by
  rw [equation_eq_terms, Sparse.eval_secondCoordinateDerivative_ofTerms]
  change ((levelTerm.coordinateDerivative first).coordinateDerivative last).eval env +
    (((lastSquare.coordinateDerivative first).coordinateDerivative last).eval env +
      (((firstSquare.coordinateDerivative first).coordinateDerivative last).eval env + 0)) = _
  rw [level_second, square_second_x, square_second_y]
  rcases Cases.three first with rfl | rfl | rfl <;>
    rcases Cases.three last with rfl | rfl | rfl <;> decide +kernel

/-- The original retained Hessian is diagonal with horizontal entries minus two. -/
public theorem equation_hessian {box : Box} {first : DerivativeRanges equation box}
    (jet : PolynomialJet first) (env : Fin 3 → Rational) :
    jet.hessian 2 env = ⟨-2, 0, 0, 0, -2, 0, 0, 0, 0⟩ := by
  rw [jet.hessian_original]
  have horizontal : (graphAxes 2).t = 0 := rfl
  have vertical : (graphAxes 2).r = 1 := rfl
  dsimp only
  rw [horizontal, vertical]
  rw [equation_second env 0 0, equation_second env 0 1, equation_second env 0 2, equation_second env 1 0,
    equation_second env 1 1, equation_second env 1 2, equation_second env 2 0, equation_second env 2 1,
    equation_second env 2 2]
  rfl

/-- The original projective normal scales both original graph coordinates by minus two. -/
public theorem projectiveNormal_eq {box : Box} (first : DerivativeRanges equation box) (env : Fin 3 → Rational) :
    projectiveCoordinates (PolynomialJet.gradient first 2 env) = ⟨-2 * env 0, -2 * env 1⟩ := by
  rw [equation_gradient, projectiveCoordinates_eq]
  apply Point.ext <;> dsimp only [] <;>
    rw [Fraction.Field.div_eq_mul_inv_direct, (show (1 : Rational)⁻¹ = 1 by decide +kernel),
      Fraction.Field.mul_one_direct]

/-- The actual projection Jacobian of the original graph is positive and constant. -/
public theorem projectiveJacobian_eq_four {box : Box} {first : DerivativeRanges equation box}
    (jet : PolynomialJet first) (env : Fin 3 → Rational) :
    projectiveGraphJacobian (PolynomialJet.gradient first 2 env) (jet.hessian 2 env) = 4 := by
  have regular : (PolynomialJet.gradient first 2 env).s ≠ 0 := by
    rw [equation_gradient]
    exact (by decide +kernel : (1 : Rational) ≠ 0)
  rw [projectiveGraphJacobian_eq_hessian _ _ regular, equation_gradient, equation_hessian]
  dsimp only [Graph.hessian, Graph.pairing, Graph.tangentX, Graph.tangentY, Matrix3.rowMul, Vector3.dot,
    Matrix.determinant]
  simp only [Fraction.Field.div_eq_mul_inv_direct, show (1 : Rational)⁻¹ = 1 by decide +kernel]
  ring1

/-- The original period density is exactly four times the actual projective target area density. -/
public theorem periodDensity_eq {box : Box} {first : DerivativeRanges equation box}
    (jet : PolynomialJet first) (env : Fin 3 → Rational) (time : Rational) :
    Implicit.periodDensity (PolynomialJet.gradient first 2 env) (jet.hessian 2 env) time =
      4 * projectiveAreaSlice ⟨-2 * env 0, -2 * env 1⟩ time := by
  have regular : (PolynomialJet.gradient first 2 env).s ≠ 0 := by
    rw [equation_gradient]
    exact (by decide +kernel : (1 : Rational) ≠ 0)
  rw [graphPeriodDensity_eq_projective _ _ _ regular, projectiveJacobian_eq_four jet,
    projectiveNormal_eq first]

end Purelib.Examples.Geometry.Paraboloid.Triangle
