module

public import Purelib.Geometry.Surfaces.Implicit.Jet
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
import Purelib.Tactic.Ring

/-! # Root-free Gaussian curvature of a regular implicit graph

Contract the Hessian's adjugate with the original gradient and divide by
the square of the gradient's quadrance. The graph comparison uses the
determinants of the actual height Hessian and induced Gram matrix.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The original Hessian's adjugate paired with the given direction twice. -/
private def cofactor (direction : Vector3 Rational) (ambient : Matrix3 Rational) : Rational :=
  Graph.pairing ambient.adjugate direction direction

/-- The exact Gaussian curvature quotient in terms of ambient polynomial derivatives.

The formula reads the original gradient and Hessian at the same point. A
nonzero gradient makes the squared quadrance denominator positive.
-/
public def gaussian (gradient : Vector3 Rational) (ambient : Matrix3 Rational) : Rational :=
  cofactor gradient ambient / gradient.quadrance ^ 2

/-- The Gaussian scalar reads the original ambient adjugate contraction and gradient quadrance. -/
public theorem gaussian_eq_adjugate (gradient : Vector3 Rational) (ambient : Matrix3 Rational) :
    gaussian gradient ambient =
      Graph.pairing ambient.adjugate gradient gradient / gradient.quadrance ^ 2 := (rfl)

/-- The oriented cross product of the graph tangents uses its two original slopes. -/
private theorem cross_tangents (first : Point Rational) :
    (Graph.tangentX first).cross (Graph.tangentY first) = ⟨-first.x, -first.y, 1⟩ := by
  apply Vector3.ext <;> dsimp only [Graph.tangentX, Graph.tangentY, Vector3.cross] <;> ring1

/-- The original gradient equals the graph's oriented normal scaled by its dependent derivative. -/
private theorem gradient_eq_scale_cross (gradient : Vector3 Rational) (nonzero : gradient.s ≠ 0) :
    gradient = Vector3.scale gradient.s ((Graph.tangentX (Graph.slope gradient)).cross
      (Graph.tangentY (Graph.slope gradient))) := by
  have product := Graph.slope_mul gradient nonzero
  rw [cross_tangents]
  apply Vector3.ext
  · calc
      gradient.t = -((Graph.slope gradient).x * gradient.s) := by rw [product.1]; ring1
      _ = _ := by dsimp only [Vector3.scale]; ring1
  · calc
      gradient.r = -((Graph.slope gradient).y * gradient.s) := by rw [product.2]; ring1
      _ = _ := by dsimp only [Vector3.scale]; ring1
  · dsimp only [Vector3.scale]
    ring1

/-- The squared length of the original oriented normal is the induced graph Gram determinant. -/
private theorem quadrance_cross_eq_gram (first : Point Rational) :
    ((Graph.tangentX first).cross (Graph.tangentY first)).quadrance =
      (Graph.gram first).determinant := by
  rw [cross_tangents, Graph.gram_determinant]
  dsimp only [Vector3.quadrance, Vector3.dot]
  ring1

/-- The dependent derivative's square converts the area determinant to the original gradient quadrance. -/
public theorem gradient_quadrance_eq (gradient : Vector3 Rational) (nonzero : gradient.s ≠ 0) :
    gradient.quadrance = gradient.s ^ 2 * (Graph.gram (Graph.slope gradient)).determinant := by
  have scale := congrArg Vector3.quadrance (gradient_eq_scale_cross gradient nonzero)
  rw [Vector3.quadrance_scale, quadrance_cross_eq_gram] at scale
  exact scale

/-- The plane restriction determinant is the adjugate paired with the graph's oriented normal. -/
private theorem restriction_determinant (first : Point Rational) (ambient : Matrix3 Rational) :
    Matrix.determinant
      ⟨Graph.pairing ambient (Graph.tangentX first) (Graph.tangentX first),
        Graph.pairing ambient (Graph.tangentX first) (Graph.tangentY first),
        Graph.pairing ambient (Graph.tangentY first) (Graph.tangentX first),
        Graph.pairing ambient (Graph.tangentY first) (Graph.tangentY first)⟩ =
      cofactor ((Graph.tangentX first).cross (Graph.tangentY first)) ambient := by
  rw [cross_tangents]
  dsimp only [Matrix.determinant, Graph.tangentX, Graph.tangentY, Graph.pairing,
    Vector3.dot, Matrix3.rowMul, Matrix3.adjugate, cofactor]
  ring1

/-- Scaling the original normal scales its Hessian adjugate pairing quadratically. -/
private theorem cofactor_scale (factor : Rational) (direction : Vector3 Rational)
    (ambient : Matrix3 Rational) :
    cofactor (Vector3.scale factor direction) ambient = factor ^ 2 * cofactor direction ambient := by
  dsimp only [cofactor, Graph.pairing, Matrix3.rowMul, Vector3.dot, Vector3.scale]
  ring1

/-- The original dependent derivative's square converts the graph Hessian determinant to the normal cofactor. -/
private theorem hessian_determinant_mul (pivot : Rational) (nonzero : pivot ≠ 0)
    (ambient : Matrix3 Rational) (first : Point Rational) :
    (Graph.hessian pivot ambient first).determinant * pivot ^ 2 =
      cofactor ((Graph.tangentX first).cross (Graph.tangentY first)) ambient := by
  rw [← restriction_determinant]
  let xx := Graph.pairing ambient (Graph.tangentX first) (Graph.tangentX first)
  let xy := Graph.pairing ambient (Graph.tangentX first) (Graph.tangentY first)
  let yx := Graph.pairing ambient (Graph.tangentY first) (Graph.tangentX first)
  let yy := Graph.pairing ambient (Graph.tangentY first) (Graph.tangentY first)
  change ((-xx / pivot) * (-yy / pivot) - (-xy / pivot) * (-yx / pivot)) * pivot ^ 2 =
    xx * yy - xy * yx
  calc
    _ = ((-xx / pivot) * pivot) * ((-yy / pivot) * pivot) -
        ((-xy / pivot) * pivot) * ((-yx / pivot) * pivot) := by ring1
    _ = _ := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero,
        Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      ring1

/-- The root-free cofactor quotient agrees with the graph's Gaussian curvature formula.

The height Hessian uses the original differentiated implicit equation. The
area determinant is that of the Euclidean metric induced by the same graph
tangents. Both formulas use exact rational arithmetic.
-/
public theorem gaussian_eq_graph (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (nonzero : gradient.s ≠ 0) :
    gaussian gradient ambient =
      (Graph.hessian gradient.s ambient (Graph.slope gradient)).determinant /
        (Graph.gram (Graph.slope gradient)).determinant ^ 2 := by
  let first := Graph.slope gradient
  let normal := (Graph.tangentX first).cross (Graph.tangentY first)
  let area := (Graph.gram first).determinant
  let height := (Graph.hessian gradient.s ambient first).determinant
  have areaPos : 0 < area :=
    (show (0 : Rational) < 1 by decide +kernel).trans_le (Graph.gram_determinant_floor first)
  have normalPos : 0 < gradient.quadrance :=
    (Fraction.Order.Arithmetic.mul_pos_direct
      (Fraction.Order.Arithmetic.exact_rational_sq_pos nonzero) areaPos).trans_eq
        (gradient_quadrance_eq gradient nonzero).symm
  have areaNonzero := Fraction.Field.pow_ne_zero_direct area areaPos.ne' 2
  have normNonzero := Fraction.Field.pow_ne_zero_direct gradient.quadrance normalPos.ne' 2
  have normalCofactor : cofactor gradient ambient = gradient.s ^ 2 * cofactor normal ambient :=
    (congrArg (fun vector => cofactor vector ambient)
      (gradient_eq_scale_cross gradient nonzero)).trans (cofactor_scale gradient.s normal ambient)
  have heightCofactor : height * gradient.s ^ 2 = cofactor normal ambient :=
    hessian_determinant_mul gradient.s nonzero ambient first
  change cofactor gradient ambient / gradient.quadrance ^ 2 = height / area ^ 2
  apply Fraction.Field.div_eq_div_of_cross_mul normNonzero areaNonzero
  calc
    _ = (gradient.s ^ 2 * (height * gradient.s ^ 2)) * area ^ 2 := by rw [normalCofactor, ← heightCofactor]
    _ = height * (gradient.s ^ 2 * area) ^ 2 := by ring1
    _ = _ := by rw [← gradient_quadrance_eq gradient nonzero]

/-- Read one rational auxiliary slice of the original graph's Gaussian curvature density.

The existing quarter-period kernel supplies the area weight from the
original Gram determinant even when that determinant is nonsquare.
-/
public def periodDensity (gradient : Vector3 Rational) (ambient : Matrix3 Rational) (time : Rational) : Rational :=
  gaussian gradient ambient * QuarterPeriod.densityKernel (Graph.gram (Graph.slope gradient)).determinant time

/-- The slice uses the original Gaussian scalar and the existing quarter-period area kernel. -/
public theorem periodDensity_eq (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (time : Rational) :
    periodDensity gradient ambient time =
      gaussian gradient ambient * QuarterPeriod.densityKernel (Graph.gram (Graph.slope gradient)).determinant time :=
  (rfl)

end Purelib.Geometry.Surfaces.Implicit
