module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
import Purelib.Geometry.Surfaces.Implicit.Curvature.Period.Jet
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Polynomial.Multivariate.Composition
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Tactic.Ring

/-! # The actual rational curvature expression on a retained implicit fiber

The two expression variables are the original spatial fiber clock and
the existing auxiliary quarter time. The cached original polynomials are
restricted along the same spatial affine fiber. The two original
fixed-clock tangents vary affinely in the first variable.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {lifted : FaceLift prepared index weights}
  {first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}

namespace FiberPeriod

/-- The two original variables are the actual spatial clock and quarter time. -/
public def environment (clock time : Rational) : Fin 2 → Rational :=
  Point.environment ⟨clock, time⟩

/-- The first physical variable reads the same original spatial clock. -/
public theorem environment_clock (clock time : Rational) : environment clock time 0 = clock :=
  Point.environment_zero _

/-- The second physical variable reads the same existing auxiliary clock. -/
public theorem environment_auxiliary (clock time : Rational) : environment clock time 1 = time :=
  Point.environment_one _

/-- The coefficient tables use these same two original variables. -/
private abbrev Expression := Sparse Rational 2

/-- Read a linearly interpolated scalar at the original spatial clock. -/
private def line (first last : Rational) : Expression :=
  (((Sparse.constant 1).sub (Sparse.atom 0)).mul (Sparse.constant first)).add
    ((Sparse.atom 0).mul (Sparse.constant last))

/-- The original polynomial line uses its two supplied endpoint values. -/
private theorem line_eval (first last clock auxiliary : Rational) :
    (line first last).eval (environment clock auxiliary) = (1 - clock) * first + clock * last := by
  unfold line
  rewrite [Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_sub]
  repeat first | rewrite [Sparse.eval_atom] | rewrite [Sparse.eval_constant]
  rewrite [environment_clock]
  rfl

/-- The original ambient coordinate is the line between the same two retained endpoints. -/
private def coordinates (lifted : FaceLift prepared index weights) (axis : Fin 3) : Expression :=
  line (spatialCoordinate (lifted.fiber.first.position lifted.vertices) axis)
    (spatialCoordinate (lifted.fiber.last.position lifted.vertices) axis)

/-- Evaluate the coordinate line at the actual retained sample. -/
private theorem coordinate_eval (sample : lifted.CrossingSample depth) (auxiliary : Rational) (axis : Fin 3) :
    (coordinates lifted axis).eval (environment sample.bracket.interval.lower auxiliary) = sample.point axis := by
  let child := input.partition.leaves.get (divNat lifted.cell)
  let tetrahedron := modNat lifted.cell
  have endpoint (point : Purelib.Geometry.Space.Tetrahedron.Barycentric) :
      spatialCoordinate (point.position lifted.vertices) axis =
        point.affine (child.tetrahedronCoordinate tetrahedron axis) := by
    have shape := child.tetrahedron_position_eq tetrahedron point
    exact (congrArg (fun value => spatialCoordinate value axis) shape).trans
      (spatialCoordinate_assembled (fun j => point.affine (child.tetrahedronCoordinate tetrahedron j)) axis)
  unfold coordinates
  rw [line_eval, endpoint lifted.fiber.first, endpoint lifted.fiber.last,
    sample.point_eq, sample.barycentric_eq, lifted.fiber.atTime_affine]

/-- The clock restriction uses the same supplied original polynomial evaluation. -/
private theorem compose_eval (sample : lifted.CrossingSample depth) (auxiliary : Rational)
    (polynomial : Sparse Rational 3) :
    (polynomial.compose (coordinates lifted)).eval (environment sample.bracket.interval.lower auxiliary) =
      polynomial.eval sample.point := by
  rw [Sparse.eval_compose]
  exact polynomial.eval_congr _ _ (coordinate_eval sample auxiliary)

/-- Evaluate the three displayed polynomial coordinate tables. -/
private def vectorEval (value : Vector3 Expression) (env : Fin 2 → Rational) : Vector3 Rational :=
  ⟨value.t.eval env, value.r.eval env, value.s.eval env⟩

/-- Evaluate the nine displayed polynomial matrix tables. -/
private def matrixEval (value : Matrix3 Expression) (env : Fin 2 → Rational) : Matrix3 Rational :=
  ⟨value.tt.eval env, value.tr.eval env, value.ts.eval env,
    value.rt.eval env, value.rr.eval env, value.rs.eval env, value.st.eval env, value.sr.eval env, value.ss.eval env⟩

/-- Restrict the original three retained first derivatives to the displayed fiber. -/
private def gradient (lifted : FaceLift prepared index weights)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))) : Vector3 Expression :=
  let restrict := fun axis => (first.polynomials.get axis).compose (coordinates lifted)
  ⟨restrict 0, restrict 1, restrict 2⟩

/-- Restrict the original nine ordered second derivatives to the displayed fiber. -/
private def hessian (lifted : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}
    (jet : PolynomialJet first) : Matrix3 Expression :=
  let restrict := fun row column => ((jet.seconds.get row).get column).compose (coordinates lifted)
  ⟨restrict 0 0, restrict 0 1, restrict 0 2, restrict 1 0, restrict 1 1, restrict 1 2,
    restrict 2 0, restrict 2 1, restrict 2 2⟩

/-- The restricted first derivative tables read the exact original sample gradient. -/
private theorem gradient_eval (sample : lifted.CrossingSample depth) (auxiliary : Rational)
    (first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))) :
    vectorEval (gradient lifted first) (environment sample.bracket.interval.lower auxiliary) =
      PolynomialJet.gradient first 2 sample.point := by
  have axes : graphAxes 2 = ⟨0, 1, 2⟩ := rfl
  rw [PolynomialJet.gradient_original, axes]
  have reading (axis : Fin 3) := (compose_eval sample auxiliary (first.polynomials.get axis)).trans
    (congrArg (fun p : Sparse Rational 3 => p.eval sample.point) (first.polynomials_eq axis))
  exact Vector3.ext (reading 0) (reading 1) (reading 2)

/-- The restricted ordered derivative tables read the exact original sample Hessian. -/
private theorem hessian_eval (sample : lifted.CrossingSample depth) (auxiliary : Rational)
    (jet : PolynomialJet first) :
    matrixEval (hessian lifted jet) (environment sample.bracket.interval.lower auxiliary) =
      jet.hessian 2 sample.point := by
  have axes : graphAxes 2 = ⟨0, 1, 2⟩ := rfl
  rw [jet.hessian_original, axes]
  have reading (row column : Fin 3) := (compose_eval sample auxiliary ((jet.seconds.get row).get column)).trans
    (congrArg (fun p : Sparse Rational 3 => p.eval sample.point) (jet.second_original row column))
  exact Matrix3.ext (reading 0 0) (reading 0 1) (reading 0 2) (reading 1 0) (reading 1 1) (reading 1 2)
    (reading 2 0) (reading 2 1) (reading 2 2)

/-- Hold the actual ambient clock direction constant in the coefficient expression. -/
private def clockDirection (lifted : FaceLift prepared index weights) : Vector3 Expression :=
  let value := lifted.clockDirection
  ⟨Sparse.constant value.t, Sparse.constant value.r, Sparse.constant value.s⟩

/-- The direction tables read the same fixed original clock direction. -/
private theorem clockDirection_eval (lifted : FaceLift prepared index weights) (clock auxiliary : Rational) :
    vectorEval (clockDirection lifted) (environment clock auxiliary) = lifted.clockDirection :=
  Vector3.ext (Sparse.eval_constant _ _) (Sparse.eval_constant _ _) (Sparse.eval_constant _ _)

/-- The actual held-clock chart tangent is the line through its endpoint tangents. -/
private def tangent (lifted : FaceLift prepared index weights) (direction : Fin 2) : Vector3 Expression :=
  let first := lifted.chartTangent direction 0
  let last := lifted.chartTangent direction 1
  ⟨line first.t last.t, line first.r last.r, line first.s last.s⟩

/-- The tangent expression reads the very same original lifted chart tangent. -/
private theorem tangent_eval (lifted : FaceLift prepared index weights) (direction : Fin 2)
    (clock auxiliary : Rational) :
    vectorEval (tangent lifted direction) (environment clock auxiliary) = lifted.chartTangent direction clock := by
  rw [lifted.chartTangent_affine direction clock]
  exact Vector3.ext (line_eval _ _ clock auxiliary) (line_eval _ _ clock auxiliary) (line_eval _ _ clock auxiliary)

/-- Form the exact polynomial dot product of the two given displayed vectors. -/
private def dot (first last : Vector3 Expression) : Expression :=
  ((first.t.mul last.t).add (first.r.mul last.r)).add (first.s.mul last.s)

/-- The polynomial dot product reads the same original spatial scalar pairing. -/
private theorem dot_eval (first last : Vector3 Expression) (env : Fin 2 → Rational) :
    (dot first last).eval env = (vectorEval first env).dot (vectorEval last env) := by
  unfold dot
  rewrite [Sparse.eval_add, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_mul, Sparse.eval_mul]
  rfl

/-- Form the same oriented determinant as a polynomial in the actual fiber clocks. -/
private def determinant (first second third : Vector3 Expression) : Expression :=
  let a := first.t.mul ((second.r.mul third.s).sub (second.s.mul third.r))
  let b := first.r.mul ((second.t.mul third.s).sub (second.s.mul third.t))
  let c := first.s.mul ((second.t.mul third.r).sub (second.r.mul third.t))
  (a.sub b).add c

/-- The polynomial determinant reads the original ordered spatial determinant. -/
private theorem determinant_eval (first second third : Vector3 Expression) (env : Fin 2 → Rational) :
    (determinant first second third).eval env =
      Vector3.determinant (vectorEval first env) (vectorEval second env) (vectorEval third env) := by
  unfold determinant
  repeat first | rewrite [Sparse.eval_add] | rewrite [Sparse.eval_sub] | rewrite [Sparse.eval_mul]
  rfl

/-- The exact root-free two-variable period quotient along the original retained fiber. -/
public def expression (lifted : FaceLift prepared index weights)
    {first : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}
    (jet : PolynomialJet first) : RationalFunction 2 :=
  let gradient := gradient lifted first
  let hessian := hessian lifted jet
  let direction := clockDirection lifted
  let norm := dot gradient gradient
  let pivotSq := Sparse.pow (dot gradient direction) 2
  let frameSq := Sparse.pow (determinant (tangent lifted 0) (tangent lifted 1) direction) 2
  let auxiliary := Sparse.atom 1
  let reverse := (Sparse.constant 1).sub auxiliary
  ⟨(PolynomialJet.cofactorExpression gradient hessian).mul frameSq,
    norm.mul ((pivotSq.mul (Sparse.pow reverse 2)).add ((frameSq.mul norm).mul (Sparse.pow auxiliary 2)))⟩

/-- The compiled expression's denominator has the same exact original sample readback. -/
public theorem denominator_eval (sample : lifted.CrossingSample depth) (jet : PolynomialJet first)
    (auxiliary : Rational) :
    (expression lifted jet).denominator.eval (environment sample.bracket.interval.lower auxiliary) =
      Transversal.periodDenominator (PolynomialJet.gradient first 2 sample.point) lifted.clockDirection
        (lifted.chartTangent 0 sample.bracket.interval.lower)
        (lifted.chartTangent 1 sample.bracket.interval.lower) auxiliary := by
  unfold expression
  rw [Transversal.periodDenominator_def]
  repeat first
    | rewrite [Sparse.eval_mul]
    | rewrite [Sparse.eval_add]
    | rewrite [Sparse.eval_sub]
    | rewrite [Sparse.eval_pow]
    | rewrite [Sparse.eval_atom]
    | rewrite [Sparse.eval_constant]
  repeat first | rewrite [dot_eval] | rewrite [determinant_eval]
  repeat first | rewrite [gradient_eval sample] | rewrite [tangent_eval] | rewrite [clockDirection_eval]
  rewrite [environment_auxiliary]
  rfl

/-- The compiled expression's numerator pairs the same cached original jet and frame. -/
private theorem numerator_eval (sample : lifted.CrossingSample depth) (jet : PolynomialJet first)
    (auxiliary : Rational) :
    (expression lifted jet).numerator.eval (environment sample.bracket.interval.lower auxiliary) =
      Graph.pairing (jet.hessian 2 sample.point).adjugate (PolynomialJet.gradient first 2 sample.point)
        (PolynomialJet.gradient first 2 sample.point) *
      Vector3.determinant (lifted.chartTangent 0 sample.bracket.interval.lower)
        (lifted.chartTangent 1 sample.bracket.interval.lower) lifted.clockDirection ^ 2 := by
  unfold expression
  rewrite [Sparse.eval_mul, Sparse.eval_pow, determinant_eval]
  rewrite [tangent_eval, tangent_eval, clockDirection_eval]
  have cofactor : (PolynomialJet.cofactorExpression (gradient lifted first) (hessian lifted jet)).eval
      (environment sample.bracket.interval.lower auxiliary) =
    Graph.pairing (matrixEval (hessian lifted jet) (environment sample.bracket.interval.lower auxiliary)).adjugate
      (vectorEval (gradient lifted first) (environment sample.bracket.interval.lower auxiliary))
      (vectorEval (gradient lifted first) (environment sample.bracket.interval.lower auxiliary)) :=
    PolynomialJet.cofactorExpression_eval _ _ _
  rw [cofactor, hessian_eval sample, gradient_eval sample]

/-- At every sufficiently refined actual sample, the compiled quotient is the original signed period density. -/
public theorem expression_eval (sample : lifted.CrossingSample depth)
    (jet : PolynomialJet first) (sufficient : lifted.interiorDepth ≤ depth) (auxiliary : Rational) :
    (expression lifted jet).eval (environment sample.bracket.interval.lower auxiliary) =
      Transversal.periodDensity (PolynomialJet.gradient first 2 sample.point) lifted.clockDirection
        (lifted.chartTangent 0 sample.bracket.interval.lower)
        (lifted.chartTangent 1 sample.bracket.interval.lower) (jet.hessian 2 sample.point) auxiliary := by
  have positive := sample.gradient_dot_clockDirection_pos first sufficient
  have interior := sample.clock_interior sufficient
  have frame := lifted.chartFrame_ne_zero sample.bracket.interval.lower interior.1 interior.2
  rw [RationalFunction.eval, numerator_eval sample jet auxiliary, denominator_eval sample jet auxiliary]
  exact (Transversal.periodDensity_eq_quotient _ _ _ _ _ _ positive.ne' frame).symm

end FiberPeriod
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
