module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial
public import Purelib.Geometry.Plane.Point.RationalMap.Polynomial
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Quadrant
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Original polynomial coordinates of the triangle contraction

The original scale and chord-time atoms supply two retained polynomial
barycentric factors. Both actual map components consume those same factors
and one common unit denominator. Genuine sparse partials identify the same
triangle contraction and its ordered Jacobian; no region integral is assigned.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map

open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Retain two actual polynomial component tables built from the same original barycentric factor caches. -/
@[expose] def polynomials (index : Quadrant) : Point (Sparse Rational 2) :=
  let scale := Sparse.atom 0
  let time := Sparse.atom 1
  let first := Sparse.mul scale (Sparse.sub (Sparse.constant 1) time)
  let second := Sparse.mul scale time
  let axis := Quadrant.axis index
  let next := Quadrant.axis (Quadrant.next index)
  ⟨Sparse.add (Sparse.mul (Sparse.constant axis.x) first) (Sparse.mul (Sparse.constant next.x) second),
    Sparse.add (Sparse.mul (Sparse.constant axis.y) first) (Sparse.mul (Sparse.constant next.y) second)⟩

/-- Adopt the same two polynomial coordinate tables into the original rational map with one shared unit denominator. -/
@[expose] def ofQuadrant (index : Quadrant) : RationalMap :=
  let original := polynomials index
  let denominator := Sparse.constant 1
  ⟨⟨original.x, denominator⟩, ⟨original.y, denominator⟩⟩

/-- Both original rational coordinate owners consume that same retained unit denominator. -/
theorem denominator_eq (index : Quadrant) :
    (ofQuadrant index).x.denominator = (ofQuadrant index).y.denominator := rfl

/-- The same actual triangle map retains both of its literal original unit denominator tables. -/
theorem unit_denominators (index : Quadrant) : (ofQuadrant index).UnitDenominators := ⟨rfl, rfl⟩

/-- The actual original polynomial component tables read the same original triangle contraction. -/
theorem polynomials_eval (index : Quadrant) (point : Point Rational) :
    (⟨(polynomials index).x.eval (Point.environment point),
      (polynomials index).y.eval (Point.environment point)⟩ : Point Rational) =
      Radial.parameterize index point.x point.y := by
  rewrite [parameterize_readback]
  apply Point.ext <;>
    dsimp only [polynomials, Triangle.parameterize, Affine.affineCombinationThree] <;>
    simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_sub,
      Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero, Point.environment_one] <;> ring1

/-- The same actual rational map is defined on the entire original parameter plane. -/
theorem defined (index : Quadrant) (point : Point Rational) : (ofQuadrant index).Defined point := by
  have nonzero : (Sparse.constant (arity := 2) (1 : Rational)).eval (Point.environment point) ≠ 0 := by
    rewrite [Sparse.eval_constant]
    exact (by decide : (1 : Rational) ≠ 0)
  exact ⟨nonzero, nonzero⟩

/-- The actual converted rational-map owner reads the same original contraction at the original source point. -/
theorem eval (index : Quadrant) (point : Point Rational) :
    (ofQuadrant index).eval point = Radial.parameterize index point.x point.y := by
  have original := polynomials_eval index point
  apply Point.ext
  · change (polynomials index).x.eval (Point.environment point) /
      (Sparse.constant (arity := 2) 1).eval (Point.environment point) = _
    rewrite [Sparse.eval_constant, Fraction.Field.div_eq_mul_inv_direct,
      show (1 : Rational)⁻¹ = 1 by decide, Fraction.Field.mul_one_direct]
    exact congrArg Point.x original
  · change (polynomials index).y.eval (Point.environment point) /
      (Sparse.constant (arity := 2) 1).eval (Point.environment point) = _
    rewrite [Sparse.eval_constant, Fraction.Field.div_eq_mul_inv_direct,
      show (1 : Rational)⁻¹ = 1 by decide, Fraction.Field.mul_one_direct]
    exact congrArg Point.y original

/-- The actual original coordinate atom reads its genuine sparse partial. -/
private theorem atom_partial (environment : Fin 2 → Rational) (coordinate direction : Fin 2) :
    (Sparse.derivative direction (Sparse.atom coordinate)).eval environment =
      if coordinate = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction environment (Sparse.atom coordinate)).symm.trans
    (RationalFunction.derivative_eval_coordinate environment coordinate direction)

/-- The polynomial component partial retains its original axis coefficients and both factor derivatives. -/
private theorem component_partial (first second : Rational) (point : Point Rational) (direction : Fin 2) :
    (Sparse.derivative direction (Sparse.add
      (Sparse.mul (Sparse.constant first) (Sparse.mul (Sparse.atom 0)
        (Sparse.sub (Sparse.constant 1) (Sparse.atom 1))))
      (Sparse.mul (Sparse.constant second) (Sparse.mul (Sparse.atom 0) (Sparse.atom 1))))).eval
        (Point.environment point) =
      first * ((if (0 : Fin 2) = direction then 1 else 0) * (1 - point.y) -
        point.x * (if (1 : Fin 2) = direction then 1 else 0)) +
      second * ((if (0 : Fin 2) = direction then 1 else 0) * point.y +
        point.x * (if (1 : Fin 2) = direction then 1 else 0)) := by
  simp only [-eq_self, -iff_self, Sparse.eval_partial_add, Sparse.eval_partial_mul,
    Sparse.eval_partial_sub, Sparse.eval_partial_constant, atom_partial, Sparse.eval_mul,
    Sparse.eval_sub, Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero, Point.environment_one]
  ring1

/-- The true first coordinate-direction map variation is the same original chord point. -/
theorem scale_partial (index : Quadrant) (point : Point Rational) :
    (⟨((ofQuadrant index).x.derivative 0).eval (Point.environment point),
      ((ofQuadrant index).y.derivative 0).eval (Point.environment point)⟩ : Point Rational) =
      chord index point.y := by
  apply Point.ext <;>
    change ((RationalFunction.ofPolynomial _).derivative 0).eval (Point.environment point) = _ <;>
    rewrite [RationalFunction.derivative_eval_ofPolynomial] <;>
    dsimp only [polynomials] <;>
    rewrite [component_partial, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] <;>
    dsimp only [chord, Triangle.parameterize, Affine.affineCombinationThree] <;> ring1

/-- The true second coordinate-direction map variation is scale times the original axis-chord displacement. -/
theorem time_partial (index : Quadrant) (point : Point Rational) :
    (⟨((ofQuadrant index).x.derivative 1).eval (Point.environment point),
      ((ofQuadrant index).y.derivative 1).eval (Point.environment point)⟩ : Point Rational) =
      Point.Vector.scale point.x (Point.Vector.displacement (Quadrant.axis index)
        (Quadrant.axis (Quadrant.next index))) := by
  apply Point.ext <;>
    change ((RationalFunction.ofPolynomial _).derivative 1).eval (Point.environment point) = _ <;>
    rewrite [RationalFunction.derivative_eval_ofPolynomial] <;>
    dsimp only [polynomials] <;>
    rewrite [component_partial, ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_left rfl] <;>
    dsimp only [Point.Vector.scale, Point.Vector.displacement] <;> ring1

/-- Read the ordered geometric Jacobian from its same original chord and scaled original chord displacement. -/
@[expose] def jacobian (index : Quadrant) (point : Point Rational) : Matrix Rational :=
  let first := chord index point.y
  let second := Point.Vector.scale point.x
    (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)))
  ⟨first.x, second.x, first.y, second.y⟩

/-- Any supplied original actual expression bank reads that same ordered polynomial-map Jacobian. -/
theorem jacobian_eval (index : Quadrant) (expressions : RationalMap.Expressions (ofQuadrant index))
    (point : Point Rational) :
    Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian = jacobian index point := by
  have scale := scale_partial index point
  have time := time_partial index point
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  · change ((expressions.first.get 0).get 0).eval (Point.environment point) = (chord index point.y).x
    rewrite [expressions.first_eq, Point.environment_zero]
    exact congrArg Point.x scale
  · change ((expressions.first.get 1).get 0).eval (Point.environment point) =
      (Point.Vector.scale point.x
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)))).x
    rewrite [expressions.first_eq, Point.environment_zero]
    exact congrArg Point.x time
  · change ((expressions.first.get 0).get 1).eval (Point.environment point) = (chord index point.y).y
    rewrite [expressions.first_eq, Point.environment_one]
    exact congrArg Point.y scale
  · change ((expressions.first.get 1).get 1).eval (Point.environment point) =
      (Point.Vector.scale point.x
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index)))).y
    rewrite [expressions.first_eq, Point.environment_one]
    exact congrArg Point.y time

/-- The same genuine ordered triangle Jacobian has the original scale as determinant. -/
theorem jacobian_determinant (index : Quadrant) (point : Point Rational) :
    (jacobian index point).determinant = point.x := by
  dsimp only [jacobian, Matrix.determinant, Point.Vector.scale, Point.Vector.displacement, chord]
  rewrite [Triangle.parameterize_readback, Quadrant.next_axis]
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;>
    dsimp only [Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two, Quadrant.rotate_three,
      Quadrant.axis] <;> ring1

/-- The actual retained original map determinant reads the same supplied original scale coordinate. -/
theorem determinant_eval (index : Quadrant) (expressions : RationalMap.Expressions (ofQuadrant index))
    (point : Point Rational) : expressions.determinant.eval (Point.environment point) = point.x := by
  rewrite [expressions.determinant_eval point (defined index point), jacobian_eval, jacobian_determinant]
  rfl

/-- Every positive original scale admits that same actual expression bank, including both chord-time endpoints. -/
theorem admitted (index : Quadrant) (expressions : RationalMap.Expressions (ofQuadrant index))
    (point : Point Rational) (scalePositive : 0 < point.x) : expressions.Admitted point := by
  refine ⟨defined index point, ?_⟩
  rewrite [determinant_eval]
  exact scalePositive.ne'

/-- The same actual original polynomial-map owner sends its unit square into the original triangle. -/
theorem contains (index : Quadrant) (point : Point Rational)
    (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1) (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    Triangle.Contains index ((ofQuadrant index).eval point) := by
  rewrite [eval]
  exact Radial.contains index point.x point.y scaleLower scaleUpper timeLower timeUpper

/-- Every original rational triangle point has the same constructed inverse in its original actual polynomial map. -/
theorem covers (index : Quadrant) (original : Point Rational) (inside : Triangle.Contains index original) :
    (ofQuadrant index).eval (coordinates index original) = original := by
  rewrite [eval]
  exact (Radial.covers index original inside).2.2.2.2

/-- The actual original inverse reads both original nonzero-scale map parameters. -/
theorem coordinates_eval (index : Quadrant) (point : Point Rational) (nonzero : point.x ≠ 0) :
    coordinates index ((ofQuadrant index).eval point) = point := by
  rewrite [eval, coordinates_parameterize index point.x point.y nonzero]
  rfl

/-- Store the four original quadrant polynomial-map owners once in their original finite vector. -/
@[expose] def ofQuadrants : Data.Vector RationalMap 4 := vectorOfFn ofQuadrant

/-- Each retained bounded map occurrence reads its original same-quadrant construction. -/
theorem ofQuadrants_get (index : Quadrant) : ofQuadrants.get index = ofQuadrant index :=
  vectorOfFn_apply _ index

/-- The original polynomial map sends every strict unit-square parameter to its genuine open disk sector. -/
theorem strict_contains (index : Quadrant) (point : Point Rational)
    (scalePositive : 0 < point.x) (scaleUpper : point.x < 1)
    (timePositive : 0 < point.y) (timeUpper : point.y < 1) :
    Sector.StrictContains index ((ofQuadrant index).eval point) := by
  rewrite [eval]
  exact Radial.strict_contains index point.x point.y scalePositive scaleUpper timePositive timeUpper

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Radial.Map
