module

public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring

/-!
# Covered contractions of actual rational Jacobian fields

A retained rational map's Jacobian acts on the supplied original tangent.
The two actual polynomial contraction coordinates stay within the same
covered source box. The construction contracts the parameter domain to a
retained base point, rather than interpolating a matrix with the identity.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Gaussian.Basic (add_re add_im sub_re sub_im mul_re mul_im)
open Purelib.Data.Gaussian.Cast (ofCoordinate_re ofCoordinate_im)

namespace Expressions

/-- Contract the same actual retained Jacobian expressions with the supplied original tangent coordinates.

The original map, first-partial bank and Jacobian remain the parents.
Only the two requested rational linear combinations are constructed; no
map differential, derivative bank or physical curve is rebuilt.
-/
def tangent {map : RationalMap} (expressions : Expressions map) (vector : Point Rational) : RationalMap :=
  let matrix := expressions.jacobian
  let horizontal := RationalFunction.constant vector.x
  let vertical := RationalFunction.constant vector.y
  ⟨RationalFunction.add (RationalFunction.mul matrix.a horizontal) (RationalFunction.mul matrix.b vertical),
    RationalFunction.add (RationalFunction.mul matrix.c horizontal) (RationalFunction.mul matrix.d vertical)⟩

/-- The actual original map domain defines both same retained Jacobian contractions. -/
theorem tangent_defined {map : RationalMap} (expressions : Expressions map) (vector point : Point Rational)
    (defined : map.Defined point) : (expressions.tangent vector).Defined point := by
  have actual := expressions.jacobian_defined point defined
  constructor
  · exact RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ actual.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ actual.2.1 (RationalFunction.defined_constant _ _))
  · exact RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ actual.2.2.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ actual.2.2.2 (RationalFunction.defined_constant _ _))

/-- Both original quotient contractions read the same actual Jacobian action on the supplied tangent. -/
theorem tangent_eval {map : RationalMap} (expressions : Expressions map) (vector point : Point Rational)
    (defined : map.Defined point) :
    (expressions.tangent vector).eval point =
      Point.Vector.transform (Matrix2.RationalFunctions.eval
        (Point.environment point) expressions.jacobian) vector := by
  have actual := expressions.jacobian_defined point defined
  apply Point.ext
  · change (RationalFunction.add _ _).eval _ = _
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ actual.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ actual.2.1 (RationalFunction.defined_constant _ _)),
      RationalFunction.eval_mul, RationalFunction.eval_mul,
      RationalFunction.eval_constant, RationalFunction.eval_constant]
    rfl
  · change (RationalFunction.add _ _).eval _ = _
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ actual.2.2.1 (RationalFunction.defined_constant _ _))
      (RationalFunction.defined_mul _ _ _ actual.2.2.2 (RationalFunction.defined_constant _ _)),
      RationalFunction.eval_mul, RationalFunction.eval_mul,
      RationalFunction.eval_constant, RationalFunction.eval_constant]
    rfl

/-- Both retained tangent denominators read the actual products of their original Jacobian entry denominators. -/
theorem tangent_denominators {map : RationalMap} (expressions : Expressions map)
    (vector point : Point Rational) :
    (expressions.tangent vector).x.denominator.eval (Point.environment point) =
      expressions.jacobian.a.denominator.eval (Point.environment point) *
        expressions.jacobian.b.denominator.eval (Point.environment point) ∧
    (expressions.tangent vector).y.denominator.eval (Point.environment point) =
      expressions.jacobian.c.denominator.eval (Point.environment point) *
        expressions.jacobian.d.denominator.eval (Point.environment point) := by
  constructor
  all_goals
    change (Sparse.mul (Sparse.mul _ (Sparse.constant 1)) (Sparse.mul _ (Sparse.constant 1))).eval _ = _
    repeat first
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_constant]
    ring1

/-- Apply the same retained Jacobian along an actual point map to an independently supplied rational vector map.

The original Jacobian is read once. Its four requested quotient
compositions and the two original vector coordinates supply the actual
finite products and sums; no differential, frame or scan is rebuilt.
-/
def tangentAlong {map : RationalMap} (expressions : Expressions map) (points vectors : RationalMap) : RationalMap :=
  let matrix := expressions.jacobian
  let coordinates := Point.environment points
  let a := matrix.a.compose coordinates
  let b := matrix.b.compose coordinates
  let c := matrix.c.compose coordinates
  let d := matrix.d.compose coordinates
  let horizontal := vectors.x
  let vertical := vectors.y
  ⟨RationalFunction.add (RationalFunction.mul a horizontal) (RationalFunction.mul b vertical),
    RationalFunction.add (RationalFunction.mul c horizontal) (RationalFunction.mul d vertical)⟩

/-- An actual supplied point-map domain transports the original entry domain through its literal composition. -/
private theorem entry_defined (input : RationalFunction 2) (points : RationalMap) (point : Point Rational)
    (pointsDefined : points.Defined point) (defined : input.Defined (Point.environment (points.eval point))) :
    (input.compose (Point.environment points)).Defined (Point.environment point) :=
  RationalFunction.defined_compose input (Point.environment points) (Point.environment point)
    (points.coordinate_defined point pointsDefined)
    (RationalFunction.defined_congr input _ _ (points.coordinate_eval point) defined)

/-- Literal quotient composition reads the original entry at the same actual retained point-map image. -/
private theorem entry_eval (input : RationalFunction 2) (points : RationalMap) (point : Point Rational)
    (pointsDefined : points.Defined point) (defined : input.Defined (Point.environment (points.eval point))) :
    (input.compose (Point.environment points)).eval (Point.environment point) =
      input.eval (Point.environment (points.eval point)) :=
  (RationalFunction.eval_compose input (Point.environment points) (Point.environment point)
    (points.coordinate_defined point pointsDefined)
    (RationalFunction.defined_congr input _ _ (points.coordinate_eval point) defined)).trans
    (RationalFunction.eval_congr input _ _ (fun index => (points.coordinate_eval point index).symm))

/-- Genuine original point, vector and map domains define both retained variable-vector Jacobian contractions. -/
theorem tangentAlong_defined {map : RationalMap} (expressions : Expressions map) (points vectors : RationalMap)
    (point : Point Rational) (pointsDefined : points.Defined point) (vectorsDefined : vectors.Defined point)
    (defined : map.Defined (points.eval point)) : (expressions.tangentAlong points vectors).Defined point := by
  have actual := expressions.jacobian_defined (points.eval point) defined
  constructor
  · exact RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ (entry_defined _ points point pointsDefined actual.1) vectorsDefined.1)
      (RationalFunction.defined_mul _ _ _ (entry_defined _ points point pointsDefined actual.2.1) vectorsDefined.2)
  · exact RationalFunction.defined_add _ _ _
      (RationalFunction.defined_mul _ _ _ (entry_defined _ points point pointsDefined actual.2.2.1) vectorsDefined.1)
      (RationalFunction.defined_mul _ _ _ (entry_defined _ points point pointsDefined actual.2.2.2) vectorsDefined.2)

/-- Both original variable-vector quotient expressions read the same actual Jacobian action at the retained point.

All three domains are those of the original supplied maps. This identity
follows from their actual finite quotient operations and composition; no
geometric tangent reading or scanner relation is a premise.
-/
theorem tangentAlong_eval {map : RationalMap} (expressions : Expressions map) (points vectors : RationalMap)
    (point : Point Rational) (pointsDefined : points.Defined point) (vectorsDefined : vectors.Defined point)
    (defined : map.Defined (points.eval point)) :
    (expressions.tangentAlong points vectors).eval point =
      Point.Vector.transform
        (Matrix2.RationalFunctions.eval (Point.environment (points.eval point)) expressions.jacobian)
        (vectors.eval point) := by
  have actual := expressions.jacobian_defined (points.eval point) defined
  apply Point.ext
  · change (RationalFunction.add _ _).eval _ = _
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ (entry_defined _ points point pointsDefined actual.1) vectorsDefined.1)
      (RationalFunction.defined_mul _ _ _ (entry_defined _ points point pointsDefined actual.2.1) vectorsDefined.2),
      RationalFunction.eval_mul, RationalFunction.eval_mul,
      entry_eval _ points point pointsDefined actual.1, entry_eval _ points point pointsDefined actual.2.1]
    rfl
  · change (RationalFunction.add _ _).eval _ = _
    rewrite [RationalFunction.eval_add _ _ _
      (RationalFunction.defined_mul _ _ _ (entry_defined _ points point pointsDefined actual.2.2.1) vectorsDefined.1)
      (RationalFunction.defined_mul _ _ _ (entry_defined _ points point pointsDefined actual.2.2.2) vectorsDefined.2),
      RationalFunction.eval_mul, RationalFunction.eval_mul,
      entry_eval _ points point pointsDefined actual.2.2.1, entry_eval _ points point pointsDefined actual.2.2.2]
    rfl

/-- Actual variable-vector denominators retain every original composed entry and vector-denominator occurrence. -/
theorem tangentAlong_denominators {map : RationalMap} (expressions : Expressions map)
    (points vectors : RationalMap) (point : Point Rational) :
    (expressions.tangentAlong points vectors).x.denominator.eval (Point.environment point) =
      ((expressions.jacobian.a.compose (Point.environment points)).denominator.eval (Point.environment point) *
        vectors.x.denominator.eval (Point.environment point)) *
      ((expressions.jacobian.b.compose (Point.environment points)).denominator.eval (Point.environment point) *
        vectors.y.denominator.eval (Point.environment point)) ∧
    (expressions.tangentAlong points vectors).y.denominator.eval (Point.environment point) =
      ((expressions.jacobian.c.compose (Point.environment points)).denominator.eval (Point.environment point) *
        vectors.x.denominator.eval (Point.environment point)) *
      ((expressions.jacobian.d.compose (Point.environment points)).denominator.eval (Point.environment point) *
        vectors.y.denominator.eval (Point.environment point)) := by
  constructor
  all_goals
    change (Sparse.mul (Sparse.mul _ _) (Sparse.mul _ _)).eval _ = _
    repeat rewrite [Sparse.eval_mul]
    rfl

end Expressions

namespace Contraction

/-- The actual source point follows the same original affine edge and its radial path from the retained base point. -/
def point (base first last : Canonical) (parameters : Canonical) : Canonical :=
  Affine.line base (Affine.line first (last - first) parameters.im - base) parameters.re

/-- The zero radial side is the same retained original base point. -/
theorem initial (base first last : Canonical) (time : Rational) : point base first last ⟨0, time⟩ = base :=
  Affine.line_zero base _

/-- The unit radial side is the same original parameter-edge point. -/
theorem terminal (base first last : Canonical) (time : Rational) :
    point base first last ⟨1, time⟩ = Affine.line first (last - first) time :=
  Affine.line_one base _

/-- The original first edge parameter retains its SAME radial endpoint connector at every supplied radial time. -/
theorem point_start (base first last : Canonical) (scale : Rational) :
    point base first last ⟨scale, 0⟩ = Affine.line base (first - base) scale :=
  congrArg (fun target : Canonical => Affine.line base (target - base) scale) (Affine.line_zero first _)

/-- The original last edge parameter retains its SAME radial endpoint connector at every supplied radial time. -/
theorem point_finish (base first last : Canonical) (scale : Rational) :
    point base first last ⟨scale, 1⟩ = Affine.line base (last - base) scale :=
  congrArg (fun target : Canonical => Affine.line base (target - base) scale) (Affine.line_one first last)

/-- A repeated original edge vertex gives its SAME radial source segment independently of the corner-ray parameter. -/
theorem point_same (base vertex : Canonical) (parameters : Canonical) :
    point base vertex vertex parameters = Affine.line base (vertex - base) parameters.re := by
  have stationary : Affine.line vertex (vertex - vertex) parameters.im = vertex := by
    apply Canonical.ext
    all_goals
      dsimp only [Affine.line]
      simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, ofCoordinate_re, ofCoordinate_im]
      ring1
  exact congrArg (fun target : Canonical => Affine.line base (target - base) parameters.re) stationary

/-- Both actual affine segments remain inside the original box containing their supplied endpoints. -/
theorem inside (box : Box) (base first last : Canonical)
    (baseInside : box.Contains base) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (parameters : Canonical) (unit : Box.unit.Contains parameters) : box.Contains (point base first last parameters) :=
  Box.contains_line baseInside (Box.contains_line firstInside lastInside unit.2.2) ⟨unit.1, unit.2.1⟩

/-- Materialize the two actual polynomial contraction coordinates as the original rational map.

The source coordinates are the radial parameter and original edge
parameter. Every supplied base and endpoint coefficient is retained in
its actual polynomial expression, whose quotient denominator is one.
-/
def map (base first last : Canonical) : RationalMap :=
  let scale := Sparse.atom (0 : Fin 2)
  let time := Sparse.atom (1 : Fin 2)
  let firstX := Sparse.constant first.re
  let firstY := Sparse.constant first.im
  let baseX := Sparse.constant base.re
  let baseY := Sparse.constant base.im
  let alongX := Sparse.add firstX (Sparse.mul time (Sparse.constant (last.re - first.re)))
  let alongY := Sparse.add firstY (Sparse.mul time (Sparse.constant (last.im - first.im)))
  ⟨RationalFunction.ofPolynomial (Sparse.add baseX (Sparse.mul scale (Sparse.sub alongX baseX))),
    RationalFunction.ofPolynomial (Sparse.add baseY (Sparse.mul scale (Sparse.sub alongY baseY)))⟩

/-- Both original polynomial-coordinate quotients are defined at every supplied parameter point. -/
theorem defined (base first last : Canonical) (parameters : Point Rational) :
    (map base first last).Defined parameters :=
  ⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _⟩

/-- Every displayed contraction-coordinate denominator reads one at the original supplied parameter point. -/
theorem denominator (base first last : Canonical) (parameters : Point Rational) (axis : Fin 2) :
    (Point.environment (map base first last) axis).denominator.eval (Point.environment parameters) = 1 := by
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) axis
  · change (Sparse.constant (1 : Rational)).eval _ = 1
    exact Sparse.eval_constant _ _
  · change (Sparse.constant (1 : Rational)).eval _ = 1
    exact Sparse.eval_constant _ _

/-- The two actual retained contraction coordinates read the original nested affine source point. -/
theorem eval (base first last : Canonical) (parameters : Canonical) :
    (map base first last).eval (⟨parameters.re, parameters.im⟩ : Point Rational) =
      (⟨(point base first last parameters).re, (point base first last parameters).im⟩ : Point Rational) := by
  apply Point.ext
  all_goals
    dsimp only [RationalMap.eval, map]
    rewrite [RationalFunction.eval_ofPolynomial]
    repeat first
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
    rewrite [Point.environment_zero, Point.environment_one]
    dsimp only [point]
    simp only [Affine.line, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      ofCoordinate_re, ofCoordinate_im]
    ring1

/-- Retain the actual affine corner-ray field as two original polynomial quotients with unit denominators.

The second parameter is the original ray interpolation. The first
parameter remains free for the independently retained source contraction.
-/
def rays (left right : Point Rational) : RationalMap :=
  let time := Sparse.atom (1 : Fin 2)
  let complement := Sparse.sub (Sparse.constant 1) time
  ⟨RationalFunction.ofPolynomial (Sparse.add (Sparse.mul complement (Sparse.constant left.x))
      (Sparse.mul time (Sparse.constant right.x))),
    RationalFunction.ofPolynomial (Sparse.add (Sparse.mul complement (Sparse.constant left.y))
      (Sparse.mul time (Sparse.constant right.y)))⟩

/-- Both original affine ray-coordinate quotients are defined at every actual retained parameter point. -/
theorem rays_defined (left right : Point Rational) (parameters : Point Rational) :
    (rays left right).Defined parameters :=
  ⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _⟩

/-- Each actual retained ray-coordinate denominator reads one at the supplied original parameter point. -/
theorem rays_denominator (left right : Point Rational) (parameters : Point Rational) (axis : Fin 2) :
    (Point.environment (rays left right) axis).denominator.eval (Point.environment parameters) = 1 := by
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) axis
  · exact Sparse.eval_constant _ _
  · exact Sparse.eval_constant _ _

/-- The actual two polynomial ray tables read the original affine interpolation of the supplied corner rays. -/
theorem rays_eval (left right : Point Rational) (parameters : Point Rational) :
    (rays left right).eval parameters =
      ⟨(1 - parameters.y) * left.x + parameters.y * right.x,
        (1 - parameters.y) * left.y + parameters.y * right.y⟩ := by
  apply Point.ext
  all_goals
    dsimp only [RationalMap.eval, rays]
    rewrite [RationalFunction.eval_ofPolynomial]
    repeat first
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
    rewrite [Point.environment_one]
    rfl

/-- Each original contraction coordinate retains its exact supplied radial-affine quotient table.

The actual source and endpoint coefficients remain visible through this
readback while the original map factory stays opaque. The finite axis
eliminator reads the two original fields; no coordinate cache or
composition is reconstructed.
-/
theorem map_coordinate (base first last : Canonical) (axis : Fin 2) :
    Point.environment (map base first last) axis =
      let source := Point.environment (⟨base.re, base.im⟩ : Point Rational) axis
      let initial := Point.environment (⟨first.re, first.im⟩ : Point Rational) axis
      let terminal := Point.environment (⟨last.re, last.im⟩ : Point Rational) axis
      RationalFunction.ofPolynomial (Sparse.add (Sparse.constant source)
        (Sparse.mul (Sparse.atom 0) (Sparse.sub
          (Sparse.add (Sparse.constant initial)
            (Sparse.mul (Sparse.atom 1) (Sparse.constant (terminal - initial))))
          (Sparse.constant source)))) := by
  refine Fin.cases ?_ (fun next => Fin.cases ?_ (fun empty => Fin.elim0 empty) next) axis
  · rfl
  · rfl

end Contraction

end Purelib.Geometry.Plane.Point.RationalMap

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Expressions

open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The original variable-ray Jacobian constructor is the matrix action on its same composed entries.

The supplied expression, point-map and vector-map owners remain unchanged.
This whole factory equation exposes the original row operations without
exposing the builder body or constructing another map or coefficient bank.
-/
theorem tangentAlong_matrixAction {map : RationalMap} (expressions : Expressions map)
    (points vectors : RationalMap) :
    expressions.tangentAlong points vectors = RationalMap.matrixAction
      (Matrix2.map (fun coefficient => coefficient.compose (Point.environment points)) expressions.jacobian)
      vectors := by rfl

end Purelib.Geometry.Plane.Point.RationalMap.Expressions

end
