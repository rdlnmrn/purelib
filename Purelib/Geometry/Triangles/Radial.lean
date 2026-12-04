module

import Purelib.Geometry.Triangles.Containment
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Polynomial.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Composition

/-!
# Rational square coordinates of a closed triangle

The two polynomial coordinates are the original barycentric factors
`s * (1 - t)` and `s * t`. Their actual rational map has determinant `s`.
Every rational point of the unit triangle has a displayed rational square
preimage. Affine transport consumes supplied original forward and inverse
maps; the collapsed edge is retained without inverse-Jacobian admission.
-/

public section

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The two original polynomial barycentric factors share the retained scale atom. -/
private def polynomials : Point (Sparse Rational 2) :=
  let scale := Sparse.atom 0
  let time := Sparse.atom 1
  ⟨Sparse.mul scale (Sparse.sub (Sparse.constant 1) time), Sparse.mul scale time⟩

/-- Adopt the same two polynomial tables into their original rational map with one shared unit denominator. -/
def map : RationalMap :=
  let original := polynomials
  let denominator := Sparse.constant 1
  ⟨⟨original.x, denominator⟩, ⟨original.y, denominator⟩⟩

/-- Both original coordinate denominators are nonzero on the entire parameter plane. -/
theorem defined (point : Point Rational) : map.Defined point := by
  have nonzero : (Sparse.constant (arity := 2) (1 : Rational)).eval (Point.environment point) ≠ 0 := by
    rewrite [Sparse.eval_constant]
    exact (by decide : (1 : Rational) ≠ 0)
  exact ⟨nonzero, nonzero⟩

/-- The actual rational map reads its two original polynomial barycentric factors. -/
theorem eval (point : Point Rational) : map.eval point = ⟨point.x * (1 - point.y), point.x * point.y⟩ := by
  apply Point.ext <;>
    change (RationalFunction.ofPolynomial _).eval (Point.environment point) = _ <;>
    rewrite [RationalFunction.eval_ofPolynomial] <;>
    dsimp only [polynomials] <;>
    simp only [-eq_self, -iff_self, Sparse.eval_mul, Sparse.eval_sub, Sparse.eval_constant,
      Sparse.eval_atom, Point.environment_zero, Point.environment_one]
  all_goals rfl

/-- The original scale-zero edge is the same actual first vertex at every chord time. -/
theorem eval_zero (time : Rational) : map.eval ⟨0, time⟩ = ⟨0, 0⟩ := by
  rewrite [eval]
  apply Point.ext <;> change (0 : Rational) * _ = 0 <;> ring1

/-- The actual scale atom reads its original sparse coordinate derivative. -/
private theorem atom_partial (environment : Fin 2 → Rational) (coordinate direction : Fin 2) :
    (Sparse.derivative direction (Sparse.atom coordinate)).eval environment =
      if coordinate = direction then 1 else 0 :=
  (RationalFunction.derivative_eval_ofPolynomial direction environment (Sparse.atom coordinate)).symm.trans
    (RationalFunction.derivative_eval_coordinate environment coordinate direction)

/-- Genuine quotient partials of the original coordinate bank read the ordered radial Jacobian. -/
theorem jacobian (expressions : RationalMap.Expressions map) (point : Point Rational) :
    Matrix.RationalFunctions.eval (Point.environment point) expressions.jacobian =
      ⟨1 - point.y, -point.x, point.y, point.x⟩ := by
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  all_goals
    change ((expressions.first.get _).get _).eval (Point.environment point) = _
    rewrite [expressions.first_eq]
  all_goals
    first | rewrite [Point.environment_zero] | rewrite [Point.environment_one]
    change ((RationalFunction.ofPolynomial _).derivative _).eval (Point.environment point) = _
    rewrite [RationalFunction.derivative_eval_ofPolynomial]
    dsimp only [polynomials]
    simp only [-eq_self, -iff_self, Sparse.eval_partial_mul, Sparse.eval_partial_sub,
      Sparse.eval_partial_constant, atom_partial, Sparse.eval_sub, Sparse.eval_constant,
      Sparse.eval_atom, Point.environment_zero, Point.environment_one,
      ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1

/-- A retained coordinate atom has zero ordered second partial in every actual coordinate environment. -/
private theorem atom_second (environment : Fin 2 → Rational) (outer inner coordinate : Fin 2) :
    (((Sparse.atom coordinate : Sparse Rational 2).derivative inner).derivative outer).eval environment = 0 := by
  have cases : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases cases outer with rfl | rfl <;>
    rcases cases inner with rfl | rfl <;>
    rcases cases coordinate with rfl | rfl <;>
    change (0 : Rational) = 0 <;> rfl

/-- The actual radial Jacobian variation reads the original ordered formal second-partial bank.

The same source point and expression cache are retained, including the
collapsed edge. This is a formal polynomial readback and asserts no inverse
Jacobian, source metric admission or positive determinant there.
-/
theorem jacobianDerivative (expressions : RationalMap.Expressions map) (point : Point Rational)
    (direction : Fin 2) :
    Matrix.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get direction) =
      if direction = 0 then ⟨0, -1, 0, 1⟩ else ⟨-1, 0, 1, 0⟩ := by
  have cases : direction = 0 ∨ direction = 1 :=
    (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) direction
  rcases cases with rfl | rfl
  all_goals
    simp only [-eq_self, -iff_self, ite_eq_left (show (0 : Fin 2) = 0 from rfl),
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    rewrite [expressions.jacobianDerivatives_eq]
    apply Matrix.ext
  all_goals
    change (((expressions.second.get _).get _).get _).eval (Point.environment point) = _
    rewrite [expressions.second_eq, expressions.first_eq]
  all_goals
    first | rewrite [Point.environment_zero] | rewrite [Point.environment_one]
    change (((RationalFunction.ofPolynomial _).derivative _).derivative _).eval _ = _
    rewrite [RationalFunction.derivative_eval_second_ofPolynomial]
    dsimp only [polynomials]
    simp only [-eq_self, -iff_self, Sparse.eval_partial_second_mul, Sparse.eval_partial_second_sub,
      Sparse.eval_partial_second_constant, atom_second,
      Sparse.eval_partial_sub, Sparse.eval_partial_constant, atom_partial, Sparse.eval_sub,
      Sparse.eval_constant, Sparse.eval_atom, Point.environment_zero, Point.environment_one,
      ite_eq_left (show (0 : Fin 2) = 0 from rfl), ite_eq_left (show (1 : Fin 2) = 1 from rfl),
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    ring1

/-- The original retained determinant reads the actual scale, including the collapsed edge. -/
theorem determinant (expressions : RationalMap.Expressions map) (point : Point Rational) :
    expressions.determinant.eval (Point.environment point) = point.x := by
  rewrite [expressions.determinant_eval point (defined point), jacobian]
  change (1 - point.y) * point.x - (-point.x) * point.y = point.x
  ring1

/-- Numeric inverse-Jacobian data are admitted precisely away from the actual collapsed scale. -/
theorem admitted (expressions : RationalMap.Expressions map) (point : Point Rational) (nonzero : point.x ≠ 0) :
    expressions.Admitted point := by
  refine ⟨defined point, ?_⟩
  rewrite [determinant]
  exact nonzero

/-- The same original determinant forbids numeric inverse-Jacobian admission on the collapsed edge. -/
theorem collapsed (expressions : RationalMap.Expressions map) (time : Rational) :
    ¬ expressions.Admitted ⟨0, time⟩ := by
  intro admission
  exact admission.2 (determinant expressions ⟨0, time⟩)

/-- Coordinate inequalities characterize original nonnegative barycentric membership in the unit triangle. -/
theorem contains_iff (point : Point Rational) :
    LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ ↔
      0 ≤ point.x ∧ 0 ≤ point.y ∧ point.x + point.y ≤ 1 := by
  constructor
  · intro member
    obtain ⟨a, b, c, lowerA, lowerB, lowerC, total, original⟩ := member
    have first : b = point.x := by
      have reading := congrArg Point.x original
      change a * 0 + b * 1 + c * 0 = point.x at reading
      exact (show b = a * 0 + b * 1 + c * 0 by ring1).trans reading
    have second : c = point.y := by
      have reading := congrArg Point.y original
      change a * 0 + b * 0 + c * 1 = point.y at reading
      exact (show c = a * 0 + b * 0 + c * 1 by ring1).trans reading
    refine ⟨first ▸ lowerB, second ▸ lowerC, ?_⟩
    have bound := Arithmetic.add_le_add_direct lowerA (Basic.le_refl (b + c))
    rewrite [Fraction.Field.zero_add] at bound
    calc
      point.x + point.y = b + c := by rewrite [first, second]; rfl
      _ ≤ a + (b + c) := bound
      _ = 1 := (show a + (b + c) = a + b + c by ring1).trans total
  · intro inside
    refine LiesOnTriangle.ofWeights point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩
      (1 - (point.x + point.y)) point.x point.y
      (Arithmetic.sub_nonneg_direct inside.2.2) inside.1 inside.2.1 (by ring1) ?_
    apply Point.ext <;> dsimp only [Point.Affine.affineCombinationThree] <;> ring1

/-- Every original point of the unit square maps into the same closed unit triangle. -/
theorem contains (point : Point Rational) (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1)
    (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    LiesOnTriangle (map.eval point) ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ := by
  apply (contains_iff _).mpr
  rewrite [eval]
  refine ⟨Arithmetic.mul_nonneg_direct scaleLower (Arithmetic.sub_nonneg_direct timeUpper),
    Arithmetic.mul_nonneg_direct scaleLower timeLower, ?_⟩
  change point.x * (1 - point.y) + point.x * point.y ≤ 1
  rewrite [show point.x * (1 - point.y) + point.x * point.y = point.x by ring1]
  exact scaleUpper

/-- Compute the actual rational scale and chord time, with a specified value at the collapsed vertex. -/
def coordinates (point : Point Rational) : Point Rational :=
  let scale := point.x + point.y
  ⟨scale, if scale = 0 then 0 else point.y / scale⟩

/-- Every original unit-triangle point has a constructed bounded preimage in the original parameter square. -/
theorem covers (point : Point Rational) (member : LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩) :
    0 ≤ (coordinates point).x ∧ (coordinates point).x ≤ 1 ∧
      0 ≤ (coordinates point).y ∧ (coordinates point).y ≤ 1 ∧ map.eval (coordinates point) = point := by
  rewrite [eval]
  have inside := (contains_iff point).mp member
  have lower := Arithmetic.add_le_add_direct inside.1 inside.2.1
  rewrite [show (0 : Rational) + 0 = 0 by ring1] at lower
  dsimp only [coordinates]
  change 0 ≤ point.x + point.y ∧ point.x + point.y ≤ 1 ∧
    0 ≤ (if point.x + point.y = 0 then 0 else point.y / (point.x + point.y)) ∧
      (if point.x + point.y = 0 then 0 else point.y / (point.x + point.y)) ≤ 1 ∧ _
  by_cases zero : point.x + point.y = 0
  · simp only [-eq_self, -iff_self, ite_eq_left zero]
    refine ⟨lower, inside.2.2, by decide, by decide, ?_⟩
    have firstBound := Arithmetic.add_le_add_direct (Basic.le_refl point.x) inside.2.1
    have secondBound := Arithmetic.add_le_add_direct inside.1 (Basic.le_refl point.y)
    rewrite [show point.x + (0 : Rational) = point.x by ring1, zero] at firstBound
    rewrite [Fraction.Field.zero_add, zero] at secondBound
    have first := Basic.le_antisymm _ _ firstBound inside.1
    have second := Basic.le_antisymm _ _ secondBound inside.2.1
    change (⟨(point.x + point.y) * (1 - 0), (point.x + point.y) * 0⟩ : Point Rational) = point
    rewrite [zero]
    apply Point.ext
    · exact (show (0 : Rational) * (1 - 0) = 0 by ring1).trans first.symm
    · exact (show (0 : Rational) * 0 = 0 by ring1).trans second.symm
  · simp only [-eq_self, -iff_self, ite_eq_right zero]
    have positive : 0 < point.x + point.y := lt_of_le_of_ne lower (Ne.symm zero)
    refine ⟨lower, inside.2.2, Fraction.Order.Field.div_nonneg_direct inside.2.1 lower, ?_, ?_⟩
    · apply (Fraction.Order.Field.div_le_iff_pos positive).mpr
      rewrite [Fraction.Field.one_mul]
      have bound := Arithmetic.add_le_add_direct inside.1 (Basic.le_refl point.y)
      rewrite [Fraction.Field.zero_add] at bound
      exact bound
    · have cancellation := Fraction.Field.div_mul_cancel_of_ne point.y (point.x + point.y) zero
      apply Point.ext
      · change (point.x + point.y) * (1 - point.y / (point.x + point.y)) = point.x
        calc
          _ = point.x + point.y - (point.y / (point.x + point.y)) * (point.x + point.y) := by ring1
          _ = point.x := by rewrite [cancellation]; ring1
      · change (point.x + point.y) * (point.y / (point.x + point.y)) = point.y
        rewrite [Fraction.Field.mul_comm (point.x + point.y), cancellation]
        rfl

/-- The actual coordinate inverse recovers both supplied parameters whenever the scale is nonzero. -/
theorem coordinates_eval (point : Point Rational) (nonzero : point.x ≠ 0) :
    coordinates (map.eval point) = point := by
  rewrite [eval]
  dsimp only [coordinates]
  have total : point.x * (1 - point.y) + point.x * point.y = point.x := by ring1
  rewrite [total, ite_eq_right nonzero]
  apply Point.ext
  · rfl
  · change point.x * point.y / point.x = point.y
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    ring1

/-- Compose the original radial coordinate owner with a supplied original affine map. -/
def ofAffine (linear : RationalMap) : RationalMap := linear.compose map

/-- Original coordinate-domain evidence suffices on the entire forward radial map. -/
theorem ofAffine_defined (linear : RationalMap) (point : Point Rational)
    (defined : linear.Defined (map.eval point)) : (ofAffine linear).Defined point :=
  RationalMap.compose_defined linear map point (Radial.defined point) defined

/-- The actual composite map reads the same retained affine map at its original barycentric factors. -/
theorem ofAffine_eval (linear : RationalMap) (point : Point Rational)
    (defined : linear.Defined (map.eval point)) :
    (ofAffine linear).eval point = linear.eval (map.eval point) :=
  RationalMap.compose_eval linear map point (Radial.defined point) defined

/-- The genuine composite Jacobian consumes both supplied original derivative banks. -/
theorem ofAffine_jacobian (matrix : Matrix Rational) (offset : Point Rational)
    {linear : RationalMap} (original : linear = RationalMap.Affine.ofMatrix matrix offset)
    (linearPartials : RationalMap.Expressions linear) (radialPartials : RationalMap.Expressions map)
    (partials : RationalMap.Expressions (ofAffine linear)) (point : Point Rational) :
    Matrix.RationalFunctions.eval (Point.environment point) partials.jacobian =
      Matrix.mul matrix ⟨1 - point.y, -point.x, point.y, point.x⟩ := by
  have domain : linear.Defined (map.eval point) := original ▸ RationalMap.Affine.defined matrix offset _
  have reading := RationalMap.Expressions.jacobian_compose linearPartials radialPartials partials point
    (defined point) domain
  rewrite [RationalMap.Affine.jacobian matrix offset original linearPartials, jacobian] at reading
  exact reading

/-- The actual affine triangle determinant is the original oriented area times the retained scale. -/
theorem ofAffine_determinant (matrix : Matrix Rational) (offset : Point Rational)
    {linear : RationalMap} (original : linear = RationalMap.Affine.ofMatrix matrix offset)
    (linearPartials : RationalMap.Expressions linear) (radialPartials : RationalMap.Expressions map)
    (partials : RationalMap.Expressions (ofAffine linear)) (point : Point Rational) :
    partials.determinant.eval (Point.environment point) = point.x * matrix.determinant := by
  have domain : linear.Defined (map.eval point) := original ▸ RationalMap.Affine.defined matrix offset _
  have reading := RationalMap.Expressions.determinant_compose linearPartials radialPartials partials point
    (defined point) domain
  rewrite [RationalMap.Affine.determinant matrix offset original linearPartials, determinant] at reading
  exact reading.trans (Fraction.Field.mul_comm _ _)

/-- The original affine radial image belongs to the triangle of the same three original affine vertex images. -/
theorem ofAffine_contains (matrix : Matrix Rational) (offset : Point Rational)
    {linear : RationalMap} (original : linear = RationalMap.Affine.ofMatrix matrix offset)
    (point : Point Rational) (scaleLower : 0 ≤ point.x) (scaleUpper : point.x ≤ 1)
    (timeLower : 0 ≤ point.y) (timeUpper : point.y ≤ 1) :
    LiesOnTriangle ((ofAffine linear).eval point)
      (linear.eval ⟨0, 0⟩) (linear.eval ⟨1, 0⟩) (linear.eval ⟨0, 1⟩) := by
  cases original
  rewrite [ofAffine_eval _ _ (RationalMap.Affine.defined matrix offset _)]
  exact RationalMap.Affine.contains_image matrix offset (contains point scaleLower scaleUpper timeLower timeUpper)

/-- Apply the supplied original inverse coordinate map once before computing rational radial coordinates. -/
def affineCoordinates (inverse : RationalMap) (point : Point Rational) : Point Rational :=
  coordinates (inverse.eval point)

/-- Genuine affine inverse coordinates give every original triangle point its bounded rational square preimage.

The two original maps remain indices through their construction equations.
Only the supplied inverse map is evaluated by `affineCoordinates`; inverse
matrices and original coordinate expressions are not reconstructed there.
-/
theorem ofAffine_covers (matrix : Matrix.Invertible Rational) (offset : Point Rational)
    {linear inverse : RationalMap} (original : linear = RationalMap.Affine.ofMatrix matrix.matrix offset)
    (inverseOriginal : inverse = RationalMap.Affine.ofMatrix matrix.inverse.matrix
      (Point.Vector.transform matrix.inverse.matrix (Point.Vector.opposite offset)))
    (point : Point Rational)
    (member : LiesOnTriangle point (linear.eval ⟨0, 0⟩) (linear.eval ⟨1, 0⟩) (linear.eval ⟨0, 1⟩)) :
    0 ≤ (affineCoordinates inverse point).x ∧ (affineCoordinates inverse point).x ≤ 1 ∧
      0 ≤ (affineCoordinates inverse point).y ∧ (affineCoordinates inverse point).y ≤ 1 ∧
        (ofAffine linear).eval (affineCoordinates inverse point) = point := by
  have inverseAfter (coordinate : Point Rational) : inverse.eval (linear.eval coordinate) = coordinate := by
    rewrite [original, inverseOriginal]
    exact RationalMap.Affine.inverse_after matrix offset coordinate
  have afterInverse : linear.eval (inverse.eval point) = point := by
    rewrite [original, inverseOriginal]
    exact RationalMap.Affine.after_inverse matrix offset point
  have image := RationalMap.Affine.contains_image matrix.inverse.matrix
    (Point.Vector.transform matrix.inverse.matrix (Point.Vector.opposite offset)) member
  rewrite [← inverseOriginal, inverseAfter, inverseAfter, inverseAfter] at image
  have covered := covers (inverse.eval point) image
  refine ⟨covered.1, covered.2.1, covered.2.2.1, covered.2.2.2.1, ?_⟩
  rewrite [ofAffine_eval _ _ (original ▸ RationalMap.Affine.defined matrix.matrix offset _)]
  exact (congrArg linear.eval covered.2.2.2.2).trans afterInverse

/-- The retained affine inverse reads the original noncollapsed square parameters after the same forward map. -/
theorem affineCoordinates_eval (matrix : Matrix.Invertible Rational) (offset : Point Rational)
    {linear inverse : RationalMap} (original : linear = RationalMap.Affine.ofMatrix matrix.matrix offset)
    (inverseOriginal : inverse = RationalMap.Affine.ofMatrix matrix.inverse.matrix
      (Point.Vector.transform matrix.inverse.matrix (Point.Vector.opposite offset)))
    (point : Point Rational) (nonzero : point.x ≠ 0) :
    affineCoordinates inverse ((ofAffine linear).eval point) = point := by
  dsimp only [affineCoordinates]
  rewrite [ofAffine_eval _ _ (original ▸ RationalMap.Affine.defined matrix.matrix offset _), original, inverseOriginal,
    RationalMap.Affine.inverse_after]
  exact coordinates_eval point nonzero

/-- The retained composite Jacobian partial reads the same affine matrix times the original radial partial.

The supplied expression banks retain their genuine formal second partials.
The original second chain rule and zero affine Hessian derive this reading
on the whole parameter plane, including the singular collapsed edge.
-/
theorem ofAffine_jacobianDerivative (matrix : Matrix Rational) (offset : Point Rational)
    {linear : RationalMap} (original : linear = RationalMap.Affine.ofMatrix matrix offset)
    (linearPartials : RationalMap.Expressions linear) (radialPartials : RationalMap.Expressions map)
    (partials : RationalMap.Expressions (ofAffine linear)) (point : Point Rational) (direction : Fin 2) :
    Matrix.RationalFunctions.eval (Point.environment point) (partials.jacobianDerivatives.get direction) =
      Matrix.mul matrix (Matrix.RationalFunctions.eval (Point.environment point)
        (radialPartials.jacobianDerivatives.get direction)) := by
  have domain : linear.Defined (map.eval point) := original ▸ RationalMap.Affine.defined matrix offset _
  have second (previous component : Fin 2) :
      (((partials.second.get direction).get previous).get component).eval (Point.environment point) =
        ((linearPartials.first.get 0).get component).eval (Point.environment (map.eval point)) *
          (((radialPartials.second.get direction).get previous).get 0).eval (Point.environment point) +
        ((linearPartials.first.get 1).get component).eval (Point.environment (map.eval point)) *
          (((radialPartials.second.get direction).get previous).get 1).eval (Point.environment point) := by
    have actual := RationalMap.Expressions.second_compose linearPartials radialPartials partials point
      (defined point) domain direction previous component
    rewrite [RationalMap.Affine.second matrix offset original linearPartials _ 0 0 component,
      RationalMap.Affine.second matrix offset original linearPartials _ 1 0 component,
      RationalMap.Affine.second matrix offset original linearPartials _ 0 1 component,
      RationalMap.Affine.second matrix offset original linearPartials _ 1 1 component] at actual
    exact actual.trans (by ring1)
  have outer := RationalMap.Affine.jacobian matrix offset original linearPartials (map.eval point)
  rewrite [linearPartials.jacobian_eq] at outer
  have aa := congrArg Matrix.a outer
  have ab := congrArg Matrix.b outer
  have ac := congrArg Matrix.c outer
  have ad := congrArg Matrix.d outer
  change ((linearPartials.first.get 0).get 0).eval (Point.environment (map.eval point)) = matrix.a at aa
  change ((linearPartials.first.get 1).get 0).eval (Point.environment (map.eval point)) = matrix.b at ab
  change ((linearPartials.first.get 0).get 1).eval (Point.environment (map.eval point)) = matrix.c at ac
  change ((linearPartials.first.get 1).get 1).eval (Point.environment (map.eval point)) = matrix.d at ad
  rewrite [partials.jacobianDerivatives_eq, radialPartials.jacobianDerivatives_eq]
  apply Matrix.ext
  · exact (second 0 0).trans (by rewrite [aa, ab]; rfl)
  · exact (second 1 0).trans (by rewrite [aa, ab]; rfl)
  · exact (second 0 1).trans (by rewrite [ac, ad]; rfl)
  · exact (second 1 1).trans (by rewrite [ac, ad]; rfl)

/-- Each retained original radial coordinate has the same literal unit denominator table. -/
theorem coordinate_denominator (component : Fin 2) :
    (Point.environment map component).denominator = Sparse.constant 1 := by
  refine Fin.cases ?_ (fun tail => Fin.cases ?_ (fun empty => nomatch empty) tail) component
  all_goals rfl

/-- Radial composition preserves genuine original unit coordinate denominators, including the collapsed edge.

This exact coefficient readback uses the supplied original outer-coordinate
equations and the same original radial map. It assumes no inverse map,
metric admission or scalar positivity at any parameter point.
-/
theorem ofAffine_coordinate_denominator (linear : RationalMap)
    (unit : ∀ component, (Point.environment linear component).denominator = Sparse.constant 1)
    (component : Fin 2) : (Point.environment (ofAffine linear) component).denominator = Sparse.constant 1 := by
  change (Point.environment (linear.compose map) component).denominator = Sparse.constant 1
  rewrite [RationalMap.coordinate_compose,
    RationalFunction.compose_of_unit_coordinates _ _ coordinate_denominator]
  change (Point.environment linear component).denominator.compose
    (fun index => (Point.environment map index).numerator) = Sparse.constant 1
  rewrite [unit component, Sparse.compose_constant]
  rfl

end Purelib.Geometry.Triangles.Radial

namespace Purelib.Geometry.Triangles.Radial

open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order

/-- Compute the three original barycentric coefficients of a retained radial parameter once. -/
def weights (parameter : Point Rational) : Rational × Rational × Rational :=
  ⟨1 - parameter.x, parameter.x * (1 - parameter.y), parameter.x * parameter.y⟩

/-- The complete coefficient tuple contains the same original scale and chord-time factors. -/
theorem weights_factory (parameter : Point Rational) : weights parameter =
    ⟨1 - parameter.x, parameter.x * (1 - parameter.y), parameter.x * parameter.y⟩ := by rfl

/-- Genuine unit-square bounds make all three retained radial coefficients nonnegative. -/
theorem weights_nonnegative (parameter : Point Rational)
    (scaleLower : 0 ≤ parameter.x) (scaleUpper : parameter.x ≤ 1)
    (timeLower : 0 ≤ parameter.y) (timeUpper : parameter.y ≤ 1) :
    0 ≤ (weights parameter).1 ∧ 0 ≤ (weights parameter).2.1 ∧ 0 ≤ (weights parameter).2.2 := by
  rewrite [weights_factory]
  exact ⟨Arithmetic.sub_nonneg_direct scaleUpper,
    Arithmetic.mul_nonneg_direct scaleLower (Arithmetic.sub_nonneg_direct timeUpper),
    Arithmetic.mul_nonneg_direct scaleLower timeLower⟩

/-- The original radial coefficients sum to one, including the collapsed edge. -/
theorem weights_normalized (parameter : Point Rational) :
    (weights parameter).1 + (weights parameter).2.1 + (weights parameter).2.2 = 1 := by
  rewrite [weights_factory]
  change (1 - parameter.x) + parameter.x * (1 - parameter.y) + parameter.x * parameter.y = 1
  ring1

/-- Every parameter on the collapsed edge retains exactly the first-vertex coefficients. -/
theorem weights_zero (time : Rational) : weights ⟨0, time⟩ = ⟨1, 0, 0⟩ := by
  rewrite [weights_factory]
  apply Prod.ext
  · change (1 : Rational) - 0 = 1
    ring1
  · apply Prod.ext <;> change (0 : Rational) * _ = 0 <;> ring1

end Purelib.Geometry.Triangles.Radial
