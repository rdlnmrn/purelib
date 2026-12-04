module

public import Purelib.Geometry.Surfaces.Atlas
public import Purelib.Geometry.Triangles.Containment
import Purelib.Geometry.Triangles.Radial
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.RationalFunctions.Multivariate.Differential
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Tactic.Ring

/-! # Rational square coordinates for the part of a triangle with largest first weight -/

public section

namespace Purelib.Geometry.Triangles.BarycentricSquare

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment environment_zero environment_one)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The complementary first barycentric coordinate of a unit-triangle point. -/
@[expose] def first (point : Point Rational) : Rational := 1 - (point.x + point.y)

/-- The first barycentric weight is at least both other nonnegative original weights. -/
@[expose] def Region (point : Point Rational) : Prop :=
  0 ≤ point.x ∧ 0 ≤ point.y ∧ point.x ≤ first point ∧ point.y ≤ first point

/-- The exact unit-square parameter domain in plane coordinates. -/
abbrev Domain (point : Point Rational) := 0 ≤ point.x ∧ point.x ≤ 1 ∧ 0 ≤ point.y ∧ point.y ≤ 1

/-- The polynomial denominator of the original forward square chart. -/
private def sum : Sparse Rational 2 := Sparse.add (Sparse.add (Sparse.constant 1) (Sparse.atom 0)) (Sparse.atom 1)

/-- The polynomial denominator of the original inverse square chart. -/
private def complement : Sparse Rational 2 :=
  Sparse.sub (Sparse.constant 1) (Sparse.add (Sparse.atom 0) (Sparse.atom 1))

/-- The projective normalizer sends (u,v) to the two normalized weights (u,v)/(1+u+v). -/
def map : RationalMap := ⟨⟨Sparse.atom 0, sum⟩, ⟨Sparse.atom 1, sum⟩⟩

/-- The inverse chart divides both remaining weights by the largest first weight. -/
def inverse : RationalMap :=
  ⟨⟨Sparse.atom 0, complement⟩, ⟨Sparse.atom 1, complement⟩⟩

/-- The forward normalization reads the actual sum of the three displayed weights. -/
private theorem sum_eval (point : Point Rational) : sum.eval (environment point) = 1 + point.x + point.y := by
  unfold sum
  rewrite [Sparse.eval_add, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, Sparse.eval_atom, environment_zero, environment_one]
  rfl

/-- The inverse denominator is the same first barycentric weight. -/
private theorem complement_eval (point : Point Rational) : complement.eval (environment point) = first point := by
  unfold complement first
  rewrite [Sparse.eval_sub, Sparse.eval_add, Sparse.eval_constant,
    Sparse.eval_atom, Sparse.eval_atom, environment_zero, environment_one]
  rfl

/-- Read the two original normalized coordinate quotients. -/
theorem map_eval (point : Point Rational) :
    map.eval point = ⟨point.x / (1 + point.x + point.y), point.y / (1 + point.x + point.y)⟩ := by
  apply Point.ext
  · change (Sparse.atom 0 : Sparse Rational 2).eval (environment point) /
      sum.eval (environment point) = point.x / (1 + point.x + point.y)
    rewrite [Sparse.eval_atom, environment_zero, sum_eval]
    rfl
  · change (Sparse.atom 1 : Sparse Rational 2).eval (environment point) /
      sum.eval (environment point) = point.y / (1 + point.x + point.y)
    rewrite [Sparse.eval_atom, environment_one, sum_eval]
    rfl

/-- Read the same two inverse ratios at their original largest first weight. -/
theorem inverse_eval (point : Point Rational) :
    inverse.eval point = ⟨point.x / first point, point.y / first point⟩ := by
  apply Point.ext
  · change (Sparse.atom 0 : Sparse Rational 2).eval (environment point) /
      complement.eval (environment point) = point.x / (first point)
    rewrite [Sparse.eval_atom, environment_zero, complement_eval]
    rfl
  · change (Sparse.atom 1 : Sparse Rational 2).eval (environment point) /
      complement.eval (environment point) = point.y / (first point)
    rewrite [Sparse.eval_atom, environment_one, complement_eval]
    rfl

/-- The exact forward denominator lies between one and three on the original closed square. -/
theorem map_denominator_bounds (point : Point Rational) (member : Domain point) :
    1 ≤ 1 + point.x + point.y ∧ 1 + point.x + point.y ≤ 3 := by
  exact ⟨(show (1 : Rational) = 1 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) member.1) member.2.2.1),
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Basic.le_refl _) member.2.1)
      member.2.2.2).trans_eq (by ring1)⟩

/-- Each actual native coordinate denominator is at least one on the closed square. -/
theorem map_coordinate_denominator (point : Point Rational) (inside : Domain point) (coordinate : Fin 2) :
    1 ≤ (environment map coordinate).denominator.eval (environment point) := by
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) coordinate with rfl | rfl <;>
    change (1 : Rational) ≤ sum.eval (environment point) <;> rw [sum_eval] <;>
    exact (map_denominator_bounds point inside).1

/-- A largest barycentric weight is at least one third over the entire retained region. -/
theorem first_floor (point : Point Rational) (member : Region point) : (1 : Rational) / 3 ≤ first point := by
  apply (Field.div_le_iff_pos (by decide : (0 : Rational) < 3)).mpr
  have sum := Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct (Basic.le_refl (first point)) member.2.2.1) member.2.2.2
  exact (show (1 : Rational) = first point + point.x + point.y by unfold first; ring1).trans_le
    (sum.trans_eq (by ring1))

/-- Both actual forward numerator and denominator coordinates are defined on the whole square. -/
theorem map_defined (point : Point Rational) (member : Domain point) : map.Defined point := by
  have bound := (map_denominator_bounds point member).1
  have positive := (show (0 : Rational) < 1 by decide).trans_le bound
  constructor <;> change sum.eval (environment point) ≠ 0 <;> rewrite [sum_eval] <;> exact positive.ne'

/-- Both inverse coordinate quotients are defined at every retained triangular point. -/
theorem inverse_defined (point : Point Rational) (member : Region point) : inverse.Defined point := by
  have bound := first_floor point member
  have positive := (show (0 : Rational) < 1 / 3 by decide).trans_le bound
  constructor <;> change complement.eval (environment point) ≠ 0 <;> rewrite [complement_eval] <;> exact positive.ne'

/-- The square image's first coordinate is the reciprocal of the same forward normalizer. -/
theorem first_map (point : Point Rational) (member : Domain point) :
    first (map.eval point) = 1 / (1 + point.x + point.y) := by
  let scale := 1 + point.x + point.y
  have positive : 0 < scale := (show (0 : Rational) < 1 by decide).trans_le (map_denominator_bounds point member).1
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  rewrite [map_eval, first]
  change (1 - (point.x / scale + point.y / scale)) * scale = 1 / scale * scale
  calc
    _ = scale - (point.x / scale * scale + point.y / scale * scale) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne',
        Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne',
        Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
      unfold scale
      ring1

/-- Every original square point maps into the region with largest first barycentric coordinate. -/
theorem map_mem (point : Point Rational) (member : Domain point) : Region (map.eval point) := by
  have scale := (show (0 : Rational) < 1 by decide).trans_le (map_denominator_bounds point member).1
  have firstEq := first_map point member
  have upper {value : Rational} (atMostOne : value ≤ 1) :
      value / (1 + point.x + point.y) ≤ 1 / (1 + point.x + point.y) := by
    apply (Field.div_le_iff_pos scale).mpr
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ scale.ne']
    exact atMostOne
  rewrite [Region, firstEq, map_eval]
  exact ⟨Field.div_nonneg_direct member.1 scale.le, Field.div_nonneg_direct member.2.2.1 scale.le,
    upper member.2.1, upper member.2.2.2⟩

/-- The actual inverse ratios are between zero and one. -/
theorem inverse_mem (point : Point Rational) (member : Region point) : Domain (inverse.eval point) := by
  have scale := (show (0 : Rational) < 1 / 3 by decide).trans_le (first_floor point member)
  rewrite [inverse_eval]
  refine ⟨Field.div_nonneg_direct member.1 scale.le, ?_, Field.div_nonneg_direct member.2.1 scale.le, ?_⟩
  · exact (Field.div_le_iff_pos scale).mpr (member.2.2.1.trans_eq (by ring1))
  · exact (Field.div_le_iff_pos scale).mpr (member.2.2.2.trans_eq (by ring1))

/-- Dividing two weights normalized by the same positive scale recovers their original ratio. -/
private theorem ratio (value scale : Rational) (positive : 0 < scale) :
    (value / scale) / (1 / scale) = value := by
  have reciprocal := Field.div_pos_direct (by decide : (0 : Rational) < 1) positive
  apply Fraction.Field.mul_right_cancel_of_ne reciprocal.ne'
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ reciprocal.ne']
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  calc
    _ = value * 1 := by ring1
    _ = value * ((1 / scale) * scale) := by rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']; rfl
    _ = _ := by ring1

/-- The inverse square chart recovers every parameter in the actual closed square. -/
theorem inverse_after (point : Point Rational) (member : Domain point) : inverse.eval (map.eval point) = point := by
  have scale := (show (0 : Rational) < 1 by decide).trans_le (map_denominator_bounds point member).1
  rewrite [inverse_eval, first_map point member, map_eval]
  exact Point.ext (ratio _ _ scale) (ratio _ _ scale)

/-- The original normalization recovers every point with largest first barycentric coordinate. -/
theorem after_inverse (point : Point Rational) (member : Region point) : map.eval (inverse.eval point) = point := by
  have scale := (show (0 : Rational) < 1 / 3 by decide).trans_le (first_floor point member)
  have normalizer : 1 + point.x / first point + point.y / first point = 1 / first point := by
    apply Fraction.Field.mul_right_cancel_of_ne scale.ne'
    calc
      _ = first point + point.x / first point * first point + point.y / first point * first point := by ring1
      _ = _ := by
        rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ scale.ne', Fraction.Field.div_mul_cancel_of_ne _ _ scale.ne',
          Fraction.Field.div_mul_cancel_of_ne _ _ scale.ne']
        unfold first
        ring1
  rewrite [map_eval, inverse_eval]
  change (⟨(point.x / first point) / _, (point.y / first point) / _⟩ : Point Rational) = point
  rewrite [normalizer]
  exact Point.ext (ratio _ _ scale) (ratio _ _ scale)

/-- The two rational coordinate maps give an original atlas chart with genuine bounded inverses. -/
theorem chart : Chart map.eval inverse.eval Domain Region :=
  ⟨map_mem, inverse_mem, inverse_after, after_inverse⟩

/-- The gradient of the actual normalizing polynomial has both coordinate values one. -/
private theorem sum_partial (point : Point Rational) (direction : Fin 2) :
    (Sparse.derivative direction sum).eval (environment point) = 1 := by
  have atom (component : Fin 2) : (Sparse.derivative direction (Sparse.atom component)).eval (environment point) =
      if component = direction then 1 else 0 :=
    (RationalFunction.derivative_eval_ofPolynomial direction (environment point) _).symm.trans
      (RationalFunction.derivative_eval_coordinate (environment point) component direction)
  unfold sum
  rewrite [Sparse.eval_partial_add, Sparse.eval_partial_add, Sparse.eval_partial_constant, atom, atom]
  have choice : direction = 0 ∨ direction = 1 := (by decide : ∀ d : Fin 2, d = 0 ∨ d = 1) direction
  rcases choice with rfl | rfl <;> decide

/-- An original coordinate quotient has the exact first partial of the retained projective chart. -/
private theorem map_partial (point : Point Rational) (direction component : Fin 2) :
    ((RationalFunction.derivative direction ⟨Sparse.atom component, sum⟩)).eval (environment point) =
      let q := 1 + point.x + point.y
      ((if component = direction then 1 else 0) * q - environment point component) / (q * q) := by
  have atom : (Sparse.derivative direction (Sparse.atom component)).eval (environment point) =
      if component = direction then 1 else 0 :=
    (RationalFunction.derivative_eval_ofPolynomial direction (environment point) _).symm.trans
      (RationalFunction.derivative_eval_coordinate (environment point) component direction)
  rewrite [RationalFunction.eval_derivative]
  change ((Sparse.derivative direction (Sparse.atom component)).eval (environment point) *
    sum.eval (environment point) - (Sparse.atom component).eval (environment point) *
      (Sparse.derivative direction sum).eval (environment point)) /
        (sum.eval (environment point) * sum.eval (environment point)) = _
  rewrite [atom, sum_eval, Sparse.eval_atom, sum_partial, mul_one]
  rfl

/-- Every actual retained Jacobian cache reads the original project's quotient-rule partials. -/
theorem jacobian (expressions : RationalMap.Expressions map) (point : Point Rational) :
    let q := 1 + point.x + point.y
    Matrix.RationalFunctions.eval (environment point) expressions.jacobian =
      ⟨(q - point.x) / (q * q), -point.x / (q * q), -point.y / (q * q), (q - point.y) / (q * q)⟩ := by
  intro q
  rewrite [expressions.jacobian_eq]
  apply Matrix.ext
  · change ((expressions.first.get 0).get 0).eval (environment point) = _
    rewrite [expressions.first_eq]
    have exactPartial := map_partial point 0 0
    rw [ite_eq_left (rfl : (0 : Fin 2) = 0), environment_zero] at exactPartial
    change _ = (1 * q - point.x) / (q * q) at exactPartial
    rw [one_mul] at exactPartial
    exact exactPartial
  · change ((expressions.first.get 1).get 0).eval (environment point) = _
    rewrite [expressions.first_eq]
    have exactPartial := map_partial point 1 0
    rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1), environment_zero] at exactPartial
    change _ = (0 * q - point.x) / (q * q) at exactPartial
    rw [zero_mul] at exactPartial
    exact exactPartial.trans (congrArg (fun x => x / (q * q)) (by ring1))
  · change ((expressions.first.get 0).get 1).eval (environment point) = _
    rewrite [expressions.first_eq]
    have exactPartial := map_partial point 0 1
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), environment_one] at exactPartial
    change _ = (0 * q - point.y) / (q * q) at exactPartial
    rw [zero_mul] at exactPartial
    exact exactPartial.trans (congrArg (fun x => x / (q * q)) (by ring1))
  · change ((expressions.first.get 1).get 1).eval (environment point) = _
    rewrite [expressions.first_eq]
    have exactPartial := map_partial point 1 1
    rw [ite_eq_left (rfl : (1 : Fin 2) = 1), environment_one] at exactPartial
    change _ = (1 * q - point.y) / (q * q) at exactPartial
    rw [one_mul] at exactPartial
    exact exactPartial

/-- The actual forward Jacobian determinant is the reciprocal cube of the original normalizer. -/
theorem determinant (expressions : RationalMap.Expressions map) (point : Point Rational) (inside : Domain point) :
    let q := 1 + point.x + point.y
    expressions.determinant.eval (environment point) = 1 / (q * q * q) := by
  intro q
  have positive : 0 < q := (show (0 : Rational) < 1 by decide).trans_le (map_denominator_bounds point inside).1
  have second := Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne'
  have third := Fraction.Field.mul_ne_zero_direct second positive.ne'
  have fourth := Fraction.Field.mul_ne_zero_direct second second
  rewrite [expressions.determinant_eval point (map_defined point inside), jacobian expressions point]
  change (q - point.x) / (q * q) * ((q - point.y) / (q * q)) -
    (-point.x / (q * q) * (-point.y / (q * q))) = 1 / (q * q * q)
  apply Fraction.Field.mul_right_cancel_of_ne fourth
  calc
    _ = ((q - point.x) / (q * q) * (q * q)) * ((q - point.y) / (q * q) * (q * q)) -
        (-point.x / (q * q) * (q * q)) * (-point.y / (q * q) * (q * q)) := by ring1
    _ = q := by
      repeat rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ second]
      unfold q
      ring1
    _ = (1 / (q * q * q) * (q * q * q)) * q := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ third]
      ring1
    _ = _ := by ring1

/-- The actual Jacobian determinant has the uniform rational floor one over twenty-seven. -/
theorem determinant_floor (expressions : RationalMap.Expressions map) (point : Point Rational)
    (inside : Domain point) : (1 : Rational) / 27 ≤ expressions.determinant.eval (environment point) := by
  let q := 1 + point.x + point.y
  have upper : q ≤ 3 := (map_denominator_bounds point inside).2
  have positive : 0 < q := (show (0 : Rational) < 1 by decide).trans_le (map_denominator_bounds point inside).1
  have square := Arithmetic.mul_le_mul_of_nonneg_left_direct upper positive.le
  have squareUpper : q * q ≤ 3 * 3 :=
    square.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct upper (by decide))
  have cubeUpper : q * q * q ≤ 27 :=
    ((Arithmetic.mul_le_mul_of_nonneg_right_direct squareUpper positive.le).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide))).trans_eq (by decide)
  rewrite [determinant expressions point inside]
  exact Field.div_le_div_of_nonneg_left_direct (by decide)
    (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive positive) positive) cubeUpper

/-- The original unit-square chart determinant is at most one. -/
theorem determinant_upper (expressions : RationalMap.Expressions map) (point : Point Rational)
    (inside : Domain point) : expressions.determinant.eval (environment point) ≤ 1 := by
  let q := 1 + point.x + point.y
  have bound : 1 ≤ q := (map_denominator_bounds point inside).1
  have positive : 0 < q := (show (0 : Rational) < 1 by decide).trans_le bound
  have square : 1 ≤ q * q := (show (1 : Rational) = 1 * 1 by decide).trans_le
    (Arithmetic.mul_le_mul_direct bound bound (by decide) positive.le)
  have cube : 1 ≤ q * q * q := (show (1 : Rational) = 1 * 1 by decide).trans_le
    (Arithmetic.mul_le_mul_direct square bound (by decide) (Arithmetic.mul_nonneg_direct positive.le positive.le))
  rw [determinant expressions point inside]
  apply (Field.div_le_iff_pos (Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct positive positive) positive)).mpr
  rwa [one_mul]

/-- Cyclically move the first barycentric coordinate to the last position. -/
@[expose] def rotate (point : Point Rational) : Point Rational := ⟨point.y, first point⟩

/-- The subsequent first weight was the previous second weight. -/
theorem rotate_first (point : Point Rational) : first (rotate point) = point.x := by
  change 1 - (point.y + (1 - (point.x + point.y))) = point.x
  ring1

/-- Normalize the first, second or third original vertex to the first coordinate. -/
@[expose] def atVertex (vertex : Fin 3) (point : Point Rational) : Point Rational :=
  Fin.cases point (fun next => Fin.cases (rotate point)
    (fun final => Fin.cases (rotate (rotate point)) (fun empty => nomatch empty) final) next) vertex

/-- Select a largest original barycentric coordinate by three finite rational comparisons.

Ties lie on exact shared quadrilateral boundaries. The resulting bounded
cell index and its original coordinate inequality are retained together.
-/
def choose (point : Point Rational)
    (inside : LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩) :
    {vertex : Fin 3 // Region (atVertex vertex point)} := by
  have weights := (Radial.contains_iff point).mp inside
  have firstNonnegative : 0 ≤ first point := Arithmetic.sub_nonneg_direct weights.2.2
  have third (firstLe : first point ≤ point.y) (secondLe : point.x ≤ point.y) :
      Region (atVertex 2 point) := by
    change 0 ≤ first point ∧ 0 ≤ first (rotate point) ∧
      first point ≤ first (rotate (rotate point)) ∧ first (rotate point) ≤ first (rotate (rotate point))
    have read : first (rotate (rotate point)) = point.y := rotate_first (rotate point)
    rewrite [read, rotate_first]
    exact ⟨firstNonnegative, weights.1, firstLe, secondLe⟩
  if firstBelowSecond : first point ≤ point.x then
    if secondBelowThird : point.x ≤ point.y then
      exact ⟨2, third (firstBelowSecond.trans secondBelowThird) secondBelowThird⟩
    else
      refine ⟨1, ?_⟩
      change 0 ≤ point.y ∧ 0 ≤ first point ∧ point.y ≤ first (rotate point) ∧ first point ≤ first (rotate point)
      rewrite [rotate_first]
      exact ⟨weights.2.1, firstNonnegative, le_of_not_ge secondBelowThird, firstBelowSecond⟩
  else if firstBelowThird : first point ≤ point.y then
    exact ⟨2, third firstBelowThird ((le_of_not_ge firstBelowSecond).trans firstBelowThird)⟩
  else
    exact ⟨0, weights.1, weights.2.1, le_of_not_ge firstBelowSecond, le_of_not_ge firstBelowThird⟩

/-- The first-weight quadrilateral lies in the original unit triangle. -/
theorem region_triangle (point : Point Rational) (member : Region point) :
    LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ :=
  (Radial.contains_iff point).mpr ⟨member.1, member.2.1,
    Arithmetic.le_of_sub_nonneg_direct (member.1.trans member.2.2.1)⟩

/-- The third cyclic rotation recovers the same original triangular coordinates. -/
theorem rotate_three (point : Point Rational) : rotate (rotate (rotate point)) = point := by
  apply Point.ext
  · exact rotate_first point
  · exact rotate_first (rotate point)

/-- Cyclic rotation maps the original unit triangle to itself. -/
private theorem rotate_mem (point : Point Rational) (inside : LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩) :
    LiesOnTriangle (rotate point) ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ := by
  have weights := (Radial.contains_iff point).mp inside
  apply (Radial.contains_iff (rotate point)).mpr
  refine ⟨weights.2.1, Arithmetic.sub_nonneg_direct weights.2.2, ?_⟩
  change point.y + first point ≤ 1
  have read : point.y + first point = 1 - point.x := by unfold first; ring1
  rewrite [read]
  exact (Arithmetic.sub_le_sub_left_direct weights.1 1).trans_eq (by ring1)

/-- All three choices of first vertex preserve the actual same unit triangular domain. -/
theorem atVertex_mem (vertex : Fin 3) (point : Point Rational)
    (inside : LiesOnTriangle point ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩) :
    LiesOnTriangle (atVertex vertex point) ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl
  · exact inside
  · exact rotate_mem point inside
  · exact rotate_mem (rotate point) (rotate_mem point inside)

/-- The inverse cyclic rotation of an original vertex label. -/
@[expose] def reverseVertex (vertex : Fin 3) : Fin 3 :=
  Fin.cases 0 (fun next => Fin.cases 2 (fun final => Fin.cases 1 (fun empty => nomatch empty) final) next) vertex

/-- The inverse original cyclic order restores the original native point. -/
theorem atVertex_reverse (vertex : Fin 3) (point : Point Rational) :
    atVertex (reverseVertex vertex) (atVertex vertex point) = point := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl
  · rfl
  · exact rotate_three point
  · exact rotate_three point

/-- The original cyclic order after its inverse restores the same native point. -/
theorem reverse_atVertex (vertex : Fin 3) (point : Point Rational) :
    atVertex vertex (atVertex (reverseVertex vertex) point) = point := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl
  · rfl
  · exact rotate_three point
  · exact rotate_three point

/-- The literal affine coordinate transformation for each original cyclic order. -/
def rotation (vertex : Fin 3) : RationalMap :=
  let affine := RationalMap.Affine.ofMatrix
  Fin.cases (affine ⟨1, 0, 0, 1⟩ ⟨0, 0⟩)
    (fun next => Fin.cases (affine ⟨0, 1, -1, -1⟩ ⟨0, 1⟩)
      (fun final => Fin.cases (affine ⟨-1, -1, 1, 0⟩ ⟨1, 0⟩) (fun empty => nomatch empty) final) next) vertex

/-- The original cyclic choice is exactly an affine map with its own retained original table. -/
theorem rotation_affine (vertex : Fin 3) :
    ∃ matrix : Matrix Rational, ∃ offset : Point Rational,
      rotation vertex = RationalMap.Affine.ofMatrix matrix offset := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl
  · exact ⟨⟨1, 0, 0, 1⟩, ⟨0, 0⟩, rfl⟩
  · exact ⟨⟨0, 1, -1, -1⟩, ⟨0, 1⟩, rfl⟩
  · exact ⟨⟨-1, -1, 1, 0⟩, ⟨1, 0⟩, rfl⟩

/-- Original cyclic coordinate changes are defined on the entire rational plane. -/
theorem rotation_defined (vertex : Fin 3) (point : Point Rational) : (rotation vertex).Defined point := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl <;>
    exact RationalMap.Affine.defined _ _ _

/-- Each cyclic affine coordinate keeps its original unit denominator. -/
theorem rotation_coordinate_denominator (vertex : Fin 3) (point : Point Rational) (coordinate : Fin 2) :
    (environment (rotation vertex) coordinate).denominator.eval (environment point) = 1 := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl <;>
    change (environment (RationalMap.Affine.ofMatrix _ _) coordinate).denominator.eval (environment point) = 1 <;>
    rw [RationalMap.Affine.coordinate_denominator, Sparse.eval_constant]

/-- The actual rational coordinate change is the original cyclic barycentric order. -/
theorem rotation_eval (vertex : Fin 3) (point : Point Rational) :
    (rotation vertex).eval point = atVertex vertex point := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl
  · rw [show rotation 0 = RationalMap.Affine.ofMatrix ⟨1, 0, 0, 1⟩ ⟨0, 0⟩ from rfl, RationalMap.Affine.eval]
    apply Point.ext <;>
      dsimp only [atVertex, Fin.cases_zero, Point.Affine.translationPoint, Point.Vector.transform] <;> ring1
  · rw [show rotation 1 = RationalMap.Affine.ofMatrix ⟨0, 1, -1, -1⟩ ⟨0, 1⟩ from rfl, RationalMap.Affine.eval]
    change _ = rotate point
    apply Point.ext
    · change 0 * point.x + 1 * point.y + 0 = point.y
      ring1
    · change (-1) * point.x + (-1) * point.y + 1 = 1 - (point.x + point.y)
      ring1
  · rw [show rotation 2 = RationalMap.Affine.ofMatrix ⟨-1, -1, 1, 0⟩ ⟨1, 0⟩ from rfl, RationalMap.Affine.eval]
    change _ = rotate (rotate point)
    rw [show rotate (rotate point) = ⟨first point, point.x⟩ from Point.ext rfl (rotate_first point)]
    apply Point.ext
    · change (-1) * point.x + (-1) * point.y + 1 = 1 - (point.x + point.y)
      ring1
    · change 1 * point.x + 0 * point.y + 0 = point.x
      ring1

/-- Map the original closed square into the chosen largest-weight quadrilateral. -/
@[expose] def vertexMap (vertex : Fin 3) : RationalMap := (rotation (reverseVertex vertex)).compose map

/-- The true inverse normalizes the chosen barycentric weight before the original coordinate ratio. -/
def vertexInverse (vertex : Fin 3) : RationalMap := inverse.compose (rotation vertex)

/-- The original vertex map is defined throughout the closed square. -/
theorem vertexMap_defined (vertex : Fin 3) (point : Point Rational) (inside : Domain point) :
    (vertexMap vertex).Defined point :=
  RationalMap.compose_defined _ _ _ (map_defined point inside) (rotation_defined _ _)

/-- A cyclic choice preserves the unit floor of the actual unreduced chart denominators. -/
theorem vertexMap_coordinate_denominator (vertex : Fin 3) (point : Point Rational) (inside : Domain point)
    (coordinate : Fin 2) : 1 ≤ (environment (vertexMap vertex) coordinate).denominator.eval (environment point) := by
  rw [vertexMap, RationalMap.coordinate_compose]
  have outer :
      (environment (rotation (reverseVertex vertex)) coordinate).denominator.eval
        (fun index => (environment map index).eval (environment point)) = 1 := by
    rw [Sparse.eval_congr _ _ _ (fun index => (map.coordinate_eval point index).symm)]
    exact rotation_coordinate_denominator _ _ _
  exact outer.symm.trans_le (RationalFunction.compose_denominator_lower _ _ _
    (map_coordinate_denominator point inside) ((by decide : (0 : Rational) ≤ 1).trans_eq outer.symm))

/-- The vertex inverse is defined throughout the exact original quadrilateral. -/
theorem vertexInverse_defined (vertex : Fin 3) (point : Point Rational) (inside : Region (atVertex vertex point)) :
    (vertexInverse vertex).Defined point :=
  RationalMap.compose_defined _ _ _ (rotation_defined _ _)
    (inverse_defined _ ((rotation_eval vertex point).symm ▸ inside))

/-- The actual square image reorders the same original barycentric normalizer. -/
theorem vertexMap_eval (vertex : Fin 3) (point : Point Rational) (inside : Domain point) :
    (vertexMap vertex).eval point = atVertex (reverseVertex vertex) (map.eval point) :=
  (RationalMap.compose_eval _ _ _ (map_defined point inside) (rotation_defined _ _)).trans (rotation_eval _ _)

/-- The actual inverse chart reads the original selected coordinate ratio. -/
theorem vertexInverse_eval (vertex : Fin 3) (point : Point Rational) (inside : Region (atVertex vertex point)) :
    (vertexInverse vertex).eval point = inverse.eval (atVertex vertex point) :=
  (RationalMap.compose_eval _ _ _ (rotation_defined _ _)
    (inverse_defined _ ((rotation_eval vertex point).symm ▸ inside))).trans (congrArg inverse.eval (rotation_eval _ _))

/-- Each original rational square chart is a true atlas chart on its chosen largest-weight quadrilateral. -/
theorem vertexChart (vertex : Fin 3) :
    Chart (vertexMap vertex).eval (vertexInverse vertex).eval Domain (fun point => Region (atVertex vertex point)) := by
  have image (point : Point Rational) (inside : Domain point) :
      Region (atVertex vertex ((vertexMap vertex).eval point)) := by
    rewrite [vertexMap_eval vertex point inside, reverse_atVertex]
    exact map_mem point inside
  refine ⟨image, ?_, ?_, ?_⟩
  · intro point inside
    rewrite [vertexInverse_eval vertex point inside]
    exact inverse_mem _ inside
  · intro point inside
    rewrite [vertexInverse_eval vertex _ (image point inside), vertexMap_eval vertex point inside, reverse_atVertex]
    exact inverse_after point inside
  · intro point inside
    have inverseInside : Domain ((vertexInverse vertex).eval point) :=
      (vertexInverse_eval vertex point inside).symm ▸ inverse_mem _ inside
    rewrite [vertexMap_eval vertex _ inverseInside, vertexInverse_eval vertex point inside, after_inverse _ inside]
    exact atVertex_reverse vertex point

/-- A chosen regular square image lies in the same original standard triangle. -/
theorem vertexMap_triangle (vertex : Fin 3) (point : Point Rational) (inside : Domain point) :
    LiesOnTriangle ((vertexMap vertex).eval point) ⟨0, 0⟩ ⟨1, 0⟩ ⟨0, 1⟩ := by
  let image := (vertexMap vertex).eval point
  have largest := (vertexChart vertex).image_mem point inside
  have selected := atVertex_mem (reverseVertex vertex) _ (region_triangle _ largest)
  rewrite [atVertex_reverse vertex image] at selected
  exact selected

/-- Each original cyclic affine order has determinant one. -/
theorem rotation_determinant (vertex : Fin 3) (expressions : RationalMap.Expressions (rotation vertex))
    (point : Point Rational) : expressions.determinant.eval (environment point) = 1 := by
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl
  · exact (RationalMap.Affine.determinant ⟨1, 0, 0, 1⟩ ⟨0, 0⟩ rfl expressions point).trans (by decide)
  · exact (RationalMap.Affine.determinant ⟨0, 1, -1, -1⟩ ⟨0, 1⟩ rfl expressions point).trans (by decide)
  · exact (RationalMap.Affine.determinant ⟨-1, -1, 1, 0⟩ ⟨1, 0⟩ rfl expressions point).trans (by decide)

/-- Every original cyclic chart has the same actual Jacobian determinant as the first chart. -/
theorem vertexMap_determinant_eq (vertex : Fin 3) (expressions : RationalMap.Expressions (vertexMap vertex))
    (point : Point Rational) (inside : Domain point) :
    expressions.determinant.eval (environment point) =
      (RationalMap.Expressions.ofMap map).determinant.eval (environment point) := by
  let outer := RationalMap.Expressions.ofMap (rotation (reverseVertex vertex))
  let inner := RationalMap.Expressions.ofMap map
  rewrite [RationalMap.Expressions.determinant_compose outer inner expressions point
    (map_defined point inside) (rotation_defined _ _), rotation_determinant _ outer, one_mul]
  rfl

/-- The actual selected square retains the same positive constant determinant floor. -/
theorem vertexMap_determinant_floor (vertex : Fin 3) (expressions : RationalMap.Expressions (vertexMap vertex))
    (point : Point Rational) (inside : Domain point) :
    (1 : Rational) / 27 ≤ expressions.determinant.eval (environment point) :=
  (determinant_floor _ point inside).trans_eq (vertexMap_determinant_eq vertex expressions point inside).symm

/-- The strict square has both original parameters strictly between zero and one. -/
abbrev StrictDomain (point : Point Rational) := 0 < point.x ∧ point.x < 1 ∧ 0 < point.y ∧ point.y < 1

/-- An interior point of the original quadrilateral has a strictly dominant first barycentric weight. -/
@[expose] def StrictRegion (point : Point Rational) : Prop :=
  0 < point.x ∧ 0 < point.y ∧ point.x < first point ∧ point.y < first point

/-- A strict unit-square point is in the same closed square. -/
theorem StrictDomain.closed {point : Point Rational} (inside : StrictDomain point) : Domain point :=
  ⟨inside.1.le, inside.2.1.le, inside.2.2.1.le, inside.2.2.2.le⟩

/-- The original open square maps to strictly ordered weights of its chosen quadrilateral. -/
theorem vertexMap_strict (vertex : Fin 3) (point : Point Rational) (inside : StrictDomain point) :
    StrictRegion (atVertex vertex ((vertexMap vertex).eval point)) := by
  rewrite [vertexMap_eval vertex point inside.closed, reverse_atVertex, StrictRegion, first_map point inside.closed]
  have scale := (show (0 : Rational) < 1 by decide).trans_le (map_denominator_bounds point inside.closed).1
  have upper {value : Rational} (atMostOne : value < 1) :
      value / (1 + point.x + point.y) < 1 / (1 + point.x + point.y) := by
    apply (Field.div_lt_iff_pos scale).mpr
    rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ scale.ne']
    exact atMostOne
  rewrite [map_eval]
  exact ⟨Field.div_pos_direct inside.1 scale, Field.div_pos_direct inside.2.2.1 scale,
    upper inside.2.1, upper inside.2.2.2⟩

/-- A point cannot lie in two different strict largest-weight quadrilaterals. -/
theorem strict_region_unique (point : Point Rational) (firstVertex lastVertex : Fin 3)
    (firstStrict : StrictRegion (atVertex firstVertex point)) (lastStrict : StrictRegion (atVertex lastVertex point)) :
    firstVertex = lastVertex := by
  have zero (inside : StrictRegion (atVertex 0 point)) : point.x < first point ∧ point.y < first point :=
    inside.2.2
  have one (inside : StrictRegion (atVertex 1 point)) : point.y < point.x ∧ first point < point.x := by
    have weights := inside.2.2
    change point.y < first (rotate point) ∧ first point < first (rotate point) at weights
    rewrite [rotate_first] at weights
    exact weights
  have two (inside : StrictRegion (atVertex 2 point)) : first point < point.y ∧ point.x < point.y := by
    have weights := inside.2.2
    change first point < first (rotate (rotate point)) ∧
      first (rotate point) < first (rotate (rotate point)) at weights
    rewrite [rotate_first (rotate point), rotate_first point] at weights
    exact weights
  have cases : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide
  rcases cases firstVertex with rfl | rfl | rfl <;> rcases cases lastVertex with rfl | rfl | rfl
  · rfl
  · exact (lt_irrefl _ ((zero firstStrict).1.trans (one lastStrict).2)).elim
  · exact (lt_irrefl _ ((zero firstStrict).2.trans (two lastStrict).1)).elim
  · exact (lt_irrefl _ ((one firstStrict).2.trans (zero lastStrict).1)).elim
  · rfl
  · exact (lt_irrefl _ ((one firstStrict).1.trans (two lastStrict).2)).elim
  · exact (lt_irrefl _ ((two firstStrict).1.trans (zero lastStrict).2)).elim
  · exact (lt_irrefl _ ((two firstStrict).2.trans (one lastStrict).1)).elim
  · rfl

/-- Strict square images have all three original positive barycentric coordinates. -/
theorem vertexMap_positiveWeights (vertex : Fin 3) (point : Point Rational)
    (inside : StrictDomain point) :
    let native := (vertexMap vertex).eval point
    0 < first native ∧ 0 < native.x ∧ 0 < native.y := by
  intro native
  have largest := vertexMap_strict vertex point inside
  rcases (by decide : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2) vertex with rfl | rfl | rfl
  · exact ⟨largest.1.trans largest.2.2.1, largest.1, largest.2.1⟩
  · change StrictRegion (rotate native) at largest
    have positive : 0 < first (rotate native) := largest.1.trans largest.2.2.1
    rewrite [rotate_first] at positive
    exact ⟨largest.2.1, positive, largest.1⟩
  · change StrictRegion (rotate (rotate native)) at largest
    have positive : 0 < first (rotate (rotate native)) := largest.1.trans largest.2.2.1
    have firstPositive : 0 < first native := largest.1
    have secondPositive : 0 < first (rotate native) := largest.2.1
    rewrite [rotate_first (rotate native)] at positive
    rewrite [rotate_first] at secondPositive
    exact ⟨firstPositive, secondPositive, positive⟩

end Purelib.Geometry.Triangles.BarycentricSquare

end
