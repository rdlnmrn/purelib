module

public import Purelib.Geometry.Plane.Metric.Connection.Geodesic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Plane.Metric.Connection.Differential
import Purelib.Geometry.Plane.Point.Affine
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Radial
public import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Differential

import Purelib.Data.Rat.Fraction.Order.Field

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Multivariate.Sparse.Ring
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-!
# The original spherical metric on the reference triangles

The supplied rational map and metric pullback retain their coefficient and
first-jet parents. Regional positive determinant densities use the same
composed metric coefficient and a supplied signed product cache.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Compact spherical pullback coefficients in the original quadrant triangle coordinates.

The polynomial expressions use the quadrant's native coordinates and a shared
denominator. Their finite coefficient identities with the independently
retained pullback are proved by `source_compact_identities`.
-/
@[expose] def compactMetric (index : Quadrant) : Field :=
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  let u := if index.val = 0 then x else if index.val = 1 then y else if index.val = 2 then -x else -y
  let v := if index.val = 0 then y else if index.val = 1 then -x else if index.val = 2 then -y else x
  let d := 1 + v * v
  let e := 1 + 2 * v - v * v
  let p := d * d + 2 * u * v * v * (1 + v) + u * u * (1 + v) * (1 + v)
  let denominator := p * p
  let first : RationalFunction 2 := ⟨4 * d * (1 + v) * (1 + v), denominator⟩
  let mixed : RationalFunction 2 := ⟨4 * (1 + v) * (v * d + u * (1 - v)), denominator⟩
  let last : RationalFunction 2 := ⟨4 * (d * d + 2 * u * e + 2 * u * u), denominator⟩
  if index.val = 0 ∨ index.val = 2 then ⟨first, mixed, last⟩
  else ⟨last, RationalFunction.neg mixed, first⟩

/-- The compact common denominator is positive on the native reference triangle. -/
private theorem compact_denominator_positive (u v : Rational) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < (1 + v * v) * (1 + v * v) + 2 * u * v * v * (1 + v) +
      u * u * (1 + v) * (1 + v) := by
  have onePlus : 0 ≤ 1 + v :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (by decide) hv)
  have dPositive : 0 < 1 + v * v :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
      (Arithmetic.mul_nonneg_direct hv hv)
  have first : 0 ≤ 2 * u * v * v * (1 + v) :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct
          (Arithmetic.mul_nonneg_direct (by decide) hu) hv) hv) onePlus
  have second : 0 ≤ u * u * (1 + v) * (1 + v) :=
    Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct hu hu) onePlus) onePlus
  exact Arithmetic.add_pos_of_pos_of_nonneg_direct
    (Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.mul_pos_direct dPositive dPositive) first) second

/-- Each compact coefficient is defined on the original native reference triangle. -/
theorem compactMetric_defined (index : Quadrant) (point : Point Rational) (inside : Contains index point) :
    (compactMetric index).Defined point := by
  let native := Quadrant.unrotate index point
  have positive := compact_denominator_positive native.x native.y inside.1.2.1 inside.1.2.2
  have square := Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne'
  have evalMul (a b : Sparse Rational 2) :
      (a * b).eval (Point.environment point) = a.eval (Point.environment point) * b.eval (Point.environment point) :=
    Sparse.eval_mul _ a b
  have evalAdd (a b : Sparse Rational 2) :
      (a + b).eval (Point.environment point) = a.eval (Point.environment point) + b.eval (Point.environment point) :=
    Sparse.eval_add _ a b
  have evalNeg (a : Sparse Rational 2) :
      (-a).eval (Point.environment point) = -a.eval (Point.environment point) := Sparse.eval_neg _ a
  have evalOne : (1 : Sparse Rational 2).eval (Point.environment point) = 1 := Sparse.eval_constant _ 1
  have two : (2 : Sparse Rational 2) = Sparse.constant 2 := by
    apply Sparse.ext
    intro term
    have same : (2 : Sparse Rational 2).terms = (Sparse.constant 2 : Sparse Rational 2).terms := by decide
    exact congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient term) same
  have evalTwo : (2 : Sparse Rational 2).eval (Point.environment point) = 2 := by
    rewrite [two, Sparse.eval_constant]
    rfl
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [native, Quadrant.unrotate_zero, Quadrant.unrotate_one,
      Quadrant.unrotate_two, Quadrant.unrotate_three] at square
    dsimp only [compactMetric, Field.Defined, RationalFunction.Defined, RationalFunction.neg]
    simp (disch := decide) only [ite_eq_left, ite_eq_right]
    simp only [-eq_self, -iff_self, evalMul, evalAdd, evalNeg, evalOne, evalTwo,
      Sparse.eval_atom, Point.environment_zero, Point.environment_one]
    exact ⟨square, square, square⟩

/-- The positive signed-density candidate using the supplied retained metric denominator. -/
@[expose] def compactDensity (index : Quadrant) (metric : Field) : RationalFunction 2 :=
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  let u := if index.val = 0 then x else if index.val = 1 then y else if index.val = 2 then -x else -y
  let v := if index.val = 0 then y else if index.val = 1 then -x else if index.val = 2 then -y else x
  let d := 1 + v * v
  ⟨4 * (1 + v) * (d + u * (1 + v)), metric.xx.denominator⟩

/-- The two compact numerator forms have the same determinant square. -/
private theorem numerator_square (u v : Sparse Rational 2) :
    let d := 1 + v * v
    let e := 1 + 2 * v - v * v
    let first := 4 * d * (1 + v) * (1 + v)
    let mixed := 4 * (1 + v) * (v * d + u * (1 - v))
    let last := 4 * (d * d + 2 * u * e + 2 * u * u)
    let density := 4 * (1 + v) * (d + u * (1 + v))
    first * last - mixed * mixed = density * density := by
  dsimp only
  ring1

/-- An original common denominator and the derived numerator equation give the exact coefficient identity. -/
private theorem common_denominator_factor
    (first mixed last density denominator : Sparse Rational 2)
    (square : first * last - mixed * mixed = density * density) :
    (⟨⟨first, denominator⟩, ⟨mixed, denominator⟩, ⟨last, denominator⟩⟩ : Field).determinant.Identity
      (RationalFunction.mul
        (RationalFunction.mul ⟨density, denominator⟩ ⟨density, denominator⟩)
        (RationalFunction.constant 1)) := by
  dsimp only [Field.determinant, RationalFunction.Identity, RationalFunction.sub,
    RationalFunction.add, RationalFunction.neg, RationalFunction.mul, RationalFunction.constant,
    RationalFunction.ofPolynomial]
  apply congrArg Sparse.terms
  have mul_spec (left right : Sparse Rational 2) : left.mul right = left * right := rfl
  have add_spec (left right : Sparse Rational 2) : left.add right = left + right := rfl
  have neg_spec (value : Sparse Rational 2) : value.neg = -value := rfl
  simp only [-eq_self, -iff_self, Sparse.constant_one, mul_spec, add_spec, neg_spec]
  calc
    _ = (first * last - mixed * mixed) * (denominator * denominator) ^ 2 := by ring1
    _ = (density * density) * (denominator * denominator) ^ 2 :=
      congrArg (fun value : Sparse Rational 2 => value * (denominator * denominator) ^ 2) square
    _ = _ := by ring1

/-- Negating the mixed coefficient leaves the same derived determinant numerator. -/
private theorem numerator_square_negated (u v : Sparse Rational 2) :
    let d := 1 + v * v
    let e := 1 + 2 * v - v * v
    let first := 4 * d * (1 + v) * (1 + v)
    let mixed := 4 * (1 + v) * (v * d + u * (1 - v))
    let last := 4 * (d * d + 2 * u * e + 2 * u * u)
    let density := 4 * (1 + v) * (d + u * (1 + v))
    last * first - (-mixed) * (-mixed) = density * density := by
  dsimp only
  ring1

/-- The compact metric's actual retained coefficients satisfy a parameter-one determinant identity. -/
private theorem compact_factorization (index : Quadrant) :
    Field.DeterminantFactor.Factorization (compactMetric index) 1
      (compactDensity index (compactMetric index)) := by
  apply Field.DeterminantFactor.Factorization.ofIdentity (by decide)
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [compactMetric, compactDensity, RationalFunction.neg]
    simp (disch := decide) only [ite_eq_left, ite_eq_right]
  · exact common_denominator_factor _ _ _ _ _ (numerator_square _ _)
  · exact common_denominator_factor _ _ _ _ _ (numerator_square_negated _ _)
  · exact common_denominator_factor _ _ _ _ _ (numerator_square _ _)
  · exact common_denominator_factor _ _ _ _ _ (numerator_square_negated _ _)

/-- The compact density uses the same denominator as the retained compact metric. -/
private theorem compactDensity_defined (index : Quadrant) (point : Point Rational)
    (inside : Contains index point) :
    (compactDensity index (compactMetric index)).Defined (Point.environment point) := by
  change (compactMetric index).xx.Defined (Point.environment point)
  exact (compactMetric_defined index point inside).1

/-- The compact density has a positive reading on the original native triangle. -/
private theorem compactDensity_positive (index : Quadrant) (point : Point Rational)
    (inside : Contains index point) :
    0 < (compactDensity index (compactMetric index)).eval (Point.environment point) := by
  let native := Quadrant.unrotate index point
  have horizontal : 0 ≤ native.x := inside.1.2.1
  have vertical : 0 ≤ native.y := inside.1.2.2
  have onePlus : 0 < 1 + native.y :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) vertical
  have dPositive : 0 < 1 + native.y * native.y :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
      (Arithmetic.mul_nonneg_direct vertical vertical)
  have innerPositive : 0 < (1 + native.y * native.y) + native.x * (1 + native.y) :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct dPositive
      (Arithmetic.mul_nonneg_direct horizontal onePlus.le)
  have numeratorPositive : 0 < 4 * (1 + native.y) *
      ((1 + native.y * native.y) + native.x * (1 + native.y)) :=
    Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct (by decide) onePlus) innerPositive
  have pPositive := compact_denominator_positive native.x native.y horizontal vertical
  have denominatorPositive := Arithmetic.mul_pos_direct pPositive pPositive
  have evalMul (a b : Sparse Rational 2) :
      (a * b).eval (Point.environment point) = a.eval (Point.environment point) * b.eval (Point.environment point) :=
    Sparse.eval_mul _ a b
  have evalAdd (a b : Sparse Rational 2) :
      (a + b).eval (Point.environment point) = a.eval (Point.environment point) + b.eval (Point.environment point) :=
    Sparse.eval_add _ a b
  have evalNeg (a : Sparse Rational 2) :
      (-a).eval (Point.environment point) = -a.eval (Point.environment point) := Sparse.eval_neg _ a
  have evalOne : (1 : Sparse Rational 2).eval (Point.environment point) = 1 := Sparse.eval_constant _ 1
  have two : (2 : Sparse Rational 2) = Sparse.constant 2 := by
    apply Sparse.ext
    intro term
    have same : (2 : Sparse Rational 2).terms = (Sparse.constant 2 : Sparse Rational 2).terms := by decide
    exact congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient term) same
  have four : (4 : Sparse Rational 2) = Sparse.constant 4 := by
    apply Sparse.ext
    intro term
    have same : (4 : Sparse Rational 2).terms = (Sparse.constant 4 : Sparse Rational 2).terms := by decide
    exact congrArg (Purelib.Polynomial.Multivariate.Terms.coefficient term) same
  have evalTwo : (2 : Sparse Rational 2).eval (Point.environment point) = 2 := by
    rewrite [two, Sparse.eval_constant]
    rfl
  have evalFour : (4 : Sparse Rational 2).eval (Point.environment point) = 4 := by
    rewrite [four, Sparse.eval_constant]
    rfl
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [native, Quadrant.unrotate_zero, Quadrant.unrotate_one,
      Quadrant.unrotate_two, Quadrant.unrotate_three] at numeratorPositive denominatorPositive
    dsimp only [compactDensity, compactMetric, RationalFunction.eval, RationalFunction.neg]
    simp (disch := decide) only [ite_eq_left, ite_eq_right]
    simp only [-eq_self, -iff_self, evalMul, evalAdd, evalNeg, evalOne, evalTwo, evalFour,
      Sparse.eval_atom, Point.environment_zero, Point.environment_one]
    exact Field.div_pos_direct numeratorPositive denominatorPositive

/-- The compact candidate retains its positive parameter-one factor on the actual native triangle. -/
theorem compactDensity_on (index : Quadrant) :
    Field.DeterminantFactor.On (compactMetric index) 1
      (compactDensity index (compactMetric index)) (Contains index) := by
  apply Field.DeterminantFactor.On.ofIdentity (by decide)
  · intro point inside _
    exact compactDensity_defined index point inside
  · intro point inside _
    exact compactDensity_positive index point inside
  · exact (compact_factorization index).identity


namespace CompactProof

open Purelib.Polynomial.Multivariate

private theorem mul_readback (left right : RationalFunction 2) : left * right = RationalFunction.mul left right := rfl
private theorem add_readback (left right : RationalFunction 2) : left + right = RationalFunction.add left right := rfl
private theorem sparse_mul (left right : Sparse Rational 2) : Sparse.mul left right = left * right := rfl
private theorem sparse_add (left right : Sparse Rational 2) : Sparse.add left right = left + right := rfl


/-- Retain the sphere density's original numerator coefficient table. -/
private theorem density_numerator : density.numerator.terms = [⟨.cons 0 (.cons 0 .nil), 4⟩] := by decide

/-- Retain the sphere density's original denominator coefficient table. -/
private theorem density_denominator : density.denominator.terms =
    [⟨.cons 0 (.cons 0 .nil), 1⟩, ⟨.cons 0 (.cons 2 .nil), 2⟩,
      ⟨.cons 0 (.cons 4 .nil), 1⟩, ⟨.cons 2 (.cons 0 .nil), 2⟩,
      ⟨.cons 2 (.cons 2 .nil), 2⟩, ⟨.cons 4 (.cons 0 .nil), 1⟩] := by decide

private theorem constant_two : (Sparse.constant (2 : Rational) : Sparse Rational 2) = 2 := by
  apply Sparse.ext
  intro index
  have same : (Sparse.constant (2 : Rational) : Sparse Rational 2).terms = (2 : Sparse Rational 2).terms := by decide
  exact congrArg (Terms.coefficient index) same

private theorem constant_four : (Sparse.constant (4 : Rational) : Sparse Rational 2) = 4 := by
  apply Sparse.ext
  intro index
  have same : (Sparse.constant (4 : Rational) : Sparse Rational 2).terms = (4 : Sparse Rational 2).terms := by decide
  exact congrArg (Terms.coefficient index) same

private theorem monomial_nil (coordinates : Fin 0 → RationalFunction 2) :
    Monomial.substitute .nil coordinates = RationalFunction.constant 1 := rfl

private theorem monomial_cons {arity : Nat} (exponent : Nat) (tail : Monomial arity)
    (coordinates : Fin (arity + 1) → RationalFunction 2) :
    Monomial.substitute (.cons exponent tail) coordinates =
      RationalFunction.mul (RationalFunction.pow (coordinates 0) exponent)
        (Monomial.substitute tail (fun index => coordinates index.succ)) := rfl

private theorem zero_val {arity : Nat} : (0 : Fin (arity + 1)).val = 0 := rfl

/-- Composition of the original density with two actual common-denominator coordinates. -/
private theorem density_compose_common (x y q : Sparse Rational 2) :
    density.compose (Point.environment (⟨⟨x, q⟩, ⟨y, q⟩⟩ : RationalMap)) =
      ⟨4 * q ^ 16, q ^ 12 * ((q * q + x * x + y * y) * (q * q + x * x + y * y))⟩ := by
  apply congrArg₂ RationalFunction.mk
  · dsimp only [RationalFunction.compose, Sparse.substitute]
    rewrite [density_numerator, density_denominator]
    dsimp only [Terms.substitute, Term.substitute, Monomial.substitute, RationalFunction.pow,
      RationalFunction.add, RationalFunction.mul, RationalFunction.neg, RationalFunction.div,
      RationalFunction.inv, RationalFunction.constant, RationalFunction.ofPolynomial,
      Point.environment]
    simp only [monomial_cons, monomial_nil]
    dsimp only [RationalFunction.pow, RationalFunction.add, RationalFunction.mul,
      RationalFunction.neg, RationalFunction.constant, RationalFunction.ofPolynomial, Point.environment]
    simp only [zero_val, ite_eq_left (Eq.refl (0 : Nat)), show (Fin.succ (0 : Fin 1)).val = 1 from rfl,
      ite_eq_right (by decide : ¬ (1 : Nat) = 0), -eq_self, -iff_self]
    simp only [Sparse.constant_zero, Sparse.constant_one, constant_four, sparse_mul, sparse_add]
    ring1
  · dsimp only [RationalFunction.compose, Sparse.substitute]
    rewrite [density_numerator, density_denominator]
    dsimp only [Terms.substitute, Term.substitute, Monomial.substitute, RationalFunction.pow,
      RationalFunction.add, RationalFunction.mul, RationalFunction.neg, RationalFunction.div,
      RationalFunction.inv, RationalFunction.constant, RationalFunction.ofPolynomial,
      Point.environment]
    simp only [monomial_cons, monomial_nil]
    dsimp only [RationalFunction.pow, RationalFunction.add, RationalFunction.mul,
      RationalFunction.neg, RationalFunction.constant, RationalFunction.ofPolynomial, Point.environment]
    simp only [zero_val, ite_eq_left (Eq.refl (0 : Nat)), show (Fin.succ (0 : Fin 1)).val = 1 from rfl,
      ite_eq_right (by decide : ¬ (1 : Nat) = 0), -eq_self, -iff_self]
    simp only [Sparse.constant_zero, Sparse.constant_one, constant_two, sparse_mul, sparse_add]
    ring1

/-- Formal common-denominator Gram product for the actual two column directions. -/
private theorem common_denominator_pullback (a b c z d s : Sparse Rational 2) :
    let jacobian : Matrix2 (RationalFunction 2) :=
      ⟨⟨a, d * d⟩, ⟨b, d * d⟩, ⟨c, d * d⟩, ⟨z, d * d⟩⟩
    let coefficient : RationalFunction 2 := ⟨4 * d ^ 16, d ^ 12 * (s * s)⟩
    let target : Field := ⟨coefficient, RationalFunction.constant 0, coefficient⟩
    let product := Matrix2.mul jacobian.transpose (Matrix2.mul target.matrixExpressions jacobian)
    product.a.Identity ⟨4 * (a * a + c * c), s * s⟩ ∧
      product.b.Identity ⟨4 * (a * b + c * z), s * s⟩ ∧
      product.d.Identity ⟨4 * (b * b + z * z), s * s⟩ := by
  dsimp only
  constructor
  · apply congrArg Sparse.terms
    dsimp only [Matrix2.mul, Matrix2.transpose, Field.matrixExpressions]
    simp only [mul_readback, add_readback]
    dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.constant,
      RationalFunction.ofPolynomial]
    simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add]
    ring1
  · constructor
    · apply congrArg Sparse.terms
      dsimp only [Matrix2.mul, Matrix2.transpose, Field.matrixExpressions]
      simp only [mul_readback, add_readback]
      dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.constant,
        RationalFunction.ofPolynomial]
      simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add]
      ring1
    · apply congrArg Sparse.terms
      dsimp only [Matrix2.mul, Matrix2.transpose, Field.matrixExpressions]
      simp only [mul_readback, add_readback]
      dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.constant,
        RationalFunction.ofPolynomial]
      simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add]
      ring1

/-- The common-radius and three Jacobian Gram factors reduce in the native coordinates. -/
private theorem native_factors (u v : Sparse Rational 2) :
    let d := 1 + v * v
    let a := 1 + v
    let b := 1 - 2 * v - v * v
    let e := 1 + 2 * v - v * v
    let h := u * a
    let k := v * (d + h)
    let p := d * d + 2 * u * v * v * a + u * u * a * a
    let j00 := a * d
    let j01 := u * b
    let j10 := v * a * d
    let j11 := d * d + u * e
    (d * d + h * h + k * k = d * p) ∧
      (j00 * j00 + j10 * j10 = d * d * d * a * a) ∧
      (j00 * j01 + j10 * j11 = d * d * a * (v * d + u * (1 - v))) ∧
      (j01 * j01 + j11 * j11 = d * d * (d * d + 2 * u * e + 2 * u * u)) := by
  dsimp only
  constructor
  · ring1
  constructor
  · ring1
  constructor <;> ring1


/-- The native factored Gram product represents the three compact coefficients. -/
private theorem native_even_identities (u v : Sparse Rational 2) (environment : Fin 2 → Rational)
    (middleDefined :
      (let d := 1 + v * v
       let h := u * (1 + v)
       let k := v * (d + h)
       let s := d * d + h * h + k * k
       (⟨0, s * s⟩ : RationalFunction 2)).Defined environment) :
    let d := 1 + v * v
    let a := 1 + v
    let b := 1 - 2 * v - v * v
    let e := 1 + 2 * v - v * v
    let h := u * a
    let k := v * (d + h)
    let p := d * d + 2 * u * v * v * a + u * u * a * a
    let s := d * d + h * h + k * k
    let j00 := a * d
    let j01 := u * b
    let j10 := v * a * d
    let j11 := d * d + u * e
    let jacobian : Matrix2 (RationalFunction 2) :=
      ⟨⟨j00, d * d⟩, ⟨j01, d * d⟩, ⟨j10, d * d⟩, ⟨j11, d * d⟩⟩
    let coefficient : RationalFunction 2 := ⟨4 * d ^ 16, d ^ 12 * (s * s)⟩
    let target : Field := ⟨coefficient, RationalFunction.constant 0, coefficient⟩
    let product := Matrix2.mul jacobian.transpose (Matrix2.mul target.matrixExpressions jacobian)
    product.a.Identity ⟨4 * d * a * a, p * p⟩ ∧
      product.b.Identity ⟨4 * a * (v * d + u * (1 - v)), p * p⟩ ∧
      product.d.Identity ⟨4 * (d * d + 2 * u * e + 2 * u * u), p * p⟩ := by
  let d := 1 + v * v
  let a := 1 + v
  let b := 1 - 2 * v - v * v
  let e := 1 + 2 * v - v * v
  let h := u * a
  let k := v * (d + h)
  let p := d * d + 2 * u * v * v * a + u * u * a * a
  let s := d * d + h * h + k * k
  let j00 := a * d
  let j01 := u * b
  let j10 := v * a * d
  let j11 := d * d + u * e
  have factors : (s = d * p) ∧
      (j00 * j00 + j10 * j10 = d * d * d * a * a) ∧
      (j00 * j01 + j10 * j11 = d * d * a * (v * d + u * (1 - v))) ∧
      (j01 * j01 + j11 * j11 = d * d * (d * d + 2 * u * e + 2 * u * u)) :=
    native_factors u v
  have xx : (⟨4 * (j00 * j00 + j10 * j10), s * s⟩ : RationalFunction 2).Identity
      ⟨4 * d * a * a, p * p⟩ := by
    apply congrArg Sparse.terms
    change (4 * (j00 * j00 + j10 * j10)) * (p * p) = (4 * d * a * a) * (s * s)
    rw [factors.1, factors.2.1]
    ring1
  have xy : (⟨4 * (j00 * j01 + j10 * j11), s * s⟩ : RationalFunction 2).Identity
      ⟨4 * a * (v * d + u * (1 - v)), p * p⟩ := by
    apply congrArg Sparse.terms
    change (4 * (j00 * j01 + j10 * j11)) * (p * p) =
      (4 * a * (v * d + u * (1 - v))) * (s * s)
    rw [factors.1, factors.2.2.1]
    ring1
  have yy : (⟨4 * (j01 * j01 + j11 * j11), s * s⟩ : RationalFunction 2).Identity
      ⟨4 * (d * d + 2 * u * e + 2 * u * u), p * p⟩ := by
    apply congrArg Sparse.terms
    change (4 * (j01 * j01 + j11 * j11)) * (p * p) =
      (4 * (d * d + 2 * u * e + 2 * u * u)) * (s * s)
    rw [factors.1, factors.2.2.2]
    ring1
  have core := common_denominator_pullback j00 j01 j10 j11 d s
  exact ⟨core.1.trans_of_defined xx environment middleDefined,
    core.2.1.trans_of_defined xy environment middleDefined,
    core.2.2.trans_of_defined yy environment middleDefined⟩

/-- Sparse negation reads the same polynomial ring operation. -/
private theorem sparse_neg_readback (value : Sparse Rational 2) : value.neg = -value := rfl

/-- The rotated Gram product satisfies the retained compact coefficient identities. -/
private theorem odd_pullback (a b c z d s p first mixed last : Sparse Rational 2)
    (radius : s = d * p)
    (firstNorm : z * z + b * b = d * d * first)
    (mixedNorm : z * (-c) + (-b) * a = d * d * mixed)
    (lastNorm : (-c) * (-c) + a * a = d * d * last) :
    let jacobian : Matrix2 (RationalFunction 2) :=
      ⟨⟨z, d * d⟩, ⟨-c, d * d⟩, ⟨-b, d * d⟩, ⟨a, d * d⟩⟩
    let coefficient : RationalFunction 2 := ⟨4 * d ^ 16, d ^ 12 * (s * s)⟩
    let target : Field := ⟨coefficient, RationalFunction.constant 0, coefficient⟩
    let product := Matrix2.mul jacobian.transpose (Matrix2.mul target.matrixExpressions jacobian)
    product.a.Identity ⟨4 * first, p * p⟩ ∧
      product.b.Identity ⟨4 * mixed, p * p⟩ ∧
      product.d.Identity ⟨4 * last, p * p⟩ := by
  have firstBalance :
      (z * z + (-b) * (-b)) * (4 * d ^ 16) * (p * p) =
        (4 * first) * (d ^ 12 * (s * s)) * ((d * d) * (d * d)) := by
    have n : z * z + (-b) * (-b) = d * d * first := by
      calc
        _ = z * z + b * b := by ring1
        _ = _ := firstNorm
    rewrite [n, radius]
    ring1
  have mixedBalance :
      (z * (-c) + (-b) * a) * (4 * d ^ 16) * (p * p) =
        (4 * mixed) * (d ^ 12 * (s * s)) * ((d * d) * (d * d)) := by
    rewrite [mixedNorm, radius]
    ring1
  have lastBalance :
      ((-c) * (-c) + a * a) * (4 * d ^ 16) * (p * p) =
        (4 * last) * (d ^ 12 * (s * s)) * ((d * d) * (d * d)) := by
    rewrite [lastNorm, radius]
    ring1
  dsimp only
  constructor
  · apply congrArg Sparse.terms
    dsimp only [Matrix2.mul, Matrix2.transpose, Field.matrixExpressions]
    simp only [mul_readback, add_readback]
    dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.constant,
      RationalFunction.ofPolynomial]
    simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add]
    calc
      _ = ((z * z + (-b) * (-b)) * (4 * d ^ 16) * (p * p)) *
          ((d ^ 12 * (s * s)) * (d * d) ^ 4) := by ring1
      _ = ((4 * first) * (d ^ 12 * (s * s)) * ((d * d) * (d * d))) *
          ((d ^ 12 * (s * s)) * (d * d) ^ 4) :=
        congrArg (fun value : Sparse Rational 2 =>
          value * ((d ^ 12 * (s * s)) * (d * d) ^ 4)) firstBalance
      _ = _ := by ring1
  · constructor
    · apply congrArg Sparse.terms
      dsimp only [Matrix2.mul, Matrix2.transpose, Field.matrixExpressions]
      simp only [mul_readback, add_readback]
      dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.constant,
        RationalFunction.ofPolynomial]
      simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add]
      calc
        _ = ((z * (-c) + (-b) * a) * (4 * d ^ 16) * (p * p)) *
            ((d ^ 12 * (s * s)) * (d * d) ^ 4) := by ring1
        _ = ((4 * mixed) * (d ^ 12 * (s * s)) * ((d * d) * (d * d))) *
            ((d ^ 12 * (s * s)) * (d * d) ^ 4) :=
          congrArg (fun value : Sparse Rational 2 =>
            value * ((d ^ 12 * (s * s)) * (d * d) ^ 4)) mixedBalance
        _ = _ := by ring1
    · apply congrArg Sparse.terms
      dsimp only [Matrix2.mul, Matrix2.transpose, Field.matrixExpressions]
      simp only [mul_readback, add_readback]
      dsimp only [RationalFunction.add, RationalFunction.mul, RationalFunction.constant,
        RationalFunction.ofPolynomial]
      simp only [Sparse.constant_zero, Sparse.constant_one, sparse_mul, sparse_add]
      calc
        _ = (((-c) * (-c) + a * a) * (4 * d ^ 16) * (p * p)) *
            ((d ^ 12 * (s * s)) * (d * d) ^ 4) := by ring1
        _ = ((4 * last) * (d ^ 12 * (s * s)) * ((d * d) * (d * d))) *
            ((d ^ 12 * (s * s)) * (d * d) ^ 4) :=
          congrArg (fun value : Sparse Rational 2 =>
            value * ((d ^ 12 * (s * s)) * (d * d) ^ 4)) lastBalance
        _ = _ := by ring1


end CompactProof

/-- The actual triangle map has its compact common-denominator coefficient tables. -/
private theorem toSector_compact (index : Quadrant) :
    toSector index =
      let x : Sparse Rational 2 := Sparse.atom 0
      let y : Sparse Rational 2 := Sparse.atom 1
      let u := if index.val = 0 then x else if index.val = 1 then y else if index.val = 2 then -x else -y
      let v := if index.val = 0 then y else if index.val = 1 then -x else if index.val = 2 then -y else x
      let d := 1 + v * v
      let h := u * (1 + v)
      let k := v * (d + h)
      if index.val = 0 then ⟨⟨h, d⟩, ⟨k, d⟩⟩
      else if index.val = 1 then ⟨⟨-k, d⟩, ⟨h, d⟩⟩
      else if index.val = 2 then ⟨⟨-h, d⟩, ⟨-k, d⟩⟩
      else ⟨⟨k, d⟩, ⟨-h, d⟩⟩ := by
  have sparse_eq {left right : Sparse Rational 2} (same : left.terms = right.terms) : left = right := by
    cases left
    cases right
    cases same
    rfl
  have cases : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases cases with rfl | rfl | rfl | rfl
  all_goals
    rewrite [toSector_factory]
    simp (disch := decide) only [ite_eq_left, ite_eq_right]
    apply congrArg₂ Point.mk <;> apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide

/-- The retained derivative bank has the native factored Jacobian in each quadrant. -/
private theorem toSector_jacobian_compact (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index)) :
    let x : Sparse Rational 2 := Sparse.atom 0
    let y : Sparse Rational 2 := Sparse.atom 1
    let u := if index.val = 0 then x else if index.val = 1 then y else if index.val = 2 then -x else -y
    let v := if index.val = 0 then y else if index.val = 1 then -x else if index.val = 2 then -y else x
    let d := 1 + v * v
    let a := 1 + v
    let b := 1 - 2 * v - v * v
    let e := 1 + 2 * v - v * v
    let j00 := a * d
    let j01 := u * b
    let j10 := v * a * d
    let j11 := d * d + u * e
    expressions.jacobian =
      (if index.val = 0 ∨ index.val = 2 then
        ⟨⟨j00, d * d⟩, ⟨j01, d * d⟩, ⟨j10, d * d⟩, ⟨j11, d * d⟩⟩
      else ⟨⟨j11, d * d⟩, ⟨-j10, d * d⟩, ⟨-j01, d * d⟩, ⟨j00, d * d⟩⟩ :
        Matrix2 (RationalFunction 2)) := by
  have sparse_eq {left right : Sparse Rational 2} (same : left.terms = right.terms) : left = right := by
    cases left
    cases right
    cases same
    rfl
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals
    dsimp only
    simp (disch := decide) only [ite_eq_left, ite_eq_right]
    rewrite [expressions.jacobian_eq]
    apply Matrix2.ext
    · change ((expressions.first.get 0).get 0) = _
      rewrite [expressions.first_eq 0 0, toSector_factory]
      apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
    · change ((expressions.first.get 1).get 0) = _
      rewrite [expressions.first_eq 1 0, toSector_factory]
      apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
    · change ((expressions.first.get 0).get 1) = _
      rewrite [expressions.first_eq 0 1, toSector_factory]
      apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide
    · change ((expressions.first.get 1).get 1) = _
      rewrite [expressions.first_eq 1 1, toSector_factory]
      apply congrArg₂ RationalFunction.mk <;> apply sparse_eq <;> decide

/-- Composing the original zero coefficient leaves the same zero quotient. -/
private theorem compact_zero_compose (map : RationalMap) :
    (RationalFunction.constant 0).compose (Point.environment map) = RationalFunction.constant 0 := by
  rfl

/-- The original sphere metric composition has a common-denominator form. -/
private theorem compact_sphere_compose (x y d : Sparse Rational 2) :
    Stereographic.metric.compose (⟨⟨x, d⟩, ⟨y, d⟩⟩ : RationalMap) =
      let s := d * d + x * x + y * y
      let coefficient : RationalFunction 2 := ⟨4 * d ^ 16, d ^ 12 * (s * s)⟩
      ⟨coefficient, RationalFunction.constant 0, coefficient⟩ := by
  dsimp only [Field.compose, Stereographic.metric]
  rewrite [CompactProof.density_compose_common, compact_zero_compose]
  rfl

/-- The retained quadrant-zero pullback has the compact coefficient identities. -/
private theorem compact_source_zero
    (expressions : RationalMap.Expressions (toSector 0))
    (pullback : Field.Pullback Stereographic.metric expressions) :
    pullback.source.xx.Identity (compactMetric 0).xx ∧
      pullback.source.xy.Identity (compactMetric 0).xy ∧
      pullback.source.yy.Identity (compactMetric 0).yy := by
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  let u := x
  let v := y
  let d := 1 + v * v
  let a := 1 + v
  let b := 1 - 2 * v - v * v
  let e := 1 + 2 * v - v * v
  let h := u * a
  let k := v * (d + h)
  let s := d * d + h * h + k * k
  let j00 := a * d
  let j01 := u * b
  let j10 := v * a * d
  let j11 := d * d + u * e
  let coefficient : RationalFunction 2 := ⟨4 * d ^ 16, d ^ 12 * (s * s)⟩
  have map_eq : toSector 0 = (⟨⟨h, d⟩, ⟨k, d⟩⟩ : RationalMap) := by
    simpa (disch := decide) only [ite_eq_left, ite_eq_right] using toSector_compact 0
  have jacobian_eq : expressions.jacobian =
      (⟨⟨j00, d * d⟩, ⟨j01, d * d⟩, ⟨j10, d * d⟩, ⟨j11, d * d⟩⟩ :
        Matrix2 (RationalFunction 2)) := by
    simpa (disch := decide) only [ite_eq_left, ite_eq_right] using toSector_jacobian_compact 0 expressions
  have composed_eq : Stereographic.metric.compose (toSector 0) =
      (⟨coefficient, RationalFunction.constant 0, coefficient⟩ : Field) := by
    rw [map_eq]
    exact compact_sphere_compose h k d
  have middleDefined : (⟨0, s * s⟩ : RationalFunction 2).Defined
      (Point.environment (⟨0, 0⟩ : Point Rational)) := by
    change (s * s).eval (Point.environment (⟨0, 0⟩ : Point Rational)) ≠ 0
    have evalMul (left right : Sparse Rational 2) :
        (left * right).eval (Point.environment (⟨0, 0⟩ : Point Rational)) =
          left.eval (Point.environment (⟨0, 0⟩ : Point Rational)) *
            right.eval (Point.environment (⟨0, 0⟩ : Point Rational)) := Sparse.eval_mul _ left right
    have evalAdd (left right : Sparse Rational 2) :
        (left + right).eval (Point.environment (⟨0, 0⟩ : Point Rational)) =
          left.eval (Point.environment (⟨0, 0⟩ : Point Rational)) +
            right.eval (Point.environment (⟨0, 0⟩ : Point Rational)) := Sparse.eval_add _ left right
    have evalOne : (1 : Sparse Rational 2).eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 1 :=
      Sparse.eval_constant _ 1
    simp only [s, k, h, a, d, v, u, x, y, evalMul, evalAdd, evalOne,
      Sparse.eval_atom, Point.environment_zero, Point.environment_one]
    decide
  have identities := CompactProof.native_even_identities u v
    (Point.environment (⟨0, 0⟩ : Point Rational)) middleDefined
  rw [pullback.source_eq, pullback.product_eq, pullback.composed_eq, jacobian_eq, composed_eq]
  exact identities

/-- The retained quadrant-two pullback has the compact coefficient identities. -/
private theorem compact_source_two
    (expressions : RationalMap.Expressions (toSector 2))
    (pullback : Field.Pullback Stereographic.metric expressions) :
    pullback.source.xx.Identity (compactMetric 2).xx ∧
      pullback.source.xy.Identity (compactMetric 2).xy ∧
      pullback.source.yy.Identity (compactMetric 2).yy := by
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  let u := -x
  let v := -y
  let d := 1 + v * v
  let a := 1 + v
  let b := 1 - 2 * v - v * v
  let e := 1 + 2 * v - v * v
  let h := u * a
  let k := v * (d + h)
  let s := d * d + h * h + k * k
  let j00 := a * d
  let j01 := u * b
  let j10 := v * a * d
  let j11 := d * d + u * e
  let coefficient : RationalFunction 2 := ⟨4 * d ^ 16, d ^ 12 * (s * s)⟩
  have map_eq : toSector 2 = (⟨⟨-h, d⟩, ⟨-k, d⟩⟩ : RationalMap) := by
    simpa (disch := decide) only [ite_eq_left, ite_eq_right] using toSector_compact 2
  have jacobian_eq : expressions.jacobian =
      (⟨⟨j00, d * d⟩, ⟨j01, d * d⟩, ⟨j10, d * d⟩, ⟨j11, d * d⟩⟩ :
        Matrix2 (RationalFunction 2)) := by
    simpa (disch := decide) only [ite_eq_left, ite_eq_right] using toSector_jacobian_compact 2 expressions
  have composed_eq : Stereographic.metric.compose (toSector 2) =
      (⟨coefficient, RationalFunction.constant 0, coefficient⟩ : Field) := by
    rw [map_eq, compact_sphere_compose]
    have radius : d * d + (-h) * (-h) + (-k) * (-k) = s := by
      dsimp only [s]
      ring1
    rw [radius]
  have middleDefined : (⟨0, s * s⟩ : RationalFunction 2).Defined
      (Point.environment (⟨0, 0⟩ : Point Rational)) := by
    change (s * s).eval (Point.environment (⟨0, 0⟩ : Point Rational)) ≠ 0
    have evalMul (left right : Sparse Rational 2) :
        (left * right).eval (Point.environment (⟨0, 0⟩ : Point Rational)) =
          left.eval (Point.environment (⟨0, 0⟩ : Point Rational)) *
            right.eval (Point.environment (⟨0, 0⟩ : Point Rational)) := Sparse.eval_mul _ left right
    have evalAdd (left right : Sparse Rational 2) :
        (left + right).eval (Point.environment (⟨0, 0⟩ : Point Rational)) =
          left.eval (Point.environment (⟨0, 0⟩ : Point Rational)) +
            right.eval (Point.environment (⟨0, 0⟩ : Point Rational)) := Sparse.eval_add _ left right
    have evalOne : (1 : Sparse Rational 2).eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 1 :=
      Sparse.eval_constant _ 1
    simp only [s, k, h, a, d, v, u, x, y, evalMul, evalAdd, evalOne]
    decide
  have identities := CompactProof.native_even_identities u v
    (Point.environment (⟨0, 0⟩ : Point Rational)) middleDefined
  rw [pullback.source_eq, pullback.product_eq, pullback.composed_eq, jacobian_eq, composed_eq]
  exact identities

/-- Original odd-quadrant pullbacks have the compact coefficient identities. -/
private theorem odd_source_identities (index : Quadrant)
    (odd : index = 1 ∨ index = 3)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions) :
    pullback.source.xx.Identity (compactMetric index).xx ∧
      pullback.source.xy.Identity (compactMetric index).xy ∧
      pullback.source.yy.Identity (compactMetric index).yy := by
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  let u := if index.val = 1 then y else -y
  let v := if index.val = 1 then -x else x
  let d := 1 + v * v
  let a := 1 + v
  let b := 1 - 2 * v - v * v
  let e := 1 + 2 * v - v * v
  let h := u * a
  let k := v * (d + h)
  let p := d * d + 2 * u * v * v * a + u * u * a * a
  let s := d * d + h * h + k * k
  let j00 := a * d
  let j01 := u * b
  let j10 := v * a * d
  let j11 := d * d + u * e
  let first := d * d + 2 * u * e + 2 * u * u
  let mixed := -(a * (v * d + u * (1 - v)))
  let last := d * a * a
  have factors : (s = d * p) ∧
      (j00 * j00 + j10 * j10 = d * d * d * a * a) ∧
      (j00 * j01 + j10 * j11 = d * d * a * (v * d + u * (1 - v))) ∧
      (j01 * j01 + j11 * j11 = d * d * first) :=
    CompactProof.native_factors u v
  have firstNorm : j11 * j11 + j01 * j01 = d * d * first := by
    calc
      _ = j01 * j01 + j11 * j11 := by ring1
      _ = _ := factors.2.2.2
  have mixedNorm : j11 * (-j10) + (-j01) * j00 = d * d * mixed := by
    calc
      _ = -(j00 * j01 + j10 * j11) := by ring1
      _ = -(d * d * a * (v * d + u * (1 - v))) := congrArg Neg.neg factors.2.2.1
      _ = _ := by dsimp only [mixed]; ring1
  have lastNorm : (-j10) * (-j10) + j00 * j00 = d * d * last := by
    calc
      _ = j00 * j00 + j10 * j10 := by ring1
      _ = d * d * d * a * a := factors.2.1
      _ = _ := by dsimp only [last]; ring1
  have jacobian_polynomial : expressions.jacobian =
      (⟨⟨j11, d * d⟩, ⟨-j10, d * d⟩, ⟨-j01, d * d⟩, ⟨j00, d * d⟩⟩ :
        Matrix2 (RationalFunction 2)) := by
    rcases odd with rfl | rfl
    all_goals
      simpa (disch := decide) only [ite_eq_left, ite_eq_right, j00, j01, j10, j11, d, a, b, e, u, v, x, y] using
        (toSector_jacobian_compact _ expressions)
  have zero_compose (map : RationalMap) :
      (RationalFunction.constant 0).compose (Point.environment map) = RationalFunction.constant 0 := by
    rfl
  have metric_composed_polynomial : Stereographic.metric.compose (toSector index) =
      let coefficient : RationalFunction 2 := ⟨4 * d ^ 16, d ^ 12 * (s * s)⟩
      ⟨coefficient, RationalFunction.constant 0, coefficient⟩ := by
    rcases odd with rfl | rfl
    · have map_polynomial : toSector 1 = (⟨⟨-k, d⟩, ⟨h, d⟩⟩ : RationalMap) := by
        simpa (disch := decide) only [ite_eq_left, ite_eq_right, k, h, a, d, u, v, x, y] using (toSector_compact 1)
      have radius : d * d + (-k) * (-k) + h * h = s := by
        dsimp only [s]
        ring1
      rw [map_polynomial, Stereographic.metric_conformal]
      dsimp only [Field.compose, Field.conformal]
      rw [CompactProof.density_compose_common, zero_compose, radius]
    · have map_polynomial : toSector 3 = (⟨⟨k, d⟩, ⟨-h, d⟩⟩ : RationalMap) := by
        simpa (disch := decide) only [ite_eq_left, ite_eq_right, k, h, a, d, u, v, x, y] using (toSector_compact 3)
      have radius : d * d + k * k + (-h) * (-h) = s := by
        dsimp only [s]
        ring1
      rw [map_polynomial, Stereographic.metric_conformal]
      dsimp only [Field.compose, Field.conformal]
      rw [CompactProof.density_compose_common, zero_compose, radius]
  have compact_polynomial : compactMetric index =
      (⟨⟨4 * first, p * p⟩, ⟨4 * mixed, p * p⟩, ⟨4 * last, p * p⟩⟩ : Field) := by
    have mixedSign : -(4 * a * (v * d + u * (1 - v))) = 4 * mixed := by
      dsimp only [mixed]
      ring1
    rcases odd with rfl | rfl
    all_goals
      dsimp only [compactMetric, RationalFunction.neg]
      simp (disch := decide) only [ite_eq_left, ite_eq_right]
      dsimp only [j00, j01, j10, j11, first, last, mixed, p, d, a, b, e, u, v, x, y] at *
      simp (disch := decide) only [ite_eq_left, ite_eq_right] at *
      simp only [CompactProof.sparse_neg_readback]
      congr 2
  have core := CompactProof.odd_pullback j00 j01 j10 j11 d s p first mixed last
    factors.1 firstNorm mixedNorm lastNorm
  rw [pullback.source_eq, pullback.product_eq, pullback.composed_eq,
    jacobian_polynomial, metric_composed_polynomial, compact_polynomial]
  exact core

/-- The first quadrant retains its original pullback identities. -/
private theorem source_one_identities
    (expressions : RationalMap.Expressions (toSector 1))
    (pullback : Field.Pullback Stereographic.metric expressions) :
    pullback.source.xx.Identity (compactMetric 1).xx ∧
      pullback.source.xy.Identity (compactMetric 1).xy ∧
      pullback.source.yy.Identity (compactMetric 1).yy :=
  odd_source_identities 1 (Or.inl rfl) expressions pullback

/-- The third quadrant retains its original pullback identities. -/
private theorem source_three_identities
    (expressions : RationalMap.Expressions (toSector 3))
    (pullback : Field.Pullback Stereographic.metric expressions) :
    pullback.source.xx.Identity (compactMetric 3).xx ∧
      pullback.source.xy.Identity (compactMetric 3).xy ∧
      pullback.source.yy.Identity (compactMetric 3).yy :=
  odd_source_identities 3 (Or.inr rfl) expressions pullback

/-- The compact metric has the same three coefficient readings as the original spherical pullback.

The finite cross-product identities retain the original chart expression bank
and pullback owner. Each coefficient keeps its own original denominator; their
pointwise readings agree wherever both expressions are defined.
-/
theorem source_compact_identities (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions) :
    pullback.source.xx.Identity (compactMetric index).xx ∧
      pullback.source.xy.Identity (compactMetric index).xy ∧
      pullback.source.yy.Identity (compactMetric index).yy := by
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  · exact compact_source_zero expressions pullback
  · exact source_one_identities expressions pullback
  · exact compact_source_two expressions pullback
  · exact source_three_identities expressions pullback

/-- The compact field is admitted wherever the original pullback is admitted on its native triangle.

The three coefficient certificates identify the original Gram form at the
same point, while the compact denominator proof supplies its own domain.
-/
theorem compactMetric_admitted (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions)
    (point : Point Rational) (inside : Contains index point)
    (sourceAdmitted : pullback.source.Admitted point) : (compactMetric index).Admitted point := by
  have identities := source_compact_identities index expressions pullback
  have defined := compactMetric_defined index point inside
  have forms : pullback.source.formAt point = (compactMetric index).formAt point := by
    apply Gram.eq_of_matrix_eq
    apply Matrix2.ext
    · exact identities.1.eval _ sourceAdmitted.1.1 defined.1
    · exact identities.2.1.eval _ sourceAdmitted.1.2.1 defined.2.1
    · exact identities.2.1.eval _ sourceAdmitted.1.2.1 defined.2.1
    · exact identities.2.2.eval _ sourceAdmitted.1.2.2 defined.2.2
  exact ⟨defined, forms ▸ sourceAdmitted.2⟩

/-- The compact spherical metric is admitted throughout the original native triangle.

The original chart differential and sphere metric construct the source
admission, and the coefficient identities transport its positive Gram form.
-/
theorem compactMetric_admitted_on (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions)
    (point : Point Rational) (inside : Contains index point) : (compactMetric index).Admitted point := by
  let domain := toSector_admitted index expressions point inside
  let mapData := RationalMap.Differential.ofPoint expressions point domain
  exact compactMetric_admitted index expressions pullback point inside
    (pullback.source_admitted mapData (Stereographic.metric_admitted mapData.image))

/-- The original sphere coefficient has value four at the same chart origin. -/
private theorem sphere_density_origin :
    Stereographic.density.eval (Point.environment (⟨0, 0⟩ : Point Rational)) = 4 :=
  (Stereographic.density_eval (⟨0, 0⟩ : Point Rational)).trans (by decide)

/-- The original sphere coefficient has value one at each retained unit-axis point. -/
private theorem sphere_density_axis (index : Quadrant) :
    Stereographic.density.eval (Point.environment (Quadrant.axis index)) = 1 := by
  have denominator : 1 + (Quadrant.axis index).x * (Quadrant.axis index).x +
      (Quadrant.axis index).y * (Quadrant.axis index).y = (2 : Rational) := by
    calc
      _ = 1 + ((Quadrant.axis index).x * (Quadrant.axis index).x +
        (Quadrant.axis index).y * (Quadrant.axis index).y) := by ring1
      _ = 2 := by rewrite [Quadrant.axis_radius]; decide
  exact (Stereographic.density_eval (Quadrant.axis index)).trans (by rewrite [denominator]; decide)

/-- The same retained pullback field has its true varying reference-vertex Gram forms.

The original target sphere metric and original Jacobian expressions
construct the supplied pullback. The three forms are pointwise readings
of that source coefficient owner; the old static reference face form is
not substituted for this varying field.
-/
theorem vertex_forms (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions) :
    pullback.source.formAt (⟨0, 0⟩ : Point Rational) = Gram.ofCoefficients 4 0 4 ∧
      pullback.source.formAt (Quadrant.axis index) =
        (if index.val = 0 ∨ index.val = 2 then Gram.ofCoefficients 1 1 5 else Gram.ofCoefficients 5 (-1) 1) ∧
      pullback.source.formAt (Quadrant.axis (Quadrant.next index)) =
        (if index.val = 0 ∨ index.val = 2 then Gram.ofCoefficients 2 1 1 else Gram.ofCoefficients 1 (-1) 2) := by
  have vertices := toSector_vertices index
  have jacobians := toSector_vertex_jacobians index expressions
  have original (point : Point Rational) : pullback.source.formAt point =
      (Gram.ofCoefficients
        (Stereographic.density.eval (Point.environment ((toSector index).eval point))) 0
        (Stereographic.density.eval (Point.environment ((toSector index).eval point)))).pullback
          (Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian) :=
    (pullback.source_form point (toSector_defined index point)
      (Stereographic.metric_admitted ((toSector index).eval point)).1).trans
        (congrArg (fun form : Gram Rational => form.pullback
          (Matrix2.RationalFunctions.eval (Point.environment point) expressions.jacobian))
            (Field.Conformal.formAt Stereographic.density ((toSector index).eval point)))
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  refine ⟨?_, ?_, ?_⟩
  · have actual := original (⟨0, 0⟩ : Point Rational)
    rewrite [vertices.1, sphere_density_origin, jacobians.1] at actual
    apply actual.trans
    apply Gram.eq_of_matrix_eq
    decide
  · have actual := original (Quadrant.axis index)
    rewrite [vertices.2.1, sphere_density_axis, jacobians.2.1] at actual
    apply actual.trans
    apply Gram.eq_of_matrix_eq
    rcases choices with rfl | rfl | rfl | rfl <;> decide
  · have actual := original (Quadrant.axis (Quadrant.next index))
    rewrite [vertices.2.2, sphere_density_axis, jacobians.2.2] at actual
    apply actual.trans
    apply Gram.eq_of_matrix_eq
    rcases choices with rfl | rfl | rfl | rfl <;> decide

/-- The same supplied map and metric differentials retain their genuine positive pointwise determinant factor.

The target's original conformal coefficient and the actual map determinant
factor give the source determinant square. This pointwise cache reading is
not a rational-function coefficient Identity or a global density-domain
certificate, and it supplies no angle, winding or integral relation.
-/
theorem cached_density_factor {index : Quadrant}
    {expressions : RationalMap.Expressions (toSector index)}
    (pullback : Field.Pullback Stereographic.metric expressions)
    {point : Point Rational} (inside : Contains index point)
    {mapAdmitted : expressions.Admitted point}
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) :
    let factor := targetData.form.matrix.a * mapData.factor
    sourceData.form.determinant = factor * factor ∧ 0 < factor := by
  have actual := congrArg Gram.determinant (pullback.source_cache mapData targetData sourceData)
  rewrite [Gram.pullback_determinant, ← mapData.factor_eq] at actual
  have target : targetData.form = Gram.ofCoefficients
      (Stereographic.density.eval (Point.environment mapData.image)) 0
      (Stereographic.density.eval (Point.environment mapData.image)) :=
    targetData.form_eq.trans (Field.Conformal.formAt Stereographic.density mapData.image)
  have targetSquare : targetData.form.determinant = targetData.form.matrix.a * targetData.form.matrix.a := by
    rewrite [target, Gram.ofCoefficients_determinant, Gram.ofCoefficients_matrix]
    let value := Stereographic.density.eval (Point.environment mapData.image)
    exact (show value * value - 0 * 0 = value * value by ring1)
  have mapPositive : 0 < mapData.factor :=
    (toSector_determinant_positive index expressions point inside).trans_eq mapData.factor_original.symm
  refine ⟨?_, Arithmetic.mul_pos_direct targetData.positive.1 mapPositive⟩
  exact actual.trans (by rewrite [targetSquare]; ring1)

/-- The retained signed density is a positive determinant factor on the original reference triangle.

The supplied pullback keeps the original sphere metric and map expression
bank. Its composed first coefficient supplies the existing density cache;
the supplied source density keeps its exact determinant-product equation.
Actual forward domains and the positive triangle Jacobian derive the local
density evidence with the same quadratic parameter one.
-/
theorem density_on (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions)
    (sourceDensity : RationalFunction 2)
    (sourceOriginal : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx) :
    Field.DeterminantFactor.On pullback.source 1 sourceDensity (Contains index) := by
  have composedOriginal : pullback.composed.xx =
      Stereographic.density.compose (Point.environment (toSector index)) :=
    congrArg Field.xx pullback.composed_eq
  have composedDefined (point : Point Rational) :
      pullback.composed.xx.Defined (Point.environment point) :=
    (pullback.composed_defined point (toSector_defined index point)
      (Stereographic.metric_admitted ((toSector index).eval point)).1).1
  have composedValue (point : Point Rational) :
      pullback.composed.xx.eval (Point.environment point) =
        Stereographic.density.eval (Point.environment ((toSector index).eval point)) := by
    rewrite [composedOriginal]
    exact (RationalFunction.eval_compose _ _ _
      ((toSector index).coordinate_defined point (toSector_defined index point))
      (RationalFunction.defined_congr Stereographic.density _ _ ((toSector index).coordinate_eval point)
        (Stereographic.density_defined ((toSector index).eval point)))).trans
      (RationalFunction.eval_congr Stereographic.density _ _
        (fun component => ((toSector index).coordinate_eval point component).symm))
  have factor := Stereographic.densityFactor.factorization.pullback pullback
    pullback.composed.xx sourceDensity composedOriginal sourceOriginal (⟨0, 0⟩ : Point Rational)
    (toSector_defined index (⟨0, 0⟩ : Point Rational))
    (Stereographic.metric_admitted ((toSector index).eval (⟨0, 0⟩ : Point Rational))).1
    (Stereographic.density_defined ((toSector index).eval (⟨0, 0⟩ : Point Rational)))
  apply Field.DeterminantFactor.On.ofIdentity factor.parameter_positive
  · intro point _ _
    rewrite [sourceOriginal]
    exact RationalFunction.defined_mul _ _ _
      (expressions.determinant_defined point (toSector_defined index point)) (composedDefined point)
  · intro point inside _
    rewrite [sourceOriginal, RationalFunction.eval_mul, composedValue point]
    exact Arithmetic.mul_pos_direct (toSector_determinant_positive index expressions point inside)
      (Stereographic.density_positive ((toSector index).eval point))
  · exact factor.identity

/-- The same original point and metric datums read the exact retained signed density factor.

The supplied determinant-product expression is read through the original
map differential and both retained metric differentials. Membership in the
original triangle supplies its sign; the density-domain certificate supplies
the determinant square identity.
-/
theorem density_cache {index : Quadrant} {expressions : RationalMap.Expressions (toSector index)}
    (pullback : Field.Pullback Stereographic.metric expressions) (sourceDensity : RationalFunction 2)
    (original : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx)
    {point : Point Rational} (inside : Contains index point)
    {mapAdmitted : expressions.Admitted point}
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) :
    sourceDensity.eval (Point.environment point) = targetData.form.matrix.a * mapData.factor ∧
      sourceData.form.determinant = sourceDensity.eval (Point.environment point) *
        sourceDensity.eval (Point.environment point) := by
  have sourceFactor := density_on index expressions pullback sourceDensity original
  have targetFactor := Field.DeterminantFactor.On.ofFactor Stereographic.densityFactor (fun _ => True)
  have mapPositive : 0 < mapData.factor :=
    (toSector_determinant_positive index expressions point inside).trans_eq mapData.factor_original.symm
  have oriented : 0 < (1 : Rational) * mapData.factor := by
    rewrite [Fraction.one_mul]
    exact mapPositive
  have signed : sourceDensity.eval (Point.environment point) =
      (1 : Rational) * mapData.factor * Stereographic.density.eval (Point.environment mapData.image) :=
    Field.DeterminantFactor.On.density_pullback mapData pullback targetFactor sourceFactor
      targetAdmitted sourceAdmitted True.intro inside 1 (by decide +kernel) oriented
  have targetValue : targetData.form.matrix.a =
      Stereographic.density.eval (Point.environment mapData.image) :=
    (congrArg (fun form : Gram Rational => form.matrix.a) targetData.form_eq).trans
      (show (Stereographic.metric.formAt mapData.image).matrix.a =
        Stereographic.density.eval (Point.environment mapData.image) from rfl)
  rewrite [Fraction.one_mul] at signed
  have densityValue : sourceDensity.eval (Point.environment point) =
      targetData.form.matrix.a * mapData.factor :=
    signed.trans ((Fraction.mul_comm mapData.factor
      (Stereographic.density.eval (Point.environment mapData.image))).trans
      (congrArg (fun value : Rational => value * mapData.factor) targetValue.symm))
  have sourceDeterminant := (congrArg Gram.determinant sourceData.form_eq).trans
    (sourceFactor.eval point sourceAdmitted inside)
  rewrite [Fraction.Field.mul_one_direct] at sourceDeterminant
  exact ⟨densityValue, sourceDeterminant⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end
public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- Unit coordinates bound the same two scalar quotient entries of the directional Jacobian. -/
private theorem quotient_bounds (v : Rational) (lower : 0 ≤ v) (upper : v ≤ 1) :
    let denominator := 1 + v * v
    let factor := (1 + v) / denominator
    let derivative := (1 - 2 * v - v * v) / (denominator * denominator)
    (1 / 2 : Rational) ≤ factor ∧ factor ≤ 2 ∧ -4 ≤ derivative ∧ derivative ≤ 4 := by
  intro denominator factor derivative
  have squareLower := Arithmetic.mul_nonneg_direct lower lower
  have squareUpper : v * v ≤ 1 :=
    (Arithmetic.mul_le_mul_direct upper upper lower (by decide)).trans_eq (by decide)
  have denominatorLower : 1 ≤ denominator :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) squareLower)
  have denominatorUpper : denominator ≤ 2 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) squareUpper).trans_eq (by decide)
  have denominatorPositive : 0 < denominator := (by decide : (0 : Rational) < 1).trans_le denominatorLower
  have numeratorLower : 1 ≤ 1 + v :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) lower)
  have numeratorUpper : 1 + v ≤ 2 :=
    (Arithmetic.add_le_add_direct (Basic.le_refl 1) upper).trans_eq (by decide)
  have factorLower : (1 / 2 : Rational) ≤ factor := by
    apply (Fraction.Order.Field.le_div_iff_pos denominatorPositive).mpr
    exact ((Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorUpper
      (by decide : (0 : Rational) ≤ 1 / 2)).trans_eq (by decide)).trans numeratorLower
  have factorUpper : factor ≤ 2 := by
    apply (Fraction.Order.Field.div_le_iff_pos denominatorPositive).mpr
    exact numeratorUpper.trans ((show (2 : Rational) = 2 * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_left_direct denominatorLower (by decide)))
  have squaredLower : 1 ≤ denominator * denominator :=
    (show (1 : Rational) = 1 * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct denominatorLower denominatorLower (by decide)
        denominatorPositive.le)
  have squaredPositive := Arithmetic.mul_pos_direct denominatorPositive denominatorPositive
  have twiceUpper : 2 * v ≤ 2 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct upper (by decide : (0 : Rational) ≤ 2)).trans_eq
      (by decide)
  have twiceLower : 0 ≤ 2 * v := Arithmetic.mul_nonneg_direct (by decide) lower
  have sumUpper : 2 * v + v * v ≤ 3 :=
    (Arithmetic.add_le_add_direct twiceUpper squareUpper).trans_eq (by decide)
  have sumLower : 0 ≤ 2 * v + v * v :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct twiceLower squareLower)
  have derivativeNumeratorLower : -4 ≤ 1 - 2 * v - v * v :=
    (by decide : (-4 : Rational) ≤ 1 - 3).trans
      ((Arithmetic.sub_le_sub_direct (Basic.le_refl 1) sumUpper).trans_eq (by ring1))
  have derivativeNumeratorUpper : 1 - 2 * v - v * v ≤ 1 :=
    ((show 1 - 2 * v - v * v = 1 - (2 * v + v * v) by ring1).trans_le
      (Arithmetic.sub_le_sub_direct (Basic.le_refl 1) sumLower)).trans_eq (by ring1)
  refine ⟨factorLower, factorUpper, ?_, ?_⟩
  · apply (Fraction.Order.Field.le_div_iff_pos squaredPositive).mpr
    have negative := Arithmetic.neg_le_neg_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct squaredLower (by decide : (0 : Rational) ≤ 4))
    exact (show (-4 : Rational) * (denominator * denominator) = -(4 * (denominator * denominator)) by ring1).trans_le
      ((negative.trans_eq (by decide)).trans derivativeNumeratorLower)
  · apply (Fraction.Order.Field.div_le_iff_pos squaredPositive).mpr
    exact derivativeNumeratorUpper.trans ((by decide : (1 : Rational) ≤ 4).trans
      ((show (4 : Rational) = 4 * 1 by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct squaredLower (by decide))))

/-- The same admitted scalar Jacobian has finite entry bounds and a positive terminal diagonal. -/
private theorem jacobian_bounds (u v : Rational) (uLower : 0 ≤ u) (uUpper : u ≤ 1)
    (vLower : 0 ≤ v) (vUpper : v ≤ 1) :
    let denominator := 1 + v * v
    let factor := (1 + v) / denominator
    let derivative := (1 - 2 * v - v * v) / (denominator * denominator)
    let diagonal := 1 + u * factor + v * u * derivative
    (1 / 2 : Rational) ≤ factor ∧ factor ≤ 2 ∧
      -4 ≤ u * derivative ∧ u * derivative ≤ 4 ∧
      0 ≤ v * factor ∧ v * factor ≤ 2 ∧ 1 ≤ diagonal ∧ diagonal ≤ 7 := by
  intro denominator factor derivative diagonal
  have quotients := quotient_bounds v vLower vUpper
  change (1 / 2 : Rational) ≤ factor ∧ factor ≤ 2 ∧ -4 ≤ derivative ∧ derivative ≤ 4 at quotients
  have factorNonnegative : 0 ≤ factor := (by decide : (0 : Rational) ≤ 1 / 2).trans quotients.1
  have derivativeUpper : u * derivative ≤ 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct quotients.2.2.2 uLower).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct uUpper (by decide : (0 : Rational) ≤ 4)).trans_eq
        (by decide))
  have derivativeLower : -4 ≤ u * derivative := by
    have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct uUpper (by decide : (0 : Rational) ≤ 4)
    have negative := Arithmetic.neg_le_neg_direct bound
    exact ((by decide : (-4 : Rational) = -(1 * 4)).trans_le negative).trans
      ((show -(u * 4) = u * (-4) by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct quotients.2.2.1 uLower))
  have verticalLower := Arithmetic.mul_nonneg_direct vLower factorNonnegative
  have verticalUpper : v * factor ≤ 2 :=
    (Arithmetic.mul_le_mul_direct vUpper quotients.2.1 factorNonnegative (by decide)).trans_eq (by decide)
  have squareNonnegative := Arithmetic.mul_nonneg_direct vLower vLower
  have squareUpper : v * v ≤ 1 :=
    (Arithmetic.mul_le_mul_direct vUpper vUpper vLower (by decide)).trans_eq (by decide)
  have denominatorLower : 1 ≤ denominator :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) squareNonnegative)
  have denominatorPositive : 0 < denominator := (by decide : (0 : Rational) < 1).trans_le denominatorLower
  have squaredPositive := Arithmetic.mul_pos_direct denominatorPositive denominatorPositive
  have factorCross : factor * denominator = 1 + v :=
    Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne'
  have derivativeCross : derivative * (denominator * denominator) = 1 - 2 * v - v * v :=
    Fraction.Field.div_mul_cancel_of_ne _ _ squaredPositive.ne'
  have correctedCross : (factor + v * derivative) * (denominator * denominator) = 1 + 2 * v - v * v := by
    calc
      _ = (factor * denominator) * denominator + v * (derivative * (denominator * denominator)) := by ring1
      _ = (1 + v) * denominator + v * (1 - 2 * v - v * v) := by
        rewrite [factorCross, derivativeCross]
        rfl
      _ = _ := by dsimp only [denominator]; ring1
  have correctedNumerator : 0 ≤ 1 + 2 * v - v * v :=
    (Arithmetic.add_le_add_direct (Arithmetic.sub_nonneg_direct squareUpper)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) vLower)).trans_eq (by ring1)
  have correctedNonnegative : 0 ≤ factor + v * derivative := by
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := denominator * denominator) _ squaredPositive
    exact (show (0 : Rational) * (denominator * denominator) = 0 by ring1).trans_le
      (correctedNumerator.trans_eq correctedCross.symm)
  have diagonalLower : 1 ≤ diagonal :=
    ((show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1)
        (Arithmetic.mul_nonneg_direct uLower correctedNonnegative))).trans_eq (by dsimp only [diagonal]; ring1)
  have horizontalUpper : u * factor ≤ 2 :=
    (Arithmetic.mul_le_mul_direct uUpper quotients.2.1 factorNonnegative (by decide)).trans_eq (by decide)
  have productLower := Arithmetic.mul_nonneg_direct vLower uLower
  have productUpper : v * u ≤ 1 :=
    (Arithmetic.mul_le_mul_direct vUpper uUpper uLower (by decide)).trans_eq (by decide)
  have lastUpper : v * u * derivative ≤ 4 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct quotients.2.2.2 productLower).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct productUpper (by decide : (0 : Rational) ≤ 4)).trans_eq
        (by decide))
  have diagonalUpper : diagonal ≤ 7 :=
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) horizontalUpper) lastUpper).trans_eq (by decide)
  exact ⟨quotients.1, quotients.2.1, derivativeLower, derivativeUpper,
    verticalLower, verticalUpper, diagonalLower, diagonalUpper⟩

/-- Two genuine signed scalar bounds imply the owned canonical rational absolute bound. -/
private theorem absolute_bound (value bound : Rational) (lower : -bound ≤ value) (upper : value ≤ bound) :
    Fraction.abs value ≤ bound := by
  change (if value ≤ -value then -value else value) ≤ bound
  split
  · exact (Arithmetic.neg_le_neg_direct lower).trans_eq (by ring1)
  · exact upper

/-- The actual bounded Jacobian entries give finite bounds for both rotated pullback columns and mixed entries. -/
private theorem weighted_bounds (a b c d coefficient : Rational)
    (aLower : (1 / 2 : Rational) ≤ a) (aUpper : a ≤ 2)
    (bLower : -4 ≤ b) (bUpper : b ≤ 4) (cLower : 0 ≤ c) (cUpper : c ≤ 2)
    (dLower : 1 ≤ d) (dUpper : d ≤ 7)
    (coefficientLower : 1 ≤ coefficient) (coefficientUpper : coefficient ≤ 4) :
    (1 / 4 : Rational) ≤ coefficient * (a * a + c * c) ∧
      (1 / 4 : Rational) ≤ coefficient * (d * d + b * b) ∧
      Fraction.abs (coefficient * (a * b + c * d)) ≤ 88 ∧
      Fraction.abs (coefficient * (-d * c - b * a)) ≤ 88 := by
  have aNonnegative : 0 ≤ a := (by decide +kernel : (0 : Rational) ≤ 1 / 2).trans aLower
  have dNonnegative : 0 ≤ d := (by decide +kernel : (0 : Rational) ≤ 1).trans dLower
  have coefficientNonnegative : 0 ≤ coefficient :=
    (by decide +kernel : (0 : Rational) ≤ 1).trans coefficientLower
  have aSquareLower : (1 / 4 : Rational) ≤ a * a :=
    (by decide +kernel : (1 / 4 : Rational) = (1 / 2) * (1 / 2)).trans_le
      (Arithmetic.mul_le_mul_direct aLower aLower (by decide +kernel) aNonnegative)
  have cSquareLower := Arithmetic.mul_nonneg_direct cLower cLower
  have firstNormLower : (1 / 4 : Rational) ≤ a * a + c * c :=
    (show (1 / 4 : Rational) = 1 / 4 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct aSquareLower cSquareLower)
  have dSquareLower : 1 ≤ d * d :=
    (show (1 : Rational) = 1 * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct dLower dLower (by decide +kernel) dNonnegative)
  have bSquareLower : 0 ≤ b * b := (Arithmetic.sq_nonneg_direct b).trans_eq (by ring1)
  have lastNormLower : (1 / 4 : Rational) ≤ d * d + b * b :=
    (by decide +kernel : (1 / 4 : Rational) ≤ 1).trans
      ((show (1 : Rational) = 1 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct dSquareLower bSquareLower))
  have firstLower : (1 / 4 : Rational) ≤ coefficient * (a * a + c * c) :=
    (show (1 / 4 : Rational) = 1 * (1 / 4) by ring1).trans_le
      (Arithmetic.mul_le_mul_direct coefficientLower firstNormLower (by decide +kernel) coefficientNonnegative)
  have lastLower : (1 / 4 : Rational) ≤ coefficient * (d * d + b * b) :=
    (show (1 / 4 : Rational) = 1 * (1 / 4) by ring1).trans_le
      (Arithmetic.mul_le_mul_direct coefficientLower lastNormLower (by decide +kernel) coefficientNonnegative)
  have firstMixedUpper : a * b ≤ 8 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bUpper aNonnegative).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct aUpper (by decide +kernel : (0 : Rational) ≤ 4)).trans_eq
        (by decide +kernel))
  have firstMixedLower : -8 ≤ a * b := by
    have negative := Arithmetic.neg_le_neg_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct aUpper (by decide +kernel : (0 : Rational) ≤ 4))
    exact ((by decide +kernel : (-8 : Rational) = -(2 * 4)).trans_le negative).trans
      ((show -(a * 4) = a * (-4) by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct bLower aNonnegative))
  have lastMixedUpper : c * d ≤ 14 :=
    (Arithmetic.mul_le_mul_direct cUpper dUpper dNonnegative (by decide +kernel)).trans_eq
      (by decide +kernel)
  have lastMixedLower := Arithmetic.mul_nonneg_direct cLower dNonnegative
  have mixedUpper : a * b + c * d ≤ 22 :=
    (Arithmetic.add_le_add_direct firstMixedUpper lastMixedUpper).trans_eq (by decide +kernel)
  have mixedLower : -22 ≤ a * b + c * d :=
    (by decide +kernel : (-22 : Rational) ≤ -8 + 0).trans
      (Arithmetic.add_le_add_direct firstMixedLower lastMixedLower)
  have weightedUpper : coefficient * (a * b + c * d) ≤ 88 :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct mixedUpper coefficientNonnegative).trans
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct coefficientUpper
        (by decide +kernel : (0 : Rational) ≤ 22)).trans_eq
        (by ring1))
  have weightedLower : -88 ≤ coefficient * (a * b + c * d) := by
    have negative := Arithmetic.neg_le_neg_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct coefficientUpper (by decide +kernel : (0 : Rational) ≤ 22))
    exact ((by ring1 : (-88 : Rational) = -(4 * 22)).trans_le negative).trans
      ((show -(coefficient * 22) = coefficient * (-22) by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct mixedLower coefficientNonnegative))
  have oppositeLower : -88 ≤ coefficient * (-d * c - b * a) :=
    ((by rfl : (-88 : Rational) = -(88 : Rational)).trans_le
      (Arithmetic.neg_le_neg_direct weightedUpper)).trans_eq (by ring1)
  have oppositeUpper : coefficient * (-d * c - b * a) ≤ 88 :=
    (show coefficient * (-d * c - b * a) = -(coefficient * (a * b + c * d)) by ring1).trans_le
      ((Arithmetic.neg_le_neg_direct weightedLower).trans_eq (by ring1))
  exact ⟨firstLower, lastLower, absolute_bound _ _ weightedLower weightedUpper,
    absolute_bound _ _ oppositeLower oppositeUpper⟩

/-- The same retained map and metric caches have finite regional coframe bounds.

The original spherical coefficient and the exact Jacobian pullback determine
both source entries. All three Differential values remain supplied caches;
only scalar inequalities are derived on the original reference triangle.
-/
private theorem field_bounds {index : Quadrant}
    {expressions : RationalMap.Expressions (toSector index)}
    (pullback : Field.Pullback Stereographic.metric expressions)
    {point : Point Rational} (inside : Contains index point)
    {mapAdmitted : expressions.Admitted point}
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) :
    (1 / 4 : Rational) ≤ sourceData.form.matrix.a ∧
      (1 / 2 : Rational) ≤ targetData.form.matrix.a * mapData.factor ∧
      Fraction.abs sourceData.form.matrix.b ≤ 88 := by
  let native := Quadrant.unrotate index point
  let u := native.x
  let v := native.y
  let denominator := 1 + v * v
  let a := (1 + v) / denominator
  let derivative := (1 - 2 * v - v * v) / (denominator * denominator)
  let b := u * derivative
  let c := v * a
  let d := 1 + u * a + v * u * derivative
  let coefficient := Stereographic.density.eval (Point.environment mapData.image)
  have original := covers index point inside
  have uLower : 0 ≤ u := original.1
  have vLower : 0 ≤ v := original.2.1
  have total : u + v ≤ 1 := original.2.2.1
  have uUpper : u ≤ 1 :=
    ((show u = u + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl u) vLower)).trans total
  have vUpper : v ≤ 1 :=
    ((show v = 0 + v by ring1).trans_le
      (Arithmetic.add_le_add_direct uLower (Basic.le_refl v))).trans total
  have bounds := jacobian_bounds u v uLower uUpper vLower vUpper
  change (1 / 2 : Rational) ≤ a ∧ a ≤ 2 ∧ -4 ≤ b ∧ b ≤ 4 ∧
    0 ≤ c ∧ c ≤ 2 ∧ 1 ≤ d ∧ d ≤ 7 at bounds
  have imageInside : Sector.Contains index mapData.image :=
    mapData.image_eq.symm ▸ toSector_contains index point inside
  have disk := imageInside.1
  change radiusSquared.eval (Point.environment mapData.image) ≤ 1 at disk
  rewrite [radiusSquared_eval] at disk
  have coefficientBounds : 1 ≤ coefficient ∧ coefficient ≤ 4 := density_bounds mapData.image disk
  have weighted := weighted_bounds a b c d coefficient bounds.1 bounds.2.1 bounds.2.2.1
    bounds.2.2.2.1 bounds.2.2.2.2.1 bounds.2.2.2.2.2.1 bounds.2.2.2.2.2.2.1
    bounds.2.2.2.2.2.2.2 coefficientBounds.1 coefficientBounds.2
  have target : targetData.form = Gram.ofCoefficients coefficient 0 coefficient :=
    targetData.form_eq.trans (Field.Conformal.formAt Stereographic.density mapData.image)
  have targetCoefficient : targetData.form.matrix.a = coefficient := by
    rewrite [target, Gram.ofCoefficients_matrix]
    rfl
  have metric := pullback.source_cache mapData targetData sourceData
  have firstReading : sourceData.form.matrix.a =
      coefficient * (mapData.jacobian.a * mapData.jacobian.a + mapData.jacobian.c * mapData.jacobian.c) :=
    (congrArg (fun form : Gram Rational => form.matrix.a) metric).trans (by
      rewrite [target]
      change mapData.jacobian.a * (coefficient * mapData.jacobian.a + 0 * mapData.jacobian.c) +
        mapData.jacobian.c * (0 * mapData.jacobian.a + coefficient * mapData.jacobian.c) = _
      ring1)
  have mixedReading : sourceData.form.matrix.b =
      coefficient * (mapData.jacobian.a * mapData.jacobian.b + mapData.jacobian.c * mapData.jacobian.d) :=
    (congrArg (fun form : Gram Rational => form.matrix.b) metric).trans (by
      rewrite [target]
      change mapData.jacobian.a * (coefficient * mapData.jacobian.b + 0 * mapData.jacobian.d) +
        mapData.jacobian.c * (0 * mapData.jacobian.b + coefficient * mapData.jacobian.d) = _
      ring1)
  have jacobian : mapData.jacobian =
      if index.val = 0 ∨ index.val = 2 then (⟨a, b, c, d⟩ : Matrix2 Rational) else ⟨d, -c, -b, a⟩ :=
    mapData.jacobian_eq.trans (toSector_jacobian index expressions point)
  have factorReading : mapData.factor = a * (1 + u * a) :=
    mapData.factor_original.trans (toSector_determinant_eval index expressions point)
  have aNonnegative : 0 ≤ a := (by decide : (0 : Rational) ≤ 1 / 2).trans bounds.1
  have lastLower : 1 ≤ 1 + u * a :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1) (Arithmetic.mul_nonneg_direct uLower aNonnegative))
  have factorLower : (1 / 2 : Rational) ≤ a * (1 + u * a) :=
    (show (1 / 2 : Rational) = (1 / 2) * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct bounds.1 lastLower (by decide) aNonnegative)
  have coefficientNonnegative : 0 ≤ coefficient := (by decide : (0 : Rational) ≤ 1).trans coefficientBounds.1
  have densityLower : (1 / 2 : Rational) ≤ targetData.form.matrix.a * mapData.factor := by
    rewrite [targetCoefficient, factorReading]
    exact (show (1 / 2 : Rational) = 1 * (1 / 2) by ring1).trans_le
      (Arithmetic.mul_le_mul_direct coefficientBounds.1 factorLower (by decide) coefficientNonnegative)
  refine ⟨?_, densityLower, ?_⟩
  · rewrite [firstReading, jacobian]
    split
    · exact weighted.1
    · exact weighted.2.1.trans_eq (by ring1)
  · rewrite [mixedReading, jacobian]
    split
    · exact weighted.2.2.1
    · change Fraction.abs (coefficient * (d * (-c) + (-b) * a)) ≤ 88
      exact (congrArg Fraction.abs
        (show coefficient * (d * (-c) + (-b) * a) = coefficient * (-d * c - b * a) by ring1)).trans_le
          weighted.2.2.2

/-- The owned absolute bound gives the same scalar square bound without a sign choice. -/
private theorem square_bound (value bound : Rational) (bounded : Fraction.abs value ≤ bound) :
    value ^ 2 ≤ bound * bound := by
  have nonnegative := Arithmetic.abs_nonneg_direct value
  have product := Arithmetic.mul_le_mul_direct bounded bounded nonnegative (nonnegative.trans bounded)
  have square : value ^ 2 = Fraction.abs value * Fraction.abs value := by
    change value ^ 2 = (if value ≤ -value then -value else value) *
      (if value ≤ -value then -value else value)
    split <;> ring1
  exact square.trans_le product

/-- The original pulled spherical coframe has explicit finite bounds on its same reference triangle.

The actual map, target metric and source metric Differential caches retain
all original point and coefficient owners. The supplied signed density is
exactly the old determinant-first product cache. Its regional lower bound
and both source-entry bounds require no replacement field, preparation or
comparison and imply no winding, area or integral identity.
-/
theorem regional_bounds {index : Quadrant}
    {expressions : RationalMap.Expressions (toSector index)}
    (pullback : Field.Pullback Stereographic.metric expressions) (sourceDensity : RationalFunction 2)
    (original : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx)
    {point : Point Rational} (inside : Contains index point)
    {mapAdmitted : expressions.Admitted point}
    (mapData : RationalMap.Differential expressions point mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : pullback.source.Admitted point}
    (sourceData : Field.Differential pullback.source point sourceAdmitted) :
    (1 / 4 : Rational) ≤ sourceData.form.matrix.a ∧
      (1 / 2 : Rational) ≤ sourceDensity.eval (Point.environment point) ∧
      Fraction.abs sourceData.form.matrix.b ≤ 88 ∧
      sourceData.form.matrix.b ^ 2 ≤ (88 : Rational) * 88 := by
  have actual := field_bounds pullback inside mapData targetData sourceData
  have density := density_cache pullback sourceDensity original inside mapData targetData sourceData
  exact ⟨actual.1, actual.2.1.trans_eq density.1.symm, actual.2.2, square_bound _ _ actual.2.2⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Space.Sphere
open Stereographic.Sector
open Purelib.Geometry.Rational.Plane

/-- Any retained acceleration differential of an original affine segment reads zero. -/
private theorem line_acceleration_zero (first last : Canonical)
    (source : RationalCurve.Differential (Line.segment first last))
    (acceleration : RationalCurve.Differential source.tangentCurve)
    (time : Rational) : acceleration.tangent time = 0 := by
  let reference := RationalCurve.Differential.ofCurve (Line.segment (last - first) (last - first))
  have same := RationalCurve.Differential.tangent_eq_of_interval acceleration reference 0 1 (by decide) (by
    intro parameter _ _
    refine ⟨source.tangentCurve_defined parameter (Line.segment_defined _ _ _), Line.segment_defined _ _ _, ?_⟩
    rewrite [source.tangentCurve_point, Line.segment_tangent, Line.segment_point]
    apply Gaussian.Basic.ext <;>
      simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1) time
      (source.tangentCurve_defined time (Line.segment_defined _ _ _)) (Line.segment_defined _ _ _)
  exact same.symm.trans ((Line.segment_tangent _ _ reference time).trans (by ring1))

/-- An original real clearing equation reads the same supplied Gaussian value in its native quadrant. -/
private theorem real_cleared_readback (index : Quadrant) (value : Canonical) (first last denominator : Rational)
    (nonzero : denominator ≠ 0)
    (original : value * (⟨denominator, 0⟩ : Canonical) = base index * ⟨first, last⟩) :
    (⟨value.re, value.im⟩ : Point Rational) =
      Quadrant.rotate index ⟨first / denominator, last / denominator⟩ := by
  have divide (value numerator : Rational) (equation : value * denominator = numerator) :
      value = numerator / denominator :=
    Fraction.Field.mul_right_cancel_of_ne nonzero
      (equation.trans (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm)
  have realEquation : value.re * denominator = (base index * (⟨first, last⟩ : Canonical)).re :=
    (show value.re * denominator = value.re * denominator - value.im * 0 by ring1).trans
      (congrArg Gaussian.Basic.re original)
  have imaginaryEquation : value.im * denominator = (base index * (⟨first, last⟩ : Canonical)).im :=
    (show value.im * denominator = value.re * 0 + value.im * denominator by ring1).trans
      (congrArg Gaussian.Basic.im original)
  have point : (⟨value.re, value.im⟩ : Point Rational) =
      ⟨(base index * (⟨first, last⟩ : Canonical)).re / denominator,
        (base index * (⟨first, last⟩ : Canonical)).im / denominator⟩ :=
    Point.ext (divide value.re _ realEquation) (divide value.im _ imaginaryEquation)
  apply point.trans
  have choices : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 :=
    (by decide : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3) index
  rcases choices with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [base, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one,
      Quadrant.rotate_two, Quadrant.rotate_three]
    apply Point.ext <;>
      simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Fraction.Field.div_eq_mul_inv_direct] <;> ring1

/-- The old stored arc differential retains its whole-time original rational velocity. -/
theorem arc_velocity_readback (boundaries : Boundaries) (index : Quadrant)
    (prepared : Prepared (boundaries.curve index 1) 0 1) (time : Rational) :
    prepared.chartTangent time = Quadrant.rotate index
      ⟨-(4 * time) / ((1 + time * time) * (1 + time * time)),
        2 * (1 - time * time) / ((1 + time * time) * (1 + time * time))⟩ := by
  have fromCircle (curve : RationalCurve) (same : curve = Circle.circle (base index))
      (source : RationalCurve.Differential curve) :
      (⟨(source.tangent time).re, (source.tangent time).im⟩ : Point Rational) = Quadrant.rotate index
        ⟨-(4 * time) / ((1 + time * time) * (1 + time * time)),
          2 * (1 - time * time) / ((1 + time * time) * (1 + time * time))⟩ := by
    cases same
    have nonzero := Circle.denominator_real_nonzero time
    have original := real_cleared_readback index (source.tangent time) _ _ _
      (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
      (Circle.tangent_denominator_square _ source time)
    exact original.trans (by rewrite [show time ^ 2 = time * time by ring1,
      show time * time + 1 = 1 + time * time by ring1]; rfl)
  exact fromCircle _ (boundaries.arc_curve index) prepared.differential

/-- The same original arc acceleration cache retains the true rational second-jet reading. -/
private theorem arc_acceleration_readback (boundaries : Boundaries) (index : Quadrant)
    (prepared : Prepared (boundaries.curve index 1) 0 1)
    (acceleration : RationalCurve.Differential prepared.differential.tangentCurve) (time : Rational) :
    (⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ : Point Rational) =
      Quadrant.rotate index ⟨(-4 + 12 * time ^ 2) / (1 + time ^ 2) ^ 3,
        (-12 * time + 4 * time ^ 3) / (1 + time ^ 2) ^ 3⟩ := by
  have fromCircle (curve : RationalCurve) (same : curve = Circle.circle (base index))
      (source : RationalCurve.Differential curve) (second : RationalCurve.Differential source.tangentCurve) :
      (⟨(second.tangent time).re, (second.tangent time).im⟩ : Point Rational) =
        Quadrant.rotate index ⟨(-4 + 12 * time ^ 2) / (1 + time ^ 2) ^ 3,
          (-12 * time + 4 * time ^ 3) / (1 + time ^ 2) ^ 3⟩ := by
    cases same
    have nonzero := Circle.denominator_real_nonzero time
    have original := real_cleared_readback index (second.tangent time) _ _ _
      (Fraction.Field.mul_ne_zero_direct nonzero (Fraction.Field.mul_ne_zero_direct nonzero nonzero))
      (Circle.acceleration_cleared _ source second time)
    apply original.trans
    apply congrArg (Quadrant.rotate index)
    rewrite [show (time ^ 2 + 1) * ((time ^ 2 + 1) * (time ^ 2 + 1)) = (1 + time ^ 2) ^ 3 by ring1]
    apply Point.ext
    · exact congrArg (fun value : Rational => value / (1 + time ^ 2) ^ 3) (by ring1)
    · exact congrArg (fun value : Rational => value / (1 + time ^ 2) ^ 3) (by ring1)
  exact fromCircle _ (boundaries.arc_curve index) prepared.differential acceleration

/-- The exact native chord factory gives its point, velocity and zero acceleration in the original caches. -/
private theorem native_chord_jets (index : Quadrant) {curve : RationalCurve}
    (original : curve = Line.segment (base index) (base (Quadrant.next index)))
    (source : RationalCurve.Differential curve) (acceleration : RationalCurve.Differential source.tangentCurve)
    (time : Rational) :
    (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) =
        parameterize index (1 - time) time ∧
      (⟨(source.tangent time).re, (source.tangent time).im⟩ : Point Rational) =
        Quadrant.rotate index ⟨-1, 1⟩ ∧
      (⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ : Point Rational) = ⟨0, 0⟩ := by
  cases original
  refine ⟨?_, ?_, ?_⟩
  · rewrite [Line.segment_point]
    dsimp only [parameterize, Point.Affine.affineCombinationThree, base]
    apply Point.ext <;> ring1
  · rewrite [Line.segment_tangent, ← parameterize_readback]
    dsimp only [parameterize, Point.Affine.affineCombinationThree, base]
    apply Point.ext <;> simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im] <;> ring1
  · rewrite [line_acceleration_zero _ _ source acceleration time]
    rfl

/-- The retained map differential reads its original Jacobian variation when the genuine native acceleration is zero. -/
private theorem cached_variation {index : Quadrant} {expressions : RationalMap.Expressions (toSector index)}
    {point : Point Rational} {admitted : expressions.Admitted point}
    (data : RationalMap.Differential expressions point admitted) (velocity : Point Rational) :
    data.pushforwardDerivative velocity velocity ⟨0, 0⟩ =
      (let variation := Matrix2.add
        (Matrix2.scalarScale velocity.x
          (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 0)))
        (Matrix2.scalarScale velocity.y
          (Matrix2.RationalFunctions.eval (Point.environment point) (expressions.jacobianDerivatives.get 1)))
       Point.Vector.transform variation velocity) := by
  rewrite [RationalMap.Differential.pushforwardDerivative, RationalMap.Differential.jacobianVariation,
    data.derivatives_eq 0, data.derivatives_eq 1]
  apply Point.ext <;> dsimp only [Point.Vector.transform] <;> ring1

/-- The actual native chord and old spherical arc retain their true point, first-jet and second-jet chart joins. -/
theorem diagonal_chart_jets (boundaries : Boundaries) (index : Quadrant)
    (expressions : RationalMap.Expressions (toSector index))
    {curve : RationalCurve}
    (original : curve = Line.segment (base index) (base (Quadrant.next index)))
    (source : RationalCurve.Differential curve) (sourceAcceleration : RationalCurve.Differential source.tangentCurve)
    (target : Prepared (boundaries.curve index 1) 0 1)
    (targetAcceleration : RationalCurve.Differential target.differential.tangentCurve)
    (time : Rational)
    {admitted : expressions.Admitted (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational)}
    (data : RationalMap.Differential expressions _ admitted) :
    target.chartPoint time = data.image ∧
      target.chartTangent time = Point.Vector.transform data.jacobian
        ⟨(source.tangent time).re, (source.tangent time).im⟩ ∧
      (⟨(targetAcceleration.tangent time).re, (targetAcceleration.tangent time).im⟩ : Point Rational) =
        data.pushforwardDerivative
          ⟨(source.tangent time).re, (source.tangent time).im⟩
          ⟨(source.tangent time).re, (source.tangent time).im⟩
          ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩ := by
  have native := native_chord_jets index original source sourceAcceleration time
  have first := (toSector_boundary_velocities index expressions time).2.1
  have second := (toSector_boundary_accelerations index expressions time).2.1
  refine ⟨?_, ?_, ?_⟩
  · exact ((data.image_eq.trans (congrArg (toSector index).eval native.1)).trans
      (toSector_arc boundaries index time)).symm
  · rewrite [data.jacobian_eq, native.2.1, native.1, first]
    exact arc_velocity_readback boundaries index target time
  · rewrite [native.2.1, native.2.2, cached_variation data _, native.1]
    exact (arc_acceleration_readback boundaries index target targetAcceleration time).trans second.symm

section Arc

variable (boundaries : Boundaries) (index : Quadrant)
variable (prepared : Prepared (boundaries.curve index 1) 0 1)
variable (acceleration : RationalCurve.Differential prepared.differential.tangentCurve)
variable (time : Rational)

/-- The same old arc velocity and genuine acceleration have their original positive circle rate. -/
private theorem arc_velocity_turning :
    Turn.Differential.eta
      (⟨(prepared.differential.tangent time).re, (prepared.differential.tangent time).im⟩ : Pair Rational 1)
      ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ = 2 / (1 + time ^ 2) := by
  have fromCircle (curve : RationalCurve) (original : curve = Circle.circle (base index))
      (source : RationalCurve.Differential curve) (second : RationalCurve.Differential source.tangentCurve) :
      Turn.Differential.eta
        (⟨(source.tangent time).re, (source.tangent time).im⟩ : Pair Rational 1)
        ⟨(second.tangent time).re, (second.tangent time).im⟩ = 2 / (1 + time ^ 2) := by
    cases original
    exact Circle.tangent_turning_pullback _ (Boundaries.base_nonzero index) source second time
  exact fromCircle _ (boundaries.arc_curve index) prepared.differential acceleration

/-- The actual old quarter-arc velocity is nonzero in its original derivative cache. -/
private theorem arc_velocity_nonzero : prepared.differential.tangent time ≠ 0 := by
  have fromCircle (curve : RationalCurve) (original : curve = Circle.circle (base index))
      (source : RationalCurve.Differential curve) : source.tangent time ≠ 0 := by
    cases original
    exact Circle.tangent_nonzero _ (Boundaries.base_nonzero index) source time
  exact fromCircle _ (boundaries.arc_curve index) prepared.differential

end Arc

/-- The old nonzero spherical connection term cancels the true ordinary arc rate. -/
private theorem arc_connection_value (boundaries : Boundaries) (index : Quadrant)
    (prepared : Prepared (boundaries.curve index 1) 0 1) (time : Rational)
    {partials : Field.Expressions Stereographic.metric}
    {expressions : Connection.Expressions Stereographic.metric partials}
    {curvature : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvature Stereographic.densityFactor.factorization)
    {admitted : Stereographic.metric.Admitted (prepared.chartPoint time)}
    (values : Connection.Values expressions (prepared.chartPoint time) admitted) :
    RationalForm.value scaled.forms (prepared.chartPoint time) (prepared.chartTangent time) =
      -(2 / (1 + time ^ 2)) := by
  have unit : Stereographic.radiusSquared.eval (Point.environment (prepared.chartPoint time)) = 1 :=
    boundaries.arc_radius index time
  have actual := Stereographic.scaled_value_on_circle
    (data := values.data) (retained := values.retained) (connection := values.connection)
    scaled values.differential unit (prepared.chartTangent time)
  have determinant := (Radial.arc_determinant prepared time).trans (Radial.arc_eta prepared time)
  dsimp only [Radial.arcPoint, Radial.arcTangent, Point.Determinant.positionDeterminant] at determinant
  have original : (prepared.chartPoint time).x * (prepared.chartTangent time).y -
      (prepared.chartPoint time).y * (prepared.chartTangent time).x = 2 / (1 + time ^ 2) := by
    apply Eq.trans ?_ determinant
    dsimp only [Prepared.chartPoint, Prepared.chartTangent, Prepared.position, Prepared.tangent]
    ring1
  exact actual.trans ((show
    (prepared.chartPoint time).y * (prepared.chartTangent time).x -
      (prepared.chartPoint time).x * (prepared.chartTangent time).y =
      -((prepared.chartPoint time).x * (prepared.chartTangent time).y -
        (prepared.chartPoint time).y * (prepared.chartTangent time).x) by ring1).trans
          (congrArg (fun value : Rational => -value) original))

/-- The original spherical arc has zero intrinsic coefficient with its two genuine retained jet caches. -/
private theorem arc_intrinsic_zero (boundaries : Boundaries) (index : Quadrant)
    (prepared : Prepared (boundaries.curve index 1) 0 1)
    (acceleration : RationalCurve.Differential prepared.differential.tangentCurve) (time : Rational)
    {partials : Field.Expressions Stereographic.metric}
    {expressions : Connection.Expressions Stereographic.metric partials}
    {curvature : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvature Stereographic.densityFactor.factorization)
    {admitted : Stereographic.metric.Admitted (prepared.chartPoint time)}
    (values : Connection.Values expressions (prepared.chartPoint time) admitted) :
    Geodesic.expressionValue Stereographic.densityFactor.factorization expressions
      (prepared.chartPoint time) (prepared.chartTangent time) (prepared.chartTangent time)
      ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ = 0 := by
  have nonzero : (⟨(prepared.differential.tangent time).re,
      (prepared.differential.tangent time).im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    exact arc_velocity_nonzero boundaries index prepared time
      (Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have actual := (Geodesic.expressionValue_eq Stereographic.densityFactor.factorization expressions
    values.retained values.connection (prepared.chartTangent time) (prepared.chartTangent time)
    (⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ : Point Rational)).trans
      (Geodesic.decomposition (factor := Stereographic.densityFactor)
        (data := values.data) (retained := values.retained) (connection := values.connection)
        values.differential scaled _ _ _ nonzero)
  have angular : Turn.Differential.eta
      (⟨(prepared.chartTangent time).x, (prepared.chartTangent time).y⟩ : Pair Rational 1)
      ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ = 2 / (1 + time ^ 2) :=
    arc_velocity_turning boundaries index prepared acceleration time
  let connection := arc_connection_value boundaries index prepared time scaled values
  have sum := congrArg₂ (fun first last : Rational => first + last) angular connection
  exact actual.trans (sum.trans (by ring1))

/-- The same original radial-side acceleration cache vanishes by its genuine affine curve identity. -/
private theorem radial_acceleration_zero (boundaries : Boundaries) (index : Quadrant) (side : Fin 3)
    (radial : side ≠ 1) (source : RationalCurve.Differential (boundaries.curve index side))
    (acceleration : RationalCurve.Differential source.tangentCurve) (time : Rational) :
    acceleration.tangent time = 0 := by
  have fromSegment (curve : RationalCurve) (first last : Canonical) (same : curve = Line.segment first last)
      (actual : RationalCurve.Differential curve) (second : RationalCurve.Differential actual.tangentCurve) :
      second.tangent time = 0 := by
    cases same
    exact line_acceleration_zero first last actual second time
  have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rcases choices with rfl | rfl | rfl
  · exact fromSegment _ _ _ (boundaries.radial_out_curve index) source acceleration
  · exact False.elim (radial rfl)
  · exact fromSegment _ _ _ (boundaries.radial_in_curve index) source acceleration

/-- Both original radial traversals retain their true point, velocity and acceleration chart joins. -/
theorem radial_chart_jets (boundaries : Boundaries) (index : Quadrant) (side : Fin 3) (radial : side ≠ 1)
    (expressions : RationalMap.Expressions (toSector index))
    (source : RationalCurve.Differential (boundaries.curve index side))
    (sourceAcceleration : RationalCurve.Differential source.tangentCurve)
    (target : Prepared (boundaries.curve index side) 0 1)
    (targetAcceleration : RationalCurve.Differential target.differential.tangentCurve)
    (time : Rational)
    {admitted : expressions.Admitted (boundaries.point index side time)}
    (data : RationalMap.Differential expressions _ admitted) :
    target.chartPoint time = data.image ∧
      target.chartTangent time = Point.Vector.transform data.jacobian
        ⟨(source.tangent time).re, (source.tangent time).im⟩ ∧
      (⟨(targetAcceleration.tangent time).re, (targetAcceleration.tangent time).im⟩ : Point Rational) =
        data.pushforwardDerivative
          ⟨(source.tangent time).re, (source.tangent time).im⟩
          ⟨(source.tangent time).re, (source.tangent time).im⟩
          ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩ := by
  have sourceZero : (⟨(sourceAcceleration.tangent time).re,
      (sourceAcceleration.tangent time).im⟩ : Point Rational) = ⟨0, 0⟩ := by
    rewrite [radial_acceleration_zero boundaries index side radial source sourceAcceleration time]
    rfl
  have targetZero : (⟨(targetAcceleration.tangent time).re,
      (targetAcceleration.tangent time).im⟩ : Point Rational) = ⟨0, 0⟩ := by
    rewrite [radial_acceleration_zero boundaries index side radial target.differential targetAcceleration time]
    rfl
  have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rcases choices with rfl | rfl | rfl
  · have point : boundaries.point index 0 time = parameterize index time 0 := by
      rewrite [boundaries.radial_out_point]
      dsimp only [parameterize, Point.Affine.affineCombinationThree, Point.Vector.scale]
      apply Point.ext <;> ring1
    have velocity (actual : RationalCurve.Differential (boundaries.curve index 0)) :
        (⟨(actual.tangent time).re, (actual.tangent time).im⟩ : Point Rational) =
          Quadrant.rotate index ⟨1, 0⟩ := by
      rewrite [boundaries.radial_out_tangent, ← parameterize_readback]
      dsimp only [parameterize, Point.Affine.affineCombinationThree, base]
      apply Point.ext <;> ring1
    refine ⟨?_, ?_, ?_⟩
    · exact ((data.image_eq.trans (congrArg (toSector index).eval point)).trans
        (toSector_radial_out boundaries index time)).symm
    · rewrite [data.jacobian_eq, velocity source, point,
        (toSector_boundary_velocities index expressions time).1]
      exact velocity target.differential
    · rewrite [sourceZero, velocity source, cached_variation data _, point]
      exact targetZero.trans (toSector_boundary_accelerations index expressions time).1.symm
  · exact False.elim (radial rfl)
  · have point : boundaries.point index 2 time = parameterize index 0 (1 - time) := by
      rewrite [boundaries.radial_in_point]
      dsimp only [parameterize, Point.Affine.affineCombinationThree, Point.Vector.scale]
      apply Point.ext <;> ring1
    have velocity (actual : RationalCurve.Differential (boundaries.curve index 2)) :
        (⟨(actual.tangent time).re, (actual.tangent time).im⟩ : Point Rational) =
          Quadrant.rotate index ⟨0, -1⟩ := by
      rewrite [boundaries.radial_in_tangent, ← parameterize_readback]
      dsimp only [parameterize, Point.Affine.affineCombinationThree, base]
      apply Point.ext <;> simp only [Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
    refine ⟨?_, ?_, ?_⟩
    · exact ((data.image_eq.trans (congrArg (toSector index).eval point)).trans
        (toSector_radial_in boundaries index time)).symm
    · rewrite [data.jacobian_eq, velocity source, point,
        (toSector_boundary_velocities index expressions time).2.2]
      exact velocity target.differential
    · rewrite [sourceZero, velocity source, cached_variation data _, point]
      exact targetZero.trans (toSector_boundary_accelerations index expressions time).2.2.symm

/-- The same retained spherical radial connection form vanishes along both genuine signed traversals. -/
private theorem radial_connection_zero (boundaries : Boundaries) (index : Quadrant)
    (side : Fin 3) (radial : side ≠ 1) (prepared : Prepared (boundaries.curve index side) 0 1) (time : Rational)
    {partials : Field.Expressions Stereographic.metric}
    {expressions : Connection.Expressions Stereographic.metric partials}
    {curvature : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvature Stereographic.densityFactor.factorization)
    {admitted : Stereographic.metric.Admitted (prepared.chartPoint time)}
    (values : Connection.Values expressions (prepared.chartPoint time) admitted) :
    RationalForm.value scaled.forms (prepared.chartPoint time) (prepared.chartTangent time) = 0 := by
  have actual := Stereographic.scaled_primitive_value
    (data := values.data) (retained := values.retained) (connection := values.connection)
    scaled values.differential (prepared.chartTangent time)
  apply actual.trans
  have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
    (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
  rcases choices with rfl | rfl | rfl
  · change -Stereographic.Primitive.value (boundaries.point index 0 time)
      (⟨(prepared.differential.tangent time).re, (prepared.differential.tangent time).im⟩ : Point Rational) = 0
    rewrite [boundaries.radial_out_point, boundaries.radial_out_tangent, Stereographic.Primitive.value_readback]
    dsimp only [Point.Vector.scale, base]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · exact False.elim (radial rfl)
  · change -Stereographic.Primitive.value (boundaries.point index 2 time)
      (⟨(prepared.differential.tangent time).re, (prepared.differential.tangent time).im⟩ : Point Rational) = 0
    rewrite [boundaries.radial_in_point, boundaries.radial_in_tangent, Stereographic.Primitive.value_readback]
    dsimp only [Point.Vector.scale, base]
    simp only [Gaussian.Basic.neg_re, Gaussian.Basic.neg_im, Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- The same original proper radial curves have zero intrinsic coefficient with their true cached accelerations. -/
private theorem radial_intrinsic_zero (boundaries : Boundaries) (index : Quadrant)
    (side : Fin 3) (radial : side ≠ 1) (prepared : Prepared (boundaries.curve index side) 0 1)
    (acceleration : RationalCurve.Differential prepared.differential.tangentCurve) (time : Rational)
    {partials : Field.Expressions Stereographic.metric}
    {expressions : Connection.Expressions Stereographic.metric partials}
    {curvature : Curvature.Expressions expressions}
    (scaled : Connection.Scaled curvature Stereographic.densityFactor.factorization)
    {admitted : Stereographic.metric.Admitted (prepared.chartPoint time)}
    (values : Connection.Values expressions (prepared.chartPoint time) admitted) :
    Geodesic.expressionValue Stereographic.densityFactor.factorization expressions
      (prepared.chartPoint time) (prepared.chartTangent time) (prepared.chartTangent time)
      ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ = 0 := by
  have nonzero : prepared.differential.tangent time ≠ 0 := by
    have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
      (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
    rcases choices with rfl | rfl | rfl
    · rewrite [boundaries.radial_out_tangent]
      exact Boundaries.base_nonzero index
    · exact False.elim (radial rfl)
    · rewrite [boundaries.radial_in_tangent]
      intro zero
      apply Boundaries.base_nonzero (Quadrant.next index)
      exact (show base (Quadrant.next index) = -(-base (Quadrant.next index)) by ring1).trans
        ((congrArg (fun value : Canonical => -value) zero).trans (by ring1))
  have pairNonzero : (⟨(prepared.chartTangent time).x,
      (prepared.chartTangent time).y⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    exact nonzero (Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero))
  have actual := (Geodesic.expressionValue_eq Stereographic.densityFactor.factorization expressions
    values.retained values.connection (prepared.chartTangent time) (prepared.chartTangent time)
    (⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ : Point Rational)).trans
      (Geodesic.decomposition (factor := Stereographic.densityFactor)
        (data := values.data) (retained := values.retained) (connection := values.connection)
        values.differential scaled _ _ _ pairNonzero)
  have angular : Turn.Differential.eta
      (⟨(prepared.chartTangent time).x, (prepared.chartTangent time).y⟩ : Pair Rational 1)
      ⟨(acceleration.tangent time).re, (acceleration.tangent time).im⟩ = 0 := by
    rewrite [radial_acceleration_zero boundaries index side radial prepared.differential acceleration time]
    dsimp only [Turn.Differential.eta]
    simp only [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  let connection := radial_connection_zero boundaries index side radial prepared time scaled values
  have sum := congrArg₂ (fun first last : Rational => first + last) angular connection
  exact actual.trans (sum.trans (by ring1))

/-- Every native triangle side has zero intrinsic coefficient in its genuine pulled-back metric.

The original native and spherical side curves, their first and second
jets, actual map and metric caches and local density factor identify the
coefficient pointwise on the same unit interval. No programme or output
identity is required.
-/
theorem native_intrinsic_zero (boundaries : Boundaries) (index : Quadrant) (side : Fin 3)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions) (sourceDensity : RationalFunction 2)
    (densityOriginal : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx)
    {targetPartials : Field.Expressions Stereographic.metric}
    {sourcePartials : Field.Expressions pullback.source}
    (targetExpressions : Connection.Expressions Stereographic.metric targetPartials)
    (sourceExpressions : Connection.Expressions pullback.source sourcePartials)
    {targetCurvature : Curvature.Expressions targetExpressions}
    (targetScaled : Connection.Scaled targetCurvature Stereographic.densityFactor.factorization)
    {curve : RationalCurve}
    (original : curve = if side.val = 1 then Line.segment (base index) (base (Quadrant.next index))
      else boundaries.curve index side)
    (source : RationalCurve.Differential curve)
    (sourceAcceleration : RationalCurve.Differential source.tangentCurve)
    (target : Prepared (boundaries.curve index side) 0 1)
    (targetAcceleration : RationalCurve.Differential target.differential.tangentCurve)
    (mapDomains : ∀ time, 0 ≤ time → time ≤ 1 → expressions.Admitted
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (mapData : ∀ time lower upper, RationalMap.Differential expressions _ (mapDomains time lower upper))
    (targetDomains : ∀ time lower upper, Stereographic.metric.Admitted (mapData time lower upper).image)
    (sourceDomains : ∀ time, 0 ≤ time → time ≤ 1 → pullback.source.Admitted
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (targets : ∀ time lower upper, Values targetExpressions _ (targetDomains time lower upper))
    (sources : ∀ time lower upper, Values sourceExpressions _ (sourceDomains time lower upper))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Geodesic.expressionValue
      (density_on index expressions pullback sourceDensity densityOriginal).factorization
      sourceExpressions ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩ = 0 := by
  have inside (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Contains index (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) := by
    have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
      (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
    rcases choices with rfl | rfl | rfl
    · cases original
      change Contains index (boundaries.point index 0 time)
      rewrite [← radial_out boundaries index time]
      exact parameterize_contains index time 0 lower (by decide)
        ((show time + 0 = time by ring1).trans_le upper)
    · rewrite [(native_chord_jets index original source sourceAcceleration time).1]
      exact parameterize_contains index (1 - time) time
        (Fraction.Order.Arithmetic.sub_nonneg_direct upper) lower
        ((show (1 : Rational) - time + time = 1 by ring1).trans_le (Fraction.Order.Basic.le_refl 1))
    · cases original
      change Contains index (boundaries.point index 2 time)
      rewrite [← radial_in boundaries index time]
      exact parameterize_contains index 0 (1 - time) (by decide)
        (Fraction.Order.Arithmetic.sub_nonneg_direct upper)
        ((show (0 : Rational) + (1 - time) = 1 - time by ring1).trans_le
          ((Fraction.Order.Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)))
  have joins (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      target.chartPoint time = (mapData time lower upper).image ∧
        target.chartTangent time = Point.Vector.transform (mapData time lower upper).jacobian
          ⟨(source.tangent time).re, (source.tangent time).im⟩ ∧
        (⟨(targetAcceleration.tangent time).re,
          (targetAcceleration.tangent time).im⟩ : Point Rational) =
          (mapData time lower upper).pushforwardDerivative
            ⟨(source.tangent time).re, (source.tangent time).im⟩
            ⟨(source.tangent time).re, (source.tangent time).im⟩
            ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩ := by
    have choices : side = 0 ∨ side = 1 ∨ side = 2 :=
      (by decide : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2) side
    rcases choices with rfl | rfl | rfl
    · cases original
      exact radial_chart_jets boundaries index 0 (by decide) expressions source sourceAcceleration target
        targetAcceleration time (mapData time lower upper)
    · exact diagonal_chart_jets boundaries index expressions original source sourceAcceleration target
        targetAcceleration time (mapData time lower upper)
    · cases original
      exact radial_chart_jets boundaries index 2 (by decide) expressions source sourceAcceleration target
        targetAcceleration time (mapData time lower upper)
  have targetZero (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
      Geodesic.expressionValue Stereographic.densityFactor.factorization targetExpressions
        (target.chartPoint time) (target.chartTangent time) (target.chartTangent time)
        ⟨(targetAcceleration.tangent time).re, (targetAcceleration.tangent time).im⟩ = 0 := by
    have point := (joins time lower upper).1
    have atCurve (actualPoint : Point Rational) (domain : Stereographic.metric.Admitted actualPoint)
        (values : Connection.Values targetExpressions actualPoint domain)
        (same : actualPoint = target.chartPoint time) :
        Geodesic.expressionValue Stereographic.densityFactor.factorization targetExpressions
          (target.chartPoint time) (target.chartTangent time) (target.chartTangent time)
          ⟨(targetAcceleration.tangent time).re, (targetAcceleration.tangent time).im⟩ = 0 := by
      cases same
      by_cases middle : side = 1
      · cases middle
        exact arc_intrinsic_zero boundaries index target targetAcceleration time targetScaled values
      · exact radial_intrinsic_zero boundaries index side middle target targetAcceleration time
          targetScaled values
    exact atCurve _ (targetDomains time lower upper) (targets time lower upper) point.symm
  let sourceFactor := density_on index expressions pullback sourceDensity densityOriginal
  have positive : 0 < (1 : Rational) * (mapData time lower upper).factor :=
    ((toSector_determinant_positive index expressions _ (inside time lower upper)).trans_eq
      (mapData time lower upper).factor_original.symm).trans_eq (by ring1)
  have actual := Geodesic.curveCoefficient_pullback pullback (mapData time lower upper)
    (targets time lower upper).connection (sources time lower upper).connection 1 (by decide) positive
    targetExpressions sourceExpressions (targets time lower upper).retained
    (sources time lower upper).retained
    Stereographic.densityFactor.factorization sourceFactor.factorization
    (Stereographic.density_defined _) (sourceFactor.density_defined _
      (sourceDomains time lower upper) (inside time lower upper))
    (Stereographic.density_positive _) (sourceFactor.density_positive _
      (sourceDomains time lower upper) (inside time lower upper))
    source target.differential sourceAcceleration targetAcceleration rfl rfl time rfl
    (joins time lower upper).1 (joins time lower upper).2.1 (joins time lower upper).2.2
  have zeroTarget : (⟨Geodesic.expressionValue Stereographic.densityFactor.factorization targetExpressions
      (target.chartPoint time) (target.chartTangent time) (target.chartTangent time)
      ⟨(targetAcceleration.tangent time).re, (targetAcceleration.tangent time).im⟩, 0⟩ : Canonical) = 0 :=
    Gaussian.Basic.ext (targetZero time lower upper) rfl
  have coefficient := zeroTarget.symm.trans (actual.trans (Gaussian.Basic.one_mul _))
  exact (congrArg Canonical.re coefficient).symm

/-- The original zero programme admits the actual intrinsic coefficient of every native pulled-back triangle side.

The native source curve keeps its exact line or radial factory identity.
Its retained differential and acceleration, the old spherical target jets
and the original map partial banks derive both chart jets. Local density
positivity follows on the genuine native triangle; no global extension,
source balance or integral assignment is supplied.
-/
theorem native_intrinsic_admitted (boundaries : Boundaries) (index : Quadrant) (side : Fin 3)
    (expressions : RationalMap.Expressions (toSector index))
    (pullback : Field.Pullback Stereographic.metric expressions) (sourceDensity : RationalFunction 2)
    (densityOriginal : sourceDensity = RationalFunction.mul expressions.determinant pullback.composed.xx)
    {targetPartials : Field.Expressions Stereographic.metric}
    {sourcePartials : Field.Expressions pullback.source}
    (targetExpressions : Connection.Expressions Stereographic.metric targetPartials)
    (sourceExpressions : Connection.Expressions pullback.source sourcePartials)
    {targetCurvature : Curvature.Expressions targetExpressions}
    (targetScaled : Connection.Scaled targetCurvature Stereographic.densityFactor.factorization)
    {curve : RationalCurve}
    (original : curve = if side.val = 1 then Line.segment (base index) (base (Quadrant.next index))
      else boundaries.curve index side)
    (source : RationalCurve.Differential curve)
    (sourceAcceleration : RationalCurve.Differential source.tangentCurve)
    (target : Prepared (boundaries.curve index side) 0 1)
    (targetAcceleration : RationalCurve.Differential target.differential.tangentCurve)
    (mapDomains : ∀ time, 0 ≤ time → time ≤ 1 → expressions.Admitted
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (mapData : ∀ time lower upper, RationalMap.Differential expressions _ (mapDomains time lower upper))
    (targetDomains : ∀ time lower upper, Stereographic.metric.Admitted (mapData time lower upper).image)
    (sourceDomains : ∀ time, 0 ≤ time → time ≤ 1 → pullback.source.Admitted
      (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational))
    (targets : ∀ time lower upper, Values targetExpressions _ (targetDomains time lower upper))
    (sources : ∀ time lower upper, Values sourceExpressions _ (sourceDomains time lower upper))
    (program : RefinementProgram)
    (zeroAdmission : program.Admits (fun _ => (0 : Canonical))) :
    program.Admits (fun time => (⟨Geodesic.expressionValue
      (density_on index expressions pullback sourceDensity densityOriginal).factorization
      sourceExpressions ⟨(curve.point time).re, (curve.point time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(source.tangent time).re, (source.tangent time).im⟩
      ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩, 0⟩ : Canonical)) := by
  apply zeroAdmission.congr
  intro time lower upper
  have zero := native_intrinsic_zero boundaries index side expressions pullback sourceDensity densityOriginal
    targetExpressions sourceExpressions targetScaled original source sourceAcceleration target targetAcceleration
    mapDomains mapData targetDomains sourceDomains targets sources time lower upper
  exact Gaussian.Basic.ext zero.symm rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
