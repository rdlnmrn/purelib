module

public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Bounds.Horner
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Coefficient bounds for original multivariate polynomials

A structural fold over the original finite exponents and coefficients computes
squared value and squared displacement bounds in the existing Horner pair.
The same bound applies to two environments in one retained coordinate ball;
no derivative bound, root, normalization or completed function is assumed.
-/

public section

namespace Purelib.Polynomial.Multivariate.Sparse.Bounds

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Bounds.Square
open Purelib.Polynomial.Bounds (Horner)

/-- The actual scalar pair obeys the same retained value and displacement bounds. -/
private abbrev Spec (bounds : Horner) (first last distance : Rational) : Prop :=
  0 ≤ bounds.value ∧ 0 ≤ bounds.slope ∧ first ^ 2 ≤ bounds.value ∧
    last ^ 2 ≤ bounds.value ∧ (first - last) ^ 2 ≤ bounds.slope * distance

/-- Multiply two original squared value and displacement bounds. -/
@[expose] def product (first last : Horner) : Horner :=
  ⟨first.value * last.value, 2 * (first.slope * last.value + first.value * last.slope)⟩

/-- Add two original squared value and displacement bounds. -/
@[expose] def sum (first last : Horner) : Horner :=
  ⟨2 * (first.value + last.value), 2 * (first.slope + last.slope)⟩

/-- Constant readings have zero actual displacement. -/
private theorem constant_spec (value distance : Rational) : Spec ⟨value ^ 2, 0⟩ value value distance := by
  refine ⟨Arithmetic.sq_nonneg_direct _, Basic.le_refl _, Basic.le_refl _, Basic.le_refl _, ?_⟩
  exact (show (value - value) ^ 2 = (0 : Rational) * distance by ring1).le

/-- True factor readings derive the same product bound without a derivative premise. -/
private theorem product_spec {first last : Horner} {a b c d distance : Rational}
    (firstSpec : Spec first a b distance) (lastSpec : Spec last c d distance)
    (distanceNonnegative : 0 ≤ distance) : Spec (product first last) (a * c) (b * d) distance := by
  have firstValue := Arithmetic.mul_nonneg_direct firstSpec.1 lastSpec.1
  have firstSlope := Arithmetic.mul_nonneg_direct firstSpec.2.1 lastSpec.1
  have lastSlope := Arithmetic.mul_nonneg_direct firstSpec.1 lastSpec.2.1
  refine ⟨firstValue, twice_nonneg (add_nonneg firstSlope lastSlope), ?_, ?_, ?_⟩
  · exact (show (a * c) ^ 2 = a ^ 2 * c ^ 2 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct firstSpec.2.2.1 lastSpec.2.2.1
        (Arithmetic.sq_nonneg_direct c) firstSpec.1)
  · exact (show (b * d) ^ 2 = b ^ 2 * d ^ 2 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct firstSpec.2.2.2.1 lastSpec.2.2.2.1
        (Arithmetic.sq_nonneg_direct d) firstSpec.1)
  · have left := Arithmetic.mul_le_mul_direct firstSpec.2.2.2.2 lastSpec.2.2.1
      (Arithmetic.sq_nonneg_direct c) (Arithmetic.mul_nonneg_direct firstSpec.2.1 distanceNonnegative)
    have right := Arithmetic.mul_le_mul_direct firstSpec.2.2.2.1 lastSpec.2.2.2.2
      (Arithmetic.sq_nonneg_direct (c - d)) firstSpec.1
    calc
      (a * c - b * d) ^ 2 = ((a - b) * c + b * (c - d)) ^ 2 := by ring1
      _ ≤ 2 * (((a - b) * c) ^ 2 + (b * (c - d)) ^ 2) := add_sq_le_two _ _
      _ = 2 * ((a - b) ^ 2 * c ^ 2 + b ^ 2 * (c - d) ^ 2) := by ring1
      _ ≤ 2 * ((first.slope * distance) * last.value + first.value * (last.slope * distance)) :=
        twice_le_twice (Arithmetic.add_le_add_direct left right)
      _ = (product first last).slope * distance := by dsimp only [product]; ring1

/-- True summand readings derive the same sum bound without a desired displacement estimate. -/
private theorem sum_spec {first last : Horner} {a b c d distance : Rational}
    (firstSpec : Spec first a b distance) (lastSpec : Spec last c d distance) :
    Spec (sum first last) (a + c) (b + d) distance := by
  refine ⟨twice_nonneg (add_nonneg firstSpec.1 lastSpec.1),
    twice_nonneg (add_nonneg firstSpec.2.1 lastSpec.2.1), ?_, ?_, ?_⟩
  · exact (add_sq_le_two a c).trans
      (twice_le_twice (Arithmetic.add_le_add_direct firstSpec.2.2.1 lastSpec.2.2.1))
  · exact (add_sq_le_two b d).trans
      (twice_le_twice (Arithmetic.add_le_add_direct firstSpec.2.2.2.1 lastSpec.2.2.2.1))
  · calc
      (a + c - (b + d)) ^ 2 = ((a - b) + (c - d)) ^ 2 := by ring1
      _ ≤ 2 * ((a - b) ^ 2 + (c - d) ^ 2) := add_sq_le_two _ _
      _ ≤ 2 * (first.slope * distance + last.slope * distance) :=
        twice_le_twice (Arithmetic.add_le_add_direct firstSpec.2.2.2.2 lastSpec.2.2.2.2)
      _ = (sum first last).slope * distance := by dsimp only [sum]; ring1

/-- Compute a bound for the actual finite natural power of one original coordinate. -/
@[expose] def power (radius : Rational) : Nat → Horner
  | 0 => ⟨1, 0⟩
  | exponent + 1 => product (power radius exponent) ⟨radius, 1⟩

/-- The computed power bound reads the actual original powers of both coordinates. -/
private theorem power_spec (radius distance a b : Rational) (radiusNonnegative : 0 ≤ radius)
    (distanceNonnegative : 0 ≤ distance) (first : a ^ 2 ≤ radius) (last : b ^ 2 ≤ radius)
    (difference : (a - b) ^ 2 ≤ distance) :
    ∀ exponent, Spec (power radius exponent) (a ^ exponent) (b ^ exponent) distance
  | 0 => by
      change Spec ⟨1, 0⟩ 1 1 distance
      exact constant_spec 1 distance
  | exponent + 1 => by
      have coordinateSpec : Spec ⟨radius, 1⟩ a b distance :=
        ⟨radiusNonnegative, by change (0 : Rational) ≤ 1; decide, first, last,
          difference.trans_eq (Purelib.Data.Rat.Fraction.Field.one_mul distance).symm⟩
      have retained := product_spec
        (power_spec radius distance a b radiusNonnegative distanceNonnegative first last difference exponent)
        coordinateSpec distanceNonnegative
      rewrite [pow_succ, pow_succ]
      exact retained

/-- Compute bounds from the same structural vector of original monomial exponents. -/
@[expose] def monomial (radius : Rational) : {arity : Nat} → Monomial arity → Horner
  | 0, .nil => ⟨1, 0⟩
  | _ + 1, .cons exponent tail =>
      let first := power radius exponent
      let last := monomial radius tail
      product first last

/-- The original finite monomial reads within its coefficient-computed paired bound. -/
private theorem monomial_spec {arity : Nat} (input : Monomial arity) (radius distance : Rational)
    (first last : Fin arity → Rational) (radiusNonnegative : 0 ≤ radius) (distanceNonnegative : 0 ≤ distance)
    (firstBounds : ∀ index, first index ^ 2 ≤ radius) (lastBounds : ∀ index, last index ^ 2 ≤ radius)
    (differences : ∀ index, (first index - last index) ^ 2 ≤ distance) :
    Spec (monomial radius input) (input.eval first) (input.eval last) distance := by
  induction input with
  | nil => exact constant_spec 1 distance
  | cons exponent tail ih =>
      exact product_spec
        (power_spec radius distance (first 0) (last 0) radiusNonnegative distanceNonnegative
          (firstBounds 0) (lastBounds 0) (differences 0) exponent)
        (ih (fun index => first index.succ) (fun index => last index.succ)
          (fun index => firstBounds index.succ) (fun index => lastBounds index.succ)
          (fun index => differences index.succ)) distanceNonnegative

/-- Compute one original term's bound while retaining its actual coefficient square. -/
@[expose] def term {arity : Nat} (radius : Rational) (input : Term Rational arity) : Horner :=
  let coefficient : Horner := ⟨input.coefficient ^ 2, 0⟩
  let powers := monomial radius input.monomial
  product coefficient powers

/-- Compute one paired bound by the original finite ordered term list. -/
@[expose] def terms {arity : Nat} (radius : Rational) : List (Term Rational arity) → Horner
  | [] => ⟨0, 0⟩
  | first :: last =>
      let head := term radius first
      let tail := terms radius last
      sum head tail

/-- The original ordered coefficient fold bounds both actual readings and their squared displacement. -/
private theorem terms_spec {arity : Nat} (input : List (Term Rational arity)) (radius distance : Rational)
    (first last : Fin arity → Rational) (radiusNonnegative : 0 ≤ radius) (distanceNonnegative : 0 ≤ distance)
    (firstBounds : ∀ index, first index ^ 2 ≤ radius) (lastBounds : ∀ index, last index ^ 2 ≤ radius)
    (differences : ∀ index, (first index - last index) ^ 2 ≤ distance) :
    Spec (terms radius input) (Terms.eval first input) (Terms.eval last input) distance := by
  induction input with
  | nil => exact constant_spec 0 distance
  | cons head tail ih =>
      exact sum_spec
        (product_spec (constant_spec head.coefficient distance)
          (monomial_spec head.monomial radius distance first last radiusNonnegative distanceNonnegative
            firstBounds lastBounds differences) distanceNonnegative) ih

/-- Compute a squared value and squared Lipschitz bound from the retained original sparse coefficients.

The existing Horner carrier stores both results of the same original
coefficient fold. Its slope multiplies any common squared bound on all
coordinate displacements; the coordinate ball and polynomial remain supplied.
-/
@[expose] def bounds {arity : Nat} (polynomial : Sparse Rational arity) (radius : Rational) : Horner :=
  terms radius polynomial.terms

/-- Both computed components are nonnegative for a genuine nonnegative coordinate-square radius. -/
theorem nonnegative {arity : Nat} (polynomial : Sparse Rational arity) (radius : Rational)
    (radiusNonnegative : 0 ≤ radius) : 0 ≤ (bounds polynomial radius).value ∧ 0 ≤ (bounds polynomial radius).slope := by
  have actual := terms_spec polynomial.terms radius 0 (fun _ => 0) (fun _ => 0)
    radiusNonnegative (Basic.le_refl _) (fun _ => radiusNonnegative) (fun _ => radiusNonnegative)
    (fun _ => Basic.le_refl _)
  exact ⟨actual.1, actual.2.1⟩

/-- Actual bounded coordinate readings satisfy the original computed squared value bound. -/
theorem value_sq_le {arity : Nat} (polynomial : Sparse Rational arity) (radius : Rational)
    (radiusNonnegative : 0 ≤ radius) (environment : Fin arity → Rational)
    (inside : ∀ index, environment index ^ 2 ≤ radius) :
    polynomial.eval environment ^ 2 ≤ (bounds polynomial radius).value := by
  have actual := terms_spec polynomial.terms radius 0 environment environment radiusNonnegative
    (Basic.le_refl _) inside inside (fun index => by
      exact (show (environment index - environment index) ^ 2 = (0 : Rational) by ring1).le)
  exact actual.2.2.1

/-- Two actual bounded environments satisfy the same computed squared Lipschitz bound.

The supplied distance bounds each original coordinate displacement square.
All value and slope constants are derived from the same retained finite
coefficients; no derivative-error or output-agreement premise is consumed.
-/
theorem difference_sq_le {arity : Nat} (polynomial : Sparse Rational arity) (radius distance : Rational)
    (radiusNonnegative : 0 ≤ radius) (distanceNonnegative : 0 ≤ distance)
    (first last : Fin arity → Rational) (firstBounds : ∀ index, first index ^ 2 ≤ radius)
    (lastBounds : ∀ index, last index ^ 2 ≤ radius)
    (differences : ∀ index, (first index - last index) ^ 2 ≤ distance) :
    (polynomial.eval first - polynomial.eval last) ^ 2 ≤ (bounds polynomial radius).slope * distance := by
  exact (terms_spec polynomial.terms radius distance first last radiusNonnegative distanceNonnegative
    firstBounds lastBounds differences).2.2.2.2

/-- Order both components of the original paired bound, retaining nonnegativity of the lower pair. -/
private abbrev Ordered (lower upper : Horner) : Prop :=
  0 ≤ lower.value ∧ 0 ≤ lower.slope ∧ lower.value ≤ upper.value ∧ lower.slope ≤ upper.slope

/-- The exact componentwise product preserves order of nonnegative pairs. -/
private theorem product_ordered {a b c d : Horner} (first : Ordered a b) (last : Ordered c d) :
    Ordered (product a c) (product b d) :=
  ⟨Arithmetic.mul_nonneg_direct first.1 last.1,
    twice_nonneg (add_nonneg (Arithmetic.mul_nonneg_direct first.2.1 last.1)
      (Arithmetic.mul_nonneg_direct first.1 last.2.1)),
    Arithmetic.mul_le_mul_direct first.2.2.1 last.2.2.1 last.1 (first.1.trans first.2.2.1),
    twice_le_twice (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_direct first.2.2.2 last.2.2.1 last.1 (first.2.1.trans first.2.2.2))
      (Arithmetic.mul_le_mul_direct first.2.2.1 last.2.2.2 last.2.1 (first.1.trans first.2.2.1)))⟩

/-- The exact componentwise sum preserves order of nonnegative pairs. -/
private theorem sum_ordered {a b c d : Horner} (first : Ordered a b) (last : Ordered c d) :
    Ordered (sum a c) (sum b d) :=
  ⟨twice_nonneg (add_nonneg first.1 last.1), twice_nonneg (add_nonneg first.2.1 last.2.1),
    twice_le_twice (Arithmetic.add_le_add_direct first.2.2.1 last.2.2.1),
    twice_le_twice (Arithmetic.add_le_add_direct first.2.2.2 last.2.2.2)⟩

/-- Repeated products preserve order of the original nonnegative power bounds. -/
private theorem power_ordered {radius outer : Rational} (nonnegative : 0 ≤ radius) (order : radius ≤ outer) :
    ∀ exponent, Ordered (power radius exponent) (power outer exponent)
  | 0 => ⟨(by decide : (0 : Rational) ≤ 1), Basic.le_refl 0, Basic.le_refl _, Basic.le_refl _⟩
  | exponent + 1 =>
      product_ordered (power_ordered nonnegative order exponent)
        (show Ordered ⟨radius, 1⟩ ⟨outer, 1⟩ from
          ⟨nonnegative, (by decide : (0 : Rational) ≤ 1), order, Basic.le_refl _⟩)

/-- Each original monomial's bound is monotone in the common squared coordinate radius. -/
private theorem monomial_ordered {arity : Nat} {radius outer : Rational} (nonnegative : 0 ≤ radius)
    (order : radius ≤ outer) (source : Monomial arity) :
    Ordered (monomial radius source) (monomial outer source) := by
  induction source with
  | nil => exact ⟨(by decide : (0 : Rational) ≤ 1), Basic.le_refl 0, Basic.le_refl _, Basic.le_refl _⟩
  | cons exponent tail previous => exact product_ordered (power_ordered nonnegative order exponent) previous

/-- The original sparse squared value and difference bounds grow with the squared coordinate radius. -/
theorem bounds_le {arity : Nat} (source : Sparse Rational arity) {radius outer : Rational}
    (nonnegative : 0 ≤ radius) (order : radius ≤ outer) :
    (bounds source radius).value ≤ (bounds source outer).value ∧
      (bounds source radius).slope ≤ (bounds source outer).slope := by
  have comparison : Ordered (terms radius source.terms) (terms outer source.terms) := by
    induction source.terms with
    | nil => exact ⟨Basic.le_refl _, Basic.le_refl _, Basic.le_refl _, Basic.le_refl _⟩
    | cons head tail previous =>
        have coefficient : Ordered ⟨head.coefficient ^ 2, 0⟩ ⟨head.coefficient ^ 2, 0⟩ :=
          ⟨Arithmetic.sq_nonneg_direct _, Basic.le_refl _, Basic.le_refl _, Basic.le_refl _⟩
        exact sum_ordered (product_ordered coefficient (monomial_ordered nonnegative order head.monomial)) previous
  exact comparison.2.2

end Purelib.Polynomial.Multivariate.Sparse.Bounds
