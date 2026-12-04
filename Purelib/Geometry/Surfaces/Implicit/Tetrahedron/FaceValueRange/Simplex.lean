module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.FaceValueRange
public import Purelib.Polynomial.Multivariate.Rational.CoefficientPartition
public import Purelib.Polynomial.Multivariate.Rational.Homogeneous.Composition
import Purelib.Algebra.FiniteSum.Fin

/-!
# Finite simplex coefficient bounds for the original implicit polynomial

The original sparse equation is composed with the actual tetrahedral
vertex coordinates and homogenized with the sum of the four weights.
The canonical terms of that sum's power give the finite normalized
coefficient partition. Each face selects only the supported coefficients.
-/

namespace Purelib.Geometry.Surfaces.Implicit.FaceValueRange.Simplex

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Multivariate.Sparse.CoefficientPartition (Checked Inspection)

set_option genInjectivity false in
/-- The original polynomial and its original normalization power on one tetrahedron's barycentric coordinates. -/
public structure Tables (equation : Sparse Rational 3) (box : Box) (index : Fin 6) where
  /-- The composed original equation in the four original vertex variables. -/
  polynomial : Sparse Rational 4
  /-- The original normalization power of the sum of all four vertex variables. -/
  basis : Sparse Rational 4
  /-- The composition reads the actual equation on each original barycentric point. -/
  polynomial_eq : ∀ point : Barycentric, polynomial.eval point.weight =
    spatialEval equation (point.position (box.tetrahedronVertices index))
  /-- The same four original weights normalize the retained basis. -/
  basis_unit : ∀ point : Barycentric, basis.eval point.weight = 1

/-- The original coordinate's affine polynomial in the four vertex weights. -/
private def linear (values : Fin 4 → Rational) : Sparse Rational 4 :=
  let entry := fun index : Fin 4 => (⟨Monomial.atom 4 index, values index⟩ : Term Rational 4)
  Sparse.ofTerms [entry 0, entry 1, entry 2, entry 3]

/-- The original affine polynomial reads the same weighted sum as the geometric location. -/
private theorem linear_eval (values : Fin 4 → Rational) (point : Barycentric) :
    (linear values).eval point.weight = point.affine values := by
  unfold linear
  rw [Sparse.eval_ofTerms]
  change Terms.eval point.weight [⟨Monomial.atom 4 0, values 0⟩, ⟨Monomial.atom 4 1, values 1⟩,
    ⟨Monomial.atom 4 2, values 2⟩, ⟨Monomial.atom 4 3, values 3⟩] = _
  dsimp only [Terms.eval, Term.eval]
  rw [Monomial.eval_atom, Monomial.eval_atom, Monomial.eval_atom, Monomial.eval_atom]
  unfold Barycentric.affine
  rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
  have empty : sumFin (fun i : Fin 0 => point.weight i.succ.succ.succ.succ * values i.succ.succ.succ.succ) = 0 := rfl
  rw [empty]
  rw [mul_comm (values 0) (point.weight 0), mul_comm (values 1) (point.weight 1),
    mul_comm (values 2) (point.weight 2), mul_comm (values 3) (point.weight 3)]
  rfl

/-- Build the source and basis tables from the actual spatial coordinate readings. -/
private def tables (equation : Sparse Rational 3) (box : Box) (index : Fin 6) (degree : Nat) :
    Tables equation box index := by
  let coordinates := fun axis => linear (box.tetrahedronCoordinate index axis)
  let unit := linear (fun _ => 1)
  let polynomial := equation.composeHomogeneous coordinates unit degree
  let basis := unit.pow degree
  have normalized (point : Barycentric) : unit.eval point.weight = 1 := by
    change (linear (fun _ => 1)).eval point.weight = 1
    rw [linear_eval]
    unfold Barycentric.affine
    have read := sumFin_mul_right point.weight (1 : Rational)
    rw [point.total, one_mul] at read
    exact read
  refine ⟨polynomial, basis, ?_, ?_⟩
  · intro point
    let location := fun axis => point.affine (box.tetrahedronCoordinate index axis)
    calc
      _ = equation.eval (fun axis => (coordinates axis).eval point.weight) :=
        equation.eval_composeHomogeneous coordinates unit degree point.weight (normalized point)
      _ = equation.eval location := equation.eval_congr _ _ (fun axis => linear_eval _ point)
      _ = _ := by rw [box.tetrahedron_position_eq, spatialEval_coordinates equation location]
  · intro point
    change (unit.pow degree).eval point.weight = 1
    rw [Sparse.eval_pow, normalized, one_pow]

/-- The uncollected contribution allowance for the source terms and the original normalization power. -/
public def contributionCount (equation : Sparse Rational 3) : Nat :=
  (equation.terms.length + 1) * 4 ^ equation.totalDegree

set_option genInjectivity false in
/-- The actual first stopped count in the coefficient contribution preflight.

The retained count already exceeds the supplied capacity. The remaining
factor count reads back to the exact full contribution allowance.
-/
public structure Limit (required budget : Nat) where
  /-- The actual count at the stopped stage. -/
  count : Nat
  /-- The number of factors still to contribute to that same count. -/
  remaining : Nat
  /-- The observed count already exceeds capacity. -/
  exceeds : budget < count
  /-- The stopped stage keeps the exact original full count. -/
  original : count * 4 ^ remaining = required

/-- The full original contribution allowance exceeds capacity at the stopped stage. -/
public theorem Limit.exceedsCapacity {required budget : Nat} (limited : Limit required budget) :
    budget < required := by
  have factor : 1 ≤ 4 ^ limited.remaining := Nat.succ_le_of_lt (Nat.pow_pos (by decide +kernel))
  have same : limited.count ≤ required := by
    calc
      _ = limited.count * 1 := (Nat.mul_one _).symm
      _ ≤ limited.count * 4 ^ limited.remaining := Nat.mul_le_mul_left _ factor
      _ = _ := limited.original
  exact Nat.lt_of_lt_of_le limited.exceeds same

set_option genInjectivity false in
/-- The capacity comparison retains the actual stopped stage when the allowance is too large. -/
private inductive Capacity (required budget : Nat) where
  | fits (within : required ≤ budget)
  | stopped (limited : Limit required budget)

/-- Check capacity without computing an out-of-budget power. -/
private def capacity (budget count : Nat) : (remaining : Nat) → Capacity (count * 4 ^ remaining) budget
  | 0 =>
    if small : count ≤ budget then .fits (by rw [Nat.pow_zero, Nat.mul_one]; exact small)
    else .stopped ⟨count, 0, Nat.lt_of_not_ge small, rfl⟩
  | degree + 1 =>
    if small : count ≤ budget then
      let same : count * 4 ^ (degree + 1) = (count * 4) * 4 ^ degree := by
        rw [Nat.pow_succ, Nat.mul_comm (4 ^ degree) 4]
        exact (Nat.mul_assoc _ _ _).symm
      match capacity budget (count * 4) degree with
      | .fits inside => .fits (same.symm ▸ inside)
      | .stopped limited =>
        .stopped ⟨limited.count, limited.remaining, limited.exceeds, limited.original.trans same.symm⟩
    else .stopped ⟨count, degree + 1, Nat.lt_of_not_ge small, rfl⟩

set_option genInjectivity false in
/-- The finite coefficient attempt for the actual original equation, tetrahedron and capacity. -/
public inductive Preparation (equation : Sparse Rational 3) (box : Box) (index : Fin 6) (budget : Nat) where
  /-- The actual raw contribution allowance exceeds the stated capacity, so no expanded tables were computed. -/
  | limited (attempt : Limit (contributionCount equation) budget)
  /-- The actual expanded tables and the outcome of checking their retained coefficient partition. -/
  | expanded (saved : Tables equation box index) (outcome : Inspection saved.polynomial saved.basis)

/-- Try the exact coefficient partition with a finite preflight bound on uncollected contributions. -/
public def prepare (equation : Sparse Rational 3) (box : Box) (index : Fin 6) (budget : Nat) :
    Preparation equation box index budget :=
  let degree := equation.totalDegree
  match capacity budget (equation.terms.length + 1) degree with
  | .stopped limit => .limited limit
  | .fits _ =>
    let saved := tables equation box index degree
    .expanded saved (Sparse.CoefficientPartition.inspect saved.polynomial saved.basis)

/-- Use the retained coefficient range on the original labeled face.

The initial hull value can reuse the original seed vertex evaluation.
Only basis monomials supported on the original face can contribute to its
exact polynomial reading.
-/
public def faceRange {equation : Sparse Rational 3} {box : Box} {index : Fin 6}
    (tables : Tables equation box index) (saved : Checked tables.polynomial tables.basis)
    (labels : Fin 4 → Bool) (side : Bool) (initial : Rational) : FaceValueRange equation box index labels side := by
  let available := fun axis => labels axis = side
  letI : ∀ axis, Decidable (available axis) := fun _ => inferInstanceAs (Decidable (_ = _))
  refine ⟨saved.bounds available initial, ?_⟩
  intro point outside
  have enclosed := saved.bounds_contains available initial point.weight point.nonnegative outside
    (tables.basis_unit point)
  rw [tables.polynomial_eq point] at enclosed
  exact enclosed

end Purelib.Geometry.Surfaces.Implicit.FaceValueRange.Simplex
