module

public import Purelib.LinearAlgebra.Coordinates2.Matrix
public import Purelib.Geometry.Plane.Point.Determinant
public import Purelib.Geometry.Plane.Point.Vector
public import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.Group.Negation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Symmetric plane metrics and their quadratic-pair turns

A Gram form retains its original symmetric matrix and computed determinant.
Its corner pairs use that same determinant as their quadratic parameter. The
norm and composition identities are exact coordinate algebra, without roots.
-/

public section

namespace Purelib.Geometry.Plane.Metric

open Purelib.Algebra.Field
open Purelib.Algebra.Quadratic
open Purelib.LinearAlgebra.Coordinates2
open scoped Purelib.Data.Nat

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

set_option genInjectivity false in
/-- A symmetric plane form with its original matrix and cached determinant.

The off-diagonal equality certifies symmetry. Degenerate forms are allowed;
positive or nondegenerate metric evidence is supplied by the relevant client.
-/
structure Gram (K : Type*) [ExplicitField K] where
  /-- The original displayed matrix of the plane form. -/
  matrix : Matrix K
  /-- The original off-diagonal entries agree. -/
  symmetric : matrix.c = matrix.b
  /-- The cached determinant of the original matrix. -/
  determinant : K
  /-- The cache is the determinant of that same matrix. -/
  determinant_eq : determinant = Matrix.determinant matrix

constructive_injectivity Gram

namespace Gram

variable {K : Type*} [ExplicitField K]

/-- Equal original displayed matrices determine the same Gram form and its certified determinant cache. -/
theorem eq_of_matrix_eq (left right : Gram K) (matrix : left.matrix = right.matrix) : left = right := by
  cases left with
  | mk leftMatrix leftSymmetric leftDeterminant leftEq =>
    cases right with
    | mk rightMatrix rightSymmetric rightDeterminant rightEq =>
      dsimp only at matrix
      cases matrix
      have determinant : leftDeterminant = rightDeterminant := leftEq.trans rightEq.symm
      cases determinant
      rfl

/-- Retain a symmetric displayed matrix and compute its determinant once. -/
@[expose] def ofMatrix (matrix : Matrix K) (symmetric : matrix.c = matrix.b) : Gram K :=
  ⟨matrix, symmetric, Matrix.determinant matrix, rfl⟩

/-- Construct the symmetric form with coefficients `a,b,c` in coordinate order. -/
@[expose] def ofCoefficients (a b c : K) : Gram K :=
  ofMatrix ⟨a, b, b, c⟩ rfl

/-- Coefficient construction retains the supplied symmetric matrix literally. -/
theorem ofCoefficients_matrix (a b c : K) :
    (ofCoefficients a b c).matrix = ⟨a, b, b, c⟩ := rfl

/-- Coefficient construction caches the displayed Gram determinant. -/
theorem ofCoefficients_determinant (a b c : K) :
    (ofCoefficients a b c).determinant = a * c - b * b := rfl

/-- The retained symmetry gives the two-coefficient determinant formula. -/
theorem determinant_coordinate (form : Gram K) :
    form.determinant = form.matrix.a * form.matrix.d - form.matrix.b * form.matrix.b := by
  rewrite [form.determinant_eq, Matrix.determinant, form.symmetric]
  rfl

/-- Divide the original adjugate coefficients by the same retained Gram determinant. -/
@[expose] def inverse (form : Gram K) : Matrix K :=
  ⟨form.matrix.d / form.determinant, -form.matrix.b / form.determinant,
    -form.matrix.c / form.determinant, form.matrix.a / form.determinant⟩

/-- The displayed adjugate quotient is a left inverse of the original nondegenerate Gram matrix. -/
theorem inverse_mul (form : Gram K) (nonzero : form.determinant ≠ 0) :
    Matrix.mul form.inverse form.matrix = Matrix.identity := by
  calc
    _ = Matrix.scalarScale form.determinant⁻¹ (Matrix.mul form.matrix.adjugate form.matrix) := by
      apply Matrix.ext <;> dsimp only [inverse, Matrix.mul, Matrix.scalarScale, Matrix.adjugate] <;>
        simp only [ExplicitField.div_eq_mul_inv] <;> ring1
    _ = Matrix.scalarScale form.determinant⁻¹ (Matrix.scalarScale form.determinant Matrix.identity) := by
      rewrite [Matrix.adjugate_mul, ← form.determinant_eq]
      rfl
    _ = _ := by
      have inverseCancel : form.determinant⁻¹ * form.determinant = 1 :=
        (mul_comm _ _).trans (ExplicitField.mul_inv_cancel _ nonzero)
      apply Matrix.ext <;> dsimp only [Matrix.scalarScale, Matrix.identity]
      · rewrite [← mul_assoc, inverseCancel]
        exact one_mul _
      · ring1
      · ring1
      · rewrite [← mul_assoc, inverseCancel]
        exact one_mul _

/-- Pair two position-vector coordinates with the original Gram matrix. -/
@[expose] def pairing (form : Gram K) (left right : Point K) : K :=
  form.matrix.a * left.x * right.x + form.matrix.b * left.x * right.y +
    form.matrix.c * left.y * right.x + form.matrix.d * left.y * right.y

/-- The quadrance of position-vector coordinates in the retained form. -/
@[expose] def quadrance (form : Gram K) (vector : Point K) : K :=
  form.pairing vector vector

/-- The original diagonal form with coefficients one and the retained parameter reads that same quadratic-pair norm. -/
theorem diagonal_quadrance (parameter : K) (position : Point K) :
    (ofCoefficients 1 0 parameter).quadrance position =
      (⟨position.x, position.y⟩ : Pair K parameter).norm := by
  dsimp only [quadrance, pairing]
  rewrite [ofCoefficients_matrix]
  dsimp only [Pair.norm]
  ring1

/-- Scaling both original vector coordinates multiplies their quadrance by the square of the same scalar. -/
theorem quadrance_scale (form : Gram K) (scalar : K) (vector : Point K) :
    form.quadrance ⟨scalar * vector.x, scalar * vector.y⟩ = scalar ^ 2 * form.quadrance vector := by
  unfold quadrance pairing
  ring1

/-- Symmetry of the original matrix makes its pairing symmetric. -/
theorem pairing_comm (form : Gram K) (left right : Point K) :
    form.pairing left right = form.pairing right left := by
  unfold pairing
  rewrite [form.symmetric]
  ring1

/-- Agreement of all original pairings determines the actual retained Gram matrix. -/
theorem matrix_eq_of_pairing (left right : Gram K)
    (same : ∀ first second : Point K, left.pairing first second = right.pairing first second) :
    left.matrix = right.matrix := by
  have first := same ⟨1, 0⟩ ⟨1, 0⟩
  have upper := same ⟨1, 0⟩ ⟨0, 1⟩
  have lower := same ⟨0, 1⟩ ⟨1, 0⟩
  have last := same ⟨0, 1⟩ ⟨0, 1⟩
  simp only [pairing, mul_one, mul_zero, zero_add, add_zero, -eq_self, -iff_self] at first upper lower last
  exact Matrix.ext first upper lower last

/-- Complete the first-coordinate square without division or a root operation. -/
theorem quadrance_completed_square (form : Gram K) (vector : Point K) :
    form.matrix.a * form.quadrance vector =
      (form.matrix.a * vector.x + form.matrix.b * vector.y) ^ 2 +
        form.determinant * vector.y ^ 2 := by
  unfold quadrance pairing
  rewrite [form.determinant_coordinate, form.symmetric]
  ring1

/-- Negating both position vectors preserves their metric pairing. -/
theorem pairing_halfTurn (form : Gram K) (left right : Point K) :
    form.pairing ⟨-left.x, -left.y⟩ ⟨-right.x, -right.y⟩ =
      form.pairing left right := by
  unfold pairing
  ring1

/-- The rational half-turn map preserves the original quadrance. -/
theorem quadrance_halfTurn (form : Gram K) (vector : Point K) :
    form.quadrance ⟨-vector.x, -vector.y⟩ = form.quadrance vector :=
  form.pairing_halfTurn vector vector

/-- Reversing the two original position endpoints preserves their metric displacement quadrance. -/
theorem quadrance_displacement_comm (form : Gram K) (first second : Point K) :
    form.quadrance (Point.Vector.displacement first second) =
      form.quadrance (Point.Vector.displacement second first) := by
  rewrite [Point.Vector.displacement_reverse first second]
  exact (form.quadrance_halfTurn (Point.Vector.displacement first second)).symm

/-- Resolve a metric pairing into the determinant coordinates of two basis vectors. -/
theorem pairing_basis (form : Gram K) (first second vector : Point K) :
    form.quadrance first * Point.Determinant.positionDeterminant vector second +
      form.pairing first second * Point.Determinant.positionDeterminant first vector =
        Point.Determinant.positionDeterminant first second * form.pairing first vector := by
  unfold quadrance pairing Point.Determinant.positionDeterminant
  rewrite [form.symmetric]
  ring1

/-- The metric turn between two directions, with the original cached parameter.

Its real coordinate is the retained metric pairing and its second coordinate
is the oriented coordinate determinant. No unit-vector normalization occurs.
-/
@[expose] def turn (form : Gram K) (left right : Point K) : Pair K form.determinant :=
  ⟨form.pairing left right, Point.Determinant.positionDeterminant left right⟩

/-- Turns from one original vector preserve the target determinant with its quadrance scale. -/
theorem turn_determinant (form : Gram K) (base left right : Point K) :
    (form.turn base left).re * (form.turn base right).im -
      (form.turn base right).re * (form.turn base left).im =
        form.quadrance base * Point.Determinant.positionDeterminant left right := by
  unfold turn quadrance pairing Point.Determinant.positionDeterminant
  rewrite [form.symmetric]
  ring1

/-- The norm of a metric turn is the product of the two original quadrances. -/
theorem turn_norm (form : Gram K) (left right : Point K) :
    (form.turn left right).norm = form.quadrance left * form.quadrance right := by
  unfold turn Pair.norm quadrance pairing Point.Determinant.positionDeterminant
  rewrite [form.determinant_coordinate, form.symmetric]
  ring1

/-- Two successive metric turns compose with the intermediate quadrance factor.

Every pair uses the original form's cached determinant. For a positive metric
and nonzero intermediate direction the factor is a positive ray rescaling.
-/
theorem turn_compose (form : Gram K) (first middle last : Point K) :
    form.turn first middle * form.turn middle last =
      Pair.scale (form.quadrance middle) (form.turn first last) := by
  apply Pair.ext
  · change (form.turn first middle).re * (form.turn middle last).re -
        form.determinant * (form.turn first middle).im * (form.turn middle last).im = _
    unfold turn Pair.scale quadrance pairing Point.Determinant.positionDeterminant
    rewrite [form.determinant_coordinate, form.symmetric]
    ring1
  · change (form.turn first middle).re * (form.turn middle last).im +
        (form.turn first middle).im * (form.turn middle last).re = _
    unfold turn Pair.scale quadrance pairing Point.Determinant.positionDeterminant
    rewrite [form.symmetric]
    ring1

/-- Reversing the two directions conjugates their original metric turn. -/
theorem turn_reverse (form : Gram K) (first second : Point K) :
    form.turn second first = (form.turn first second).conjugate := by
  apply Pair.ext
  · exact form.pairing_comm second first
  · change Point.Determinant.positionDeterminant second first =
      -Point.Determinant.positionDeterminant first second
    unfold Point.Determinant.positionDeterminant
    ring1

/-- The rational half-turn map preserves the complete metric turn pair. -/
theorem turn_halfTurn (form : Gram K) (first second : Point K) :
    form.turn ⟨-first.x, -first.y⟩ ⟨-second.x, -second.y⟩ =
      form.turn first second := by
  apply Pair.ext
  · exact form.pairing_halfTurn first second
  · exact Point.Vector.determinant_opposite first second

/-- A direction turned to its opposite gives the negative quadrance scalar pair. -/
theorem turn_opposite (form : Gram K) (vector : Point K) :
    form.turn vector ⟨-vector.x, -vector.y⟩ = Pair.scalar (-form.quadrance vector) := by
  apply Pair.ext
  · unfold turn quadrance pairing Pair.scalar
    ring1
  · unfold turn Point.Determinant.positionDeterminant Pair.scalar
    ring1

/-- Three successive turns ending at the opposite initial direction multiply to a negative scalar. -/
theorem turn_cycle_product (form : Gram K) (first middle last : Point K) :
    form.turn first middle * form.turn middle last * form.turn last ⟨-first.x, -first.y⟩ =
      Pair.scalar (-(form.quadrance first * form.quadrance middle * form.quadrance last)) := by
  rewrite [form.turn_compose, Pair.scale_mul, form.turn_compose, form.turn_opposite,
    Pair.scale_scale, Pair.scale_scalar]
  apply congrArg Pair.scalar
  ring1

/-- Squared pairing plus determinant-weighted squared area equals both quadrances. -/
theorem pairing_determinant (form : Gram K) (left right : Point K) :
    form.pairing left right ^ 2 +
      form.determinant * Point.Determinant.positionDeterminant left right ^ 2 =
        form.quadrance left * form.quadrance right := by
  have identity := form.turn_norm left right
  change form.pairing left right * form.pairing left right +
    form.determinant * Point.Determinant.positionDeterminant left right *
      Point.Determinant.positionDeterminant left right = _ at identity
  calc
    _ = form.pairing left right * form.pairing left right +
        form.determinant * Point.Determinant.positionDeterminant left right *
          Point.Determinant.positionDeterminant left right := by ring1
    _ = _ := identity

end Gram

end Purelib.Geometry.Plane.Metric
