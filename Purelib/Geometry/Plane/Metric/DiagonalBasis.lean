module

public import Purelib.Geometry.Plane.Metric.Positive
public import Purelib.Geometry.Plane.Point.Vector
public import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Oriented rational diagonal bases of symmetric plane forms -/

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Point.Determinant (positionDeterminant)
open Point.Vector (opposite scale)

set_option genInjectivity false in
/-- A diagonal basis of the original symmetric form with oriented determinant one. -/
public structure DiagonalBasis (form : Gram Rational) where
  /-- First original rational basis vector. -/
  first : Point Rational
  /-- Second original rational basis vector. -/
  second : Point Rational
  /-- The basis preserves the positive ambient orientation with unit determinant. -/
  oriented : positionDeterminant first second = 1
  /-- The cross coefficient vanishes in the basis of the same original form. -/
  orthogonal : form.pairing first second = 0

/-- When both diagonal entries vanish on a nondegenerate form, the off-diagonal entry is nonzero. -/
public theorem matrix_b_ne_zero {form : Gram Rational} (nondegenerate : form.determinant ≠ 0)
    (firstZero : form.matrix.a = 0) (secondZero : form.matrix.d = 0) : form.matrix.b ≠ 0 := by
  intro zero
  apply nondegenerate
  rw [form.determinant_coordinate, firstZero, secondZero, zero]
  ring1

/-- The vector `(1, 1)` has nonzero quadrance when both diagonal entries vanish on a nondegenerate form. -/
public theorem quadrance_one_one_ne_zero {form : Gram Rational} (nondegenerate : form.determinant ≠ 0)
    (firstZero : form.matrix.a = 0) (secondZero : form.matrix.d = 0) :
    form.quadrance ⟨1, 1⟩ ≠ 0 := by
  have read : form.quadrance ⟨1, 1⟩ = 2 * form.matrix.b := by
    dsimp only [quadrance, pairing]
    rw [firstZero, secondZero, form.symmetric]
    ring1
  rw [read]
  exact Fraction.Field.mul_ne_zero_direct (by decide +kernel)
    (matrix_b_ne_zero nondegenerate firstZero secondZero)

/-- The vector `(0, 1)` has nonzero quadrance when the second diagonal entry is nonzero. -/
public theorem quadrance_zero_one_ne_zero {form : Gram Rational} (secondNonzero : form.matrix.d ≠ 0) :
    form.quadrance ⟨0, 1⟩ ≠ 0 := by
  have read : form.quadrance ⟨0, 1⟩ = form.matrix.d := by
    dsimp only [quadrance, pairing]
    ring1
  rw [read]
  exact secondNonzero

/-- The vector `(1, 0)` has nonzero quadrance when the first diagonal entry is nonzero. -/
public theorem quadrance_one_zero_ne_zero {form : Gram Rational} (firstNonzero : form.matrix.a ≠ 0) :
    form.quadrance ⟨1, 0⟩ ≠ 0 := by
  have read : form.quadrance ⟨1, 0⟩ = form.matrix.a := by
    dsimp only [quadrance, pairing]
    ring1
  rw [read]
  exact firstNonzero

/-- Pick a first vector with nonzero quadrance and a positively oriented second vector. -/
@[expose] public def pivot (form : Gram Rational) (nondegenerate : form.determinant ≠ 0) :
    {vectors : Point Rational × Point Rational //
      positionDeterminant vectors.1 vectors.2 = 1 ∧ form.quadrance vectors.1 ≠ 0} :=
  if firstZero : form.matrix.a = 0 then
    if secondZero : form.matrix.d = 0 then
      ⟨(⟨1, 1⟩, ⟨0, 1⟩), by decide +kernel, quadrance_one_one_ne_zero nondegenerate firstZero secondZero⟩
    else
      ⟨(⟨0, 1⟩, ⟨-1, 0⟩), by decide +kernel, quadrance_zero_one_ne_zero secondZero⟩
  else
    ⟨(⟨1, 0⟩, ⟨0, 1⟩), by decide +kernel, quadrance_one_zero_ne_zero firstZero⟩

/-- Shearing the second basis vector along the first preserves the unit orientation. -/
public theorem diagonalBasis_oriented {first second : Point Rational}
    (oriented : positionDeterminant first second = 1) (factor : Rational) :
    positionDeterminant first ⟨second.x - factor * first.x, second.y - factor * first.y⟩ = 1 := by
  calc
    _ = positionDeterminant first second := by
      dsimp only [positionDeterminant]
      ring1
    _ = 1 := oriented

/-- Shearing the second basis vector by the Gram quotient makes it orthogonal to the first. -/
public theorem diagonalBasis_orthogonal {form : Gram Rational} {first second : Point Rational}
    (nonzero : form.quadrance first ≠ 0) :
    let factor := form.pairing first second / form.quadrance first
    form.pairing first ⟨second.x - factor * first.x, second.y - factor * first.y⟩ = 0 := by
  intro factor
  calc
    _ = form.pairing first second - factor * form.quadrance first := by
      dsimp only [quadrance, pairing]
      ring1
    _ = 0 := by
      dsimp only [factor]
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
      ring1

/-- Diagonalize the original form by a rational unit-determinant shear.

A zero first diagonal entry uses the other axis when its pivot is nonzero.
When both diagonal entries vanish, the vector `(1,1)` has nonzero quadrance
because the mixed entry is nonzero. Only the chosen nonzero pivot is divided.
-/
@[expose] public def diagonalBasis (form : Gram Rational) (nondegenerate : form.determinant ≠ 0) :
    form.DiagonalBasis :=
  let initial := pivot form nondegenerate
  let first := initial.val.1
  let second := initial.val.2
  let factor := form.pairing first second / form.quadrance first
  ⟨first, ⟨second.x - factor * first.x, second.y - factor * first.y⟩,
    diagonalBasis_oriented initial.property.1 factor,
    diagonalBasis_orthogonal initial.property.2⟩

namespace DiagonalBasis

variable {form : Gram Rational}

/-- The product of the retained diagonal quadrances is the exact original determinant. -/
public theorem quadrance_product (basis : form.DiagonalBasis) :
    form.quadrance basis.first * form.quadrance basis.second = form.determinant := by
  have product := form.pairing_determinant basis.first basis.second
  rw [basis.orthogonal, basis.oriented] at product
  calc
    _ = (0 : Rational) ^ 2 + form.determinant * (1 : Rational) ^ 2 := product.symm
    _ = _ := by ring1

/-- Read the first and second basis vectors followed by their negatives in cyclic order. -/
@[expose] public def ray (basis : form.DiagonalBasis) (index : Fin 4) : Point Rational :=
  if index.val = 0 then basis.first
  else if index.val = 1 then basis.second
  else if index.val = 2 then opposite basis.first
  else opposite basis.second

/-- Each consecutive pair of the four retained rays preserves the unit orientation. -/
public theorem ray_orientation (basis : form.DiagonalBasis) :
    positionDeterminant (basis.ray 0) (basis.ray 1) = 1 ∧
      positionDeterminant (basis.ray 1) (basis.ray 2) = 1 ∧
      positionDeterminant (basis.ray 2) (basis.ray 3) = 1 ∧
      positionDeterminant (basis.ray 3) (basis.ray 0) = 1 := by
  change positionDeterminant basis.first basis.second = 1 ∧
    positionDeterminant basis.second (opposite basis.first) = 1 ∧
    positionDeterminant (opposite basis.first) (opposite basis.second) = 1 ∧
    positionDeterminant (opposite basis.second) basis.first = 1
  refine ⟨basis.oriented, ?_,
    (Point.Vector.determinant_opposite basis.first basis.second).trans basis.oriented, ?_⟩
  · calc
      _ = positionDeterminant basis.first basis.second := by
        dsimp only [opposite, positionDeterminant]
        ring1
      _ = 1 := basis.oriented
  · calc
      _ = positionDeterminant basis.first basis.second := by
        dsimp only [opposite, positionDeterminant]
        ring1
      _ = 1 := basis.oriented

end DiagonalBasis

/-- Quadrance is even under the rational half-turn. -/
public theorem quadrance_opposite (form : Gram Rational) (vector : Point Rational) :
    form.quadrance (opposite vector) = form.quadrance vector := by
  dsimp only [quadrance, pairing, opposite]
  ring1

/-- A positive determinant gives one strict sign on all nonzero original directions. -/
public theorem quadrance_definite (form : Gram Rational) (determinant : 0 < form.determinant) :
    (∀ vector : Point Rational, vector ≠ ⟨0, 0⟩ → 0 < form.quadrance vector) ∨
    (∀ vector : Point Rational, vector ≠ ⟨0, 0⟩ → form.quadrance vector < 0) := by
  rcases lt_trichotomy form.matrix.a 0 with negative | zero | positive
  · let negated := Gram.ofCoefficients (-form.matrix.a) (-form.matrix.b) (-form.matrix.d)
    have first : 0 < negated.matrix.a := Arithmetic.neg_lt_neg_direct negative
    have detRead : negated.determinant = form.determinant := by
      rw [form.determinant_coordinate]
      dsimp only [negated, Gram.ofCoefficients, Gram.ofMatrix, Purelib.LinearAlgebra.Coordinates2.Matrix.determinant]
      ring1
    have original : negated.Positive := ⟨first, detRead.symm ▸ determinant⟩
    apply Or.inr
    intro vector nonzero
    have read : negated.quadrance vector = -form.quadrance vector := by
      dsimp only [negated, Gram.ofCoefficients, Gram.ofMatrix, quadrance, pairing]
      rw [form.symmetric]
      ring1
    have positive := negated.quadrance_pos original vector nonzero
    rw [read] at positive
    have flipped := Arithmetic.neg_lt_neg_direct positive
    have result : -(-form.quadrance vector) = form.quadrance vector := by ring1
    rw [result] at flipped
    exact flipped
  · have impossible : form.determinant ≤ 0 := by
      rw [form.determinant_coordinate, zero]
      have bound := Arithmetic.sq_nonneg_direct form.matrix.b
      have rest : form.matrix.b * form.matrix.b = form.matrix.b ^ 2 := by ring1
      rw [rest]
      have nonpositive : -(form.matrix.b ^ 2) ≤ 0 := Arithmetic.neg_le_neg_direct bound
      rw [show (0 : Rational) * form.matrix.d - form.matrix.b ^ 2 = -(form.matrix.b ^ 2) by ring1]
      exact nonpositive
    exact False.elim (determinant.2 impossible)
  · exact Or.inl fun vector nonzero => form.quadrance_pos ⟨positive, determinant⟩ vector nonzero

/-- Quarter-turn rotation of a diagonal basis preserves orientation. -/
public theorem rotate_oriented {form : Gram Rational} (basis : form.DiagonalBasis) :
    positionDeterminant basis.second (opposite basis.first) = 1 := by
  calc
    _ = positionDeterminant basis.first basis.second := by
      dsimp only [opposite, positionDeterminant]
      ring1
    _ = 1 := basis.oriented

/-- Quarter-turn rotation of a diagonal basis preserves orthogonality. -/
public theorem rotate_orthogonal {form : Gram Rational} (basis : form.DiagonalBasis) :
    form.pairing basis.second (opposite basis.first) = 0 := by
  calc
    _ = -form.pairing basis.second basis.first := by
      dsimp only [pairing, opposite]
      ring1
    _ = 0 := by rw [form.pairing_comm, basis.orthogonal]; ring1

/-- Rotate a diagonal basis to exchange its two axes while preserving orientation. -/
@[expose] public def rotate {form : Gram Rational} (basis : form.DiagonalBasis) : form.DiagonalBasis where
  first := basis.second
  second := opposite basis.first
  oriented := rotate_oriented basis
  orthogonal := rotate_orthogonal basis

/-- A negative determinant with positive first quadrance forces negative second quadrance. -/
public theorem saddleBasis_second_neg {form : Gram Rational} (negative : form.determinant < 0)
    (basis : form.DiagonalBasis) (firstPos : 0 < form.quadrance basis.first) :
    form.quadrance basis.second < 0 := by
  apply Arithmetic.lt_of_not_ge_direct
  intro nonnegative
  apply negative.2
  rw [← basis.quadrance_product]
  exact Arithmetic.mul_nonneg_direct firstPos.le nonnegative

/-- A negative determinant with nonpositive first quadrance forces positive second and negative first quadrance. -/
public theorem saddleBasis_rotated_signs {form : Gram Rational} (negative : form.determinant < 0)
    (basis : form.DiagonalBasis) (notFirstPos : ¬ 0 < form.quadrance basis.first) :
    0 < form.quadrance (rotate basis).first ∧ form.quadrance (rotate basis).second < 0 := by
  have product := basis.quadrance_product
  have firstNeg : form.quadrance basis.first < 0 := by
    rcases lt_trichotomy (form.quadrance basis.first) 0 with firstNeg | firstZero | positive
    · exact firstNeg
    · rw [firstZero, Fraction.Field.zero_mul_direct] at product
      exact False.elim (negative.ne product.symm)
    · exact False.elim (notFirstPos positive)
  have secondPos : 0 < form.quadrance basis.second := by
    apply Arithmetic.lt_of_not_ge_direct
    intro notPositive
    apply negative.2
    rw [← product]
    exact Arithmetic.product_nonnegative_of_both_nonpositive firstNeg.le notPositive
  refine ⟨secondPos, ?_⟩
  change form.quadrance (opposite basis.first) < 0
  rw [form.quadrance_opposite]
  exact firstNeg

/-- Select an exact positively oriented diagonal basis with positive first and negative second quadrance. -/
@[expose] public def saddleBasis (form : Gram Rational) (negative : form.determinant < 0) :
    {basis : form.DiagonalBasis //
      0 < form.quadrance basis.first ∧ form.quadrance basis.second < 0} :=
  let basis := form.diagonalBasis negative.ne
  if firstPos : 0 < form.quadrance basis.first then
    ⟨basis, firstPos, saddleBasis_second_neg negative basis firstPos⟩
  else
    ⟨rotate basis, saddleBasis_rotated_signs negative basis firstPos⟩

/-- Scaling each of the four original saddle rays by a positive rational preserves its alternating sign. -/
public theorem saddleRay_sign (form : Gram Rational) (negative : form.determinant < 0)
    (radius : Rational) (positive : 0 < radius) :
    let basis := (form.saddleBasis negative).val
    0 < form.quadrance (scale radius (basis.ray 0)) ∧
      form.quadrance (scale radius (basis.ray 1)) < 0 ∧
      0 < form.quadrance (scale radius (basis.ray 2)) ∧
      form.quadrance (scale radius (basis.ray 3)) < 0 := by
  let saved := form.saddleBasis negative
  have radiusSq : 0 < radius ^ 2 := Arithmetic.exact_rational_sq_pos positive.ne'
  have first := Arithmetic.mul_pos_direct radiusSq saved.property.1
  have second := Arithmetic.mul_neg_of_pos_of_neg_direct radiusSq saved.property.2
  have read (ray : Point Rational) : form.quadrance (scale radius ray) = radius ^ 2 * form.quadrance ray :=
    form.quadrance_scale radius ray
  change 0 < form.quadrance (scale radius saved.val.first) ∧
    form.quadrance (scale radius saved.val.second) < 0 ∧
    0 < form.quadrance (scale radius (opposite saved.val.first)) ∧
    form.quadrance (scale radius (opposite saved.val.second)) < 0
  rw [read, read, read, read, quadrance_opposite, quadrance_opposite]
  exact ⟨first, second, first, second⟩

end Purelib.Geometry.Plane.Metric.Gram
