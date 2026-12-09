module

public import Purelib.LinearAlgebra.Matrix.Blocks
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Norm
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
import Purelib.LinearAlgebra.Matrix.Hermitian.Coercivity.Determinant
public import Purelib.LinearAlgebra.Matrix.Hermitian.Gram
public import Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse
import Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Normalize
public import Purelib.LinearAlgebra.PolynomialMatrix.Congruence
public import Purelib.LinearAlgebra.PolynomialMatrix.Basic
public import Purelib.LinearAlgebra.PolynomialMatrix.Evaluation
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite symplectic forms, isotropic and Lagrangian frames over `ℚ(i)`,
the exact rational unitary Souriau map `W = (X - i Y)(X + i Y)^{-1}`,
symplectic completions of reference Lagrangians, and piecewise-polynomial
Lagrangian paths. -/

public section

namespace Purelib.LinearAlgebra.Symplectic

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_split sumFin_zero
  sumFin_mul_left sumFin_mul_right sumFin_ite_eq sumFin_succ map_sumFin)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum weight_sum_nonnegative)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular)
open Purelib.LinearAlgebra.Matrix.Blocks (block block_ll block_lr block_rl block_rr)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul matrixVector matrixVector_apply
  vectorMatrix vectorMatrix_apply scaleIdentity scaleIdentity_apply mul_unit unit_mul
  matrixVector_add matrixVector_mul vectorMatrix_mul)
open Purelib.LinearAlgebra.Matrix.Multiplication renaming mul_assoc → mat_mul_assoc
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Inverse.PivotedScaledInverse (LeftKernelTrivial ScaledInverse)
open Purelib.LinearAlgebra.Matrix.Inverse.Scaled.Basic.ScaledInverse (normalize_scalar)
open Purelib.LinearAlgebra.Matrix.Inverse.ExactPivotInverse (invert)
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- Polynomial matrix type alias over Gaussian rationals. -/
abbrev PolyMatrix (n : Nat) := Purelib.LinearAlgebra.PolynomialMatrix.Basic.Matrix Canonical n

/-! ## Basic matrix, block-index, and imaginary-combination algebra -/

/-- Dependent case split on `Fin (m + n)` into left `Fin.castAdd n` and right `Fin.natAdd m`. -/
@[elab_as_elim]
private theorem fin_add_cases {m n : Nat} {P : Fin (m + n) → Prop}
    (hL : ∀ i : Fin m, P (Fin.castAdd n i)) (hR : ∀ j : Fin n, P (Fin.natAdd m j))
    (idx : Fin (m + n)) : P idx := by
  by_cases h : idx.val < m
  · have hEq : Fin.castAdd n ⟨idx.val, h⟩ = idx := Fin.ext rfl
    rw [← hEq]
    exact hL ⟨idx.val, h⟩
  · have hGe : m ≤ idx.val := Nat.le_of_not_lt h
    have hLt : idx.val - m < n := Nat.sub_lt_left_of_lt_add hGe idx.isLt
    have hEq : Fin.natAdd m ⟨idx.val - m, hLt⟩ = idx := Fin.ext (Nat.add_sub_of_le hGe)
    rw [← hEq]
    exact hR ⟨idx.val - m, hLt⟩

/-- `scaleIdentity 1` equals `identity`. -/
theorem scaleIdentity_one_eq_identity {n : Nat} :
    (scaleIdentity (1 : Canonical) : SquareMatrix Canonical n) = identity := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [scaleIdentity_apply]
  unfold identity
  rw [matrixOfFn_apply]

private theorem zero_matrix_mul {n : Nat} (M : SquareMatrix Canonical n) :
    mul (matrixOfFn fun _ _ => 0) M = matrixOfFn (fun _ _ => 0) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply]
  exact (sumFin_congr (fun k => by rw [matrixOfFn_apply, zero_mul])).trans sumFin_zero

private theorem matrix_mul_zero {n : Nat} (M : SquareMatrix Canonical n) :
    mul M (matrixOfFn fun _ _ => 0) = matrixOfFn (fun _ _ => 0) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply]
  exact (sumFin_congr (fun k => by rw [matrixOfFn_apply, mul_zero])).trans sumFin_zero

private theorem zero_matrix_add {n : Nat} (M : SquareMatrix Canonical n) :
    SquareMatrix.add (matrixOfFn fun _ _ => 0) M = M := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.add_apply, matrixOfFn_apply, zero_add]

private theorem matrix_add_zero {n : Nat} (M : SquareMatrix Canonical n) :
    SquareMatrix.add M (matrixOfFn fun _ _ => 0) = M := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.add_apply, matrixOfFn_apply, add_zero]

/-- Right multiplication by `identity` is the identity map. -/
theorem mul_identity {n : Nat} (M : SquareMatrix Canonical n) : mul M identity = M := by
  rw [← scaleIdentity_one_eq_identity]
  exact mul_unit M

/-- Left multiplication by `identity` is the identity map. -/
theorem identity_mul {n : Nat} (M : SquareMatrix Canonical n) : mul identity M = M := by
  rw [← scaleIdentity_one_eq_identity]
  exact unit_mul M

/-- `SquareMatrix.add` agrees entrywise with `SquareMatrix.Arithmetic.add`. -/
theorem add_eq_arithAdd {n : Nat} (A B : SquareMatrix Canonical n) :
    SquareMatrix.add A B = SquareMatrix.Arithmetic.add A B := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.add_apply]

/-- Adjoint of `SquareMatrix.add` is the sum of adjoints. -/
theorem adjoint_add {n : Nat} (A B : SquareMatrix Canonical n) :
    adjoint (SquareMatrix.add A B) = SquareMatrix.add (adjoint A) (adjoint B) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [adjoint_apply, SquareMatrix.add_apply, SquareMatrix.add_apply, adjoint_apply, adjoint_apply,
    Gaussian.Basic.conj_add]

/-- Adjoint of `SquareMatrix.Arithmetic.scale a M` scales `adjoint M` by `conj a`. -/
theorem adjoint_scale {n : Nat} (a : Canonical) (M : SquareMatrix Canonical n) :
    adjoint (SquareMatrix.Arithmetic.scale a M) = SquareMatrix.Arithmetic.scale (conj a) (adjoint M) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [adjoint_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
    adjoint_apply, Gaussian.Basic.conj_mul]

/-- Adjoint of `identity` is `identity`. -/
theorem adjoint_identity {n : Nat} : adjoint (identity : SquareMatrix Canonical n) = identity := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [adjoint_apply]
  unfold identity
  rw [matrixOfFn_apply, matrixOfFn_apply]
  by_cases h : c = r
  · rw [ite_eq_left h, ite_eq_left h.symm]
    decide +kernel
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    exact Gaussian.Basic.conj_zero

/-- Scalar multiplication commutes with matrix multiplication on the left. -/
theorem mul_scale_left {n : Nat} (a : Canonical) (A B : SquareMatrix Canonical n) :
    mul (SquareMatrix.Arithmetic.scale a A) B = SquareMatrix.Arithmetic.scale a (mul A B) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Arithmetic.scale_apply,
    SquareMatrix.Multiplication.mul_apply, ← sumFin_mul_left]
  apply sumFin_congr
  intro k
  rw [SquareMatrix.Arithmetic.scale_apply, _root_.mul_assoc]

/-- Scalar multiplication commutes with matrix multiplication on the right. -/
theorem mul_scale_right {n : Nat} (a : Canonical) (A B : SquareMatrix Canonical n) :
    mul A (SquareMatrix.Arithmetic.scale a B) = SquareMatrix.Arithmetic.scale a (mul A B) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Arithmetic.scale_apply,
    SquareMatrix.Multiplication.mul_apply, ← sumFin_mul_left]
  apply sumFin_congr
  intro k
  rw [SquareMatrix.Arithmetic.scale_apply]
  ring1

/-- `scale a M` equals `mul (scaleIdentity a) M`. -/
theorem scale_eq_mul_scaleIdentity {n : Nat} (a : Canonical) (M : SquareMatrix Canonical n) :
    SquareMatrix.Arithmetic.scale a M = mul (scaleIdentity a) M := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Multiplication.mul_apply]
  have eq1 : sumFin (fun k => scaleIdentity a r k * M k c) =
      sumFin (fun k => if k = r then a * M r c else 0) := by
    apply sumFin_congr
    intro k
    rw [scaleIdentity_apply]
    by_cases h : k = r
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
  rw [eq1, sumFin_ite_eq]

/-- Imaginary-unit combination `X + i Y`. -/
@[expose] def plusImag {n : Nat} (X Y : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  SquareMatrix.add X (SquareMatrix.Arithmetic.scale ⟨0, 1⟩ Y)

/-- Imaginary-unit combination `X - i Y`. -/
@[expose] def minusImag {n : Nat} (X Y : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  SquareMatrix.add X (SquareMatrix.Arithmetic.scale ⟨0, -1⟩ Y)

/-- Entrywise read of `plusImag X Y`. -/
theorem plusImag_apply {n : Nat} (X Y : SquareMatrix Canonical n) (r c : Fin n) :
    plusImag X Y r c = X r c + (⟨0, 1⟩ : Canonical) * Y r c := by
  unfold plusImag
  rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]

/-- Entrywise read of `minusImag X Y`. -/
theorem minusImag_apply {n : Nat} (X Y : SquareMatrix Canonical n) (r c : Fin n) :
    minusImag X Y r c = X r c + (⟨0, -1⟩ : Canonical) * Y r c := by
  unfold minusImag
  rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]

/-- Sum of `minusImag X Y` and `plusImag X Y` equals `2 X`. -/
theorem minusImag_add_plusImag {n : Nat} (X Y : SquareMatrix Canonical n) :
    SquareMatrix.add (minusImag X Y) (plusImag X Y) = SquareMatrix.Arithmetic.scale (2 : Canonical) X := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.add_apply, minusImag_apply, plusImag_apply, SquareMatrix.Arithmetic.scale_apply]
  apply Gaussian.Basic.ext
  · change ((X r c).re + (0 * (Y r c).re - (-1) * (Y r c).im)) +
      ((X r c).re + (0 * (Y r c).re - 1 * (Y r c).im)) = 2 * (X r c).re - 0 * (X r c).im
    ring1
  · change ((X r c).im + (0 * (Y r c).im + (-1) * (Y r c).re)) +
      ((X r c).im + (0 * (Y r c).im + 1 * (Y r c).re)) = 2 * (X r c).im + 0 * (X r c).re
    ring1

/-- Right multiplication distributes into `plusImag`. -/
theorem plusImag_mul_right {n : Nat} (X Y G : SquareMatrix Canonical n) :
    plusImag (mul X G) (mul Y G) = mul (plusImag X Y) G := by
  unfold plusImag
  rw [add_eq_arithAdd, add_eq_arithAdd, SquareMatrix.Arithmetic.add_mul, mul_scale_left]

/-- Right multiplication distributes into `minusImag`. -/
theorem minusImag_mul_right {n : Nat} (X Y G : SquareMatrix Canonical n) :
    minusImag (mul X G) (mul Y G) = mul (minusImag X Y) G := by
  unfold minusImag
  rw [add_eq_arithAdd, add_eq_arithAdd, SquareMatrix.Arithmetic.add_mul, mul_scale_left]

/-- Matrix-vector action of `identity` is the identity function on vectors. -/
private theorem matrixVector_identity {n : Nat} (v : Data.Vector Canonical n) :
    matrixVector (identity : SquareMatrix Canonical n) v = v := by
  apply Data.Vector.Basic.vector_ext
  intro r
  rw [matrixVector_apply]
  have eq1 : sumFin (fun k => identity r k * v k) = sumFin (fun k => if k = r then v r else 0) := by
    apply sumFin_congr; intro k
    unfold identity; rw [matrixOfFn_apply]
    by_cases h : k = r
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
  rw [eq1, sumFin_ite_eq]

/-- Row-matrix action of `identity` is the identity function on vectors. -/
private theorem vectorMatrix_identity {n : Nat} (v : Data.Vector Canonical n) (r : Fin n) :
    vectorMatrix v (identity : SquareMatrix Canonical n) r = v r := by
  rw [vectorMatrix_apply]
  have eq1 : sumFin (fun k => v k * identity k r) = sumFin (fun k => if k = r then v r else 0) := by
    apply sumFin_congr; intro k
    unfold identity; rw [matrixOfFn_apply]
    by_cases h : k = r
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [eq1, sumFin_ite_eq]

/-- Any matrix `A` with a right inverse `B` (`A * B = I`) has trivial left kernel. -/
private theorem leftKernelTrivial_of_right_inv {n : Nat} {A B : SquareMatrix Canonical n}
    (hAB : mul A B = identity) : LeftKernelTrivial A := by
  intro v hVanish r
  have hV : vectorMatrix v (mul A B) r = v r := by
    rw [hAB]; exact vectorMatrix_identity v r
  rw [← hV, vectorMatrix_mul, vectorMatrix_apply]
  have eq0 : sumFin (fun k => vectorMatrix v A k * B k r) = sumFin (fun _ : Fin n => (0 : Canonical)) :=
    sumFin_congr (fun k => by rw [hVanish k, zero_mul])
  rw [eq0, sumFin_zero]

/-- Any square matrix `A` with a left inverse `B` (`B * A = I`) also satisfies `A * B = I`. -/
private theorem right_inv_of_left_inv {n : Nat} {A B : SquareMatrix Canonical n}
    (hBA : mul B A = identity) : mul A B = identity := by
  have hLeftB : LeftKernelTrivial B := leftKernelTrivial_of_right_inv hBA
  let rawB := invert B hLeftB
  let invB := (rawB.inverse.normalize rawB.scalar_nonzero).inverse
  have hInvBL : mul invB B = identity := by
    have h := (rawB.inverse.normalize rawB.scalar_nonzero).left_identity
    rw [normalize_scalar rawB.inverse rawB.scalar_nonzero, scaleIdentity_one_eq_identity] at h
    exact h
  have hAEq : A = invB := by
    calc
      A = mul identity A := (identity_mul A).symm
      _ = mul (mul invB B) A := by rw [hInvBL]
      _ = mul invB (mul B A) := mat_mul_assoc invB B A
      _ = mul invB identity := by rw [hBA]
      _ = invB := mul_identity invB
  rw [hAEq]
  exact hInvBL

/-! ## Finite symplectic form and block symplectic matrices -/

/-- Standard `2n × 2n` symplectic form `J_n = [[0, -I_n], [I_n, 0]]`. -/
@[expose] def symplecticForm (n : Nat) : SquareMatrix Canonical (n + n) :=
  let idRect : Rectangular Canonical n n := Rectangular.ofFn fun r c => if r = c then 1 else 0
  let negIdRect : Rectangular Canonical n n := Rectangular.ofFn fun r c => if r = c then -1 else 0
  block (matrixOfFn fun _ _ => 0) negIdRect idRect (matrixOfFn fun _ _ => 0)

/-- Predicate asserting `S^* J_n S = J_n` for a `2n × 2n` matrix `S`. -/
@[expose] def IsSymplectic {n : Nat} (S : SquareMatrix Canonical (n + n)) : Prop :=
  mul (mul (adjoint S) (symplecticForm n)) S = symplecticForm n

/-- Assemble four `n × n` square matrices into a `2n × 2n` block matrix `[[A, B], [C, D]]`. -/
@[expose] def block2 {n : Nat} (A B C D : SquareMatrix Canonical n) : SquareMatrix Canonical (n + n) :=
  block A (Rectangular.ofFn fun r c => B r c) (Rectangular.ofFn fun r c => C r c) D

/-- Matrix product of two `2n × 2n` block matrices `block2 A1 B1 C1 D1` and `block2 A2 B2 C2 D2`. -/
theorem mul_block2 {n : Nat} (A1 B1 C1 D1 A2 B2 C2 D2 : SquareMatrix Canonical n) :
    mul (block2 A1 B1 C1 D1) (block2 A2 B2 C2 D2) =
      block2
        (SquareMatrix.add (mul A1 A2) (mul B1 C2))
        (SquareMatrix.add (mul A1 B2) (mul B1 D2))
        (SquareMatrix.add (mul C1 A2) (mul D1 C2))
        (SquareMatrix.add (mul C1 B2) (mul D1 D2)) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Multiplication.mul_apply, sumFin_split]
  induction r using fin_add_cases with
  | hL rL =>
      induction c using fin_add_cases with
      | hL cL =>
          unfold block2
          rw [block_ll, SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply,
            SquareMatrix.Multiplication.mul_apply]
          congr 1
          · apply sumFin_congr; intro k; rw [block_ll, block_ll]
          · apply sumFin_congr; intro k; rw [block_lr, block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      | hR cR =>
          unfold block2
          rw [block_lr, Rectangular.ofFn_apply, SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply,
            SquareMatrix.Multiplication.mul_apply]
          congr 1
          · apply sumFin_congr; intro k; rw [block_ll, block_lr, Rectangular.ofFn_apply]
          · apply sumFin_congr; intro k; rw [block_lr, block_rr, Rectangular.ofFn_apply]
  | hR rR =>
      induction c using fin_add_cases with
      | hL cL =>
          unfold block2
          rw [block_rl, Rectangular.ofFn_apply, SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply,
            SquareMatrix.Multiplication.mul_apply]
          congr 1
          · apply sumFin_congr; intro k; rw [block_rl, block_ll, Rectangular.ofFn_apply]
          · apply sumFin_congr; intro k; rw [block_rr, block_rl, Rectangular.ofFn_apply]
      | hR cR =>
          unfold block2
          rw [block_rr, SquareMatrix.add_apply, SquareMatrix.Multiplication.mul_apply,
            SquareMatrix.Multiplication.mul_apply]
          congr 1
          · apply sumFin_congr; intro k; rw [block_rl, block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
          · apply sumFin_congr; intro k; rw [block_rr, block_rr]

/-- Adjoint of `block2 A B C D` equals `block2 (adjoint A) (adjoint C) (adjoint B) (adjoint D)`. -/
theorem adjoint_block2 {n : Nat} (A B C D : SquareMatrix Canonical n) :
    adjoint (block2 A B C D) = block2 (adjoint A) (adjoint C) (adjoint B) (adjoint D) := by
  apply SquareMatrix.matrix_ext
  intro r c
  rw [adjoint_apply]
  induction r using fin_add_cases with
  | hL rL =>
      induction c using fin_add_cases with
      | hL cL => unfold block2; rw [block_ll, block_ll, adjoint_apply]
      | hR cR => unfold block2; rw [block_rl, block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply, adjoint_apply]
  | hR rR =>
      induction c using fin_add_cases with
      | hL cL => unfold block2; rw [block_lr, block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply, adjoint_apply]
      | hR cR => unfold block2; rw [block_rr, block_rr, adjoint_apply]

set_option genInjectivity false in
/-- Exact `n × n`-block symplectic matrix `[[A, B], [C, D]]` certifying `S^* J_n S = J_n`. -/
structure SymplecticBlock (n : Nat) where
  /-- Upper-left `n × n` block. -/
  a : SquareMatrix Canonical n
  /-- Upper-right `n × n` block. -/
  b : SquareMatrix Canonical n
  /-- Lower-left `n × n` block. -/
  c : SquareMatrix Canonical n
  /-- Lower-right `n × n` block. -/
  d : SquareMatrix Canonical n
  /-- First-column isotropy `A^* C = C^* A`. -/
  ac_iso : mul (adjoint a) c = mul (adjoint c) a
  /-- Second-column isotropy `B^* D = D^* B`. -/
  bd_iso : mul (adjoint b) d = mul (adjoint d) b
  /-- Cross-pairing identity `A^* D - C^* B = I_n`. -/
  ad_sub_cb : SquareMatrix.add (mul (adjoint a) d)
    (SquareMatrix.Arithmetic.scale (-1 : Canonical) (mul (adjoint c) b)) = identity

constructive_injectivity SymplecticBlock

namespace SymplecticBlock

/-- Realize a `SymplecticBlock n` as a `2n × 2n` matrix. -/
@[expose] def toMatrix {n : Nat} (S : SymplecticBlock n) : SquareMatrix Canonical (n + n) :=
  block2 S.a S.b S.c S.d

/-- The identity symplectic block matrix `[[I, 0], [0, I]]`. -/
@[expose] def id (n : Nat) : SymplecticBlock n where
  a := identity
  b := matrixOfFn fun _ _ => 0
  c := matrixOfFn fun _ _ => 0
  d := identity
  ac_iso := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply]
    apply sumFin_congr; intro k
    rw [adjoint_apply, adjoint_apply, matrixOfFn_apply, matrixOfFn_apply,
      Gaussian.Basic.conj_zero, mul_zero, zero_mul]
  bd_iso := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply]
    apply sumFin_congr; intro k
    rw [adjoint_apply, adjoint_apply, matrixOfFn_apply, matrixOfFn_apply,
      Gaussian.Basic.conj_zero, mul_zero, zero_mul]
  ad_sub_cb := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.add_apply, adjoint_identity, identity_mul, SquareMatrix.Arithmetic.scale_apply,
      SquareMatrix.Multiplication.mul_apply]
    have hZ : sumFin (fun k : Fin n => adjoint (matrixOfFn fun _ _ => (0 : Canonical)) r k *
        (matrixOfFn fun _ _ => (0 : Canonical)) k c) = 0 := by
      have eq1 : sumFin (fun k : Fin n => adjoint (matrixOfFn fun _ _ => (0 : Canonical)) r k *
          (matrixOfFn fun _ _ => (0 : Canonical)) k c) = sumFin (fun _ : Fin n => (0 : Canonical)) :=
        sumFin_congr (fun k => by rw [matrixOfFn_apply, mul_zero])
      rw [eq1, sumFin_zero]
    rw [hZ, mul_zero, add_zero]

/-- Standard symplectic matrix `J_n = [[0, -I], [I, 0]]`. -/
@[expose] def jMatrix (n : Nat) : SymplecticBlock n where
  a := matrixOfFn fun _ _ => 0
  b := scaleIdentity (-1)
  c := identity
  d := matrixOfFn fun _ _ => 0
  ac_iso := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply]
    apply sumFin_congr; intro k
    rw [adjoint_apply, adjoint_apply, matrixOfFn_apply, matrixOfFn_apply,
      Gaussian.Basic.conj_zero, mul_zero, zero_mul]
  bd_iso := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply]
    apply sumFin_congr; intro k
    rw [adjoint_apply, adjoint_apply, matrixOfFn_apply, matrixOfFn_apply,
      Gaussian.Basic.conj_zero, mul_zero, zero_mul]
  ad_sub_cb := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, adjoint_identity, identity_mul,
      scaleIdentity_apply, SquareMatrix.Multiplication.mul_apply]
    have hZ : sumFin (fun k : Fin n => adjoint (matrixOfFn fun _ _ => (0 : Canonical)) r k *
        (matrixOfFn fun _ _ => (0 : Canonical)) k c) = 0 := by
      have eq1 : sumFin (fun k : Fin n => adjoint (matrixOfFn fun _ _ => (0 : Canonical)) r k *
          (matrixOfFn fun _ _ => (0 : Canonical)) k c) = sumFin (fun _ : Fin n => (0 : Canonical)) :=
        sumFin_congr (fun k => by rw [matrixOfFn_apply, mul_zero])
      rw [eq1, sumFin_zero]
    rw [hZ, zero_add]
    unfold identity; rw [matrixOfFn_apply]
    by_cases h : r = c
    · rw [ite_eq_left h, ite_eq_left h]; ring1
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Lower-triangular symplectic shear `[[I, 0], [C, I]]` for any Hermitian `C`. -/
@[expose] def lowerShear {n : Nat} (C : SquareMatrix Canonical n) (hC : IsHermitian C) : SymplecticBlock n where
  a := identity
  b := matrixOfFn fun _ _ => 0
  c := C
  d := identity
  ac_iso := by
    rw [adjoint_identity, identity_mul, mul_identity, (isHermitian_iff_adjoint C).mp hC]
  bd_iso := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply]
    apply sumFin_congr; intro k
    rw [adjoint_apply, adjoint_apply, matrixOfFn_apply, matrixOfFn_apply,
      Gaussian.Basic.conj_zero, mul_zero, zero_mul]
  ad_sub_cb := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.add_apply, adjoint_identity, identity_mul, SquareMatrix.Arithmetic.scale_apply,
      SquareMatrix.Multiplication.mul_apply]
    have hZ : sumFin (fun k : Fin n => adjoint C r k * (matrixOfFn fun _ _ => (0 : Canonical)) k c) = 0 := by
      have eq1 : sumFin (fun k : Fin n => adjoint C r k * (matrixOfFn fun _ _ => (0 : Canonical)) k c) =
          sumFin (fun _ : Fin n => (0 : Canonical)) :=
        sumFin_congr (fun k => by rw [matrixOfFn_apply, mul_zero])
      rw [eq1, sumFin_zero]
    rw [hZ, mul_zero, add_zero]

/-- Upper-triangular symplectic shear sending (x,y) to (x + Cy,y) for a Hermitian C. -/
@[expose] def upperShear {n : Nat} (C : SquareMatrix Canonical n) (hC : IsHermitian C) : SymplecticBlock n where
  a := identity
  b := C
  c := matrixOfFn fun _ _ => 0
  d := identity
  ac_iso := (id n).ac_iso
  bd_iso := (lowerShear C hC).ac_iso.symm
  ad_sub_cb := by
    let Z : SquareMatrix Canonical n := matrixOfFn fun _ _ => 0
    have zeroAdj : adjoint Z = Z := by
      apply SquareMatrix.matrix_ext
      intro i j
      rw [adjoint_apply, show Z j i = 0 from matrixOfFn_apply _ _ _, Gaussian.Basic.conj_zero]
      exact (show Z i j = 0 from matrixOfFn_apply _ _ _).symm
    change SquareMatrix.add (mul (adjoint identity) identity) (SquareMatrix.Arithmetic.scale (-1) (mul (adjoint Z) C)) =
      identity
    rw [zeroAdj, zero_matrix_mul, adjoint_identity, identity_mul]
    apply SquareMatrix.matrix_ext
    intro i j
    rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply, mul_zero, add_zero]

/-- Apply the four blocks to the horizontal and vertical coordinates of a frame. -/
@[expose] def act {n : Nat} (S : SymplecticBlock n)
    (v : SquareMatrix Canonical n × SquareMatrix Canonical n) : SquareMatrix Canonical n × SquareMatrix Canonical n :=
  (SquareMatrix.add (mul S.a v.1) (mul S.b v.2), SquareMatrix.add (mul S.c v.1) (mul S.d v.2))

/-- A lower shear adds the horizontal contribution to the vertical block. -/
theorem lowerShear_act {n : Nat} (C : SquareMatrix Canonical n) (hC : IsHermitian C)
    (v : SquareMatrix Canonical n × SquareMatrix Canonical n) :
    (lowerShear C hC).act v = (v.1, SquareMatrix.add (mul C v.1) v.2) := by
  unfold act lowerShear
  rw [identity_mul, identity_mul, zero_matrix_mul, matrix_add_zero]

/-- An upper shear adds the vertical contribution to the horizontal block. -/
theorem upperShear_act {n : Nat} (C : SquareMatrix Canonical n) (hC : IsHermitian C)
    (v : SquareMatrix Canonical n × SquareMatrix Canonical n) :
    (upperShear C hC).act v = (SquareMatrix.add v.1 (mul C v.2), v.2) := by
  unfold act upperShear
  rw [identity_mul, identity_mul, zero_matrix_mul, zero_matrix_add]

/-- The standard quarter-turn sends the coordinate pair to `(-Y, X)`. -/
theorem jMatrix_act {n : Nat} (v : SquareMatrix Canonical n × SquareMatrix Canonical n) :
    (jMatrix n).act v = (SquareMatrix.Arithmetic.scale (-1) v.2, v.1) := by
  unfold act jMatrix
  rw [identity_mul, zero_matrix_mul, zero_matrix_mul, zero_matrix_add, matrix_add_zero, scale_eq_mul_scaleIdentity]

private theorem adjoint_zeroMatrix {n : Nat} :
    adjoint (matrixOfFn fun _ _ : Fin n => (0 : Canonical)) = matrixOfFn (fun _ _ => 0) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [adjoint_apply, matrixOfFn_apply, matrixOfFn_apply, Gaussian.Basic.conj_zero]

/-- The cotangent lift of an invertible horizontal change of basis. Its vertical block
is the adjoint of the displayed inverse. -/
@[expose] def diagonalChange {n : Nat} (A B : SquareMatrix Canonical n) (right : mul B A = identity) :
    SymplecticBlock n where
  a := A
  b := matrixOfFn fun _ _ => 0
  c := matrixOfFn fun _ _ => 0
  d := adjoint B
  ac_iso := by rw [matrix_mul_zero, adjoint_zeroMatrix, zero_matrix_mul]
  bd_iso := by rw [adjoint_zeroMatrix, zero_matrix_mul, matrix_mul_zero]
  ad_sub_cb := by
    rw [← adjoint_mul, right, adjoint_identity, matrix_mul_zero]
    apply SquareMatrix.matrix_ext
    intro i j
    rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply, mul_zero, add_zero]

/-- Read the two coordinate blocks of a diagonal symplectic change of basis. -/
theorem diagonalChange_act {n : Nat} (A B : SquareMatrix Canonical n) (h : mul B A = identity)
    (v : SquareMatrix Canonical n × SquareMatrix Canonical n) :
    (diagonalChange A B h).act v = (mul A v.1, mul (adjoint B) v.2) := by
  unfold act diagonalChange
  rw [zero_matrix_mul, zero_matrix_mul, matrix_add_zero, zero_matrix_add]

/-- Every `SymplecticBlock n` satisfies `S^* J_n S = J_n`. -/
theorem isSymplectic {n : Nat} (S : SymplecticBlock n) : IsSymplectic S.toMatrix := by
  have hJ : symplecticForm n = block2 (matrixOfFn fun _ _ => 0) (scaleIdentity (-1))
      identity (matrixOfFn fun _ _ => 0) := by
    apply SquareMatrix.matrix_ext; intro r c
    unfold symplecticForm block2
    induction r using fin_add_cases with
    | hL rL =>
        induction c using fin_add_cases with
        | hL cL => rw [block_ll, block_ll]
        | hR cR => rw [block_lr, block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply, scaleIdentity_apply]
    | hR rR =>
        induction c using fin_add_cases with
        | hL cL =>
            rw [block_rl, block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
            unfold identity; rw [matrixOfFn_apply]
        | hR cR => rw [block_rr, block_rr]
  have hZeroMul (M : SquareMatrix Canonical n) : mul M (matrixOfFn fun _ _ => 0) = matrixOfFn fun _ _ => 0 := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, matrixOfFn_apply]
    have eq1 : sumFin (fun k => M r k * (matrixOfFn fun _ _ => (0 : Canonical)) k c) =
        sumFin (fun _ : Fin n => (0 : Canonical)) :=
      sumFin_congr (fun k => by rw [matrixOfFn_apply, mul_zero])
    rw [eq1, sumFin_zero]
  have hAddZeroL (M : SquareMatrix Canonical n) : SquareMatrix.add (matrixOfFn fun _ _ => 0) M = M := by
    apply SquareMatrix.matrix_ext; intro r c; rw [SquareMatrix.add_apply, matrixOfFn_apply, zero_add]
  have hAddZeroR (M : SquareMatrix Canonical n) : SquareMatrix.add M (matrixOfFn fun _ _ => 0) = M := by
    apply SquareMatrix.matrix_ext; intro r c; rw [SquareMatrix.add_apply, matrixOfFn_apply, add_zero]
  have hMulNegI (M : SquareMatrix Canonical n) :
      mul M (scaleIdentity (-1)) = SquareMatrix.Arithmetic.scale (-1) M := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Arithmetic.scale_apply]
    have eq1 : sumFin (fun k => M r k * scaleIdentity (-1 : Canonical) k c) =
        sumFin (fun k => if k = c then M r c * (-1 : Canonical) else 0) := by
      apply sumFin_congr; intro k
      rw [scaleIdentity_apply]
      by_cases h : k = c
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    rw [eq1, sumFin_ite_eq, mul_comm]
  have hDaSubBc : SquareMatrix.add (mul (adjoint S.d) S.a)
      (SquareMatrix.Arithmetic.scale (-1 : Canonical) (mul (adjoint S.b) S.c)) = identity := by
    have hAdj := congrArg adjoint S.ad_sub_cb
    rw [adjoint_add, adjoint_scale, adjoint_mul, adjoint_mul, adjoint_adjoint, adjoint_adjoint,
      adjoint_identity] at hAdj
    have hConjNeg1 : conj (-1 : Canonical) = -1 := by decide +kernel
    rwa [hConjNeg1] at hAdj
  unfold IsSymplectic toMatrix
  rw [hJ, adjoint_block2, mul_block2, hZeroMul, hZeroMul, hZeroMul, hZeroMul,
    hAddZeroL, hAddZeroL, hAddZeroR, hAddZeroR,
    mul_identity, mul_identity, hMulNegI, hMulNegI, mul_block2]
  apply SquareMatrix.matrix_ext; intro r c
  induction r using fin_add_cases with
  | hL rL =>
      induction c using fin_add_cases with
      | hL cL =>
          unfold block2
          rw [block_ll, block_ll, SquareMatrix.add_apply, mul_scale_left, SquareMatrix.Arithmetic.scale_apply,
            matrixOfFn_apply, S.ac_iso]
          ring1
      | hR cR =>
          unfold block2
          rw [block_lr, block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
            SquareMatrix.add_apply, mul_scale_left, SquareMatrix.Arithmetic.scale_apply, scaleIdentity_apply]
          have hEntry := congrArg (fun M : SquareMatrix Canonical n => M rL cR) S.ad_sub_cb
          rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply] at hEntry
          unfold identity at hEntry; rw [matrixOfFn_apply] at hEntry
          calc
            mul (adjoint S.c) S.b rL cR + (-1 : Canonical) * mul (adjoint S.a) S.d rL cR =
                -(mul (adjoint S.a) S.d rL cR + (-1 : Canonical) * mul (adjoint S.c) S.b rL cR) := by ring1
            _ = -(if rL = cR then (1 : Canonical) else 0) := congrArg Neg.neg hEntry
            _ = if rL = cR then (-1 : Canonical) else 0 := by
                  by_cases h : rL = cR
                  · rw [ite_eq_left h, ite_eq_left h]
                  · rw [ite_eq_right h, ite_eq_right h, neg_zero]
  | hR rR =>
      induction c using fin_add_cases with
      | hL cL =>
          unfold block2
          rw [block_rl, block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
            SquareMatrix.add_apply, mul_scale_left, SquareMatrix.Arithmetic.scale_apply]
          have hEntry := congrArg (fun M : SquareMatrix Canonical n => M rR cL) hDaSubBc
          rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply] at hEntry
          exact hEntry
      | hR cR =>
          unfold block2
          rw [block_rr, block_rr, SquareMatrix.add_apply, mul_scale_left, SquareMatrix.Arithmetic.scale_apply,
            matrixOfFn_apply, S.bd_iso]
          ring1

/-- Left inverse `S^{-1} = [[D^*, -B^*], [-C^*, A^*]]` satisfies `S^{-1} * S = I_{2n}`. -/
@[expose] def sympInvMatrix {n : Nat} (S : SymplecticBlock n) : SquareMatrix Canonical (n + n) :=
  block2 (adjoint S.d) (SquareMatrix.Arithmetic.scale (-1 : Canonical) (adjoint S.b))
    (SquareMatrix.Arithmetic.scale (-1 : Canonical) (adjoint S.c)) (adjoint S.a)

/-- `sympInvMatrix S` is an exact left inverse of `S.toMatrix`. -/
theorem sympInvMatrix_mul {n : Nat} (S : SymplecticBlock n) :
    mul S.sympInvMatrix S.toMatrix = identity := by
  have hDaSubBc : SquareMatrix.add (mul (adjoint S.d) S.a)
      (SquareMatrix.Arithmetic.scale (-1 : Canonical) (mul (adjoint S.b) S.c)) = identity := by
    have hAdj := congrArg adjoint S.ad_sub_cb
    rw [adjoint_add, adjoint_scale, adjoint_mul, adjoint_mul, adjoint_adjoint, adjoint_adjoint,
      adjoint_identity] at hAdj
    have hConjNeg1 : conj (-1 : Canonical) = -1 := by decide +kernel
    rwa [hConjNeg1] at hAdj
  unfold sympInvMatrix toMatrix
  rw [mul_block2, mul_scale_left, mul_scale_left, mul_scale_left, mul_scale_left, hDaSubBc]
  apply SquareMatrix.matrix_ext; intro r c
  induction r using fin_add_cases with
  | hL rL =>
      induction c using fin_add_cases with
      | hL cL =>
          unfold block2; rw [block_ll]
          unfold identity; rw [matrixOfFn_apply, matrixOfFn_apply]
          by_cases h : rL = cL
          · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
          · have hCast : ¬Fin.castAdd n rL = Fin.castAdd n cL :=
              fun eq => h (Fin.ext (congrArg (Fin.val (n := n + n)) eq))
            rw [ite_eq_right h, ite_eq_right hCast]
      | hR cR =>
          unfold block2; rw [block_lr, Rectangular.ofFn_apply, SquareMatrix.add_apply,
            SquareMatrix.Arithmetic.scale_apply, S.bd_iso]
          unfold identity; rw [matrixOfFn_apply, ite_eq_right (fun eq => by
            have hVal := congrArg Fin.val eq
            dsimp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
            exact Nat.not_lt.mpr (Nat.le_add_right n cR.val) (hVal ▸ rL.isLt))]
          ring1
  | hR rR =>
      induction c using fin_add_cases with
      | hL cL =>
          unfold block2; rw [block_rl, Rectangular.ofFn_apply, SquareMatrix.add_apply,
            SquareMatrix.Arithmetic.scale_apply, S.ac_iso]
          unfold identity; rw [matrixOfFn_apply, ite_eq_right (fun eq => by
            have hVal := congrArg Fin.val eq
            dsimp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
            exact Nat.not_lt.mpr (Nat.le_add_right n rR.val) (hVal.symm ▸ cL.isLt))]
          ring1
      | hR cR =>
          unfold block2; rw [block_rr]
          have hEntry := congrArg (fun M : SquareMatrix Canonical n => M rR cR) S.ad_sub_cb
          rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply] at hEntry
          rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply]
          calc
            (-1 : Canonical) * mul (adjoint S.c) S.b rR cR + mul (adjoint S.a) S.d rR cR =
                mul (adjoint S.a) S.d rR cR + (-1 : Canonical) * mul (adjoint S.c) S.b rR cR := by ring1
            _ = identity rR cR := hEntry
            _ = identity (Fin.natAdd n rR) (Fin.natAdd n cR) := by
                  unfold identity; rw [matrixOfFn_apply, matrixOfFn_apply]
                  by_cases h : rR = cR
                  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
                  · rw [ite_eq_right h,
                      ite_eq_right (fun eq => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))))]

/-- `sympInvMatrix S` is also an exact right inverse of `S.toMatrix`. -/
theorem mul_sympInvMatrix {n : Nat} (S : SymplecticBlock n) :
    mul S.toMatrix S.sympInvMatrix = identity :=
  right_inv_of_left_inv S.sympInvMatrix_mul

end SymplecticBlock

/-- The inverse symplectic transformation with blocks `D*`, `−B*`, `−C*`, `A*`. -/
def SymplecticBlock.inverse {n : Nat} (S : SymplecticBlock n) : SymplecticBlock n :=
  have hRight : mul S.toMatrix S.sympInvMatrix = identity := S.mul_sympInvMatrix
  { a := adjoint S.d
    b := SquareMatrix.Arithmetic.scale (-1 : Canonical) (adjoint S.b)
    c := SquareMatrix.Arithmetic.scale (-1 : Canonical) (adjoint S.c)
    d := adjoint S.a
    ac_iso := by
      have hConjNeg1 : conj (-1 : Canonical) = -1 := by decide +kernel
      rw [adjoint_adjoint, adjoint_scale, adjoint_adjoint, hConjNeg1, mul_scale_right, mul_scale_left]
      congr 1
      apply SquareMatrix.matrix_ext; intro r c
      have hEntry := congrArg (fun M : SquareMatrix Canonical (n + n) => M (Fin.natAdd n r) (Fin.castAdd n c)) hRight
      unfold SymplecticBlock.toMatrix SymplecticBlock.sympInvMatrix at hEntry
      rw [mul_block2, block2, block_rl, Rectangular.ofFn_apply, SquareMatrix.add_apply,
        mul_scale_right, SquareMatrix.Arithmetic.scale_apply] at hEntry
      unfold identity at hEntry
      rw [matrixOfFn_apply, ite_eq_right (fun eq => by
        have hVal := congrArg Fin.val eq
        dsimp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
        exact Nat.not_lt.mpr (Nat.le_add_right n r.val) (hVal.symm ▸ c.isLt))] at hEntry
      have hZero : mul S.c (adjoint S.d) r c + (-1 : Canonical) * mul S.d (adjoint S.c) r c = 0 := hEntry
      calc
        mul S.d (adjoint S.c) r c = mul S.c (adjoint S.d) r c -
            (mul S.c (adjoint S.d) r c + (-1 : Canonical) * mul S.d (adjoint S.c) r c) := by ring1
        _ = mul S.c (adjoint S.d) r c - 0 := by rw [hZero]
        _ = mul S.c (adjoint S.d) r c := by ring1
    bd_iso := by
      have hConjNeg1 : conj (-1 : Canonical) = -1 := by decide +kernel
      rw [adjoint_scale, adjoint_adjoint, adjoint_adjoint, hConjNeg1, mul_scale_left, mul_scale_right]
      congr 1
      apply SquareMatrix.matrix_ext; intro r c
      have hEntry := congrArg (fun M : SquareMatrix Canonical (n + n) => M (Fin.castAdd n r) (Fin.natAdd n c)) hRight
      unfold SymplecticBlock.toMatrix SymplecticBlock.sympInvMatrix at hEntry
      rw [mul_block2, block2, block_lr, Rectangular.ofFn_apply, SquareMatrix.add_apply,
        mul_scale_right, SquareMatrix.Arithmetic.scale_apply] at hEntry
      unfold identity at hEntry
      rw [matrixOfFn_apply, ite_eq_right (fun eq => by
        have hVal := congrArg Fin.val eq
        dsimp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
        exact Nat.not_lt.mpr (Nat.le_add_right n c.val) (hVal ▸ r.isLt))] at hEntry
      have hZero : (-1 : Canonical) * mul S.a (adjoint S.b) r c + mul S.b (adjoint S.a) r c = 0 := hEntry
      calc
        mul S.b (adjoint S.a) r c = mul S.a (adjoint S.b) r c +
            ((-1 : Canonical) * mul S.a (adjoint S.b) r c + mul S.b (adjoint S.a) r c) := by ring1
        _ = mul S.a (adjoint S.b) r c + 0 := by rw [hZero]
        _ = mul S.a (adjoint S.b) r c := add_zero _
    ad_sub_cb := by
      have hConjNeg1 : conj (-1 : Canonical) = -1 := by decide +kernel
      rw [adjoint_adjoint, adjoint_scale, adjoint_adjoint, hConjNeg1, mul_scale_left, mul_scale_right]
      apply SquareMatrix.matrix_ext; intro r c
      have hEntry := congrArg (fun M : SquareMatrix Canonical (n + n) => M (Fin.natAdd n r) (Fin.natAdd n c)) hRight
      unfold SymplecticBlock.toMatrix SymplecticBlock.sympInvMatrix at hEntry
      rw [mul_block2, block2, block_rr, SquareMatrix.add_apply, mul_scale_right,
        SquareMatrix.Arithmetic.scale_apply] at hEntry
      have hIdEq : (identity : SquareMatrix Canonical (n + n)) (Fin.natAdd n r) (Fin.natAdd n c) =
          (identity : SquareMatrix Canonical n) r c := by
        unfold identity; rw [matrixOfFn_apply, matrixOfFn_apply]
        by_cases h : r = c
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (fun eq => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))), ite_eq_right h]
      rw [hIdEq] at hEntry
      rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply,
        SquareMatrix.Arithmetic.scale_apply]
      calc
        mul S.d (adjoint S.a) r c +
            (-1 : Canonical) * ((-1 : Canonical) * ((-1 : Canonical) * mul S.c (adjoint S.b) r c)) =
            (-1 : Canonical) * mul S.c (adjoint S.b) r c + mul S.d (adjoint S.a) r c := by ring1
        _ = identity r c := hEntry }

/-- The assembled inverse acts by the usual symplectic inverse matrix. -/
theorem SymplecticBlock.inverse_toMatrix {n : Nat} (S : SymplecticBlock n) :
    S.inverse.toMatrix = S.sympInvMatrix := (rfl)

/-- The horizontal block row of a symplectic transformation is isotropic for the dual form. -/
theorem SymplecticBlock.row_isotropic {n : Nat} (S : SymplecticBlock n) :
    mul S.b (adjoint S.a) = mul S.a (adjoint S.b) := by
  have pair := S.inverse.bd_iso
  change mul (adjoint (SquareMatrix.Arithmetic.scale (-1 : Canonical) (adjoint S.b))) (adjoint S.a) =
    mul (adjoint (adjoint S.a)) (SquareMatrix.Arithmetic.scale (-1 : Canonical) (adjoint S.b)) at pair
  rw [adjoint_scale, adjoint_adjoint, adjoint_adjoint, mul_scale_left, mul_scale_right] at pair
  apply SquareMatrix.matrix_ext
  intro i j
  have h := congrArg (fun M : SquareMatrix Canonical n => M i j) pair
  rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply] at h
  change (-1 : Canonical) * _ = (-1 : Canonical) * _ at h
  have cancel (z : Canonical) : -((-1 : Canonical) * z) = z := by ring1
  exact (cancel _).symm.trans ((congrArg Neg.neg h).trans (cancel _))

/-! ## Isotropic frames, Gram identities, and action-gap invertibility -/

/-- Isotropy of a frame `(X, Y)`: `X^* Y = Y^* X` (Hermitian-symplectic vanishing of `ω`). -/
@[expose] def IsIsotropic {n : Nat} (X Y : SquareMatrix Canonical n) : Prop :=
  mul (adjoint X) Y = mul (adjoint Y) X

/-- Scaling `Y` by any real rational preserves isotropy. -/
theorem isIsotropic_scale_real {n : Nat} {X Y : SquareMatrix Canonical n}
    (iso : IsIsotropic X Y) (s : Rational) :
    IsIsotropic X (SquareMatrix.Arithmetic.scale ⟨s, 0⟩ Y) := by
  unfold IsIsotropic
  have hConj : conj (⟨s, 0⟩ : Canonical) = ⟨s, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · change -(0 : Rational) = 0; ring1
  rw [mul_scale_right, adjoint_scale, hConj, mul_scale_left, iso]

/-- Every Hermitian matrix `H` forms an isotropic frame `(H, I)`. -/
theorem isIsotropic_ofHermitian {n : Nat} {H : SquareMatrix Canonical n} (hH : IsHermitian H) :
    IsIsotropic H identity := by
  unfold IsIsotropic
  rw [mul_identity, adjoint_identity, identity_mul, (isHermitian_iff_adjoint H).mp hH]

/-- Right multiplication by any matrix `G` preserves isotropy. -/
theorem isIsotropic_rightMul {n : Nat} {X Y : SquareMatrix Canonical n}
    (iso : IsIsotropic X Y) (G : SquareMatrix Canonical n) :
    IsIsotropic (mul X G) (mul Y G) := by
  unfold IsIsotropic
  rw [adjoint_mul, adjoint_mul, mat_mul_assoc, mat_mul_assoc,
    ← mat_mul_assoc (adjoint X), ← mat_mul_assoc (adjoint Y), iso]

/-- Symplectic action `(X, Y) ↦ (A X + B Y, C X + D Y)` preserves isotropy. -/
theorem isIsotropic_symplectic {n : Nat} (S : SymplecticBlock n)
    {X Y : SquareMatrix Canonical n} (iso : IsIsotropic X Y) :
    IsIsotropic (SquareMatrix.add (mul S.a X) (mul S.b Y))
      (SquareMatrix.add (mul S.c X) (mul S.d Y)) := by
  let A := SquareMatrix.add (mul S.a X) (mul S.b Y)
  let C := SquareMatrix.add (mul S.c X) (mul S.d Y)
  have hDaSubBc : SquareMatrix.add (mul (adjoint S.d) S.a)
      (SquareMatrix.Arithmetic.scale (-1 : Canonical) (mul (adjoint S.b) S.c)) = identity := by
    have hAdj := congrArg adjoint S.ad_sub_cb
    rw [adjoint_add, adjoint_scale, adjoint_mul, adjoint_mul, adjoint_adjoint, adjoint_adjoint,
      adjoint_identity] at hAdj
    have hConjNeg1 : conj (-1 : Canonical) = -1 := by decide +kernel
    rwa [hConjNeg1] at hAdj
  have hReassoc (P Q R T : SquareMatrix Canonical n) :
      mul (mul P Q) (mul R T) = mul P (mul (mul Q R) T) := by
    rw [mat_mul_assoc, ← mat_mul_assoc Q]
  have hDiff : SquareMatrix.add (mul (adjoint A) C)
      (SquareMatrix.Arithmetic.scale (-1 : Canonical) (mul (adjoint C) A)) = matrixOfFn fun _ _ => 0 := by
    dsimp only [A, C]
    rw [adjoint_add, adjoint_add, adjoint_mul, adjoint_mul, adjoint_mul, adjoint_mul]
    simp only [add_eq_arithAdd, SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add]
    apply SquareMatrix.matrix_ext; intro r c
    rw [hReassoc, hReassoc, hReassoc, hReassoc, hReassoc, hReassoc, hReassoc, hReassoc,
      S.ac_iso, S.bd_iso]
    have hL1 : mul (adjoint X) (mul (mul (adjoint S.a) S.d) Y) r c +
        (-1 : Canonical) * mul (adjoint X) (mul (mul (adjoint S.c) S.b) Y) r c =
        mul (adjoint X) Y r c := by
      have hEq1 : SquareMatrix.Arithmetic.add
          (mul (adjoint X) (mul (mul (adjoint S.a) S.d) Y))
          (SquareMatrix.Arithmetic.scale (-1 : Canonical)
            (mul (adjoint X) (mul (mul (adjoint S.c) S.b) Y))) =
          mul (adjoint X) Y := by
        rw [← mul_scale_right, ← mul_scale_left, ← SquareMatrix.Arithmetic.mul_add,
          ← SquareMatrix.Arithmetic.add_mul, ← add_eq_arithAdd, S.ad_sub_cb, identity_mul]
      have hE := congrArg (fun M : SquareMatrix Canonical n => M r c) hEq1
      rwa [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply] at hE
    have hL2 : mul (adjoint Y) (mul (mul (adjoint S.d) S.a) X) r c +
        (-1 : Canonical) * mul (adjoint Y) (mul (mul (adjoint S.b) S.c) X) r c =
        mul (adjoint Y) X r c := by
      have hEq2 : SquareMatrix.Arithmetic.add
          (mul (adjoint Y) (mul (mul (adjoint S.d) S.a) X))
          (SquareMatrix.Arithmetic.scale (-1 : Canonical)
            (mul (adjoint Y) (mul (mul (adjoint S.b) S.c) X))) =
          mul (adjoint Y) X := by
        rw [← mul_scale_right, ← mul_scale_left, ← SquareMatrix.Arithmetic.mul_add,
          ← SquareMatrix.Arithmetic.add_mul, ← add_eq_arithAdd, hDaSubBc, identity_mul]
      have hE := congrArg (fun M : SquareMatrix Canonical n => M r c) hEq2
      rwa [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply] at hE
    have hIso := congrArg (fun M : SquareMatrix Canonical n => M r c) iso
    simp only [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply]
    calc
      _ = (mul (adjoint X) (mul (mul (adjoint S.a) S.d) Y) r c +
            (-1 : Canonical) * mul (adjoint X) (mul (mul (adjoint S.c) S.b) Y) r c) -
          (mul (adjoint Y) (mul (mul (adjoint S.d) S.a) X) r c +
            (-1 : Canonical) * mul (adjoint Y) (mul (mul (adjoint S.b) S.c) X) r c) := by ring1
      _ = mul (adjoint X) Y r c - mul (adjoint Y) X r c := by rw [hL1, hL2]
      _ = 0 := by rw [hIso]; ring1
  apply SquareMatrix.matrix_ext; intro r c
  have hE := congrArg (fun M : SquareMatrix Canonical n => M r c) hDiff
  rw [SquareMatrix.add_apply, SquareMatrix.Arithmetic.scale_apply, matrixOfFn_apply] at hE
  calc
    mul (adjoint A) C r c = (mul (adjoint A) C r c + (-1 : Canonical) * mul (adjoint C) A r c) +
        mul (adjoint C) A r c := by ring1
    _ = 0 + mul (adjoint C) A r c := congrArg (· + _) hE
    _ = mul (adjoint C) A r c := zero_add _

/-- Gram Pythagorean identity for `X + i Y`: `(X + i Y)^*(X + i Y) = X^* X + Y^* Y` when `X^* Y = Y^* X`. -/
theorem gram_plusImag_eq_sum {n : Nat} {X Y : SquareMatrix Canonical n} (iso : IsIsotropic X Y) :
    gram (plusImag X Y) = SquareMatrix.add (gram X) (gram Y) := by
  unfold gram plusImag
  rw [adjoint_add, adjoint_scale, add_eq_arithAdd, add_eq_arithAdd,
    SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
    mul_scale_left, mul_scale_right, mul_scale_left, mul_scale_right, iso]
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.add_apply]
  simp only [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply]
  have hConjI : conj (⟨0, 1⟩ : Canonical) = ⟨0, -1⟩ := by decide +kernel
  have hIProd : (⟨0, -1⟩ : Canonical) * ⟨0, 1⟩ = 1 := by decide +kernel
  rw [hConjI]
  calc
    (mul (adjoint X) X r c + (⟨0, 1⟩ : Canonical) * mul (adjoint Y) X r c) +
      ((⟨0, -1⟩ : Canonical) * mul (adjoint Y) X r c +
        (⟨0, -1⟩ : Canonical) * ((⟨0, 1⟩ : Canonical) * mul (adjoint Y) Y r c)) =
      mul (adjoint X) X r c + ((⟨0, 1⟩ : Canonical) + ⟨0, -1⟩) * mul (adjoint Y) X r c +
        ((⟨0, -1⟩ : Canonical) * ⟨0, 1⟩) * mul (adjoint Y) Y r c := by ring1
    _ = mul (adjoint X) X r c + (0 : Canonical) * mul (adjoint Y) X r c +
        1 * mul (adjoint Y) Y r c := by
          rw [show (⟨0, 1⟩ : Canonical) + ⟨0, -1⟩ = 0 by decide +kernel, hIProd]
    _ = mul (adjoint X) X r c + mul (adjoint Y) Y r c := by ring1

/-- Gram Pythagorean identity for `X - i Y`: `(X - i Y)^*(X - i Y) = X^* X + Y^* Y` when `X^* Y = Y^* X`. -/
theorem gram_minusImag_eq_sum {n : Nat} {X Y : SquareMatrix Canonical n} (iso : IsIsotropic X Y) :
    gram (minusImag X Y) = SquareMatrix.add (gram X) (gram Y) := by
  unfold gram minusImag
  rw [adjoint_add, adjoint_scale, add_eq_arithAdd, add_eq_arithAdd,
    SquareMatrix.Arithmetic.add_mul, SquareMatrix.Arithmetic.mul_add, SquareMatrix.Arithmetic.mul_add,
    mul_scale_left, mul_scale_right, mul_scale_left, mul_scale_right, iso]
  apply SquareMatrix.matrix_ext; intro r c
  rw [SquareMatrix.add_apply]
  simp only [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.scale_apply]
  have hConjNegI : conj (⟨0, -1⟩ : Canonical) = ⟨0, 1⟩ := by decide +kernel
  have hIProd : (⟨0, 1⟩ : Canonical) * ⟨0, -1⟩ = 1 := by decide +kernel
  rw [hConjNegI]
  calc
    (mul (adjoint X) X r c + (⟨0, -1⟩ : Canonical) * mul (adjoint Y) X r c) +
      ((⟨0, 1⟩ : Canonical) * mul (adjoint Y) X r c +
        (⟨0, 1⟩ : Canonical) * ((⟨0, -1⟩ : Canonical) * mul (adjoint Y) Y r c)) =
      mul (adjoint X) X r c + ((⟨0, -1⟩ : Canonical) + ⟨0, 1⟩) * mul (adjoint Y) X r c +
        ((⟨0, 1⟩ : Canonical) * ⟨0, -1⟩) * mul (adjoint Y) Y r c := by ring1
    _ = mul (adjoint X) X r c + (0 : Canonical) * mul (adjoint Y) X r c +
        1 * mul (adjoint Y) Y r c := by
          rw [show (⟨0, -1⟩ : Canonical) + ⟨0, 1⟩ = 0 by decide +kernel, hIProd]
    _ = mul (adjoint X) X r c + mul (adjoint Y) Y r c := by ring1

/-- Vector Pythagorean norm identity `‖(X + i Y) v‖² = ‖X v‖² + ‖Y v‖²` for any isotropic `(X, Y)`. -/
theorem norm_plusImag_eq_sum {n : Nat} {X Y : SquareMatrix Canonical n} (iso : IsIsotropic X Y)
    (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector (plusImag X Y) v) =
      Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v) := by
  rw [← quadraticForm_gram_re, gram_plusImag_eq_sum iso, quadraticForm_add_mat,
    Gaussian.Basic.add_re, quadraticForm_gram_re, quadraticForm_gram_re]

/-- Vector Pythagorean norm identity `‖(X - i Y) v‖² = ‖X v‖² + ‖Y v‖²` for any isotropic `(X, Y)`. -/
theorem norm_minusImag_eq_sum {n : Nat} {X Y : SquareMatrix Canonical n} (iso : IsIsotropic X Y)
    (v : Data.Vector Canonical n) :
    Norm.vector (matrixVector (minusImag X Y) v) =
      Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v) := by
  rw [← quadraticForm_gram_re, gram_minusImag_eq_sum iso, quadraticForm_add_mat,
    Gaussian.Basic.add_re, quadraticForm_gram_re, quadraticForm_gram_re]

/-- Any matrix `M` with positive action gap `c > 0` satisfies `c^n ≤ normSq (det M)`. -/
theorem det_normSq_lower_of_actionGap {n : Nat} (M : SquareMatrix Canonical n)
    {c : Rational} (cPos : 0 < c)
    (gap : ∀ v : Data.Vector Canonical n, c * Norm.vector v ≤ Norm.vector (matrixVector M v)) :
    c ^ n ≤ normSq (scalarDeterminant n M) := by
  have hGramHerm : IsHermitian (gram M) := by
    apply (isHermitian_iff_adjoint _).mpr
    unfold gram
    rw [adjoint_mul, adjoint_adjoint]
  have hCoerc : ∀ v : Data.Vector Canonical n, c * Norm.vector v ≤ (quadraticForm (gram M) v).re := by
    intro v
    rw [quadraticForm_gram_re]
    exact gap v
  have hBound := coercive_determinant_lower c cPos (gram M) hGramHerm hCoerc
  rwa [scalarDeterminant_gram_re] at hBound

/-- Any isotropic pair `(X, Y)` with combined action gap `c > 0` satisfies `c^n ≤ normSq (det (X + i Y))`. -/
theorem det_plusImag_normSq_lower {n : Nat} {X Y : SquareMatrix Canonical n}
    (iso : IsIsotropic X Y) {c : Rational} (cPos : 0 < c)
    (gap : ∀ v : Data.Vector Canonical n,
      c * Norm.vector v ≤ Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v)) :
    c ^ n ≤ normSq (scalarDeterminant n (plusImag X Y)) :=
  det_normSq_lower_of_actionGap (plusImag X Y) cPos (fun v => by
    rw [norm_plusImag_eq_sum iso v]
    exact gap v)

/-- Any isotropic pair `(X, Y)` with combined action gap `c > 0` satisfies `c^n ≤ normSq (det (X - i Y))`. -/
theorem det_minusImag_normSq_lower {n : Nat} {X Y : SquareMatrix Canonical n}
    (iso : IsIsotropic X Y) {c : Rational} (cPos : 0 < c)
    (gap : ∀ v : Data.Vector Canonical n,
      c * Norm.vector v ≤ Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v)) :
    c ^ n ≤ normSq (scalarDeterminant n (minusImag X Y)) :=
  det_normSq_lower_of_actionGap (minusImag X Y) cPos (fun v => by
    rw [norm_minusImag_eq_sum iso v]
    exact gap v)

/-- If `Norm.vector v = 0`, every coordinate of `v` is zero. -/
private theorem vector_eq_zero_of_norm_eq_zero {n : Nat} {v : Data.Vector Canonical n}
    (hZero : Norm.vector v = 0) (r : Fin n) : v r = 0 := by
  have entryLe : normSq (v r) ≤ Norm.vector v :=
    weight_le_sum (fun i => normSq (v i)) (fun i => Gaussian.Norm.Basic.normSq_nonneg (v i)) r
  rw [hZero] at entryLe
  exact Gaussian.Norm.Basic.normSq_eq_zero.mp
    (Basic.le_antisymm _ _ entryLe (Gaussian.Norm.Basic.normSq_nonneg (v r)))

/-- Every square matrix `M` with positive action gap `c > 0` has trivial left kernel. -/
theorem leftKernelTrivial_of_actionGap {n : Nat} (M : SquareMatrix Canonical n)
    {c : Rational} (cPos : 0 < c)
    (gap : ∀ v : Data.Vector Canonical n, c * Norm.vector v ≤ Norm.vector (matrixVector M v)) :
    LeftKernelTrivial M := by
  have hGramLeft : LeftKernelTrivial (gram M) := by
    intro v hVanish
    let w := conjugateVector v
    have hRight : ∀ r, matrixVector (gram M) w r = 0 := by
      intro r
      have hConj : conj (vectorMatrix v (gram M) r) = matrixVector (gram M) w r := by
        rw [vectorMatrix_apply, matrixVector_apply, conj_sumFin]
        apply sumFin_congr; intro k
        rw [Gaussian.Basic.conj_mul, mul_comm]
        have hAdj : adjoint (gram M) = gram M := by
          unfold gram; rw [adjoint_mul, adjoint_adjoint]
        have hEntry := congrArg (fun A : SquareMatrix Canonical n => A r k) hAdj
        rw [adjoint_apply] at hEntry
        rw [hEntry, conjugateVector_apply]
      rw [← hConj, hVanish r, Gaussian.Basic.conj_zero]
    have hQuadZero : quadraticForm (gram M) w = 0 := by
      unfold quadraticForm Vector.Dot.dot
      have eq1 : sumFin (fun r => conjugateVector w r * matrixVector (gram M) w r) =
          sumFin (fun _ : Fin n => (0 : Canonical)) :=
        sumFin_congr (fun r => by rw [hRight r, mul_zero])
      rw [eq1, sumFin_zero]
    have hNormZero : Norm.vector (matrixVector M w) = 0 := by
      rw [← quadraticForm_gram_re, hQuadZero]
      rfl
    have hLe := gap w
    rw [hNormZero] at hLe
    have hWNonpos : Norm.vector w ≤ 0 := by
      have h := mul_le_mul_of_nonneg_left_direct hLe (inv_pos_direct cPos).le
      rw [mul_zero, ← _root_.mul_assoc, Rat.Fraction.Field.inv_mul_cancel _ cPos.ne.symm, one_mul] at h
      exact h
    have hWZero : Norm.vector w = 0 := Basic.le_antisymm _ _ hWNonpos (Norm.vector_nonnegative w)
    intro r
    have hConjZero : conj (v r) = 0 := by
      have h := vector_eq_zero_of_norm_eq_zero hWZero r
      dsimp only [w] at h
      rwa [conjugateVector_apply] at h
    have := congrArg conj hConjZero
    rwa [Gaussian.Basic.conj_conj, Gaussian.Basic.conj_zero] at this
  let rawG := invert (gram M) hGramLeft
  let invG := (rawG.inverse.normalize rawG.scalar_nonzero).inverse
  have hInvGL : mul invG (gram M) = identity := by
    have h := (rawG.inverse.normalize rawG.scalar_nonzero).left_identity
    rw [normalize_scalar rawG.inverse rawG.scalar_nonzero, scaleIdentity_one_eq_identity] at h
    exact h
  let L := mul invG (adjoint M)
  have hLM : mul L M = identity := by
    dsimp only [L]
    rw [mat_mul_assoc]
    exact hInvGL
  exact leftKernelTrivial_of_right_inv (right_inv_of_left_inv hLM)

/-- Invertibility of `plusImag X Y` from isotropic combined action gap `c > 0`. -/
theorem leftKernelTrivial_plusImag_of_actionGap {n : Nat} {X Y : SquareMatrix Canonical n}
    (iso : IsIsotropic X Y) {c : Rational} (cPos : 0 < c)
    (gap : ∀ v : Data.Vector Canonical n,
      c * Norm.vector v ≤ Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v)) :
    LeftKernelTrivial (plusImag X Y) :=
  leftKernelTrivial_of_actionGap (plusImag X Y) cPos (fun v => by
    rw [norm_plusImag_eq_sum iso v]; exact gap v)

/-! ## Lagrangian frames and the exact rational unitary Souriau map -/

set_option genInjectivity false in
/-- Exact finite Lagrangian frame `(X, Y)` over `ℚ(i)` with certified isotropy `X^* Y = Y^* X`
and nondegeneracy `LeftKernelTrivial (X + i Y)`. -/
structure LagrangianFrame (n : Nat) where
  /-- Horizontal block `X : M_n(ℚ(i))`. -/
  x : SquareMatrix Canonical n
  /-- Vertical block `Y : M_n(ℚ(i))`. -/
  y : SquareMatrix Canonical n
  /-- Isotropy witness `X^* Y = Y^* X`. -/
  isotropic : IsIsotropic x y
  /-- Nondegeneracy witness: `X + i Y` has trivial left kernel (hence is invertible). -/
  nondegenerate : LeftKernelTrivial (plusImag x y)

constructive_injectivity LagrangianFrame

namespace LagrangianFrame

/-- Construct a `LagrangianFrame n` from isotropy and a combined action gap `c > 0`. -/
@[expose] def ofActionGap {n : Nat} (X Y : SquareMatrix Canonical n)
    (iso : IsIsotropic X Y) {c : Rational} (cPos : 0 < c)
    (gap : ∀ v : Data.Vector Canonical n,
      c * Norm.vector v ≤ Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v)) :
    LagrangianFrame n where
  x := X
  y := Y
  isotropic := iso
  nondegenerate := leftKernelTrivial_plusImag_of_actionGap iso cPos gap

/-- Standard vertical reference Lagrangian `Λ_vert = (0, I_n)`. -/
@[expose] def vertical (n : Nat) : LagrangianFrame n :=
  ofActionGap (matrixOfFn fun _ _ => 0) identity
    (by
      unfold IsIsotropic; rw [mul_identity, adjoint_identity, identity_mul]
      apply SquareMatrix.matrix_ext; intro r c
      rw [adjoint_apply, matrixOfFn_apply, matrixOfFn_apply, Gaussian.Basic.conj_zero])
    (by decide : (0 : Rational) < 1)
    (fun v => by
      rw [one_mul, matrixVector_identity]
      have hNonneg := Norm.vector_nonnegative (matrixVector (matrixOfFn fun _ _ => (0 : Canonical)) v)
      have h := add_le_add_direct hNonneg (Basic.le_refl (Norm.vector v))
      rwa [zero_add] at h)

/-- Standard horizontal reference Lagrangian `Λ_horiz = (I_n, 0)`. -/
@[expose] def horizontal (n : Nat) : LagrangianFrame n :=
  ofActionGap identity (matrixOfFn fun _ _ => 0)
    (by
      unfold IsIsotropic; rw [adjoint_identity, identity_mul, mul_identity]
      apply SquareMatrix.matrix_ext; intro r c
      rw [adjoint_apply, matrixOfFn_apply, matrixOfFn_apply, Gaussian.Basic.conj_zero])
    (by decide : (0 : Rational) < 1)
    (fun v => by
      rw [one_mul, matrixVector_identity]
      have hNonneg := Norm.vector_nonnegative (matrixVector (matrixOfFn fun _ _ => (0 : Canonical)) v)
      have h := add_le_add_direct (Basic.le_refl (Norm.vector v)) hNonneg
      rwa [add_zero] at h)

/-- Graph Lagrangian frame `(H, I_n)` of any Hermitian matrix `H`. -/
@[expose] def ofHermitian {n : Nat} (H : SquareMatrix Canonical n) (hH : IsHermitian H) :
    LagrangianFrame n :=
  ofActionGap H identity (isIsotropic_ofHermitian hH) (by decide : (0 : Rational) < 1)
    (fun v => by
      rw [one_mul, matrixVector_identity]
      have hNonneg := Norm.vector_nonnegative (matrixVector H v)
      have h := add_le_add_direct hNonneg (Basic.le_refl (Norm.vector v))
      rwa [zero_add] at h)

/-- Normalized exact inverse of `X + i Y` for a `LagrangianFrame n`. -/
def plusImagInverse {n : Nat} (F : LagrangianFrame n) : ScaledInverse (plusImag F.x F.y) :=
  let raw := invert (plusImag F.x F.y) F.nondegenerate
  raw.inverse.normalize raw.scalar_nonzero

/-- The normalized inverse `plusImagInverse F` has unit scalar `1`. -/
theorem plusImagInverse_scalar {n : Nat} (F : LagrangianFrame n) :
    F.plusImagInverse.scalar = 1 := by
  unfold plusImagInverse
  exact normalize_scalar _ _

/-- Left inverse identity `(X + i Y)^{-1} (X + i Y) = I`. -/
theorem plusImagInverse_mul_left {n : Nat} (F : LagrangianFrame n) :
    mul F.plusImagInverse.inverse (plusImag F.x F.y) = identity := by
  have h := F.plusImagInverse.left_identity
  rw [F.plusImagInverse_scalar, scaleIdentity_one_eq_identity] at h
  exact h

/-- Right inverse identity `(X + i Y) (X + i Y)^{-1} = I`. -/
theorem plusImagInverse_mul_right {n : Nat} (F : LagrangianFrame n) :
    mul (plusImag F.x F.y) F.plusImagInverse.inverse = identity := by
  have h := F.plusImagInverse.right_identity
  rw [F.plusImagInverse_scalar, scaleIdentity_one_eq_identity] at h
  exact h

/-- Exact rational unitary Souriau matrix `W(F) = (X - i Y)(X + i Y)^{-1}` over `ℚ(i)`. -/
def souriau {n : Nat} (F : LagrangianFrame n) : SquareMatrix Canonical n :=
  mul (minusImag F.x F.y) F.plusImagInverse.inverse

/-- Exact left unitarity `W(F)^* W(F) = I_n` of the Souriau matrix. -/
theorem souriau_unitary_left {n : Nat} (F : LagrangianFrame n) :
    mul (adjoint F.souriau) F.souriau = identity := by
  unfold souriau
  rw [adjoint_mul, mat_mul_assoc, ← mat_mul_assoc (adjoint (minusImag F.x F.y))]
  have hGramEq : mul (adjoint (minusImag F.x F.y)) (minusImag F.x F.y) =
      mul (adjoint (plusImag F.x F.y)) (plusImag F.x F.y) := by
    change gram (minusImag F.x F.y) = gram (plusImag F.x F.y)
    rw [gram_minusImag_eq_sum F.isotropic, gram_plusImag_eq_sum F.isotropic]
  rw [hGramEq, mat_mul_assoc (adjoint (plusImag F.x F.y)), F.plusImagInverse_mul_right, mul_identity]
  rw [← adjoint_mul, F.plusImagInverse_mul_right, adjoint_identity]

/-- Exact right unitarity `W(F) W(F)^* = I_n` of the Souriau matrix. -/
theorem souriau_unitary_right {n : Nat} (F : LagrangianFrame n) :
    mul F.souriau (adjoint F.souriau) = identity :=
  right_inv_of_left_inv F.souriau_unitary_left

/-- Exact identity `W(F) + I_n = (2 X)(X + i Y)^{-1}`. -/
theorem souriau_add_identity {n : Nat} (F : LagrangianFrame n) :
    SquareMatrix.add F.souriau identity =
      mul (SquareMatrix.Arithmetic.scale (2 : Canonical) F.x) F.plusImagInverse.inverse := by
  unfold souriau
  rw [add_eq_arithAdd]
  calc
    SquareMatrix.Arithmetic.add (mul (minusImag F.x F.y) F.plusImagInverse.inverse) identity =
        SquareMatrix.Arithmetic.add (mul (minusImag F.x F.y) F.plusImagInverse.inverse)
          (mul (plusImag F.x F.y) F.plusImagInverse.inverse) := by rw [F.plusImagInverse_mul_right]
    _ = mul (SquareMatrix.Arithmetic.add (minusImag F.x F.y) (plusImag F.x F.y))
          F.plusImagInverse.inverse := (SquareMatrix.Arithmetic.add_mul _ _ _).symm
    _ = mul (SquareMatrix.Arithmetic.scale (2 : Canonical) F.x) F.plusImagInverse.inverse := by
          rw [← add_eq_arithAdd, minusImag_add_plusImag]

/-- Exact determinant identity `det W(F) = det(X - i Y) * (det(X + i Y))^{-1}`. -/
theorem souriau_det_eq_div {n : Nat} (F : LagrangianFrame n) :
    scalarDeterminant n F.souriau =
      scalarDeterminant n (minusImag F.x F.y) * (scalarDeterminant n (plusImag F.x F.y))⁻¹ := by
  unfold souriau plusImagInverse
  rw [scalarDeterminant_mul]
  exact congrArg (scalarDeterminant n (minusImag F.x F.y) * ·)
    (scalarDeterminant_normalized_inverse _ _)

/-- The Souriau determinant lies identically on the rational unit circle: `normSq (det W(F)) = 1`. -/
theorem souriau_det_normSq {n : Nat} (F : LagrangianFrame n) :
    normSq (scalarDeterminant n F.souriau) = 1 := by
  have hDet := congrArg (scalarDeterminant n) F.souriau_unitary_left
  rw [scalarDeterminant_mul, scalarDeterminant_adjoint, scalarDeterminant_identity, mul_comm] at hDet
  change scalarDeterminant n F.souriau * Canonical.conj (scalarDeterminant n F.souriau) = 1 at hDet
  rw [Gaussian.Basic.Canonical.mul_conj] at hDet
  have hRe := congrArg Canonical.re hDet
  exact (Gaussian.Norm.Basic.normSq_eq_canonical _).trans hRe

/-- Positive-real-scaled polynomial determinant formula:
`det(X - i Y) * conj(det(X + i Y)) = ⟨normSq(det(X + i Y)), 0⟩ * det W(F)`. -/
theorem souriau_det_scaled {n : Nat} (F : LagrangianFrame n) :
    scalarDeterminant n (minusImag F.x F.y) * conj (scalarDeterminant n (plusImag F.x F.y)) =
      (⟨normSq (scalarDeterminant n (plusImag F.x F.y)), 0⟩ : Canonical) *
        scalarDeterminant n F.souriau := by
  let d := scalarDeterminant n (plusImag F.x F.y)
  have hDetNe : d ≠ 0 := by
    let raw := invert (plusImag F.x F.y) F.nondegenerate
    exact scalarDeterminant_ne_zero_of_scaledInverse raw.inverse raw.scalar_nonzero
  have hNormMul : (⟨normSq d, 0⟩ : Canonical) = conj d * d := by
    apply Gaussian.Basic.ext
    · rw [Gaussian.Norm.Basic.normSq_eq_canonical]
      change d.re * d.re + d.im * d.im = d.re * d.re - (-d.im) * d.im
      ring1
    · change (0 : Rational) = d.re * d.im + (-d.im) * d.re
      ring1
  rw [F.souriau_det_eq_div, hNormMul]
  calc
    scalarDeterminant n (minusImag F.x F.y) * conj d =
        scalarDeterminant n (minusImag F.x F.y) * (1 * conj d) := by rw [one_mul]
    _ = scalarDeterminant n (minusImag F.x F.y) * ((d * d⁻¹) * conj d) := by
          rw [ExplicitField.mul_inv_cancel d hDetNe]
    _ = (conj d * d) * (scalarDeterminant n (minusImag F.x F.y) * d⁻¹) := by ring1

/-- Eigenvalue `-1` characterization: `det(W(F) + I) = 0 ↔ det X = 0` (crossing `Λ_vert`). -/
theorem souriau_eigenvalue_neg_one_iff {n : Nat} (F : LagrangianFrame n) :
    scalarDeterminant n (SquareMatrix.add F.souriau identity) = 0 ↔ scalarDeterminant n F.x = 0 := by
  let raw := invert (plusImag F.x F.y) F.nondegenerate
  have hDetInvEq : scalarDeterminant n F.plusImagInverse.inverse =
      (scalarDeterminant n (plusImag F.x F.y))⁻¹ := by
    unfold plusImagInverse
    exact scalarDeterminant_normalized_inverse raw.inverse raw.scalar_nonzero
  have hDetNe : scalarDeterminant n (plusImag F.x F.y) ≠ 0 :=
    scalarDeterminant_ne_zero_of_scaledInverse raw.inverse raw.scalar_nonzero
  have hInvNe : (scalarDeterminant n (plusImag F.x F.y))⁻¹ ≠ 0 := by
    intro h0
    have hMul := ExplicitField.mul_inv_cancel _ hDetNe
    rw [h0, mul_zero] at hMul
    exact (by decide : (1 : Canonical) ≠ 0) hMul.symm
  have hTwoPowNe : ∀ k : Nat, (2 : Canonical) ^ k ≠ 0 := by
    intro k
    induction k with
    | zero => exact (by decide : (1 : Canonical) ≠ 0)
    | succ m ih =>
        rw [pow_succ]
        exact Gaussian.Field.mul_ne_zero_direct ih (by decide : (2 : Canonical) ≠ 0)
  have hScaleDet : scalarDeterminant n (SquareMatrix.Arithmetic.scale (2 : Canonical) F.x) =
      (2 : Canonical) ^ n * scalarDeterminant n F.x := by
    rw [scale_eq_mul_scaleIdentity, scalarDeterminant_mul, scalarDeterminant_scaleIdentity]
  have hDet : scalarDeterminant n (SquareMatrix.add F.souriau identity) =
      (2 : Canonical) ^ n * scalarDeterminant n F.x * (scalarDeterminant n (plusImag F.x F.y))⁻¹ := by
    rw [F.souriau_add_identity, scalarDeterminant_mul, hScaleDet, hDetInvEq]
  rw [hDet]
  constructor
  · intro hZero
    by_cases hX0 : scalarDeterminant n F.x = 0
    · exact hX0
    · have h1 := Gaussian.Field.mul_ne_zero_direct (hTwoPowNe n) hX0
      have h2 := Gaussian.Field.mul_ne_zero_direct h1 hInvNe
      exact (h2 hZero).elim
  · intro hX0
    rw [hX0, mul_zero, zero_mul]

/-- Exact frame-independence: right multiplication `(X G, Y G)` by any invertible `G` gives the exact same
Souriau unitary matrix `W(X G, Y G) = W(X, Y)`. -/
theorem souriau_rightMul {n : Nat} (F F' : LagrangianFrame n) (G : SquareMatrix Canonical n)
    (hX : F'.x = mul F.x G) (hY : F'.y = mul F.y G) :
    F'.souriau = F.souriau := by
  have hPlus : plusImag F'.x F'.y = mul (plusImag F.x F.y) G := by
    rw [hX, hY, plusImag_mul_right]
  have hMinus : minusImag F'.x F'.y = mul (minusImag F.x F.y) G := by
    rw [hX, hY, minusImag_mul_right]
  have hGInv : mul G F'.plusImagInverse.inverse = F.plusImagInverse.inverse := by
    calc
      mul G F'.plusImagInverse.inverse =
          mul identity (mul G F'.plusImagInverse.inverse) := (identity_mul _).symm
      _ = mul (mul F.plusImagInverse.inverse (plusImag F.x F.y))
            (mul G F'.plusImagInverse.inverse) := by rw [F.plusImagInverse_mul_left]
      _ = mul F.plusImagInverse.inverse (mul (mul (plusImag F.x F.y) G) F'.plusImagInverse.inverse) := by
            rw [mat_mul_assoc, ← mat_mul_assoc (plusImag F.x F.y)]
      _ = mul F.plusImagInverse.inverse (mul (plusImag F'.x F'.y) F'.plusImagInverse.inverse) :=
            congrArg (fun M => mul F.plusImagInverse.inverse (mul M F'.plusImagInverse.inverse)) hPlus.symm
      _ = mul F.plusImagInverse.inverse identity := by rw [F'.plusImagInverse_mul_right]
      _ = F.plusImagInverse.inverse := mul_identity _
  unfold souriau
  rw [hMinus, mat_mul_assoc, hGInv]

/-- The Souriau matrix of `vertical n = (0, I_n)` is `-I_n`. -/
theorem souriau_vertical (n : Nat) : (vertical n).souriau = scaleIdentity (-1 : Canonical) := by
  have hMinus : minusImag (vertical n).x (vertical n).y = scaleIdentity ⟨0, -1⟩ := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [minusImag_apply, scaleIdentity_apply]
    change (matrixOfFn fun _ _ => (0 : Canonical)) r c + (⟨0, -1⟩ : Canonical) * identity r c = _
    rw [matrixOfFn_apply, zero_add]
    unfold identity; rw [matrixOfFn_apply]
    by_cases h : r = c
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hPlus : plusImag (vertical n).x (vertical n).y = scaleIdentity ⟨0, 1⟩ := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [plusImag_apply, scaleIdentity_apply]
    change (matrixOfFn fun _ _ => (0 : Canonical)) r c + (⟨0, 1⟩ : Canonical) * identity r c = _
    rw [matrixOfFn_apply, zero_add]
    unfold identity; rw [matrixOfFn_apply]
    by_cases h : r = c
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  unfold souriau
  calc
    mul (minusImag (vertical n).x (vertical n).y) (vertical n).plusImagInverse.inverse =
        mul (scaleIdentity ⟨0, -1⟩) (vertical n).plusImagInverse.inverse := by rw [hMinus]
    _ = mul (mul (scaleIdentity (-1 : Canonical)) (scaleIdentity ⟨0, 1⟩))
          (vertical n).plusImagInverse.inverse := by
          congr 1
          apply SquareMatrix.matrix_ext; intro r c
          rw [scaleIdentity_apply, SquareMatrix.Multiplication.mul_apply]
          have eq1 : sumFin (fun k => scaleIdentity (-1 : Canonical) r k * scaleIdentity ⟨0, 1⟩ k c) =
              sumFin (fun k => if k = r then (-1 : Canonical) * scaleIdentity ⟨0, 1⟩ r c else 0) := by
            apply sumFin_congr; intro k
            rw [scaleIdentity_apply]
            by_cases h : k = r
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
          rw [eq1, sumFin_ite_eq, scaleIdentity_apply]
          by_cases h : r = c
          · rw [ite_eq_left h, ite_eq_left h]; decide +kernel
          · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    _ = mul (scaleIdentity (-1 : Canonical))
          (mul (plusImag (vertical n).x (vertical n).y) (vertical n).plusImagInverse.inverse) :=
          (mat_mul_assoc _ _ _).trans
            (congrArg (fun M => mul (scaleIdentity (-1 : Canonical))
              (mul M (vertical n).plusImagInverse.inverse)) hPlus.symm)
    _ = mul (scaleIdentity (-1 : Canonical)) identity := by rw [(vertical n).plusImagInverse_mul_right]
    _ = scaleIdentity (-1 : Canonical) := mul_identity _

/-- The Souriau matrix of `horizontal n = (I_n, 0)` is `+I_n`. -/
theorem souriau_horizontal (n : Nat) : (horizontal n).souriau = identity := by
  have hEq : minusImag (horizontal n).x (horizontal n).y = plusImag (horizontal n).x (horizontal n).y := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [minusImag_apply, plusImag_apply]
    change identity r c + _ * (matrixOfFn fun _ _ => (0 : Canonical)) r c =
      identity r c + _ * (matrixOfFn fun _ _ => (0 : Canonical)) r c
    rw [matrixOfFn_apply, mul_zero, mul_zero]
  unfold souriau
  rw [hEq]
  exact (horizontal n).plusImagInverse_mul_right

/-- Exact rational symplectic matrix `S₀` whose second block column is `(X₀, Y₀)` (mapping `Λ_vert ↦ Λ₀`),
so its symplectic inverse `S₀⁻¹` maps any certified reference Lagrangian `Λ₀` identically onto `Λ_vert`. -/
def referenceCompletion {n : Nat} (F : LagrangianFrame n) : SymplecticBlock n :=
  let G := SquareMatrix.add (gram F.x) (gram F.y)
  have hGEq : G = gram (plusImag F.x F.y) := (gram_plusImag_eq_sum F.isotropic).symm
  let invP := F.plusImagInverse.inverse
  have hGInv : mul (gram (plusImag F.x F.y)) (mul invP (adjoint invP)) = identity := by
    unfold gram
    rw [← mat_mul_assoc, mat_mul_assoc (adjoint (plusImag F.x F.y)), F.plusImagInverse_mul_right,
      mul_identity, ← adjoint_mul, F.plusImagInverse_mul_left, adjoint_identity]
  have hGLeft : LeftKernelTrivial G := by
    rw [hGEq]
    exact leftKernelTrivial_of_right_inv hGInv
  let rawG := invert G hGLeft
  let invG := (rawG.inverse.normalize rawG.scalar_nonzero).inverse
  have hInvGL : mul invG G = identity := by
    have h := (rawG.inverse.normalize rawG.scalar_nonzero).left_identity
    rw [normalize_scalar rawG.inverse rawG.scalar_nonzero, scaleIdentity_one_eq_identity] at h
    exact h
  have hInvGR : mul G invG = identity := by
    have h := (rawG.inverse.normalize rawG.scalar_nonzero).right_identity
    rw [normalize_scalar rawG.inverse rawG.scalar_nonzero, scaleIdentity_one_eq_identity] at h
    exact h
  have hGAdj : adjoint G = G := by
    rw [hGEq]; unfold gram; rw [adjoint_mul, adjoint_adjoint]
  have hInvGAdj : adjoint invG = invG := by
    have h1 : mul (adjoint invG) G = identity := by
      rw [← hGAdj, ← adjoint_mul, hInvGR, adjoint_identity]
    calc
      adjoint invG = mul (adjoint invG) identity := (mul_identity _).symm
      _ = mul (adjoint invG) (mul G invG) := by rw [hInvGR]
      _ = mul (mul (adjoint invG) G) invG := (mat_mul_assoc _ _ _).symm
      _ = mul identity invG := by rw [h1]
      _ = invG := identity_mul _
  { a := mul F.y invG
    b := F.x
    c := SquareMatrix.Arithmetic.scale (-1 : Canonical) (mul F.x invG)
    d := F.y
    ac_iso := by
      rw [adjoint_mul, hInvGAdj, adjoint_scale, adjoint_mul, hInvGAdj,
        show conj (-1 : Canonical) = -1 by decide +kernel,
        mul_scale_right, mul_scale_left]
      congr 1
      calc
        mul (mul invG (adjoint F.y)) (mul F.x invG) =
            mul invG (mul (mul (adjoint F.y) F.x) invG) := by
              rw [mat_mul_assoc, ← mat_mul_assoc (adjoint F.y)]
        _ = mul invG (mul (mul (adjoint F.x) F.y) invG) := by rw [F.isotropic]
        _ = mul (mul invG (adjoint F.x)) (mul F.y invG) :=
              (by rw [mat_mul_assoc, ← mat_mul_assoc (adjoint F.x)] :
                mul (mul invG (adjoint F.x)) (mul F.y invG) = mul invG (mul (mul (adjoint F.x) F.y) invG)).symm
    bd_iso := F.isotropic
    ad_sub_cb := by
      rw [adjoint_mul, hInvGAdj, adjoint_scale, adjoint_mul, hInvGAdj,
        show conj (-1 : Canonical) = -1 by decide +kernel,
        mul_scale_left, mat_mul_assoc, mat_mul_assoc]
      have hNegNeg : SquareMatrix.Arithmetic.scale (-1 : Canonical)
          (SquareMatrix.Arithmetic.scale (-1 : Canonical) (mul invG (mul (adjoint F.x) F.x))) =
          mul invG (mul (adjoint F.x) F.x) := by
        apply SquareMatrix.matrix_ext; intro r c
        rw [SquareMatrix.Arithmetic.scale_apply, SquareMatrix.Arithmetic.scale_apply]; ring1
      rw [hNegNeg, add_eq_arithAdd, ← SquareMatrix.Arithmetic.mul_add]
      have hComm : SquareMatrix.Arithmetic.add (mul (adjoint F.y) F.y) (mul (adjoint F.x) F.x) = G := by
        apply SquareMatrix.matrix_ext; intro r c
        dsimp only [G]; unfold gram
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.add_apply, add_comm]
      rw [hComm, hInvGL] }

/-- Exact symplectic matrix `S₀⁻¹` sending any reference Lagrangian `Λ₀ = (X₀, Y₀)` to `Λ_vert = (0, I_n)`. -/
def referenceToVertical {n : Nat} (F : LagrangianFrame n) : SymplecticBlock n :=
  F.referenceCompletion.inverse

/-- `referenceToVertical F` maps the frame `(F.x, F.y)` identically to `(0, I_n)`. -/
theorem referenceToVertical_maps_to_vertical {n : Nat} (F : LagrangianFrame n) :
    SquareMatrix.add (mul F.referenceToVertical.a F.x) (mul F.referenceToVertical.b F.y) =
      (matrixOfFn fun _ _ => 0) ∧
    SquareMatrix.add (mul F.referenceToVertical.c F.x) (mul F.referenceToVertical.d F.y) = identity := by
  let S := F.referenceCompletion
  have hS := S.sympInvMatrix_mul
  constructor
  · apply SquareMatrix.matrix_ext; intro r c
    have hEntry := congrArg (fun M : SquareMatrix Canonical (n + n) => M (Fin.castAdd n r) (Fin.natAdd n c)) hS
    unfold SymplecticBlock.sympInvMatrix SymplecticBlock.toMatrix at hEntry
    rw [mul_block2, block2, block_lr, Rectangular.ofFn_apply] at hEntry
    unfold identity at hEntry
    rw [matrixOfFn_apply, ite_eq_right (fun eq => by
      have hVal := congrArg Fin.val eq
      dsimp only [Fin.val_castAdd, Fin.val_natAdd] at hVal
      exact Nat.not_lt.mpr (Nat.le_add_right n c.val) (hVal ▸ r.isLt))] at hEntry
    rw [matrixOfFn_apply]
    exact hEntry
  · apply SquareMatrix.matrix_ext; intro r c
    have hEntry := congrArg (fun M : SquareMatrix Canonical (n + n) => M (Fin.natAdd n r) (Fin.natAdd n c)) hS
    unfold SymplecticBlock.sympInvMatrix SymplecticBlock.toMatrix at hEntry
    rw [mul_block2, block2, block_rr] at hEntry
    have hIdEq : (identity : SquareMatrix Canonical (n + n)) (Fin.natAdd n r) (Fin.natAdd n c) =
        (identity : SquareMatrix Canonical n) r c := by
      unfold identity; rw [matrixOfFn_apply, matrixOfFn_apply]
      by_cases h : r = c
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun eq => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))), ite_eq_right h]
    rw [hIdEq] at hEntry
    exact hEntry

/-- The completion used for the standard vertical reference induces the identity change of coordinates. -/
theorem referenceToVertical_vertical (n : Nat) : (vertical n).referenceToVertical = SymplecticBlock.id n := by
  let S := (vertical n).referenceToVertical
  let Z : SquareMatrix Canonical n := matrixOfFn fun _ _ => 0
  have a : S.a = identity := adjoint_identity
  have scaleZero (k : Canonical) : SquareMatrix.Arithmetic.scale k Z = Z := by
    apply SquareMatrix.matrix_ext
    intro i j
    rw [SquareMatrix.Arithmetic.scale_apply]
    dsimp only [Z]
    rw [matrixOfFn_apply, mul_zero]
  have adjZero : adjoint Z = Z := by
    apply SquareMatrix.matrix_ext
    intro i j
    dsimp only [Z]
    rw [adjoint_apply, matrixOfFn_apply, matrixOfFn_apply, Gaussian.Basic.conj_zero]
  have c : S.c = Z := by
    dsimp only [S, referenceToVertical, SymplecticBlock.inverse, referenceCompletion, vertical, ofActionGap]
    rw [zero_matrix_mul]
    change SquareMatrix.Arithmetic.scale _ (adjoint (SquareMatrix.Arithmetic.scale _ Z)) = Z
    rw [scaleZero, adjZero, scaleZero]
  have mapped := (vertical n).referenceToVertical_maps_to_vertical
  change SquareMatrix.add (mul S.a Z) (mul S.b identity) = Z ∧
    SquareMatrix.add (mul S.c Z) (mul S.d identity) = identity at mapped
  dsimp only [Z] at mapped
  rw [matrix_mul_zero, matrix_mul_zero, mul_identity, mul_identity, zero_matrix_add, zero_matrix_add] at mapped
  have same {P Q : SymplecticBlock n} (a : P.a = Q.a) (b : P.b = Q.b) (c : P.c = Q.c) (d : P.d = Q.d) :
      P = Q := by
    cases P
    cases Q
    cases a
    cases b
    cases c
    cases d
    rfl
  exact same a mapped.1 c mapped.2

end LagrangianFrame

/-! ## Piecewise-polynomial Lagrangian pieces and paths -/

/-- Entrywise polynomial combination `X(t) + i Y(t)`. -/
@[expose] def polyPlusImag {n : Nat} (X Y : PolyMatrix n) : PolyMatrix n :=
  matrixOfFn fun r c => X r c + DensePolynomial.constant (⟨0, 1⟩ : Canonical) * Y r c

/-- Entrywise polynomial combination `X(t) - i Y(t)`. -/
@[expose] def polyMinusImag {n : Nat} (X Y : PolyMatrix n) : PolyMatrix n :=
  matrixOfFn fun r c => X r c + DensePolynomial.constant (⟨0, -1⟩ : Canonical) * Y r c

/-- Evaluating `polyPlusImag X Y` at real `t` yields `plusImag (eval X t) (eval Y t)`. -/
theorem eval_polyPlusImag {n : Nat} (X Y : PolyMatrix n) (t : Rational) :
    Evaluation.evalMatrix ⟨t, 0⟩ (polyPlusImag X Y) =
      plusImag (Evaluation.evalMatrix ⟨t, 0⟩ X) (Evaluation.evalMatrix ⟨t, 0⟩ Y) := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold polyPlusImag
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, plusImag_apply, Evaluation.evalMatrix_apply,
    Evaluation.evalMatrix_apply, DensePolynomial.eval_add, DensePolynomial.eval_mul,
    DensePolynomial.eval_constant]

/-- Evaluating `polyMinusImag X Y` at real `t` yields `minusImag (eval X t) (eval Y t)`. -/
theorem eval_polyMinusImag {n : Nat} (X Y : PolyMatrix n) (t : Rational) :
    Evaluation.evalMatrix ⟨t, 0⟩ (polyMinusImag X Y) =
      minusImag (Evaluation.evalMatrix ⟨t, 0⟩ X) (Evaluation.evalMatrix ⟨t, 0⟩ Y) := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold polyMinusImag
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, minusImag_apply, Evaluation.evalMatrix_apply,
    Evaluation.evalMatrix_apply, DensePolynomial.eval_add, DensePolynomial.eval_mul,
    DensePolynomial.eval_constant]

/-- Block direct sum of two polynomial matrices `A ⊕ B` of dimensions `m` and `n`. -/
@[expose] def directSumPolyMatrix {m n : Nat} (A : PolyMatrix m) (B : PolyMatrix n) :
    PolyMatrix (m + n) :=
  matrixOfFn fun r c =>
    Data.Fin.addCases
      (fun r1 => Data.Fin.addCases (fun c1 => A r1 c1) (fun _ => 0) c)
      (fun r2 => Data.Fin.addCases (fun _ => 0) (fun c2 => B r2 c2) c) r

/-- Evaluating `directSumPolyMatrix A B` at `z` yields the block-diagonal matrix `block A(z) 0 0 B(z)`. -/
theorem eval_directSumPolyMatrix {m n : Nat} (A : PolyMatrix m) (B : PolyMatrix n) (z : Canonical) :
    Evaluation.evalMatrix z (directSumPolyMatrix A B) =
      block (Evaluation.evalMatrix z A) (Rectangular.ofFn fun _ _ => 0)
        (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix z B) := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold directSumPolyMatrix
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply]
  induction r using fin_add_cases with
  | hL r1 =>
      induction c using fin_add_cases with
      | hL c1 => rw [Data.Fin.addCases_left, Data.Fin.addCases_left, block_ll, Evaluation.evalMatrix_apply]
      | hR c2 => rw [Data.Fin.addCases_left, Data.Fin.addCases_right, block_lr, Rectangular.ofFn_apply]; rfl
  | hR r2 =>
      induction c using fin_add_cases with
      | hL c1 => rw [Data.Fin.addCases_right, Data.Fin.addCases_left, block_rl, Rectangular.ofFn_apply]; rfl
      | hR c2 => rw [Data.Fin.addCases_right, Data.Fin.addCases_right, block_rr, Evaluation.evalMatrix_apply]

/-- Constant polynomial matrix lifting a scalar `SquareMatrix Canonical n`. -/
@[expose] def constPolyMatrix {n : Nat} (M : SquareMatrix Canonical n) : PolyMatrix n :=
  PolynomialMatrix.constant M

/-- Evaluating `constPolyMatrix M` at any `z` recovers `M`. -/
theorem eval_constPolyMatrix {n : Nat} (M : SquareMatrix Canonical n) (z : Canonical) :
    Evaluation.evalMatrix z (constPolyMatrix M) = M := PolynomialMatrix.eval_constant M z

/-- Structural sum of a `Fin k`-indexed family of dense Gaussian polynomials. -/
@[expose] def polySumFin : {k : Nat} → (Fin k → DensePolynomial Canonical) → DensePolynomial Canonical
  | 0, _ => 0
  | _ + 1, f => f 0 + polySumFin (fun i => f i.succ)

/-- Evaluating `polySumFin` equals `sumFin` of pointwise polynomial evaluations. -/
theorem eval_polySumFin : {k : Nat} → (f : Fin k → DensePolynomial Canonical) → (z : Canonical) →
    (polySumFin f).eval z = sumFin (fun i => (f i).eval z)
  | 0, _, _ => rfl
  | _ + 1, f, z => by
      change (f 0 + polySumFin (fun i => f i.succ)).eval z = _
      rw [DensePolynomial.eval_add, eval_polySumFin, sumFin_succ]

/-- Left multiplication of a polynomial matrix `P` by a constant matrix `C`. -/
@[expose] def constMulPolyMatrix {n : Nat} (C : SquareMatrix Canonical n) (P : PolyMatrix n) : PolyMatrix n :=
  matrixOfFn fun r c => polySumFin fun k : Fin n => DensePolynomial.constant (C r k) * P k c

/-- Evaluating `constMulPolyMatrix C P` at `z` equals `mul C (evalMatrix z P)`. -/
theorem eval_constMulPolyMatrix {n : Nat} (C : SquareMatrix Canonical n) (P : PolyMatrix n) (z : Canonical) :
    Evaluation.evalMatrix z (constMulPolyMatrix C P) = mul C (Evaluation.evalMatrix z P) := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold constMulPolyMatrix
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, eval_polySumFin, SquareMatrix.Multiplication.mul_apply]
  apply sumFin_congr; intro k
  rw [DensePolynomial.eval_mul, DensePolynomial.eval_constant, Evaluation.evalMatrix_apply]

/-- Sum of two polynomial matrices. -/
@[expose] def addPolyMatrix {n : Nat} (A B : PolyMatrix n) : PolyMatrix n :=
  matrixOfFn fun r c => A r c + B r c

/-- Evaluating `addPolyMatrix A B` at `z` equals `SquareMatrix.add (evalMatrix z A) (evalMatrix z B)`. -/
theorem eval_addPolyMatrix {n : Nat} (A B : PolyMatrix n) (z : Canonical) :
    Evaluation.evalMatrix z (addPolyMatrix A B) =
      SquareMatrix.add (Evaluation.evalMatrix z A) (Evaluation.evalMatrix z B) := by
  apply SquareMatrix.matrix_ext; intro r c
  unfold addPolyMatrix
  rw [Evaluation.evalMatrix_apply, matrixOfFn_apply, DensePolynomial.eval_add,
    SquareMatrix.add_apply, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply]

set_option genInjectivity false in
/-- One certified polynomial piece `t ∈ [start, stop] ↦ (X(t), Y(t))` of a Lagrangian path. -/
structure LagrangianPiece (n : Nat) where
  /-- Left parameter endpoint. -/
  start : Rational
  /-- Right parameter endpoint. -/
  stop : Rational
  /-- Strict parameter ordering `start < stop`. -/
  ordered : start < stop
  /-- Polynomial horizontal block `X(t)`. -/
  xEntries : PolyMatrix n
  /-- Polynomial vertical block `Y(t)`. -/
  yEntries : PolyMatrix n
  /-- Pointwise isotropy `X(t)^* Y(t) = Y(t)^* X(t)` for every real `t`. -/
  isotropic : ∀ t : Rational,
    IsIsotropic (Evaluation.evalMatrix ⟨t, 0⟩ xEntries) (Evaluation.evalMatrix ⟨t, 0⟩ yEntries)
  /-- Uniform nondegeneracy action gap `gap > 0` on `[start, stop]`. -/
  gap : Rational
  /-- Positivity of `gap`. -/
  gap_pos : 0 < gap
  /-- Uniform lower bound `gap * ‖v‖² ≤ ‖X(t) v‖² + ‖Y(t) v‖²` on `[start, stop]`. -/
  gap_lower : ∀ t : Rational, start ≤ t ∧ t ≤ stop → ∀ v : Data.Vector Canonical n,
    gap * Norm.vector v ≤
      Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ xEntries) v) +
        Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ yEntries) v)

constructive_injectivity LagrangianPiece

namespace LagrangianPiece

/-- Evaluate the `X` block at real parameter `t`. -/
@[expose] def evalX {n : Nat} (p : LagrangianPiece n) (t : Rational) : SquareMatrix Canonical n :=
  Evaluation.evalMatrix ⟨t, 0⟩ p.xEntries

/-- Evaluate the `Y` block at real parameter `t`. -/
@[expose] def evalY {n : Nat} (p : LagrangianPiece n) (t : Rational) : SquareMatrix Canonical n :=
  Evaluation.evalMatrix ⟨t, 0⟩ p.yEntries

/-- Certified `LagrangianFrame n` at any `t ∈ [p.start, p.stop]`. -/
def frameAt {n : Nat} (p : LagrangianPiece n) (t : Rational) (ht : p.start ≤ t ∧ t ≤ p.stop) :
    LagrangianFrame n :=
  LagrangianFrame.ofActionGap (p.evalX t) (p.evalY t) (p.isotropic t) p.gap_pos (p.gap_lower t ht)

/-- Evaluating the certified frame reads the two original polynomial blocks at the same parameter. -/
theorem frameAt_blocks {n : Nat} (p : LagrangianPiece n) (t : Rational) (inside : p.start ≤ t ∧ t ≤ p.stop) :
    (p.frameAt t inside).x = p.evalX t ∧ (p.frameAt t inside).y = p.evalY t := ⟨rfl, rfl⟩

/-- Direct sum `p1 ⊕ p2` of two same-domain Lagrangian pieces. -/
@[expose] def directSum {m n : Nat} (p1 : LagrangianPiece m) (p2 : LagrangianPiece n)
    (hStart : p1.start = p2.start) (hStop : p1.stop = p2.stop) : LagrangianPiece (m + n) where
  start := p1.start
  stop := p1.stop
  ordered := p1.ordered
  xEntries := directSumPolyMatrix p1.xEntries p2.xEntries
  yEntries := directSumPolyMatrix p1.yEntries p2.yEntries
  isotropic := fun t => by
    rw [eval_directSumPolyMatrix, eval_directSumPolyMatrix]
    unfold IsIsotropic
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply,
      sumFin_split, sumFin_split]
    have hZeroRect (A : SquareMatrix Canonical m) (B : SquareMatrix Canonical n) :
        adjoint (block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B) =
          block (adjoint A) (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) (adjoint B) := by
      apply SquareMatrix.matrix_ext; intro i j
      rw [adjoint_apply]
      induction i using fin_add_cases with
      | hL i1 =>
          induction j using fin_add_cases with
          | hL j1 => rw [block_ll, block_ll, adjoint_apply]
          | hR j2 => rw [block_rl, block_lr, Rectangular.ofFn_apply, Rectangular.ofFn_apply, Gaussian.Basic.conj_zero]
      | hR i2 =>
          induction j using fin_add_cases with
          | hL j1 => rw [block_lr, block_rl, Rectangular.ofFn_apply, Rectangular.ofFn_apply, Gaussian.Basic.conj_zero]
          | hR j2 => rw [block_rr, block_rr, adjoint_apply]
    rw [hZeroRect, hZeroRect]
    have sumFin_eq_zero_of {k : Nat} (f : Fin k → Canonical) (hf : ∀ i, f i = 0) :
        sumFin f = 0 := (sumFin_congr hf).trans sumFin_zero
    induction r using fin_add_cases with
    | hL r1 =>
      induction c using fin_add_cases with
      | hL c1 =>
        have hR1 : sumFin (fun k : Fin n =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Fin.castAdd n r1) (Fin.natAdd m k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries)
              (Fin.natAdd m k) (Fin.castAdd n c1)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_lr, Rectangular.ofFn_apply, zero_mul])
        have hR2 : sumFin (fun k : Fin n =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Fin.castAdd n r1) (Fin.natAdd m k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries)
              (Fin.natAdd m k) (Fin.castAdd n c1)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_lr, Rectangular.ofFn_apply, zero_mul])
        rw [hR1, hR2, add_zero, add_zero]
        have hL1 : sumFin (fun k : Fin m =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Fin.castAdd n r1) (Fin.castAdd n k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries)
              (Fin.castAdd n k) (Fin.castAdd n c1)) =
            mul (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries))
              (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) r1 c1 := by
          rw [SquareMatrix.Multiplication.mul_apply]
          apply sumFin_congr; intro k; rw [block_ll, block_ll]
        have hL2 : sumFin (fun k : Fin m =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Fin.castAdd n r1) (Fin.castAdd n k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries)
              (Fin.castAdd n k) (Fin.castAdd n c1)) =
            mul (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries))
              (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) r1 c1 := by
          rw [SquareMatrix.Multiplication.mul_apply]
          apply sumFin_congr; intro k; rw [block_ll, block_ll]
        rw [hL1, hL2, p1.isotropic t]
      | hR c2 =>
        have hZ1 : sumFin (fun k : Fin m =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Fin.castAdd n r1) (Fin.castAdd n k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries)
              (Fin.castAdd n k) (Fin.natAdd m c2)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_lr, Rectangular.ofFn_apply, mul_zero])
        have hZ2 : sumFin (fun k : Fin n =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Fin.castAdd n r1) (Fin.natAdd m k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries)
              (Fin.natAdd m k) (Fin.natAdd m c2)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_lr, Rectangular.ofFn_apply, zero_mul])
        have hZ3 : sumFin (fun k : Fin m =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Fin.castAdd n r1) (Fin.castAdd n k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries)
              (Fin.castAdd n k) (Fin.natAdd m c2)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_lr, Rectangular.ofFn_apply, mul_zero])
        have hZ4 : sumFin (fun k : Fin n =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Fin.castAdd n r1) (Fin.natAdd m k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries)
              (Fin.natAdd m k) (Fin.natAdd m c2)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_lr, Rectangular.ofFn_apply, zero_mul])
        rw [hZ1, hZ2, hZ3, hZ4]
    | hR r2 =>
      induction c using fin_add_cases with
      | hL c1 =>
        have hZ1 : sumFin (fun k : Fin m =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Fin.natAdd m r2) (Fin.castAdd n k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries)
              (Fin.castAdd n k) (Fin.castAdd n c1)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_rl, Rectangular.ofFn_apply, zero_mul])
        have hZ2 : sumFin (fun k : Fin n =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Fin.natAdd m r2) (Fin.natAdd m k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries)
              (Fin.natAdd m k) (Fin.castAdd n c1)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_rl, Rectangular.ofFn_apply, mul_zero])
        have hZ3 : sumFin (fun k : Fin m =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Fin.natAdd m r2) (Fin.castAdd n k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries)
              (Fin.castAdd n k) (Fin.castAdd n c1)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_rl, Rectangular.ofFn_apply, zero_mul])
        have hZ4 : sumFin (fun k : Fin n =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Fin.natAdd m r2) (Fin.natAdd m k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries)
              (Fin.natAdd m k) (Fin.castAdd n c1)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_rl, Rectangular.ofFn_apply, mul_zero])
        rw [hZ1, hZ2, hZ3, hZ4]
      | hR c2 =>
        have hL1 : sumFin (fun k : Fin m =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Fin.natAdd m r2) (Fin.castAdd n k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries)
              (Fin.castAdd n k) (Fin.natAdd m c2)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_rl, Rectangular.ofFn_apply, zero_mul])
        have hL2 : sumFin (fun k : Fin m =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Fin.natAdd m r2) (Fin.castAdd n k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries)
              (Fin.castAdd n k) (Fin.natAdd m c2)) = 0 :=
          sumFin_eq_zero_of _ (fun k => by rw [block_rl, Rectangular.ofFn_apply, zero_mul])
        rw [hL1, hL2, zero_add, zero_add]
        have hR1 : sumFin (fun k : Fin n =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Fin.natAdd m r2) (Fin.natAdd m k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries)
              (Fin.natAdd m k) (Fin.natAdd m c2)) =
            mul (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries))
              (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries) r2 c2 := by
          rw [SquareMatrix.Multiplication.mul_apply]
          apply sumFin_congr; intro k; rw [block_rr, block_rr]
        have hR2 : sumFin (fun k : Fin n =>
            block (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries)) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Fin.natAdd m r2) (Fin.natAdd m k) *
            block (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) (Rectangular.ofFn fun _ _ => 0)
              (Rectangular.ofFn fun _ _ => 0) (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries)
              (Fin.natAdd m k) (Fin.natAdd m c2)) =
            mul (adjoint (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries))
              (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries) r2 c2 := by
          rw [SquareMatrix.Multiplication.mul_apply]
          apply sumFin_congr; intro k; rw [block_rr, block_rr]
        rw [hR1, hR2, p2.isotropic t]
  gap := min p1.gap p2.gap
  gap_pos := Basic.lt_min p1.gap_pos p2.gap_pos
  gap_lower := fun t ht v => by
    let v1 : Data.Vector Canonical m := Data.Vector.Basic.vectorOfFn fun i => v (Fin.castAdd n i)
    let v2 : Data.Vector Canonical n := Data.Vector.Basic.vectorOfFn fun j => v (Fin.natAdd m j)
    have hVNorm : Norm.vector v = Norm.vector v1 + Norm.vector v2 := by
      unfold Norm.vector
      rw [sumFin_split]
      congr 1
      · apply sumFin_congr; intro i; dsimp only [v1]; rw [Data.Vector.Basic.vectorOfFn_apply]
      · apply sumFin_congr; intro j; dsimp only [v2]; rw [Data.Vector.Basic.vectorOfFn_apply]
    have hBlockNorm (A : SquareMatrix Canonical m) (B : SquareMatrix Canonical n) :
        Norm.vector (matrixVector (block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B) v) =
          Norm.vector (matrixVector A v1) + Norm.vector (matrixVector B v2) := by
      unfold Norm.vector
      rw [sumFin_split]
      congr 1
      · apply sumFin_congr; intro i
        congr 1
        rw [matrixVector_apply, matrixVector_apply, sumFin_split]
        have hZ : sumFin (fun j : Fin n =>
            block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B
              (Fin.castAdd n i) (Fin.natAdd m j) * v (Fin.natAdd m j)) = 0 := by
          have eq0 : sumFin (fun j : Fin n =>
              block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B
                (Fin.castAdd n i) (Fin.natAdd m j) * v (Fin.natAdd m j)) =
              sumFin (fun _ : Fin n => (0 : Canonical)) :=
            sumFin_congr (fun j => by rw [block_lr, Rectangular.ofFn_apply, zero_mul])
          rw [eq0, sumFin_zero]
        rw [hZ, add_zero]
        apply sumFin_congr; intro k; rw [block_ll]; dsimp only [v1]; rw [Data.Vector.Basic.vectorOfFn_apply]
      · apply sumFin_congr; intro j
        congr 1
        rw [matrixVector_apply, matrixVector_apply, sumFin_split]
        have hZ : sumFin (fun i : Fin m =>
            block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B
              (Fin.natAdd m j) (Fin.castAdd n i) * v (Fin.castAdd n i)) = 0 := by
          have eq0 : sumFin (fun i : Fin m =>
              block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B
                (Fin.natAdd m j) (Fin.castAdd n i) * v (Fin.castAdd n i)) =
              sumFin (fun _ : Fin m => (0 : Canonical)) :=
            sumFin_congr (fun i => by rw [block_rl, Rectangular.ofFn_apply, zero_mul])
          rw [eq0, sumFin_zero]
        rw [hZ, zero_add]
        apply sumFin_congr; intro k; rw [block_rr]; dsimp only [v2]; rw [Data.Vector.Basic.vectorOfFn_apply]
    rw [eval_directSumPolyMatrix, eval_directSumPolyMatrix, hBlockNorm, hBlockNorm, hVNorm, mul_add]
    have ht2 : p2.start ≤ t ∧ t ≤ p2.stop := ⟨hStart ▸ ht.1, hStop ▸ ht.2⟩
    have h1 := (mul_le_mul_of_nonneg_right_direct (Basic.min_le_left p1.gap p2.gap)
      (Norm.vector_nonnegative v1)).trans (p1.gap_lower t ht v1)
    have h2 := (mul_le_mul_of_nonneg_right_direct (Basic.min_le_right p1.gap p2.gap)
      (Norm.vector_nonnegative v2)).trans (p2.gap_lower t ht2 v2)
    have hSum := add_le_add_direct h1 h2
    calc
      min p1.gap p2.gap * Norm.vector v1 + min p1.gap p2.gap * Norm.vector v2 ≤
          (Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) v1) +
            Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) v1)) +
          (Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries) v2) +
            Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries) v2)) := hSum
      _ = (Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ p1.xEntries) v1) +
            Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ p2.xEntries) v2)) +
          (Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ p1.yEntries) v1) +
            Norm.vector (matrixVector (Evaluation.evalMatrix ⟨t, 0⟩ p2.yEntries) v2)) := by ring1

/-- Positive Frobenius scaling denominator `(2n)^2 * ‖S⁻¹‖_F² + 1` for a symplectic transformation `S`. -/
@[expose] def sympInvScale {n : Nat} (S : SymplecticBlock n) : Rational :=
  ((n + n : Nat) : Rational) ^ 2 *
    (sumFin fun r : Fin (n + n) => sumFin fun c : Fin (n + n) => normSq (S.sympInvMatrix r c)) + 1

/-- `sympInvScale S` is strictly positive. -/
theorem sympInvScale_pos {n : Nat} (S : SymplecticBlock n) : 0 < sympInvScale S := by
  unfold sympInvScale
  have hFrobNonneg : 0 ≤ sumFin fun r : Fin (n + n) =>
      sumFin fun c : Fin (n + n) => normSq (S.sympInvMatrix r c) :=
    weight_sum_nonnegative _ (fun r =>
      weight_sum_nonnegative _ (fun c => Gaussian.Norm.Basic.normSq_nonneg _))
  have hProd := mul_nonneg_direct (sq_nonneg_direct ((n + n : Nat) : Rational)) hFrobNonneg
  have h := add_le_add_direct hProd (Basic.le_refl (1 : Rational))
  rw [zero_add] at h
  exact (by decide : (0 : Rational) < 1).trans_le h

/-- A symplectic change of coordinates divides a combined frame gap by the inverse norm bound. -/
private theorem transformGap {n : Nat} (S : SymplecticBlock n) (X Y : SquareMatrix Canonical n)
    {g : Rational} (gap : ∀ v : Data.Vector Canonical n, g * Norm.vector v ≤
      Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v)) (v : Data.Vector Canonical n) :
    g / sympInvScale S * Norm.vector v ≤
      Norm.vector (matrixVector (SquareMatrix.add (mul S.a X) (mul S.b Y)) v) +
        Norm.vector (matrixVector (SquareMatrix.add (mul S.c X) (mul S.d Y)) v) := by
  let frobInv : Rational :=
    sumFin fun r : Fin (n + n) => sumFin fun c : Fin (n + n) => normSq (S.sympInvMatrix r c)
  let denom : Rational := sympInvScale S
  have hDenomPos : 0 < denom := sympInvScale_pos S
  let u : Data.Vector Canonical (n + n) :=
    Data.Vector.Basic.vectorOfFn fun idx =>
      Data.Fin.addCases (fun i => matrixVector X v i) (fun j => matrixVector Y v j) idx
  let w : Data.Vector Canonical (n + n) := matrixVector S.toMatrix u
  have hWParts : Norm.vector w =
      Norm.vector (matrixVector (SquareMatrix.add (mul S.a X) (mul S.b Y)) v) +
        Norm.vector (matrixVector (SquareMatrix.add (mul S.c X) (mul S.d Y)) v) := by
    unfold Norm.vector
    rw [sumFin_split]
    congr 1
    · apply sumFin_congr; intro i; congr 1
      dsimp only [w]; rw [matrixVector_apply, sumFin_split, matrixVector_add,
        matrixVector_mul, matrixVector_mul, matrixVector_apply, matrixVector_apply]
      congr 1
      · apply sumFin_congr; intro k
        unfold SymplecticBlock.toMatrix block2; rw [block_ll]
        dsimp only [u]; rw [Data.Vector.Basic.vectorOfFn_apply, Data.Fin.addCases_left]
      · apply sumFin_congr; intro k
        unfold SymplecticBlock.toMatrix block2; rw [block_lr, Rectangular.ofFn_apply]
        dsimp only [u]; rw [Data.Vector.Basic.vectorOfFn_apply, Data.Fin.addCases_right]
    · apply sumFin_congr; intro j; congr 1
      dsimp only [w]; rw [matrixVector_apply, sumFin_split, matrixVector_add,
        matrixVector_mul, matrixVector_mul, matrixVector_apply, matrixVector_apply]
      congr 1
      · apply sumFin_congr; intro k
        unfold SymplecticBlock.toMatrix block2; rw [block_rl, Rectangular.ofFn_apply]
        dsimp only [u]; rw [Data.Vector.Basic.vectorOfFn_apply, Data.Fin.addCases_left]
      · apply sumFin_congr; intro k
        unfold SymplecticBlock.toMatrix block2; rw [block_rr]
        dsimp only [u]; rw [Data.Vector.Basic.vectorOfFn_apply, Data.Fin.addCases_right]
  have hUNorm : Norm.vector u =
      Norm.vector (matrixVector X v) + Norm.vector (matrixVector Y v) := by
    unfold Norm.vector; rw [sumFin_split]
    congr 1
    · apply sumFin_congr; intro i; dsimp only [u]
      rw [Data.Vector.Basic.vectorOfFn_apply, Data.Fin.addCases_left]
    · apply sumFin_congr; intro j; dsimp only [u]
      rw [Data.Vector.Basic.vectorOfFn_apply, Data.Fin.addCases_right]
  have hRecover : matrixVector S.sympInvMatrix w = u := by
    dsimp only [w]
    rw [← matrixVector_mul, S.sympInvMatrix_mul, matrixVector_identity]
  have hULe : Norm.vector u ≤ denom * Norm.vector w := by
    rw [← hRecover]
    have hRowBound (r : Fin (n + n)) :
        normSq (matrixVector S.sympInvMatrix w r) ≤
          ((n + n : Nat) : Rational) ^ 2 *
            (sumFin fun c : Fin (n + n) => normSq (S.sympInvMatrix r c)) * Norm.vector w := by
      rw [matrixVector_apply]
      have hTermLe (c : Fin (n + n)) :
          normSq (S.sympInvMatrix r c * w c) ≤
            (sumFin fun k : Fin (n + n) => normSq (S.sympInvMatrix r k)) * Norm.vector w := by
        rw [Gaussian.Norm.Basic.normSq_mul]
        exact mul_le_mul_direct
          (weight_le_sum (fun k => normSq (S.sympInvMatrix r k))
            (fun k => Gaussian.Norm.Basic.normSq_nonneg _) c)
          (weight_le_sum (fun k => normSq (w k))
            (fun k => Gaussian.Norm.Basic.normSq_nonneg _) c)
          (Gaussian.Norm.Basic.normSq_nonneg _)
          (weight_sum_nonnegative _ (fun k => Gaussian.Norm.Basic.normSq_nonneg _))
      have hBound := Gaussian.Norm.Sum.Indexed.normSq_sumFin_le
        (fun c : Fin (n + n) => S.sympInvMatrix r c * w c)
        ((sumFin fun k : Fin (n + n) => normSq (S.sympInvMatrix r k)) * Norm.vector w) hTermLe
      rwa [← _root_.mul_assoc] at hBound
    have hAll : Norm.vector (matrixVector S.sympInvMatrix w) ≤
        ((n + n : Nat) : Rational) ^ 2 * frobInv * Norm.vector w := by
      unfold Norm.vector
      have hS := sumFin_le hRowBound
      have hEq : sumFin (fun r : Fin (n + n) =>
          ((n + n : Nat) : Rational) ^ 2 * (sumFin fun c => normSq (S.sympInvMatrix r c)) * Norm.vector w) =
          ((n + n : Nat) : Rational) ^ 2 * frobInv * Norm.vector w := by
        dsimp only [frobInv]
        rw [sumFin_mul_right, sumFin_mul_left]
      exact hS.trans_eq hEq
    have hAdd1 : ((n + n : Nat) : Rational) ^ 2 * frobInv ≤ denom := by
      dsimp only [denom]; unfold sympInvScale
      have h := add_le_add_direct (Basic.le_refl (((n + n : Nat) : Rational) ^ 2 * frobInv))
        (by decide : (0 : Rational) ≤ 1)
      rwa [add_zero] at h
    exact hAll.trans (mul_le_mul_of_nonneg_right_direct hAdd1 (Norm.vector_nonnegative w))
  rw [← hWParts]
  have hStep1 : g * Norm.vector v ≤ denom * Norm.vector w :=
    (gap v).trans (hUNorm.symm.trans_le hULe)
  have hDiv := mul_le_mul_of_nonneg_left_direct hStep1 (inv_pos_direct hDenomPos).le
  rw [← _root_.mul_assoc denom⁻¹, ← _root_.mul_assoc denom⁻¹,
    Rat.Fraction.Field.inv_mul_cancel _ hDenomPos.ne.symm, one_mul] at hDiv
  calc
    g / denom * Norm.vector v = denom⁻¹ * g * Norm.vector v := by
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; ring1
    _ ≤ Norm.vector w := hDiv

/-- Apply a constant symplectic matrix `S : SymplecticBlock n` to a `LagrangianPiece n`.
The transformed action gap is preserved via `S.sympInvMatrix` with an explicit positive lower bound. -/
@[expose] def applySymplectic {n : Nat} (S : SymplecticBlock n) (p : LagrangianPiece n) :
    LagrangianPiece n where
  start := p.start
  stop := p.stop
  ordered := p.ordered
  xEntries := addPolyMatrix (constMulPolyMatrix S.a p.xEntries) (constMulPolyMatrix S.b p.yEntries)
  yEntries := addPolyMatrix (constMulPolyMatrix S.c p.xEntries) (constMulPolyMatrix S.d p.yEntries)
  isotropic := fun t => by
    rw [eval_addPolyMatrix, eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix,
      eval_constMulPolyMatrix, eval_constMulPolyMatrix]
    exact isIsotropic_symplectic S (p.isotropic t)
  gap := p.gap / sympInvScale S
  gap_pos := by
    rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
    exact mul_pos_direct p.gap_pos (inv_pos_direct (sympInvScale_pos S))
  gap_lower := fun t ht v => by
    rw [eval_addPolyMatrix, eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix,
      eval_constMulPolyMatrix, eval_constMulPolyMatrix]
    exact transformGap S _ _ (p.gap_lower t ht) v

/-- Acting by the identity preserves the evaluated frame in both blocks. -/
theorem applySymplectic_id_eval {n : Nat} (p : LagrangianPiece n) (t : Rational) :
    (p.applySymplectic (SymplecticBlock.id n)).evalX t = p.evalX t ∧
      (p.applySymplectic (SymplecticBlock.id n)).evalY t = p.evalY t := by
  constructor
  · unfold evalX
    change Evaluation.evalMatrix _ (addPolyMatrix (constMulPolyMatrix identity p.xEntries)
      (constMulPolyMatrix (matrixOfFn fun _ _ => 0) p.yEntries)) = _
    rw [eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix, identity_mul, zero_matrix_mul,
      matrix_add_zero]
  · unfold evalY
    change Evaluation.evalMatrix _ (addPolyMatrix (constMulPolyMatrix (matrixOfFn fun _ _ => 0) p.xEntries)
      (constMulPolyMatrix identity p.yEntries)) = _
    rw [eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix, identity_mul, zero_matrix_mul,
      zero_matrix_add]

end LagrangianPiece

namespace LagrangianFrame

/-- Apply a symplectic transformation to both blocks of a single certified frame. -/
def applySymplectic {n : Nat} (S : SymplecticBlock n) (F : LagrangianFrame n) : LagrangianFrame n :=
  let I := F.plusImagInverse
  ofActionGap (SquareMatrix.add (mul S.a F.x) (mul S.b F.y)) (SquareMatrix.add (mul S.c F.x) (mul S.d F.y))
    (isIsotropic_symplectic S F.isotropic)
    (c := I.actionMajorant⁻¹ / LagrangianPiece.sympInvScale S)
    (by rw [Rat.Fraction.Field.div_eq_mul_inv_direct]; exact mul_pos_direct (inv_pos_direct I.actionMajorant_pos)
          (inv_pos_direct (LagrangianPiece.sympInvScale_pos S)))
    (LagrangianPiece.transformGap S F.x F.y (fun v =>
      (I.action_lower F.plusImagInverse_scalar v).trans_eq (norm_plusImag_eq_sum F.isotropic v)))

/-- The transformed horizontal and vertical blocks are the two rows of the block action. -/
theorem applySymplectic_blocks {n : Nat} (S : SymplecticBlock n) (F : LagrangianFrame n) :
    (F.applySymplectic S).x = SquareMatrix.add (mul S.a F.x) (mul S.b F.y) ∧
      (F.applySymplectic S).y = SquareMatrix.add (mul S.c F.x) (mul S.d F.y) := ⟨rfl, rfl⟩

/-- The horizontal frame maps to the first block column of a symplectic transformation. -/
theorem horizontal_apply_blocks {n : Nat} (S : SymplecticBlock n) :
    let F := (horizontal n).applySymplectic S
    F.x = S.a ∧ F.y = S.c := by
  have h := (horizontal n).applySymplectic_blocks S
  change _ = SquareMatrix.add (mul S.a identity) (mul S.b (matrixOfFn fun _ _ => 0)) ∧
    _ = SquareMatrix.add (mul S.c identity) (mul S.d (matrixOfFn fun _ _ => 0)) at h
  rw [mul_identity, mul_identity, matrix_mul_zero, matrix_mul_zero, matrix_add_zero, matrix_add_zero] at h
  exact h

/-- Pulling the horizontal axis back through a symplectic chart gives its two original inverse-column blocks. -/
theorem horizontal_inverse_blocks {n : Nat} (S : SymplecticBlock n) :
    let F := (horizontal n).applySymplectic S.inverse
    F.x = adjoint S.d ∧ F.y = SquareMatrix.Arithmetic.scale (-1 : Canonical) (adjoint S.c) := by
  have h := applySymplectic_blocks S.inverse (horizontal n)
  change (horizontal n |>.applySymplectic S.inverse).x =
    SquareMatrix.add (mul S.inverse.a identity) (mul S.inverse.b (matrixOfFn fun _ _ => 0)) ∧
    (horizontal n |>.applySymplectic S.inverse).y =
    SquareMatrix.add (mul S.inverse.c identity) (mul S.inverse.d (matrixOfFn fun _ _ => 0)) at h
  rw [mul_identity, mul_identity, matrix_mul_zero, matrix_mul_zero, matrix_add_zero, matrix_add_zero] at h
  exact h

/-- The upper shear adds CY to the original horizontal block and preserves the vertical block. -/
theorem upperShear_blocks {n : Nat} (F : LagrangianFrame n) (C : SquareMatrix Canonical n) (hC : IsHermitian C) :
    let frame := F.applySymplectic (SymplecticBlock.upperShear C hC)
    frame.x = SquareMatrix.add F.x (mul C F.y) ∧ frame.y = F.y := by
  intro frame
  have h := F.applySymplectic_blocks (SymplecticBlock.upperShear C hC)
  change frame.x = SquareMatrix.add (mul identity F.x) (mul C F.y) ∧
    frame.y = SquareMatrix.add (mul (matrixOfFn fun _ _ => 0) F.x) (mul identity F.y) at h
  rw [identity_mul, identity_mul, zero_matrix_mul, zero_matrix_add] at h
  exact h

end LagrangianFrame

set_option genInjectivity false in
/-- Nonempty continuous piecewise-polynomial Lagrangian path indexed by its nonempty piece list. -/
inductive LagrangianPath {n : Nat} : List (LagrangianPiece n) → Type where
  /-- Single certified polynomial Lagrangian piece. -/
  | single (piece : LagrangianPiece n) : LagrangianPath [piece]
  /-- Prepend a piece matching the next piece's left endpoint and frame values. -/
  | cons (piece next : LagrangianPiece n) {tail : List (LagrangianPiece n)}
      (bounds : piece.stop = next.start)
      (joinX : piece.evalX piece.stop = next.evalX next.start)
      (joinY : piece.evalY piece.stop = next.evalY next.start)
      (rest : LagrangianPath (next :: tail)) : LagrangianPath (piece :: next :: tail)

constructive_injectivity LagrangianPath

namespace LagrangianPath

/-- First piece of a nonempty `LagrangianPath`. -/
@[expose] def headPiece {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (_ : LagrangianPath (piece :: tail)) : LagrangianPiece n := piece

/-- Last piece of a nonempty `LagrangianPath`. -/
@[expose] def lastPiece {n : Nat} : {pieces : List (LagrangianPiece n)} →
    LagrangianPath pieces → LagrangianPiece n
  | _, .single p => p
  | _, .cons _ _ _ _ _ rest => rest.lastPiece

/-- Starting parameter of a nonempty `LagrangianPath`. -/
@[expose] def startParam {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (_ : LagrangianPath (piece :: tail)) : Rational := piece.start

/-- Ending parameter of a nonempty `LagrangianPath`. -/
@[expose] def stopParam {n : Nat} {pieces : List (LagrangianPiece n)} (path : LagrangianPath pieces) :
    Rational := path.lastPiece.stop

/-- Starting `X` matrix of a nonempty `LagrangianPath`. -/
@[expose] def startX {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (_ : LagrangianPath (piece :: tail)) : SquareMatrix Canonical n := piece.evalX piece.start

/-- Starting `Y` matrix of a nonempty `LagrangianPath`. -/
@[expose] def startY {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (_ : LagrangianPath (piece :: tail)) : SquareMatrix Canonical n := piece.evalY piece.start

/-- Ending `X` matrix of a nonempty `LagrangianPath`. -/
@[expose] def stopX {n : Nat} {pieces : List (LagrangianPiece n)} (path : LagrangianPath pieces) :
    SquareMatrix Canonical n := path.lastPiece.evalX path.lastPiece.stop

/-- Ending `Y` matrix of a nonempty `LagrangianPath`. -/
@[expose] def stopY {n : Nat} {pieces : List (LagrangianPiece n)} (path : LagrangianPath pieces) :
    SquareMatrix Canonical n := path.lastPiece.evalY path.lastPiece.stop

/-- Certified starting `LagrangianFrame n`. -/
@[expose] def startFrame {n : Nat} {piece : LagrangianPiece n} {tail : List (LagrangianPiece n)}
    (_ : LagrangianPath (piece :: tail)) : LagrangianFrame n :=
  piece.frameAt piece.start ⟨Basic.le_refl _, piece.ordered.le⟩

/-- Certified ending `LagrangianFrame n`. -/
@[expose] def stopFrame {n : Nat} {pieces : List (LagrangianPiece n)} (path : LagrangianPath pieces) :
    LagrangianFrame n :=
  path.lastPiece.frameAt path.lastPiece.stop ⟨path.lastPiece.ordered.le, Basic.le_refl _⟩

/-- Concatenation of two matching nonempty `LagrangianPath`s. -/
@[expose] def concat {n : Nat} : {p1 : LagrangianPiece n} → {t1 : List (LagrangianPiece n)} →
    {p2 : LagrangianPiece n} → {t2 : List (LagrangianPiece n)} →
    (first : LagrangianPath (p1 :: t1)) → (second : LagrangianPath (p2 :: t2)) →
    first.stopParam = second.startParam →
    first.stopX = second.startX →
    first.stopY = second.startY →
    LagrangianPath ((p1 :: t1) ++ (p2 :: t2))
  | _, _, _, _, .single p, second, hB, hX, hY => .cons p _ hB hX hY second
  | _, _, _, _, .cons p next hB hX hY rest, second, hB2, hX2, hY2 =>
      .cons p next hB hX hY (rest.concat second hB2 hX2 hY2)

/-- Last piece of `concat` equals `second.lastPiece`. -/
theorem concat_lastPiece {n : Nat} : {p1 : LagrangianPiece n} → {t1 : List (LagrangianPiece n)} →
    {p2 : LagrangianPiece n} → {t2 : List (LagrangianPiece n)} →
    (first : LagrangianPath (p1 :: t1)) → (second : LagrangianPath (p2 :: t2)) →
    (hB : first.stopParam = second.startParam) →
    (hX : first.stopX = second.startX) → (hY : first.stopY = second.startY) →
    (first.concat second hB hX hY).lastPiece = second.lastPiece
  | _, _, _, _, .single _, _, _, _, _ => rfl
  | _, _, _, _, .cons _ _ _ _ _ rest, second, hB2, hX2, hY2 =>
      rest.concat_lastPiece second hB2 hX2 hY2

/-- Apply a constant symplectic transformation `S : SymplecticBlock n` to an entire `LagrangianPath`. -/
@[expose] def applySymplectic {n : Nat} (S : SymplecticBlock n) :
    {pieces : List (LagrangianPiece n)} → LagrangianPath pieces →
    LagrangianPath (pieces.map (LagrangianPiece.applySymplectic S))
  | _, .single p => .single (p.applySymplectic S)
  | _, .cons p next hB hX hY rest =>
      .cons (p.applySymplectic S) (next.applySymplectic S) hB
        (by
          change Evaluation.evalMatrix ⟨p.stop, 0⟩
            (addPolyMatrix (constMulPolyMatrix S.a p.xEntries) (constMulPolyMatrix S.b p.yEntries)) =
            Evaluation.evalMatrix ⟨next.start, 0⟩
              (addPolyMatrix (constMulPolyMatrix S.a next.xEntries) (constMulPolyMatrix S.b next.yEntries))
          rw [eval_addPolyMatrix, eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix,
            eval_constMulPolyMatrix, eval_constMulPolyMatrix]
          change SquareMatrix.add (mul S.a (p.evalX p.stop)) (mul S.b (p.evalY p.stop)) =
            SquareMatrix.add (mul S.a (next.evalX next.start)) (mul S.b (next.evalY next.start))
          rw [hX, hY])
        (by
          change Evaluation.evalMatrix ⟨p.stop, 0⟩
            (addPolyMatrix (constMulPolyMatrix S.c p.xEntries) (constMulPolyMatrix S.d p.yEntries)) =
            Evaluation.evalMatrix ⟨next.start, 0⟩
              (addPolyMatrix (constMulPolyMatrix S.c next.xEntries) (constMulPolyMatrix S.d next.yEntries))
          rw [eval_addPolyMatrix, eval_addPolyMatrix, eval_constMulPolyMatrix, eval_constMulPolyMatrix,
            eval_constMulPolyMatrix, eval_constMulPolyMatrix]
          change SquareMatrix.add (mul S.c (p.evalX p.stop)) (mul S.d (p.evalY p.stop)) =
            SquareMatrix.add (mul S.c (next.evalX next.start)) (mul S.d (next.evalY next.start))
          rw [hX, hY])
        (rest.applySymplectic S)

/-- Last piece of `applySymplectic S path` equals `path.lastPiece.applySymplectic S`. -/
theorem applySymplectic_lastPiece {n : Nat} (S : SymplecticBlock n) :
    {pieces : List (LagrangianPiece n)} → (path : LagrangianPath pieces) →
    (path.applySymplectic S).lastPiece = path.lastPiece.applySymplectic S
  | _, .single _ => rfl
  | _, .cons _ _ _ _ _ rest => rest.applySymplectic_lastPiece S

set_option genInjectivity false in
/-- Synchronization witness certifying two `LagrangianPath`s share the same parameter mesh. -/
inductive SameMesh {m n : Nat} : {ps1 : List (LagrangianPiece m)} → {ps2 : List (LagrangianPiece n)} →
    LagrangianPath ps1 → LagrangianPath ps2 → Type where
  /-- Single pieces with matching endpoints. -/
  | single {p1 : LagrangianPiece m} {p2 : LagrangianPiece n}
      (hStart : p1.start = p2.start) (hStop : p1.stop = p2.stop) :
      SameMesh (.single p1) (.single p2)
  /-- Matching leading pieces and synchronized tails. -/
  | cons {p1 n1 : LagrangianPiece m} {t1 : List (LagrangianPiece m)} {b1 x1 y1}
      {r1 : LagrangianPath (n1 :: t1)}
      {p2 n2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)} {b2 x2 y2}
      {r2 : LagrangianPath (n2 :: t2)}
      (hStart : p1.start = p2.start) (hStop : p1.stop = p2.stop)
      (tail : SameMesh r1 r2) :
      SameMesh (.cons p1 n1 b1 x1 y1 r1) (.cons p2 n2 b2 x2 y2 r2)

constructive_injectivity SameMesh

/-- Leading piece of a synchronized direct sum. -/
@[expose] def directSumHead {m n : Nat} {ps1 : List (LagrangianPiece m)}
    {ps2 : List (LagrangianPiece n)} {path1 : LagrangianPath ps1} {path2 : LagrangianPath ps2} :
    SameMesh path1 path2 → LagrangianPiece (m + n)
  | .single (p1 := p1) (p2 := p2) hStart hStop => p1.directSum p2 hStart hStop
  | .cons (p1 := p1) (p2 := p2) hStart hStop _ => p1.directSum p2 hStart hStop

/-- Trailing pieces of a synchronized direct sum. -/
@[expose] def directSumTail {m n : Nat} {ps1 : List (LagrangianPiece m)}
    {ps2 : List (LagrangianPiece n)} {path1 : LagrangianPath ps1} {path2 : LagrangianPath ps2} :
    SameMesh path1 path2 → List (LagrangianPiece (m + n))
  | .single _ _ => []
  | .cons _ _ tail => directSumHead tail :: directSumTail tail

/-- Block direct sum of two synchronized `LagrangianPath`s. -/
@[expose] def directSum {m n : Nat} {ps1 : List (LagrangianPiece m)}
    {ps2 : List (LagrangianPiece n)} {path1 : LagrangianPath ps1} {path2 : LagrangianPath ps2} :
    (mesh : SameMesh path1 path2) → LagrangianPath (directSumHead mesh :: directSumTail mesh)
  | .single (p1 := p1) (p2 := p2) hStart hStop =>
      .single (p1.directSum p2 hStart hStop)
  | .cons (p1 := p1) (n1 := n1) (b1 := b1) (x1 := x1) (y1 := y1)
      (p2 := p2) (n2 := n2) (b2 := b2) (x2 := x2) (y2 := y2) hStart hStop tail =>
      .cons (p1.directSum p2 hStart hStop) (directSumHead tail)
        (by cases tail <;> exact b1)
        (by
          cases tail with
          | single hS2 hE2 =>
              change Evaluation.evalMatrix ⟨p1.stop, 0⟩ (directSumPolyMatrix p1.xEntries p2.xEntries) =
                Evaluation.evalMatrix ⟨n1.start, 0⟩ (directSumPolyMatrix n1.xEntries n2.xEntries)
              rw [eval_directSumPolyMatrix, eval_directSumPolyMatrix]
              change block (p1.evalX p1.stop) _ _ (p2.evalX p1.stop) =
                block (n1.evalX n1.start) _ _ (n2.evalX n1.start)
              rw [x1, hStop, x2, hS2]
          | cons hS2 hE2 _ =>
              change Evaluation.evalMatrix ⟨p1.stop, 0⟩ (directSumPolyMatrix p1.xEntries p2.xEntries) =
                Evaluation.evalMatrix ⟨n1.start, 0⟩ (directSumPolyMatrix n1.xEntries n2.xEntries)
              rw [eval_directSumPolyMatrix, eval_directSumPolyMatrix]
              change block (p1.evalX p1.stop) _ _ (p2.evalX p1.stop) =
                block (n1.evalX n1.start) _ _ (n2.evalX n1.start)
              rw [x1, hStop, x2, hS2])
        (by
          cases tail with
          | single hS2 hE2 =>
              change Evaluation.evalMatrix ⟨p1.stop, 0⟩ (directSumPolyMatrix p1.yEntries p2.yEntries) =
                Evaluation.evalMatrix ⟨n1.start, 0⟩ (directSumPolyMatrix n1.yEntries n2.yEntries)
              rw [eval_directSumPolyMatrix, eval_directSumPolyMatrix]
              change block (p1.evalY p1.stop) _ _ (p2.evalY p1.stop) =
                block (n1.evalY n1.start) _ _ (n2.evalY n1.start)
              rw [y1, hStop, y2, hS2]
          | cons hS2 hE2 _ =>
              change Evaluation.evalMatrix ⟨p1.stop, 0⟩ (directSumPolyMatrix p1.yEntries p2.yEntries) =
                Evaluation.evalMatrix ⟨n1.start, 0⟩ (directSumPolyMatrix n1.yEntries n2.yEntries)
              rw [eval_directSumPolyMatrix, eval_directSumPolyMatrix]
              change block (p1.evalY p1.stop) _ _ (p2.evalY p1.stop) =
                block (n1.evalY n1.start) _ _ (n2.evalY n1.start)
              rw [y1, hStop, y2, hS2])
        (directSum tail)

end LagrangianPath

end Purelib.LinearAlgebra.Symplectic

namespace Purelib.LinearAlgebra.SpectralFlow.Maslov

open Purelib.LinearAlgebra.Symplectic

/-- Last piece of `LagrangianPath.directSum mesh` is the direct sum of the two last pieces. -/
theorem directSum_lastPiece {m n : Nat}
    {p1 : LagrangianPiece m} {t1 : List (LagrangianPiece m)}
    {p2 : LagrangianPiece n} {t2 : List (LagrangianPiece n)}
    {path1 : LagrangianPath (p1 :: t1)} {path2 : LagrangianPath (p2 :: t2)} :
    (mesh : LagrangianPath.SameMesh path1 path2) →
    (LagrangianPath.directSum mesh).lastPiece.stop = path1.lastPiece.stop ∧
    path1.lastPiece.stop = path2.lastPiece.stop ∧
    (LagrangianPath.directSum mesh).lastPiece.xEntries =
      directSumPolyMatrix path1.lastPiece.xEntries path2.lastPiece.xEntries ∧
    (LagrangianPath.directSum mesh).lastPiece.yEntries =
      directSumPolyMatrix path1.lastPiece.yEntries path2.lastPiece.yEntries
  | .single _ hStop => ⟨rfl, hStop, rfl, rfl⟩
  | .cons _ _ tail => directSum_lastPiece tail

end Purelib.LinearAlgebra.SpectralFlow.Maslov
