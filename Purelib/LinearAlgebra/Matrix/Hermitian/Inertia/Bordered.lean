module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Signature
public import Purelib.LinearAlgebra.Matrix.Blocks
import Purelib.LinearAlgebra.Matrix.NormalForm.GeneralizedInverse
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Stability
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.Rectangular.Arithmetic
import Purelib.LinearAlgebra.Matrix.Rectangular.Blocks
import Purelib.LinearAlgebra.Matrix.Rectangular.Identity
import Purelib.Algebra.Ring.Multiplication
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Signatures of Hermitian block forms bordered by a finite rectangular constraint. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Data.Gaussian.Basic (Canonical conj conj_add conj_conj)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_split sumFin_add sumFin_neg sumFin_zero)
open Vector.Dot (dot)

private abbrev inner {n : Nat} (x y : Vec Canonical n) := dot (conjugateVector x) y

private theorem inner_move {m n : Nat} (T : Rectangular Canonical m n) (x : Vec Canonical n) (y : Vec Canonical m) :
    inner (T.apply x) y = inner x (T.adjoint.apply y) := Rectangular.inner_apply T x y

private abbrev plus {n : Nat} (x y : Vec Canonical n) := vectorOfFn fun i => x i + y i

private theorem plus_at {n : Nat} (x y : Vec Canonical n) (i : Fin n) : plus x y i = x i + y i :=
  vectorOfFn_apply _ _

private theorem action_plus {m n : Nat} (A : Rectangular Canonical m n) (x y : Vec Canonical n) :
    A.apply (plus x y) = plus (A.apply x) (A.apply y) := Rectangular.apply_add A x y

private theorem inner_add_right {n : Nat} (x y z : Vec Canonical n) :
    inner x (plus y z) = inner x y + inner x z := by
  unfold inner dot
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  rw [plus, vectorOfFn_apply, mul_add]

private theorem inner_add_left {n : Nat} (x y z : Vec Canonical n) :
    inner (plus x y) z = inner x z + inner y z := by
  unfold inner dot
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  rw [conjugateVector_apply, plus, vectorOfFn_apply, conj_add, add_mul,
    conjugateVector_apply, conjugateVector_apply]

private abbrev zeroMap {m n : Nat} : Rectangular Canonical m n := Rectangular.ofFn fun _ _ => 0

private theorem inner_zero_action {m n : Nat} (x : Vec Canonical m) (y : Vec Canonical n) :
    inner x (zeroMap.apply y) = 0 := by
  unfold inner dot
  exact (sumFin_congr (right := fun _ => 0) (fun i => by rw [Rectangular.zeros_apply, mul_zero])).trans sumFin_zero

private theorem block_stack {m n : Nat} (A : SquareMatrix Canonical m) (B : Rectangular Canonical m n)
    (C : Rectangular Canonical n m) (D : SquareMatrix Canonical n) :
    Blocks.block A B C D = Rectangular.vstack (Rectangular.hstack A B) (Rectangular.hstack C D) := by
  apply Rectangular.ext
  intro i j
  rcases Data.Fin.addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases Data.Fin.addCases_split j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [Blocks.block_ll, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_left, Rectangular.hstack_left]
  · rw [Blocks.block_lr, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_left, Rectangular.hstack_right]
  · rw [Blocks.block_rl, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_right, Rectangular.hstack_left]
  · rw [Blocks.block_rr, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_right, Rectangular.hstack_right]

private abbrev leftPart {m n : Nat} (v : Vec Canonical (m + n)) : Vec Canonical m :=
  vectorOfFn fun i => v (Fin.castAdd n i)

private abbrev rightPart {m n : Nat} (v : Vec Canonical (m + n)) : Vec Canonical n :=
  vectorOfFn fun i => v (Fin.natAdd m i)

private theorem block_read {m n : Nat} (A : SquareMatrix Canonical m) (B : Rectangular Canonical m n)
    (C : Rectangular Canonical n m) (D : SquareMatrix Canonical n) (v : Vec Canonical (m + n)) :
    quadraticForm (Blocks.block A B C D) v =
      inner (leftPart v) (Rectangular.apply A (leftPart v)) +
      inner (leftPart v) (Rectangular.apply B (rightPart v)) +
      (inner (rightPart v) (Rectangular.apply C (leftPart v)) +
        inner (rightPart v) (Rectangular.apply D (rightPart v))) := by
  rw [quadraticForm, matrixVector_eq_rectangular, block_stack, ← inner_add_right, ← inner_add_right]
  unfold inner dot
  rw [sumFin_split]
  congr 1
  · apply sumFin_congr
    intro i
    rw [conjugateVector_apply, conjugateVector_apply, leftPart, vectorOfFn_apply,
      Rectangular.vstack_apply_left, Rectangular.hstack_apply, plus, vectorOfFn_apply]
  · apply sumFin_congr
    intro i
    rw [conjugateVector_apply, conjugateVector_apply, rightPart, vectorOfFn_apply,
      Rectangular.vstack_apply_right, Rectangular.hstack_apply, plus, vectorOfFn_apply]

/-- Border a Hermitian form by a rectangular constraint and its adjoint, with zero multiplier block. -/
@[expose] def bordered {m n : Nat} (A : SquareMatrix Canonical m) (C : Rectangular Canonical n m) :
    SquareMatrix Canonical (m + n) := Blocks.block A (Rectangular.adjoint C) C (Rectangular.ofFn fun _ _ => 0)

/-- Pairing a constraint with its adjoint gives a Hermitian bordered matrix. -/
theorem bordered_hermitian {m n : Nat} {A : SquareMatrix Canonical m} (hA : IsHermitian A)
    (C : Rectangular Canonical n m) : IsHermitian (bordered A C) := by
  intro i j
  rcases Data.Fin.addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases Data.Fin.addCases_split j with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> unfold bordered
  · rw [Blocks.block_ll, Blocks.block_ll]; exact hA i j
  · rw [Blocks.block_lr, Blocks.block_rl, Rectangular.adjoint_at]
  · rw [Blocks.block_rl, Blocks.block_lr, Rectangular.adjoint_at, conj_conj]
  · rw [Blocks.block_rr, Blocks.block_rr, Rectangular.ofFn_apply, Rectangular.ofFn_apply,
      Purelib.Data.Gaussian.Basic.conj_zero]

private theorem bordered_read {m n : Nat} (A : SquareMatrix Canonical m) (C : Rectangular Canonical n m)
    (v : Vec Canonical (m + n)) : quadraticForm (bordered A C) v =
      inner (leftPart v) (Rectangular.apply A (leftPart v)) + inner (Rectangular.apply C (leftPart v)) (rightPart v) +
      inner (rightPart v) (Rectangular.apply C (leftPart v)) := by
  rw [bordered, block_read, inner_zero_action, add_zero, inner_move C]

private theorem blockDiagonal_hermitian {m n : Nat} {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B) : IsHermitian (Blocks.block A zeroMap zeroMap B) := by
  apply (isHermitian_iff_adjoint _).2
  rw [adjoint_blockDiagonal, (isHermitian_iff_adjoint _).1 hA, (isHermitian_iff_adjoint _).1 hB]

/-- Signatures add under the direct sum of finite Hermitian forms, including degenerate summands. -/
theorem signature_blockDiagonal {m n : Nat} {A : SquareMatrix Canonical m} {B : SquareMatrix Canonical n}
    (hA : IsHermitian A) (hB : IsHermitian B)
    (h : IsHermitian (Blocks.block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0) B)) :
    signature _ h = signature A hA + signature B hB := by
  rw [signature_eq_counts h (Diagonalization.build _ h), signature_eq_counts hA (Diagonalization.build A hA),
    signature_eq_counts hB (Diagonalization.build B hB)]
  rw [Diagonalization.signCounts_blockDiagonal hA hB (Diagonalization.build A hA) (Diagonalization.build B hB)]
  dsimp only [SignCounts.add]
  omega0

private abbrev opposite {n : Nat} (x : Vec Canonical n) := vectorOfFn fun i => -x i

private theorem opposite_at {n : Nat} (x : Vec Canonical n) (i : Fin n) : opposite x i = -x i :=
  vectorOfFn_apply _ _

private theorem inner_neg_right {n : Nat} (x y : Vec Canonical n) : inner x (opposite y) = -inner x y := by
  unfold inner dot
  rw [← sumFin_neg]
  apply sumFin_congr
  intro i
  rw [opposite, vectorOfFn_apply, mul_neg]

private theorem inner_neg_left {n : Nat} (x y : Vec Canonical n) : inner (opposite x) y = -inner x y := by
  unfold inner dot
  rw [← sumFin_neg]
  apply sumFin_congr
  intro i
  have negConj (z : Canonical) : conj (-z) = -conj z := by
    apply Purelib.Data.Gaussian.Basic.ext <;> rfl
  rw [conjugateVector_apply, opposite, vectorOfFn_apply, negConj, conjugateVector_apply,
    Purelib.Algebra.Ring.Multiplication.neg_mul]

private theorem exchange_reading {m n : Nat} {A : SquareMatrix Canonical m} (hA : IsHermitian A)
    (G : Rectangular Canonical m n) (k l : Vec Canonical m) (z y : Vec Canonical n) :
    let u := G.apply z
    let x := plus k u
    let x' := plus l u
    let y' := opposite (plus y ((Rectangular.adjoint G).apply (Rectangular.apply A (plus x l))))
    inner x (Rectangular.apply A x) + inner z y + inner y z - inner l (Rectangular.apply A l) =
      -(inner x' (Rectangular.apply A x') + inner z y' + inner y' z - inner k (Rectangular.apply A k)) := by
  intro u x x' y'
  have shiftLeft : inner ((Rectangular.adjoint G).apply (Rectangular.apply A (plus x l))) z =
      inner (plus x l) (Rectangular.apply A u) := by
    rw [inner_move (Rectangular.adjoint G), Rectangular.adjoint_adjoint, inner_move A, Rectangular.adjoint_square,
      (isHermitian_iff_adjoint _).1 hA]
  have shiftRight : inner z ((Rectangular.adjoint G).apply (Rectangular.apply A (plus x l))) =
      inner u (Rectangular.apply A (plus x l)) := (Rectangular.inner_apply G z _).symm
  dsimp only [y']
  rw [inner_neg_left, inner_neg_right, inner_add_left y _ z, inner_add_right z y, shiftLeft, shiftRight]
  dsimp only [x, x']
  simp only [action_plus, inner_add_left, inner_add_right]
  ring1

private abbrev leftMap (m n : Nat) : Rectangular Canonical m (m + n) := Rectangular.reindex (Fin.castAdd n)
private abbrev rightMap (m n : Nat) : Rectangular Canonical n (m + n) := Rectangular.reindex (Fin.natAdd m)

private theorem leftMap_apply {m n : Nat} (v : Vec Canonical (m + n)) : (leftMap m n).apply v = leftPart v := by
  apply vector_ext; intro i; rw [Rectangular.reindex_apply, leftPart, vectorOfFn_apply]

private theorem rightMap_apply {m n : Nat} (v : Vec Canonical (m + n)) : (rightMap m n).apply v = rightPart v := by
  apply vector_ext; intro i; rw [Rectangular.reindex_apply, rightPart, vectorOfFn_apply]

private theorem leftPart_stack {m n p : Nat} (T : Rectangular Canonical m p) (U : Rectangular Canonical n p)
    (v : Vec Canonical p) : leftPart ((Rectangular.vstack T U).apply v) = T.apply v := by
  apply vector_ext; intro i; rw [leftPart, vectorOfFn_apply, Rectangular.vstack_apply_left]

private theorem rightPart_stack {m n p : Nat} (T : Rectangular Canonical m p) (U : Rectangular Canonical n p)
    (v : Vec Canonical p) : rightPart ((Rectangular.vstack T U).apply v) = U.apply v := by
  apply vector_ext; intro i; rw [rightPart, vectorOfFn_apply, Rectangular.vstack_apply_right]

private abbrev augmented {m n f : Nat} (A : SquareMatrix Canonical m)
    (C : Rectangular Canonical n m) (K : Rectangular Canonical m f) :=
  Blocks.block (bordered A C) zeroMap zeroMap (Arithmetic.scale (⟨-1, 0⟩ : Canonical) (pullback A K))

private theorem augmented_read {m n f : Nat} (A : SquareMatrix Canonical m)
    (C : Rectangular Canonical n m) (K : Rectangular Canonical m f) (v : Vec Canonical ((m + n) + f)) :
    let x := leftPart (leftPart v)
    let y := rightPart (leftPart v)
    let l := K.apply (rightPart v)
    quadraticForm (augmented A C K) v =
      inner x (Rectangular.apply A x) + inner (Rectangular.apply C x) y +
      inner y (Rectangular.apply C x) - inner l (Rectangular.apply A l) := by
  intro x y l
  have read {s : Nat} (B : SquareMatrix Canonical s) (w : Vec Canonical s) :
      inner w (Rectangular.apply B w) = quadraticForm B w := by rw [quadraticForm, matrixVector_eq_rectangular]
  rw [augmented, block_read, inner_zero_action, inner_zero_action, add_zero, zero_add, read, read,
    bordered_read, quadraticForm_scale, quadraticForm_pullback, ← read]
  have negOne : (⟨-1, 0⟩ : Canonical) = -1 := by decide +kernel
  rw [negOne, Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul]
  rfl

/-- The signature of a Hermitian matrix bordered by a constraint is the signature on its kernel.

The retained normal form splits the original variables into their kernel and lifted image parts.
Exchanging the kernel component with a second independent copy reverses the augmented quadratic
form, even when the original matrix or the constraint is rank deficient. -/
theorem signature_bordered {m n : Nat} {A : SquareMatrix Canonical m} (hA : IsHermitian A)
    {C : Rectangular Canonical n m} (c : NormalForm C) :
    signature (bordered A C) (bordered_hermitian hA C) = kernelSignature c A hA := by
  let K := c.kernelBasis
  let G := c.generalizedInverse
  let f := m - c.rank
  let X := Rectangular.mul (leftMap m n) (leftMap (m + n) f)
  let Y := Rectangular.mul (rightMap m n) (leftMap (m + n) f)
  let L := Rectangular.mul K (rightMap (m + n) f)
  let U := Rectangular.mul G (Rectangular.mul C X)
  let changeX := Rectangular.add L U
  let changeY := Rectangular.neg (Rectangular.add Y
    (Rectangular.mul (Rectangular.adjoint G) (Rectangular.mul A (Rectangular.add X L))))
  let changeF := Rectangular.mul c.kernelCoordinateMatrix X
  let change := Rectangular.vstack (Rectangular.vstack changeX changeY) changeF
  have reverse (v : Vec Canonical ((m + n) + f)) :
      quadraticForm (augmented A C K) v = -quadraticForm (augmented A C K) (change.apply v) := by
    let x := X.apply v
    let y := Y.apply v
    let l := L.apply v
    let z := Rectangular.apply C x
    let k := K.apply (c.kernelCoordinateMatrix.apply x)
    let u := G.apply z
    have reconstruct : plus k u = x := by
      apply vector_ext; intro i; rw [plus, vectorOfFn_apply]; exact c.kernel_add_generalizedInverse x i
    have inKernel : Rectangular.apply C l = vectorOfFn (fun _ => 0) := by
      dsimp only [l, L]; rw [Rectangular.apply_mul]; exact c.kernelBasis_kernel _
    have same : Rectangular.apply C (plus l u) = z := by
      rw [Rectangular.apply_add, inKernel, c.generalizedInverse_image]
      apply vector_ext; intro i; rw [vectorOfFn_apply, vectorOfFn_apply, zero_add]
    have original := exchange_reading hA G k l z y
    dsimp only at original
    rw [reconstruct] at original
    have xRead : x = leftPart (leftPart v) := by
      dsimp only [x, X]
      rw [Rectangular.apply_mul, leftMap_apply, leftMap_apply]
    have yRead : y = rightPart (leftPart v) := by
      dsimp only [y, Y]
      rw [Rectangular.apply_mul, leftMap_apply, rightMap_apply]
    have lRead : l = K.apply (rightPart v) := by
      dsimp only [l, L]
      rw [Rectangular.apply_mul, rightMap_apply]
    have afterX : changeX.apply v = plus l u := by
      dsimp only [changeX, U]
      rw [Rectangular.add_apply, Rectangular.apply_mul G, Rectangular.apply_mul C]
    have afterY : changeY.apply v =
        opposite (plus y ((Rectangular.adjoint G).apply (Rectangular.apply A (plus x l)))) := by
      dsimp only [changeY]
      rw [Rectangular.neg_apply, Rectangular.add_apply, Rectangular.apply_mul (Rectangular.adjoint G),
        Rectangular.apply_mul A, Rectangular.add_apply]
    have afterF : K.apply (changeF.apply v) = k := by
      dsimp only [changeF]
      rw [Rectangular.apply_mul]
    rw [augmented_read, augmented_read]
    simp only [change, leftPart_stack, rightPart_stack, afterX, afterY, afterF, same, ← lRead]
    rw [← xRead, ← yRead]
    exact original
  let hBorder := bordered_hermitian hA C
  let hKernel := pullback_hermitian hA K
  let hNeg := isHermitian_scale_real hKernel (-1)
  let hAug := blockDiagonal_hermitian hBorder hNeg
  have zero := signature_neg_of_mutual_pullback hAug hAug change change reverse reverse
  rw [signature_blockDiagonal hBorder hNeg hAug, signature_neg hKernel hNeg] at zero
  change signature (bordered A C) hBorder = signature (pullback A K) hKernel
  omega0

private theorem action_sum {m n : Nat} (A B : Rectangular Canonical m n) (v : Vec Canonical n) :
    (Rectangular.add A B).apply v = plus (A.apply v) (B.apply v) := Rectangular.add_apply A B v

private theorem action_neg {m n : Nat} (A : Rectangular Canonical m n) (v : Vec Canonical n) :
    (Rectangular.neg A).apply v = opposite (A.apply v) := Rectangular.neg_apply A v

/-- The signature on the orthogonal complement of the image of a displayed map.

Subtracting the signature on its image remains valid when that image has a radical.
The kernel of the explicit system D* H is precisely the orthogonal complement. -/
theorem signature_orthogonalComplement {m n : Nat} {H : SquareMatrix Canonical m} (hH : IsHermitian H)
    (D : Rectangular Canonical m n) (normal : NormalForm (Rectangular.mul (Rectangular.adjoint D) H)) :
    kernelSignature normal H hH =
      signature H hH - signature (pullback H D) (pullback_hermitian hH D) := by
  let C := Rectangular.mul (Rectangular.adjoint D) H
  let hB := bordered_hermitian hH C
  let hD := pullback_hermitian hH D
  let hNeg := isHermitian_scale_real hD (-1)
  let hDiag := blockDiagonal_hermitian hH hNeg
  let X := leftMap m n
  let Y := rightMap m n
  let W := Rectangular.mul D Y
  let T := Rectangular.vstack (Rectangular.add X W) Y
  let U := Rectangular.vstack (Rectangular.add X (Rectangular.neg W)) Y
  have diagonalRead (v : Vec Canonical (m + n)) :
      quadraticForm (Blocks.block H zeroMap zeroMap (Arithmetic.scale (⟨-1, 0⟩ : Canonical) (pullback H D))) v =
        inner (leftPart v) (Rectangular.apply H (leftPart v)) -
        inner (D.apply (rightPart v)) (Rectangular.apply H (D.apply (rightPart v))) := by
    have read {s : Nat} (B : SquareMatrix Canonical s) (w : Vec Canonical s) :
        inner w (Rectangular.apply B w) = quadraticForm B w := by rw [quadraticForm, matrixVector_eq_rectangular]
    rw [block_read, inner_zero_action, inner_zero_action, add_zero, zero_add, read _ (rightPart v),
      quadraticForm_scale, quadraticForm_pullback, ← read]
    have negOne : (⟨-1, 0⟩ : Canonical) = -1 := by decide +kernel
    rw [negOne, Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul]
    rfl
  have forward (v : Vec Canonical (m + n)) :
      quadraticForm (bordered H C) v = quadraticForm
        (Blocks.block H zeroMap zeroMap (Arithmetic.scale (⟨-1, 0⟩ : Canonical) (pullback H D))) (T.apply v) := by
    dsimp only [T, W, X, Y, C]
    rw [bordered_read, diagonalRead, leftPart_stack, rightPart_stack, action_sum, Rectangular.apply_mul,
      leftMap_apply, rightMap_apply, Rectangular.apply_mul]
    have a := inner_move (Rectangular.adjoint D) (Rectangular.apply H (leftPart v)) (rightPart v)
    rw [Rectangular.adjoint_adjoint] at a
    have b := inner_move H (leftPart v) (D.apply (rightPart v))
    rw [Rectangular.adjoint_square, (isHermitian_iff_adjoint _).1 hH] at b
    have d := inner_move D (rightPart v) (Rectangular.apply H (leftPart v))
    rw [a, b, ← d]
    simp only [rightMap_apply, action_plus, inner_add_left, inner_add_right]
    ring1
  have inverse (v : Vec Canonical (m + n)) : T.apply (U.apply v) = v := by
    apply vector_ext
    intro i
    rcases Data.Fin.addCases_split i with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · dsimp only [T, U, W, X, Y]
      rw [Rectangular.vstack_apply_left, action_sum, Rectangular.apply_mul, leftMap_apply, rightMap_apply,
        leftPart_stack, rightPart_stack, action_sum, action_neg, Rectangular.apply_mul,
        leftMap_apply, rightMap_apply]
      rw [plus_at, plus_at, opposite_at, show leftPart v i = v (Fin.castAdd n i) from vectorOfFn_apply _ _]
      ring1
    · dsimp only [T, U, Y]
      rw [Rectangular.vstack_apply_right, rightMap_apply, rightPart_stack, rightMap_apply,
        rightPart, vectorOfFn_apply]
  have eq := signature_eq_of_mutual_pullback hB hDiag T U forward (fun w => by rw [forward, inverse])
  rw [← signature_bordered hH normal, eq, signature_blockDiagonal hH hNeg hDiag, signature_neg hD hNeg]
  rfl

/-- The difference of two Hermitian forms, read on their common coordinate space. -/
@[expose] def difference {n : Nat} (A B : SquareMatrix Canonical n) : SquareMatrix Canonical n :=
  SquareMatrix.add A (Arithmetic.scale (⟨-1, 0⟩ : Canonical) B)

/-- Subtracting two Hermitian forms preserves Hermitian symmetry. -/
theorem difference_hermitian {n : Nat} {A B : SquareMatrix Canonical n} (hA : IsHermitian A) (hB : IsHermitian B) :
    IsHermitian (difference A B) := add hA (isHermitian_scale_real hB (-1))

private theorem minus_one_times (z : Canonical) : (⟨-1, 0⟩ : Canonical) * z = -z := by
  rw [show (⟨-1, 0⟩ : Canonical) = -1 by decide +kernel, Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul]

/-- The entry at the original indices is the difference of the two entries. -/
theorem difference_at {n : Nat} (A B : SquareMatrix Canonical n) (i j : Fin n) :
    difference A B i j = A i j - B i j := by
  rw [difference, SquareMatrix.add_apply, Arithmetic.scale_apply, minus_one_times]; rfl

/-- The action of a form difference subtracts the two original actions coordinate by coordinate. -/
theorem difference_action {n : Nat} (A B : SquareMatrix Canonical n) (v : Vec Canonical n) :
    Rectangular.apply (difference A B) v =
      vectorOfFn (fun i => Rectangular.apply A v i - Rectangular.apply B v i) := by
  have eq : difference A B = Rectangular.add A (Rectangular.neg B) := by
    apply Rectangular.ext
    intro i j
    rw [difference_at, Rectangular.add, Rectangular.ofFn_apply, Rectangular.neg, Rectangular.ofFn_apply]
    rfl
  rw [eq, Rectangular.add_apply, Rectangular.neg_apply]
  apply vector_ext; intro i; rw [plus_at, opposite_at, vectorOfFn_apply]; rfl

/-- The quadratic reading of a difference is the difference of the original readings. -/
theorem quadraticForm_difference {n : Nat} (A B : SquareMatrix Canonical n) (v : Vec Canonical n) :
    quadraticForm (difference A B) v = quadraticForm A v - quadraticForm B v := by
  rw [difference, quadraticForm_add_mat, quadraticForm_scale, minus_one_times]; rfl

/-- Differences from a common third form subtract to the original pairwise difference. -/
theorem difference_cancel_right {n : Nat} (A B C : SquareMatrix Canonical n) :
    difference (difference A C) (difference B C) = difference A B := by
  apply Rectangular.ext
  intro i j
  simp only [difference_at]
  ring1

namespace DiagonalRestriction

/-- The two forms on independent coordinates with opposite signs. -/
@[expose] def form {n : Nat} (A B : SquareMatrix Canonical n) : SquareMatrix Canonical (n + n) :=
  Blocks.block A (Rectangular.ofFn fun _ _ => 0) (Rectangular.ofFn fun _ _ => 0)
    (Arithmetic.scale (⟨-1, 0⟩ : Canonical) B)

/-- The signed direct sum of Hermitian forms is Hermitian. -/
theorem hermitian {n : Nat} {A B : SquareMatrix Canonical n} (hA : IsHermitian A) (hB : IsHermitian B) :
    IsHermitian (form A B) := blockDiagonal_hermitian hA (isHermitian_scale_real hB (-1))

private abbrev diagonal (n : Nat) : Rectangular Canonical (n + n) n :=
  Rectangular.vstack (Multiplication.scaleIdentity 1) (Multiplication.scaleIdentity 1)

/-- Orthogonality to the diagonal in the signed direct sum imposes equality of the two matrix actions. -/
def constraint {n : Nat} (A B : SquareMatrix Canonical n) : Rectangular Canonical n (n + n) :=
  Rectangular.mul (Rectangular.adjoint (diagonal n)) (form A B)

private theorem adjoint_diagonal {n : Nat} : Rectangular.adjoint (diagonal n) =
    Rectangular.hstack (Multiplication.scaleIdentity 1) (Multiplication.scaleIdentity 1) := by
  apply Rectangular.ext
  intro i j
  rcases Data.Fin.addCases_split j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [Rectangular.adjoint_at, diagonal, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_left,
      Rectangular.hstack_left]
    exact (adjoint_apply (Multiplication.scaleIdentity 1) i j).symm.trans (matrix_eq_at adjoint_unit i j)
  · rw [Rectangular.adjoint_at, diagonal, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_right,
      Rectangular.hstack_right]
    exact (adjoint_apply (Multiplication.scaleIdentity 1) i j).symm.trans (matrix_eq_at adjoint_unit i j)

private theorem negative_action {n : Nat} (B : SquareMatrix Canonical n) (y : Vec Canonical n) :
    Rectangular.apply (Arithmetic.scale (⟨-1, 0⟩ : Canonical) B) y = opposite (Rectangular.apply B y) := by
  have eq : Arithmetic.scale (⟨-1, 0⟩ : Canonical) B = Rectangular.neg B := by
    apply Rectangular.ext; intro i j
    rw [Arithmetic.scale_apply, minus_one_times, Rectangular.neg, Rectangular.ofFn_apply]
  rw [eq, Rectangular.neg_apply]

/-- The constraint evaluates to Au − Bv on the given two coordinate blocks. -/
theorem constraint_at {n : Nat} (A B : SquareMatrix Canonical n) (v : Vec Canonical (n + n))
    (x y : Vec Canonical n) (hx : ∀ i, v (Fin.castAdd n i) = x i) (hy : ∀ i, v (Fin.natAdd n i) = y i)
    (i : Fin n) : (constraint A B).apply v i = Rectangular.apply A x i - Rectangular.apply B y i := by
  have left : leftPart v = x := vector_ext (fun j => (vectorOfFn_apply _ j).trans (hx j))
  have right : rightPart v = y := vector_ext (fun j => (vectorOfFn_apply _ j).trans (hy j))
  rw [constraint, Rectangular.apply_mul, adjoint_diagonal, Rectangular.hstack_apply,
    Rectangular.apply_unit, Rectangular.apply_unit, vectorOfFn_apply, vectorOfFn_apply, form, block_stack,
    Rectangular.vstack_apply_left, Rectangular.vstack_apply_right, Rectangular.hstack_apply, Rectangular.hstack_apply,
    Rectangular.zeros_apply, Rectangular.zeros_apply, add_zero, zero_add]
  change Rectangular.apply A (leftPart v) i + Rectangular.apply (Arithmetic.scale _ B) (rightPart v) i = _
  rw [left, right, negative_action, opposite_at]
  rfl

/-- The signed direct sum evaluates to the difference of the two quadratic readings. -/
theorem quadratic_read {n : Nat} (A B : SquareMatrix Canonical n) (v : Vec Canonical (n + n))
    (x y : Vec Canonical n) (hx : ∀ i, v (Fin.castAdd n i) = x i) (hy : ∀ i, v (Fin.natAdd n i) = y i) :
    quadraticForm (form A B) v = quadraticForm A x - quadraticForm B y := by
  have left : leftPart v = x := vector_ext (fun j => (vectorOfFn_apply _ j).trans (hx j))
  have right : rightPart v = y := vector_ext (fun j => (vectorOfFn_apply _ j).trans (hy j))
  rw [form, block_read, inner_zero_action, inner_zero_action, add_zero, zero_add, left, right]
  have rd {k : Nat} (M : SquareMatrix Canonical k) (u : Vec Canonical k) :
      inner u (Rectangular.apply M u) = quadraticForm M u := by rw [quadraticForm, matrixVector_eq_rectangular]
  rw [rd, rd, quadraticForm_scale, minus_one_times]
  rfl

/-- The restricted signature on Au = Bv equals the signed sum of the three ordinary signatures. -/
theorem kernelSignature_eq {n : Nat} {A B : SquareMatrix Canonical n} (hA : IsHermitian A) (hB : IsHermitian B)
    (normal : NormalForm (constraint A B)) :
    kernelSignature normal (form A B) (hermitian hA hB) =
      signature A hA - signature B hB - signature (difference A B) (difference_hermitian hA hB) := by
  have pull (v : Vec Canonical n) : quadraticForm (pullback (form A B) (diagonal n)) v =
      quadraticForm (difference A B) v := by
    rw [quadraticForm_pullback, quadraticForm_difference]
    apply quadratic_read
    · intro i; rw [diagonal, Rectangular.vstack_apply_left, Rectangular.apply_unit]
    · intro i; rw [diagonal, Rectangular.vstack_apply_right, Rectangular.apply_unit]
  have diagonalEq := signature_eq_of_mutual_pullback (pullback_hermitian (hermitian hA hB) (diagonal n))
    (difference_hermitian hA hB) (Multiplication.scaleIdentity 1) (Multiplication.scaleIdentity 1)
    (fun v => by rw [Rectangular.apply_unit]; exact pull v)
    (fun v => by rw [Rectangular.apply_unit]; exact (pull v).symm)
  refine (signature_orthogonalComplement (hermitian hA hB) (diagonal n) normal).trans ?_
  rw [diagonalEq]
  unfold form
  rw [signature_blockDiagonal hA (isHermitian_scale_real hB (-1)) (hermitian hA hB),
    signature_neg hB (isHermitian_scale_real hB (-1))]
  omega0

/-- For matching actions, the mixed graph pairing is the difference of the two real quadratic readings. -/
theorem graph_pair {n : Nat} (P : SquareMatrix Canonical n) {Q R : SquareMatrix Canonical n}
    (hQ : IsHermitian Q) (hR : IsHermitian R) (x y : Vec Canonical n)
    (matched : Rectangular.apply (difference P R) x = Rectangular.apply (difference Q R) y) :
    dot (conjugateVector x) (Rectangular.apply Q y) - dot (conjugateVector (Rectangular.apply P x)) y =
      quadraticForm (difference P R) x - quadraticForm (difference Q R) y := by
  have action (B : SquareMatrix Canonical n) (v : Vec Canonical n) :
      Rectangular.apply (difference B R) v = plus (Rectangular.apply B v) (opposite (Rectangular.apply R v)) := by
    rw [difference_action]
    apply vector_ext; intro i; rw [plus_at, opposite_at, vectorOfFn_apply]; rfl
  have swap {A : SquareMatrix Canonical n} (hA : IsHermitian A) (v w : Vec Canonical n) :
      inner (Rectangular.apply A v) w = inner v (Rectangular.apply A w) := by
    rw [inner_move A, Rectangular.adjoint_square, (isHermitian_iff_adjoint _).1 hA]
  have b : inner y (Rectangular.apply (difference Q R) y) = inner (Rectangular.apply (difference P R) x) y := by
    rw [matched, swap (difference_hermitian hQ hR)]
  have a := congrArg (inner x) matched
  change inner x (Rectangular.apply Q y) - inner (Rectangular.apply P x) y = _
  have read (A : SquareMatrix Canonical n) (v : Vec Canonical n) :
      quadraticForm A v = inner v (Rectangular.apply A v) := by
    rw [quadraticForm, matrixVector_eq_rectangular]
  rw [read, read, b, a, action Q, action P, inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    swap hR]
  ring1

/-- Under the horizontal zero-sum condition, the vertical graph equation is exactly equality of the two differences. -/
theorem graph_equations {n : Nat} (P Q R : SquareMatrix Canonical n) (x y z : Vec Canonical n)
    (horizontal : ∀ i, x i + (y i + z i) = 0) :
    (∀ i, Rectangular.apply P x i + (Rectangular.apply Q y i + Rectangular.apply R z i) = 0) ↔
      Rectangular.apply (difference P R) x = Rectangular.apply (difference Q R) (vectorOfFn fun i => -y i) := by
  have zero : plus x (plus y z) = vectorOfFn (fun _ => 0) := by
    apply vector_ext; intro i; rw [plus_at, plus_at, vectorOfFn_apply]; exact horizontal i
  have mapped := congrArg (Rectangular.apply R) zero
  rw [action_plus, action_plus, Rectangular.apply_zero] at mapped
  have shifted (i : Fin n) : Rectangular.apply R x i + (Rectangular.apply R y i + Rectangular.apply R z i) = 0 := by
    have vi := Data.Vector.Basic.vector_eq_at mapped i
    rwa [plus_at, plus_at, vectorOfFn_apply] at vi
  have expansion (i : Fin n) : Rectangular.apply (difference Q R) (vectorOfFn fun j => -y j) i =
      -(Rectangular.apply Q y i - Rectangular.apply R y i) := by
    rw [Rectangular.apply_neg, vectorOfFn_apply, difference_action, vectorOfFn_apply]
  constructor
  · intro vertical
    apply vector_ext
    intro i
    rw [expansion, difference_action, vectorOfFn_apply]
    calc
      _ = -(Rectangular.apply Q y i - Rectangular.apply R y i) +
            (Rectangular.apply P x i + (Rectangular.apply Q y i + Rectangular.apply R z i)) -
            (Rectangular.apply R x i + (Rectangular.apply R y i + Rectangular.apply R z i)) := by ring1
      _ = _ := by rw [vertical i, shifted i]; ring1
  · intro equality i
    have vi := Data.Vector.Basic.vector_eq_at equality i
    rw [expansion, difference_action, vectorOfFn_apply] at vi
    calc
      _ = (Rectangular.apply P x i - Rectangular.apply R x i) +
            (Rectangular.apply Q y i - Rectangular.apply R y i) +
            (Rectangular.apply R x i + (Rectangular.apply R y i + Rectangular.apply R z i)) := by ring1
      _ = _ := by rw [vi, shifted i]; ring1

/-- On three graph vectors of zero sum, their first symplectic pairing is the signed quadratic reading. -/
theorem graph_pair_of_zero_sum {n : Nat} (P : SquareMatrix Canonical n) {Q R : SquareMatrix Canonical n}
    (hQ : IsHermitian Q) (hR : IsHermitian R) (x y z : Vec Canonical n)
    (horizontal : ∀ i, x i + (y i + z i) = 0)
    (vertical : ∀ i, Rectangular.apply P x i + (Rectangular.apply Q y i + Rectangular.apply R z i) = 0) :
    dot (conjugateVector (Rectangular.apply P x)) y - dot (conjugateVector x) (Rectangular.apply Q y) =
      quadraticForm (difference P R) x - quadraticForm (difference Q R) (vectorOfFn fun i => -y i) := by
  have eq := graph_pair P hQ hR x (opposite y) ((graph_equations P Q R x y z horizontal).1 vertical)
  change inner x (Rectangular.apply Q (opposite y)) - inner (Rectangular.apply P x) (opposite y) = _ at eq
  rw [Rectangular.apply_neg, inner_neg_right, inner_neg_right] at eq
  refine Eq.trans ?_ eq
  change inner (Rectangular.apply P x) y - inner x (Rectangular.apply Q y) = _
  ring1

end DiagonalRestriction

end Purelib.LinearAlgebra.Matrix.Hermitian
