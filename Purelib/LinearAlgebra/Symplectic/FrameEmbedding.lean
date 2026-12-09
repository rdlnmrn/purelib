module

public import Purelib.LinearAlgebra.Symplectic.Lagrangian
import Purelib.Algebra.Ring.Multiplication
public import Purelib.LinearAlgebra.Matrix.Rectangular.Blocks
import Purelib.LinearAlgebra.Matrix.Rectangular.Identity
import Purelib.LinearAlgebra.Matrix.Hermitian.Pullback
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
import Purelib.LinearAlgebra.Matrix.Determinant.Gaussian
import Purelib.Data.Gaussian.Power
import Purelib.Tactic.Ring
import Purelib.Algebra.FiniteSum.Gaussian
import Purelib.Algebra.FiniteSum.Fin

/-! The ambient symplectic embedding of a Lagrangian frame. -/

public section

namespace Purelib.LinearAlgebra.Symplectic

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_split sumFin_zero sumFin_neg sumFin_ite_eq sumFin_add)
open Purelib.Algebra.FiniteSum.Gaussian (conj_sumFin)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Blocks (block_ll block_lr block_rl block_rr)

/-- Pair the columns of two ambient maps by the original skew-Hermitian symplectic form. -/
def symplecticPairMatrix {n k l : Nat} (A : Rectangular Canonical (n + n) k) (B : Rectangular Canonical (n + n) l) :
    Rectangular Canonical k l := Rectangular.mul (Rectangular.adjoint A) (Rectangular.mul (symplecticForm n) B)

/-- Postcomposing both maps with an ambient symplectic transformation preserves every pair of columns. -/
theorem symplecticPairMatrix_apply {n k l : Nat} (S : SymplecticBlock n)
    (A : Rectangular Canonical (n + n) k) (B : Rectangular Canonical (n + n) l) :
    symplecticPairMatrix (Rectangular.mul S.toMatrix A) (Rectangular.mul S.toMatrix B) = symplecticPairMatrix A B := by
  have form : Rectangular.mul (Rectangular.mul (Rectangular.adjoint S.toMatrix) (symplecticForm n)) S.toMatrix =
      symplecticForm n := by
    rw [Rectangular.adjoint_square]
    exact S.isSymplectic
  unfold symplecticPairMatrix
  rw [Rectangular.adjoint_mul, Rectangular.mul_assoc, ← Rectangular.mul_assoc (symplecticForm n) S.toMatrix B,
    ← Rectangular.mul_assoc (Rectangular.adjoint S.toMatrix), ← Rectangular.mul_assoc (Rectangular.adjoint S.toMatrix),
    form]

/-- Symplectic pairing of two ambient vectors with `J = [[0,−I],[I,0]]`. -/
def symplecticPair {n : Nat} (u v : Data.Vector Canonical (n + n)) : Canonical :=
  Vector.Dot.dot (Hermitian.conjugateVector u) (Rectangular.apply (symplecticForm n) v)

/-- The quadratic expression of a pair matrix reads the symplectic pairing of its image vectors. -/
theorem symplecticPairMatrix_read {n k : Nat} (A B : Rectangular Canonical (n + n) k) (v : Data.Vector Canonical k) :
    Hermitian.quadraticForm (symplecticPairMatrix A B) v = symplecticPair (A.apply v) (B.apply v) := by
  unfold Hermitian.quadraticForm symplecticPairMatrix symplecticPair
  rw [Hermitian.matrixVector_eq_rectangular, Rectangular.apply_mul, Rectangular.apply_mul, ← Rectangular.inner_apply]

/-- In horizontal and vertical components the alternating form is `y* w − x* z`. -/
theorem symplecticPair_components {n : Nat} (u v : Data.Vector Canonical (n + n)) :
    symplecticPair u v =
      sumFin (fun i : Fin n => Data.Gaussian.Basic.conj (u (Fin.natAdd n i)) * v (Fin.castAdd n i)) -
      sumFin (fun i : Fin n => Data.Gaussian.Basic.conj (u (Fin.castAdd n i)) * v (Fin.natAdd n i)) := by
  have bounds (i : Fin n) :
      Rectangular.apply (symplecticForm n) v (Fin.castAdd n i) = -v (Fin.natAdd n i) ∧
        Rectangular.apply (symplecticForm n) v (Fin.natAdd n i) = v (Fin.castAdd n i) := by
    constructor
    · rw [Rectangular.apply_at, sumFin_split]
      have left : sumFin (fun j : Fin n => symplecticForm n (Fin.castAdd n i) (Fin.castAdd n j) *
          v (Fin.castAdd n j)) = 0 :=
        (sumFin_congr (right := fun _ => 0) (fun j => by
          rw [symplecticForm, block_ll, matrixOfFn_apply, zero_mul])).trans sumFin_zero
      rw [left, zero_add]
      calc
        _ = sumFin (fun j : Fin n => if j = i then -v (Fin.natAdd n i) else 0) := by
          apply sumFin_congr; intro j
          rw [symplecticForm, block_lr, Rectangular.ofFn_apply]
          by_cases eq : i = j
          · subst j; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
          · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), zero_mul]
        _ = _ := sumFin_ite_eq i _
    · rw [Rectangular.apply_at, sumFin_split]
      have right : sumFin (fun j : Fin n => symplecticForm n (Fin.natAdd n i) (Fin.natAdd n j) *
          v (Fin.natAdd n j)) = 0 :=
        (sumFin_congr (right := fun _ => 0) (fun j => by
          rw [symplecticForm, block_rr, matrixOfFn_apply, zero_mul])).trans sumFin_zero
      rw [right, add_zero]
      calc
        _ = sumFin (fun j : Fin n => if j = i then v (Fin.castAdd n i) else 0) := by
          apply sumFin_congr; intro j
          rw [symplecticForm, block_rl, Rectangular.ofFn_apply]
          by_cases eq : i = j
          · subst j; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
          · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), zero_mul]
        _ = _ := sumFin_ite_eq i _
  unfold symplecticPair Vector.Dot.dot
  rw [sumFin_split, sub_eq_add_neg, add_comm _ (-_)]
  congr 1
  · rw [← sumFin_neg]
    apply sumFin_congr; intro i
    rw [Hermitian.conjugateVector_apply, (bounds i).1, mul_neg]
  · apply sumFin_congr; intro i
    rw [Hermitian.conjugateVector_apply, (bounds i).2]

/-- Exchanging two arguments negates the conjugate symplectic pairing. -/
theorem symplecticPair_swap {n : Nat} (u v : Data.Vector Canonical (n + n)) :
    symplecticPair v u = -Data.Gaussian.Basic.conj (symplecticPair u v) := by
  have sub (a b : Canonical) : Data.Gaussian.Basic.conj (a - b) =
      Data.Gaussian.Basic.conj a - Data.Gaussian.Basic.conj b := Canonical.conj_sub a b
  have reverse (a b : Canonical) : -(a - b) = b - a := by ring1
  rw [symplecticPair_components, symplecticPair_components, sub,
    conj_sumFin, conj_sumFin, reverse]
  congr 1 <;> apply sumFin_congr <;> intro i <;>
    rw [Data.Gaussian.Basic.conj_mul, Data.Gaussian.Basic.conj_conj, mul_comm]

/-- The second slot of the ambient form is additive on the original finite vectors. -/
theorem symplecticPair_add {n : Nat} (u v w : Data.Vector Canonical (n + n)) :
    symplecticPair u (Data.Vector.Basic.vectorOfFn fun i => v i + w i) = symplecticPair u v + symplecticPair u w := by
  unfold symplecticPair Vector.Dot.dot
  rw [Rectangular.apply_add, ← sumFin_add]
  apply sumFin_congr
  intro i
  rw [Data.Vector.Basic.vectorOfFn_apply, mul_add]

/-- Pairing against the structural zero vector gives zero. -/
theorem symplecticPair_zero {n : Nat} (u : Data.Vector Canonical (n + n)) :
    symplecticPair u (Data.Vector.Basic.vectorOfFn (fun _ => 0)) = 0 := by
  unfold symplecticPair Vector.Dot.dot
  rw [Rectangular.apply_zero]
  exact (sumFin_congr (right := fun _ => 0) (fun j => by rw [Data.Vector.Basic.vectorOfFn_apply, mul_zero])).trans
    sumFin_zero

namespace LagrangianFrame

/-- Stack the horizontal and vertical blocks to embed the frame coordinates in the ambient space. -/
@[expose] def embedding {n : Nat} (F : LagrangianFrame n) : Rectangular Canonical (n + n) n :=
  Rectangular.vstack F.x F.y

/-- Frame transformation postcomposes the original embedding with the ambient symplectic matrix. -/
theorem embedding_applySymplectic {n : Nat} (F : LagrangianFrame n) (S : SymplecticBlock n) :
    (F.applySymplectic S).embedding = Rectangular.mul S.toMatrix F.embedding := by
  apply Rectangular.ext
  intro i j
  obtain ⟨r, rfl⟩ | ⟨r, rfl⟩ := Data.Fin.addCases_split i
  · rw [embedding, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_left, (F.applySymplectic_blocks S).1,
      SquareMatrix.add_apply, Multiplication.mul_apply, Multiplication.mul_apply, Rectangular.mul_at, sumFin_split]
    congr 1
    · apply sumFin_congr; intro k
      rw [SymplecticBlock.toMatrix, block2, block_ll, embedding, Rectangular.vstack, Rectangular.ofFn_apply,
        Data.Fin.addCases_left]
    · apply sumFin_congr; intro k
      rw [SymplecticBlock.toMatrix, block2, block_lr, Rectangular.ofFn_apply, embedding, Rectangular.vstack,
        Rectangular.ofFn_apply, Data.Fin.addCases_right]
  · rw [embedding, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_right, (F.applySymplectic_blocks S).2,
      SquareMatrix.add_apply, Multiplication.mul_apply, Multiplication.mul_apply, Rectangular.mul_at, sumFin_split]
    congr 1
    · apply sumFin_congr; intro k
      rw [SymplecticBlock.toMatrix, block2, block_rl, Rectangular.ofFn_apply, embedding, Rectangular.vstack,
        Rectangular.ofFn_apply, Data.Fin.addCases_left]
    · apply sumFin_congr; intro k
      rw [SymplecticBlock.toMatrix, block2, block_rr, embedding, Rectangular.vstack, Rectangular.ofFn_apply,
        Data.Fin.addCases_right]

/-- The ambient alternating form on the two displayed column bases of Lagrangian frames. -/
def pairMatrix {n : Nat} (F G : LagrangianFrame n) : SquareMatrix Canonical n :=
  symplecticPairMatrix F.embedding G.embedding

/-- Moving both frames by the same symplectic block preserves their pairing matrix. -/
theorem pairMatrix_applySymplectic {n : Nat} (F G : LagrangianFrame n) (S : SymplecticBlock n) :
    (F.applySymplectic S).pairMatrix (G.applySymplectic S) = F.pairMatrix G := by
  unfold pairMatrix
  rw [embedding_applySymplectic, embedding_applySymplectic, symplecticPairMatrix_apply]

/-- The pairing matrix in horizontal and vertical coordinates is the difference of the two cross terms. -/
theorem pairMatrix_entry {n : Nat} (F G : LagrangianFrame n) (i j : Fin n) :
    F.pairMatrix G i j = Multiplication.mul (Hermitian.adjoint F.y) G.x i j -
      Multiplication.mul (Hermitian.adjoint F.x) G.y i j := by
  have col : F.pairMatrix G i j = symplecticPair (F.embedding.column i) (G.embedding.column j) := by
    unfold pairMatrix symplecticPairMatrix symplecticPair Vector.Dot.dot
    rw [Rectangular.mul_at, Rectangular.apply_column]
    apply sumFin_congr
    intro l
    rw [Rectangular.adjoint_at, Hermitian.conjugateVector_apply, Rectangular.column_at, Rectangular.column_at]
  rw [col, symplecticPair_components, Multiplication.mul_apply, Multiplication.mul_apply]
  congr 1 <;> apply sumFin_congr <;> intro l <;>
    simp only [-eq_self, -iff_self, Rectangular.column_at, embedding, Rectangular.vstack, Rectangular.ofFn_apply,
      Data.Fin.addCases_left, Data.Fin.addCases_right, Hermitian.adjoint_apply] <;> rfl

private theorem cross_zero {n : Nat} (A : SquareMatrix Canonical n) :
    Multiplication.mul (Hermitian.adjoint (matrixOfFn fun _ _ : Fin n => (0 : Canonical))) A =
      matrixOfFn fun _ _ => 0 := by
  have z : Hermitian.adjoint (matrixOfFn fun _ _ : Fin n => (0 : Canonical)) =
      matrixOfFn (fun _ _ => 0) := by
    apply matrix_ext
    intro i j
    rw [Hermitian.adjoint_apply, matrixOfFn_apply, matrixOfFn_apply, Data.Gaussian.Basic.conj_zero]
  rw [z]
  exact Rectangular.zeros_mul A

/-- Pairing with the vertical axis reads the full horizontal block. -/
theorem pairMatrix_vertical_left {n : Nat} (F : LagrangianFrame n) :
    (vertical n).pairMatrix F = F.x := by
  apply matrix_ext
  intro i j
  rw [pairMatrix_entry]
  change Multiplication.mul (Hermitian.adjoint Multiplication.identity) F.x i j -
    Multiplication.mul (Hermitian.adjoint (matrixOfFn fun _ _ => 0)) F.y i j = _
  rw [adjoint_identity, identity_mul, cross_zero, matrixOfFn_apply, Data.Gaussian.Basic.sub_zero]

/-- Pairing against the vertical axis in the second slot gives the negative horizontal adjoint. -/
theorem pairMatrix_vertical_right {n : Nat} (F : LagrangianFrame n) :
    F.pairMatrix (vertical n) = Arithmetic.scale (-1 : Canonical) (Hermitian.adjoint F.x) := by
  apply matrix_ext
  intro i j
  rw [pairMatrix_entry, Arithmetic.scale_apply, Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul]
  change Multiplication.mul (Hermitian.adjoint F.y) (matrixOfFn fun _ _ => 0) i j -
    Multiplication.mul (Hermitian.adjoint F.x) Multiplication.identity i j = _
  have z : Multiplication.mul (Hermitian.adjoint F.y) (matrixOfFn fun _ _ => 0) =
      matrixOfFn (fun _ _ => 0) := Rectangular.mul_zeros _
  rw [mul_identity, z, matrixOfFn_apply, Data.Gaussian.Basic.zero_sub]

/-- A horizontal frame with an arbitrary basis reads the vertical block against its negative adjoint. -/
theorem pairMatrix_horizontal_left {n : Nat} (F G : LagrangianFrame n) (hy : F.y = matrixOfFn fun _ _ => 0) :
    F.pairMatrix G = Multiplication.mul (Arithmetic.scale (-1 : Canonical) (Hermitian.adjoint F.x)) G.y := by
  apply matrix_ext
  intro i j
  rw [pairMatrix_entry, hy, cross_zero, matrixOfFn_apply, mul_scale_left, Arithmetic.scale_apply,
    Purelib.Algebra.Ring.Multiplication.neg_mul, one_mul, Data.Gaussian.Basic.zero_sub]

/-- Equality of the two coordinate blocks determines the entire certified frame. -/
theorem eq_of_blocks {n : Nat} {F G : LagrangianFrame n} (hx : F.x = G.x) (hy : F.y = G.y) : F = G := by
  cases F; cases G; cases hx; cases hy; rfl

/-- A stacked inclusion determines both original blocks of its Lagrangian frame. -/
theorem eq_of_embedding {n : Nat} {F G : LagrangianFrame n} (same : F.embedding = G.embedding) : F = G := by
  apply eq_of_blocks <;> apply Rectangular.ext <;> intro i j
  · have h := congrArg (fun T : Rectangular Canonical (n + n) n => T (Fin.castAdd n i) j) same
    simpa only [embedding, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_left] using h
  · have h := congrArg (fun T : Rectangular Canonical (n + n) n => T (Fin.natAdd n i) j) same
    simpa only [embedding, Rectangular.vstack, Rectangular.ofFn_apply, Data.Fin.addCases_right] using h

/-- Acting on a frame first by the inverse block and then by the block recovers the original frame. -/
theorem inverse_applySymplectic {n : Nat} (F : LagrangianFrame n) (S : SymplecticBlock n) :
    (F.applySymplectic S.inverse).applySymplectic S = F := by
  apply eq_of_embedding
  rw [embedding_applySymplectic, embedding_applySymplectic, ← Rectangular.mul_assoc, S.inverse_toMatrix]
  have product : Rectangular.mul S.toMatrix S.sympInvMatrix = Multiplication.scaleIdentity 1 :=
    S.mul_sympInvMatrix.trans scaleIdentity_one_eq_identity.symm
  rw [product, Rectangular.unit_mul]

/-- Acting first by a block and then by its inverse recovers the original frame. -/
theorem applySymplectic_inverse {n : Nat} (F : LagrangianFrame n) (S : SymplecticBlock n) :
    (F.applySymplectic S).applySymplectic S.inverse = F := by
  apply eq_of_embedding
  rw [embedding_applySymplectic, embedding_applySymplectic, ← Rectangular.mul_assoc, S.inverse_toMatrix]
  have product : Rectangular.mul S.sympInvMatrix S.toMatrix = Multiplication.scaleIdentity 1 :=
    S.sympInvMatrix_mul.trans scaleIdentity_one_eq_identity.symm
  rw [product, Rectangular.unit_mul]

/-- A lower shear retains the horizontal block and adds its graph term to the vertical block. -/
theorem lowerShear_blocks {n : Nat} (F : LagrangianFrame n) (C : SquareMatrix Canonical n)
    (hC : Hermitian.IsHermitian C) :
    ((F.applySymplectic (.lowerShear C hC)).x, (F.applySymplectic (.lowerShear C hC)).y) =
      (F.x, SquareMatrix.add (Matrix.Multiplication.mul C F.x) F.y) := by
  have e := F.applySymplectic_blocks (.lowerShear C hC)
  exact (Prod.ext e.1 e.2).trans (SymplecticBlock.lowerShear_act C hC (F.x, F.y))

/-- Every lower shear fixes the vertical frame with its displayed basis. -/
theorem vertical_apply_lowerShear {n : Nat} (C : SquareMatrix Canonical n) (hC : Hermitian.IsHermitian C) :
    (LagrangianFrame.vertical n).applySymplectic (.lowerShear C hC) = LagrangianFrame.vertical n := by
  let V := LagrangianFrame.vertical n
  have e := V.lowerShear_blocks C hC
  refine LagrangianFrame.eq_of_blocks (congrArg Prod.fst e) ((congrArg Prod.snd e).trans ?_)
  change SquareMatrix.add (Matrix.Multiplication.mul C (Matrix.matrixOfFn fun _ _ => 0)) V.y = V.y
  have zero : Matrix.Multiplication.mul C (Matrix.matrixOfFn fun _ _ => 0) =
      Matrix.matrixOfFn fun _ _ => 0 := Matrix.Rectangular.mul_zeros C
  rw [zero, add_eq_arithAdd]
  exact Matrix.Arithmetic.zero_add _

/-- The inverse of the canonical reference chart sends the vertical frame back to its original basis. -/
theorem vertical_inverse_referenceToVertical {n : Nat} (F : LagrangianFrame n) :
    (vertical n).applySymplectic F.referenceToVertical.inverse = F := by
  have e := F.applySymplectic_blocks F.referenceToVertical
  have v := F.referenceToVertical_maps_to_vertical
  have same : F.applySymplectic F.referenceToVertical = vertical n :=
    eq_of_blocks (e.1.trans v.1) (e.2.trans v.2)
  rw [← same, applySymplectic_inverse]

/-- For two symplectic charts, the horizontal projection of one pulled-back vertical axis in
the other chart is the negative adjoint of the reciprocal projection. -/
theorem vertical_chart_reciprocity {n : Nat} (S K : SymplecticBlock n) :
    (((vertical n).applySymplectic K.inverse).applySymplectic S).x =
      Arithmetic.scale (-1 : Canonical)
        (Hermitian.adjoint (((vertical n).applySymplectic S.inverse).applySymplectic K).x) := by
  let V := vertical n
  let A := V.applySymplectic K.inverse
  let P := V.applySymplectic S.inverse
  have first := P.pairMatrix_applySymplectic A S
  have second := P.pairMatrix_applySymplectic A K
  dsimp only [P] at first
  dsimp only [A] at second
  rw [inverse_applySymplectic, pairMatrix_vertical_left] at first
  rw [inverse_applySymplectic, pairMatrix_vertical_right] at second
  exact first.trans second.symm

/-- If a vertical axis is transverse in the other chart, the reciprocal transverse projection
is nonsingular as well. -/
theorem vertical_chart_regular {n : Nat} (S K : SymplecticBlock n)
    (regular : Determinant.Laplace.scalarDeterminant n
      (((vertical n).applySymplectic S.inverse).applySymplectic K).x ≠ 0) :
    Determinant.Laplace.scalarDeterminant n (((vertical n).applySymplectic K.inverse).applySymplectic S).x ≠ 0 := by
  rw [vertical_chart_reciprocity, Determinant.Laplace.scalarDeterminant_scale,
    Determinant.Laplace.scalarDeterminant_adjoint]
  exact Canonical.mul_ne_zero (Data.Gaussian.Power.pow_ne_zero_direct _ (by decide +kernel) n)
    (Canonical.conj_ne_zero regular)

/-- The symplectic pairing of a vector from a Lagrangian frame with itself is zero. -/
theorem embedding_isotropic {n : Nat} (F : LagrangianFrame n) (v : Data.Vector Canonical n) :
    symplecticPair (F.embedding.apply v) (F.embedding.apply v) = 0 := by
  let x := Rectangular.apply F.x v
  let y := Rectangular.apply F.y v
  have components : symplecticPair (F.embedding.apply v) (F.embedding.apply v) =
      Vector.Dot.dot (Hermitian.conjugateVector y) x - Vector.Dot.dot (Hermitian.conjugateVector x) y := by
    rw [symplecticPair_components]
    unfold Vector.Dot.dot
    congr 1 <;> apply sumFin_congr <;> intro i <;>
      rw [embedding, Rectangular.vstack_apply_right, Rectangular.vstack_apply_left, Hermitian.conjugateVector_apply]
  have form (A B : SquareMatrix Canonical n) :
      Vector.Dot.dot (Hermitian.conjugateVector (Rectangular.apply A v)) (Rectangular.apply B v) =
        Hermitian.quadraticForm (Multiplication.mul (Hermitian.adjoint A) B) v := by
    unfold Hermitian.quadraticForm
    rw [Rectangular.inner_apply, Rectangular.adjoint_square, Hermitian.matrixVector_eq_rectangular,
      ← Rectangular.apply_mul]
    rfl
  rw [components]
  dsimp only [x, y]
  rw [form, form, F.isotropic, sub_self]

end LagrangianFrame
end Purelib.LinearAlgebra.Symplectic
