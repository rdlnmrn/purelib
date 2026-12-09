module

public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
public import Purelib.LinearAlgebra.Matrix.Hermitian.Permutation
public import Purelib.LinearAlgebra.Matrix.Determinant.BlockSchur
import Purelib.LinearAlgebra.Matrix.Determinant.Schur
public import Purelib.LinearAlgebra.PolynomialMatrix.Determinant
public import Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled.Adjugate
public import Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled.Coefficients
public import Purelib.Polynomial.Dense.Gaussian.Derivative
public import Purelib.Polynomial.Dense.Gaussian.Division
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Gaussian.Field
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Principal-block polynomial Schur reduction, crossing-form congruence and local inertia jump. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Crossings

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical conj)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_neg sumFin_mul_left sumFin_mul_right
  sumFin_ite_eq sumFin_split)
open Purelib.Data.Fin (Bijection addCases addCases_split addCases_left addCases_right)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Derivative (derivative derivative_zero eval_derivative_add eval_derivative_sub
  eval_derivative_mul eval_derivative_eq_of_sub_isZero)

/-- Dense polynomial over canonical Gaussian rationals. -/
abbrev Poly := DensePolynomial Canonical

/-- Square polynomial matrix over canonical Gaussian rationals. -/
abbrev PolyMatrix (n : Nat) := PolynomialMatrix.Basic.Matrix Canonical n

/-- Rectangular polynomial matrix over canonical Gaussian rationals. -/
abbrev PolyRect (r s : Nat) := Rectangular Poly r s

/-- Reindex rows and columns of a polynomial matrix along a finite bijection. -/
@[expose] def polyPermute {m n : Nat} (bijection : Bijection m n) (matrix : PolyMatrix n) : PolyMatrix m :=
  SquareMatrix.matrixOfFn fun row column => matrix (bijection.forward row) (bijection.forward column)

/-- Evaluating a permuted polynomial matrix agrees with permuting its evaluation. -/
theorem evalMatrix_polyPermute {m n : Nat} (bijection : Bijection m n) (matrix : PolyMatrix n) (z : Canonical) :
    Evaluation.evalMatrix z (polyPermute bijection matrix) =
      permuteMatrix bijection (Evaluation.evalMatrix z matrix) := by
  apply SquareMatrix.matrix_ext
  intro row column
  rw [Evaluation.evalMatrix_apply, polyPermute, SquareMatrix.matrixOfFn_apply,
    permuteMatrix_apply, Evaluation.evalMatrix_apply]

/-- Permuting a coefficient-Hermitian polynomial piece preserves the Hermitian coefficient law. -/
theorem polyPermute_hermitian {m n : Nat} (bijection : Bijection m n) {piece : RawPiece n}
    (hermitian : CoefficientHermitian piece) :
    CoefficientHermitian ⟨piece.start, piece.stop, polyPermute bijection piece.entries⟩ := by
  intro row column
  change (polyPermute bijection piece.entries row column).normalize =
    (Conjugate.polynomial (polyPermute bijection piece.entries column row)).normalize
  rw [polyPermute, SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
  exact hermitian (bijection.forward row) (bijection.forward column)

/-- Entrywise automatic derivative of a polynomial matrix. -/
@[expose] def polyDerivative {n : Nat} (matrix : PolyMatrix n) : PolyMatrix n :=
  SquareMatrix.matrixOfFn fun row column => derivative (matrix row column)

/-- Evaluate a rectangular polynomial matrix entrywise at a Gaussian point. -/
@[expose] def evalRect {r s : Nat} (z : Canonical) (matrix : PolyRect r s) : Rectangular Canonical r s :=
  Rectangular.ofFn fun row column => (matrix row column).eval z

/-- Reading an evaluated rectangular polynomial matrix evaluates its original entry. -/
theorem evalRect_apply {r s : Nat} (z : Canonical) (matrix : PolyRect r s) (row : Fin r) (column : Fin s) :
    evalRect z matrix row column = (matrix row column).eval z :=
  Rectangular.ofFn_apply _ _ _

/-- Evaluate a finite sum of dense polynomials entrywise. -/
theorem eval_polySumFin {m : Nat} (z : Canonical) (values : Fin m → Poly) :
    (PolynomialMatrix.Basic.sumFin values).eval z = sumFin (fun i => (values i).eval z) := by
  have aux : ∀ (xs : List Poly) (acc : Poly),
      (xs.foldl (fun a b => a + b) acc).eval z =
        (xs.map fun p => p.eval z).foldl (fun a b => a + b) (acc.eval z) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons h t ih =>
        intro acc
        change (t.foldl (fun a b => a + b) (acc + h)).eval z =
          (t.map fun p => p.eval z).foldl (fun a b => a + b) (acc.eval z + h.eval z)
        rw [ih, DensePolynomial.eval_add]
  unfold PolynomialMatrix.Basic.sumFin sumFin
  have hFold := aux (List.ofFn values) 0
  rw [DensePolynomial.eval_zero] at hFold
  rw [hFold]
  have listEq : (List.ofFn values).map (fun p => p.eval z) = List.ofFn (fun i => (values i).eval z) := by
    rw [Purelib.Data.List.OfFn.Basic.map_ofFn]
    rfl
  rw [listEq]

/-- Multiply two rectangular polynomial matrices. -/
@[expose] def polyRectMul {r s t : Nat} (left : PolyRect r s) (right : PolyRect s t) : PolyRect r t :=
  Rectangular.ofFn fun row column => PolynomialMatrix.Basic.sumFin fun mid => left row mid * right mid column

/-- Evaluating a rectangular polynomial product equals multiplying the evaluated rectangles. -/
theorem evalRect_polyRectMul {r s t : Nat} (z : Canonical) (left : PolyRect r s) (right : PolyRect s t) :
    evalRect z (polyRectMul left right) = Rectangular.mul (evalRect z left) (evalRect z right) := by
  apply Rectangular.ext
  intro row column
  rw [evalRect_apply, polyRectMul, Rectangular.ofFn_apply, eval_polySumFin, Rectangular.mul_at]
  apply sumFin_congr
  intro mid
  rw [DensePolynomial.eval_mul, evalRect_apply, evalRect_apply]

/-- Extract the upper-left `k × k` block of a `(k + d) × (k + d)` polynomial matrix. -/
@[expose] def blockAA {k d : Nat} (matrix : PolyMatrix (k + d)) : PolyMatrix k :=
  SquareMatrix.matrixOfFn fun row column => matrix (Fin.castAdd d row) (Fin.castAdd d column)

/-- Extract the upper-right `k × d` block of a `(k + d) × (k + d)` polynomial matrix. -/
@[expose] def blockAB {k d : Nat} (matrix : PolyMatrix (k + d)) : PolyRect k d :=
  Rectangular.ofFn fun row column => matrix (Fin.castAdd d row) (Fin.natAdd k column)

/-- Extract the lower-left `d × k` block of a `(k + d) × (k + d)` polynomial matrix. -/
@[expose] def blockBA {k d : Nat} (matrix : PolyMatrix (k + d)) : PolyRect d k :=
  Rectangular.ofFn fun row column => matrix (Fin.natAdd k row) (Fin.castAdd d column)

/-- Extract the lower-right `d × d` block of a `(k + d) × (k + d)` polynomial matrix. -/
@[expose] def blockBB {k d : Nat} (matrix : PolyMatrix (k + d)) : PolyMatrix d :=
  SquareMatrix.matrixOfFn fun row column => matrix (Fin.natAdd k row) (Fin.natAdd k column)

/-- Evaluating a `(k + d)` polynomial matrix matches assembling its four evaluated blocks. -/
theorem evalMatrix_blocks {k d : Nat} (z : Canonical) (matrix : PolyMatrix (k + d)) :
    Evaluation.evalMatrix z matrix =
      Blocks.block (Evaluation.evalMatrix z (blockAA matrix)) (evalRect z (blockAB matrix))
        (evalRect z (blockBA matrix)) (Evaluation.evalMatrix z (blockBB matrix)) := by
  apply Rectangular.ext
  intro row column
  rcases addCases_split row with ⟨row, rfl⟩ | ⟨row, rfl⟩ <;>
    rcases addCases_split column with ⟨column, rfl⟩ | ⟨column, rfl⟩
  · rw [Blocks.block_ll, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, blockAA,
      SquareMatrix.matrixOfFn_apply]
  · rw [Blocks.block_lr, Evaluation.evalMatrix_apply, evalRect_apply, blockAB, Rectangular.ofFn_apply]
  · rw [Blocks.block_rl, Evaluation.evalMatrix_apply, evalRect_apply, blockBA, Rectangular.ofFn_apply]
  · rw [Blocks.block_rr, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, blockBB,
      SquareMatrix.matrixOfFn_apply]

/-- Evaluating a coefficient-Hermitian polynomial matrix at a real point makes `blockBA` the adjoint of `blockAB`. -/
theorem eval_blockBA_eq_adjoint_blockAB {k d : Nat} {piece : RawPiece (k + d)}
    (hermitian : CoefficientHermitian piece) (t : Rational) :
    evalRect ⟨t, 0⟩ (blockBA piece.entries) = rectangularAdjoint (evalRect ⟨t, 0⟩ (blockAB piece.entries)) := by
  apply Rectangular.ext
  intro row column
  rw [evalRect_apply, blockBA, Rectangular.ofFn_apply, rectangularAdjoint_apply, evalRect_apply, blockAB,
    Rectangular.ofFn_apply]
  have hEval := piece.eval_hermitian hermitian t (Fin.natAdd k row) (Fin.castAdd d column)
  rw [RawPiece.eval, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply] at hEval
  exact hEval

/-- The upper-left block of a coefficient-Hermitian piece is coefficient-Hermitian. -/
theorem blockAA_hermitian {k d : Nat} {piece : RawPiece (k + d)}
    (hermitian : CoefficientHermitian piece) :
    CoefficientHermitian ⟨piece.start, piece.stop, blockAA piece.entries⟩ := by
  intro row column
  change (blockAA piece.entries row column).normalize =
    (Conjugate.polynomial (blockAA piece.entries column row)).normalize
  rw [blockAA, SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
  exact hermitian (Fin.castAdd d row) (Fin.castAdd d column)

/-- The lower-right block of a coefficient-Hermitian piece is coefficient-Hermitian. -/
theorem blockBB_hermitian {k d : Nat} {piece : RawPiece (k + d)}
    (hermitian : CoefficientHermitian piece) :
    CoefficientHermitian ⟨piece.start, piece.stop, blockBB piece.entries⟩ := by
  intro row column
  change (blockBB piece.entries row column).normalize =
    (Conjugate.polynomial (blockBB piece.entries column row)).normalize
  rw [blockBB, SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply]
  exact hermitian (Fin.natAdd k row) (Fin.natAdd k column)

/-- Check that a Gaussian polynomial is real-valued on the real line (`p = conj(p)` up to normalization). -/
@[expose] def IsRealPoly (p : Poly) : Prop :=
  (p - Conjugate.polynomial p).isZero = true

/-- A real Gaussian polynomial evaluates to a real number (`im = 0`) at every rational point. -/
theorem IsRealPoly.eval_im_zero {p : Poly} (real : IsRealPoly p) (t : Rational) :
    (p.eval ⟨t, 0⟩).im = 0 := by
  have zeroEval := DensePolynomial.eval_eq_zero_of_isZero real ⟨t, 0⟩
  rw [DensePolynomial.eval_sub, Conjugate.eval] at zeroEval
  have realConj : Canonical.conj ⟨t, 0⟩ = ⟨t, 0⟩ := by
    apply Gaussian.Basic.ext
    · rfl
    · exact neg_zero
  rw [realConj] at zeroEval
  have imZero := congrArg Canonical.im zeroEval
  change (p.eval ⟨t, 0⟩).im - -((p.eval ⟨t, 0⟩).im) = 0 at imZero
  have twoIm : (2 : Rational) * (p.eval ⟨t, 0⟩).im = 0 := by
    calc
      (2 : Rational) * (p.eval ⟨t, 0⟩).im = (p.eval ⟨t, 0⟩).im - -((p.eval ⟨t, 0⟩).im) := by ring1
      _ = 0 := imZero
  have scaled := congrArg ((2 : Rational)⁻¹ * ·) twoIm
  rw [← mul_assoc, Rat.Fraction.Field.inv_mul_cancel 2 (by decide), one_mul, mul_zero] at scaled
  exact scaled

/-- A real Gaussian polynomial evaluated at a rational point equals its embedded real part. -/
theorem IsRealPoly.eval_eq_real {p : Poly} (real : IsRealPoly p) (t : Rational) :
    p.eval ⟨t, 0⟩ = ⟨(p.eval ⟨t, 0⟩).re, 0⟩ := by
  apply Gaussian.Basic.ext
  · rfl
  · exact real.eval_im_zero t

/-- Fraction-free polynomial Schur numerator `N = δ A - B M B*`. -/
@[expose] def polySchurNumerator {k d : Nat} (matrix : PolyMatrix (k + d))
    (invData : Basic.ScaledInverseData Canonical d) : PolyMatrix k :=
  let aa := blockAA matrix
  let ab := blockAB matrix
  let ba := blockBA matrix
  let prod := polyRectMul ab (polyRectMul invData.inverse ba)
  SquareMatrix.matrixOfFn fun row column => invData.scalar * aa row column - prod row column

/-- Evaluating the polynomial Schur numerator at a point with nonzero `δ(t)` scales the normalized Schur complement. -/
theorem eval_polySchurNumerator {k d : Nat} (matrix : PolyMatrix (k + d))
    (invData : Basic.ScaledInverseData Canonical d)
    (products : Coefficients.Products (blockBB matrix) invData) (z : Canonical)
    (nz : invData.scalar.eval z ≠ 0) :
    let spec := products.specializations z
    let scaledInv : Inverse.Scaled.Basic.ScaledInverse (Evaluation.evalMatrix z (blockBB matrix)) :=
      ⟨invData.scalar.eval z, Evaluation.evalMatrix z invData.inverse, spec.1, spec.2⟩
    let unitInv := scaledInv.normalize nz
    Evaluation.evalMatrix z (polySchurNumerator matrix invData) =
      SquareMatrix.Arithmetic.scale (invData.scalar.eval z)
        (Rectangular.ofFn fun i j =>
          Evaluation.evalMatrix z (blockAA matrix) i j -
            Rectangular.mul (evalRect z (blockAB matrix))
              (Rectangular.mul unitInv.inverse (evalRect z (blockBA matrix))) i j) := by
  dsimp only
  apply SquareMatrix.matrix_ext
  intro row column
  rw [Evaluation.evalMatrix_apply, polySchurNumerator, SquareMatrix.matrixOfFn_apply,
    SquareMatrix.Arithmetic.scale_apply, Rectangular.ofFn_apply, DensePolynomial.eval_sub,
    DensePolynomial.eval_mul, Evaluation.evalMatrix_apply]
  have prodEq : (polyRectMul (blockAB matrix) (polyRectMul invData.inverse (blockBA matrix)) row column).eval z =
      Rectangular.mul (evalRect z (blockAB matrix))
        (Rectangular.mul (Evaluation.evalMatrix z invData.inverse) (evalRect z (blockBA matrix))) row column := by
    have h1 := congrArg (fun M : Rectangular Canonical k k => M row column)
      (evalRect_polyRectMul z (blockAB matrix) (polyRectMul invData.inverse (blockBA matrix)))
    rw [evalRect_apply] at h1
    rw [h1, evalRect_polyRectMul]
    have invRect : evalRect z invData.inverse = Evaluation.evalMatrix z invData.inverse := by
      apply Rectangular.ext; intro i j
      rw [evalRect_apply, Evaluation.evalMatrix_apply]
    rw [invRect]
  rw [prodEq, mul_sub]
  congr 1
  have normMul : Rectangular.mul (evalRect z (blockAB matrix))
      (Rectangular.mul (SquareMatrix.Arithmetic.scale (invData.scalar.eval z)⁻¹
        (Evaluation.evalMatrix z invData.inverse)) (evalRect z (blockBA matrix))) row column =
      (invData.scalar.eval z)⁻¹ * Rectangular.mul (evalRect z (blockAB matrix))
        (Rectangular.mul (Evaluation.evalMatrix z invData.inverse) (evalRect z (blockBA matrix))) row column := by
    rw [Rectangular.mul_at, Rectangular.mul_at, ← sumFin_mul_left]
    apply sumFin_congr; intro p
    rw [Rectangular.mul_at, Rectangular.mul_at]
    have inner : sumFin (fun q => SquareMatrix.Arithmetic.scale (invData.scalar.eval z)⁻¹
          (Evaluation.evalMatrix z invData.inverse) p q * evalRect z (blockBA matrix) q column) =
        (invData.scalar.eval z)⁻¹ * sumFin (fun q => Evaluation.evalMatrix z invData.inverse p q *
          evalRect z (blockBA matrix) q column) := by
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro q
      rw [SquareMatrix.Arithmetic.scale_apply]
      ring1
    rw [inner]
    ring1
  change _ = invData.scalar.eval z * Rectangular.mul (evalRect z (blockAB matrix))
    (Rectangular.mul (SquareMatrix.Arithmetic.scale (invData.scalar.eval z)⁻¹
      (Evaluation.evalMatrix z invData.inverse)) (evalRect z (blockBA matrix))) row column
  rw [normMul, ← mul_assoc, Purelib.Algebra.Field.ExplicitField.mul_inv_cancel _ nz, one_mul]

/-- Check exact entrywise polynomial divisibility `N = q * R` by coefficientwise polynomial division. -/
@[expose] def ExactPolyMatrixDiv {k : Nat} (numerator : PolyMatrix k) (q : Poly) (quotient : PolyMatrix k) : Prop :=
  ∀ row column, (numerator row column - q * quotient row column).isZero = true

/-- Exact matrix divisibility specializes to scalar-matrix scaling at every point. -/
theorem ExactPolyMatrixDiv.eval_eq {k : Nat} {numerator quotient : PolyMatrix k} {q : Poly}
    (div : ExactPolyMatrixDiv numerator q quotient) (z : Canonical) :
    Evaluation.evalMatrix z numerator =
      SquareMatrix.Arithmetic.scale (q.eval z) (Evaluation.evalMatrix z quotient) := by
  apply SquareMatrix.matrix_ext
  intro row column
  rw [Evaluation.evalMatrix_apply, SquareMatrix.Arithmetic.scale_apply, Evaluation.evalMatrix_apply]
  have zeroEval := DensePolynomial.eval_eq_zero_of_isZero (div row column) z
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul] at zeroEval
  calc
    (numerator row column).eval z =
        ((numerator row column).eval z - q.eval z * (quotient row column).eval z) +
          q.eval z * (quotient row column).eval z := by ring1
    _ = 0 + q.eval z * (quotient row column).eval z := by rw [zeroEval]
    _ = q.eval z * (quotient row column).eval z := zero_add _

/-- Compute exact entrywise polynomial quotient `numerator / q`, checking zero remainder on every entry. -/
def dividePolyMatrix {k : Nat} (numerator : PolyMatrix k) (q : Poly) : Option (PolyMatrix k) :=
  let quot : PolyMatrix k := SquareMatrix.matrixOfFn fun row column => (numerator row column).divMod q |>.quotient
  let ok : Bool := (List.ofFn fun row : Fin k =>
    (List.ofFn fun column : Fin k => (numerator row column - q * quot row column).isZero).all id).all id
  if ok then some quot else none

/-- Structural membership extraction from `List.all id = true`. -/
private theorem list_all_id_true : ∀ {l : List Bool}, l.all id = true → ∀ b ∈ l, b = true
  | [], _, _, hMem => nomatch hMem
  | b :: bs, hAll, x, hMem => by
      cases b with
      | false =>
          change (false && bs.all id) = true at hAll
          exact Bool.noConfusion hAll
      | true =>
          change bs.all id = true at hAll
          cases hMem with
          | head => rfl
          | tail _ hTail => exact list_all_id_true hAll x hTail

/-- A successful `dividePolyMatrix` returns an exact quotient matrix. -/
theorem dividePolyMatrix_correct {k : Nat} {numerator quotient : PolyMatrix k} {q : Poly}
    (found : dividePolyMatrix numerator q = some quotient) :
    ExactPolyMatrixDiv numerator q quotient := by
  unfold dividePolyMatrix at found
  dsimp only at found
  split at found
  · rename_i hOk
    injection found with hQuot
    subst hQuot
    intro row column
    have rowMem : (List.ofFn fun col : Fin k =>
        (numerator row col - q * ((SquareMatrix.matrixOfFn fun r c =>
          ((numerator r c).divMod q).quotient) row col)).isZero).all id ∈
        List.ofFn (fun r : Fin k =>
          (List.ofFn fun col : Fin k =>
            (numerator r col - q * ((SquareMatrix.matrixOfFn fun r' c' =>
              ((numerator r' c').divMod q).quotient) r col)).isZero).all id) :=
      Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨row, rfl⟩
    have rowOk := list_all_id_true hOk _ rowMem
    have colMem : (numerator row column - q * ((SquareMatrix.matrixOfFn fun r c =>
        ((numerator r c).divMod q).quotient) row column)).isZero ∈
        List.ofFn (fun col : Fin k =>
          (numerator row col - q * ((SquareMatrix.matrixOfFn fun r' c' =>
            ((numerator r' c').divMod q).quotient) row col)).isZero) :=
      Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨column, rfl⟩
    exact list_all_id_true rowOk _ colMem
  · cases found

/-- Fraction-free kernel-basis polynomial matrix `K(t) = [δ(t) I_k ; -M(t) B*(t)]` of size `(k + d) × k`. -/
@[expose] def polyKernelBasis {k d : Nat} (matrix : PolyMatrix (k + d))
    (invData : Basic.ScaledInverseData Canonical d) : PolyRect (k + d) k :=
  let lower := polyRectMul invData.inverse (blockBA matrix)
  Rectangular.ofFn fun row column =>
    addCases
      (fun i => if i = column then invData.scalar else 0)
      (fun j => -(lower j column))
      row

/-- Conjugate-transpose polynomial matrix `K*(t) = [δ(t) I_k , -B(t) M(t)]` of size `k × (k + d)`. -/
@[expose] def polyKernelAdjoint {k d : Nat} (matrix : PolyMatrix (k + d))
    (invData : Basic.ScaledInverseData Canonical d) : PolyRect k (k + d) :=
  let right := polyRectMul (blockAB matrix) invData.inverse
  Rectangular.ofFn fun row column =>
    addCases
      (fun i => if row = i then invData.scalar else 0)
      (fun j => -(right row j))
      column

private theorem sumFin_addCases_eq {k d : Nat} (f : Fin (k + d) → Canonical) :
    sumFin f = sumFin (fun i : Fin k => f (Fin.castAdd d i)) + sumFin (fun j : Fin d => f (Fin.natAdd k j)) :=
  sumFin_split f

/-- Exact product identity: `H_π(z) K(z) = [N(z) ; 0]` at every Gaussian point `z`. -/
theorem eval_matrix_mul_kernelBasis {k d : Nat} (matrix : PolyMatrix (k + d))
    (invData : Basic.ScaledInverseData Canonical d)
    (products : Coefficients.Products (blockBB matrix) invData) (z : Canonical) :
    ∀ (row : Fin (k + d)) (col : Fin k),
      Rectangular.mul (Evaluation.evalMatrix z matrix) (evalRect z (polyKernelBasis matrix invData)) row col =
        addCases
          (fun i => Evaluation.evalMatrix z (polySchurNumerator matrix invData) i col)
          (fun _ => (0 : Canonical))
          row := by
  intro row col
  rw [Rectangular.mul_at, sumFin_addCases_eq]
  have leftTerm : sumFin (fun i : Fin k =>
      Evaluation.evalMatrix z matrix row (Fin.castAdd d i) *
        evalRect z (polyKernelBasis matrix invData) (Fin.castAdd d i) col) =
      Evaluation.evalMatrix z matrix row (Fin.castAdd d col) * invData.scalar.eval z := by
    calc
      _ = sumFin (fun i : Fin k => if i = col then
            Evaluation.evalMatrix z matrix row (Fin.castAdd d i) * invData.scalar.eval z else 0) := by
          apply sumFin_congr; intro i
          rw [evalRect_apply, polyKernelBasis, Rectangular.ofFn_apply, addCases_left]
          by_cases h : i = col
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h, DensePolynomial.eval_zero, mul_zero]
      _ = Evaluation.evalMatrix z matrix row (Fin.castAdd d col) * invData.scalar.eval z :=
          sumFin_ite_eq col _
  have rightTerm : sumFin (fun j : Fin d =>
      Evaluation.evalMatrix z matrix row (Fin.natAdd k j) *
        evalRect z (polyKernelBasis matrix invData) (Fin.natAdd k j) col) =
      -sumFin (fun j : Fin d =>
        Evaluation.evalMatrix z matrix row (Fin.natAdd k j) *
          Rectangular.mul (Evaluation.evalMatrix z invData.inverse) (evalRect z (blockBA matrix)) j col) := by
    rw [← sumFin_neg]
    apply sumFin_congr; intro j
    rw [evalRect_apply, polyKernelBasis, Rectangular.ofFn_apply, addCases_right,
      DensePolynomial.eval_neg, mul_neg]
    congr 2
    have hProd := congrArg (fun M : Rectangular Canonical d k => M j col)
      (evalRect_polyRectMul z invData.inverse (blockBA matrix))
    rw [evalRect_apply] at hProd
    rw [hProd]
    have invEq : evalRect z invData.inverse = Evaluation.evalMatrix z invData.inverse := by
      apply Rectangular.ext; intro a b; rw [evalRect_apply, Evaluation.evalMatrix_apply]
    rw [invEq]
  rw [leftTerm, rightTerm]
  rcases addCases_split row with ⟨i, rfl⟩ | ⟨r, rfl⟩
  · rw [addCases_left, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, polySchurNumerator,
      SquareMatrix.matrixOfFn_apply, DensePolynomial.eval_sub, DensePolynomial.eval_mul, blockAA,
      SquareMatrix.matrixOfFn_apply]
    have hProd := congrArg (fun M : Rectangular Canonical k k => M i col)
      (evalRect_polyRectMul z (blockAB matrix) (polyRectMul invData.inverse (blockBA matrix)))
    rw [evalRect_apply] at hProd
    rw [hProd, evalRect_polyRectMul]
    have invEq : evalRect z invData.inverse = Evaluation.evalMatrix z invData.inverse := by
      apply Rectangular.ext; intro a b; rw [evalRect_apply, Evaluation.evalMatrix_apply]
    rw [invEq, Rectangular.mul_at]
    have matchSum : sumFin (fun j : Fin d =>
        Evaluation.evalMatrix z matrix (Fin.castAdd d i) (Fin.natAdd k j) *
          Rectangular.mul (Evaluation.evalMatrix z invData.inverse) (evalRect z (blockBA matrix)) j col) =
        sumFin (fun j : Fin d =>
          evalRect z (blockAB matrix) i j *
            Rectangular.mul (Evaluation.evalMatrix z invData.inverse) (evalRect z (blockBA matrix)) j col) := by
      apply sumFin_congr; intro j
      rw [Evaluation.evalMatrix_apply, evalRect_apply, blockAB, Rectangular.ofFn_apply]
    rw [matchSum]
    ring1
  · rw [addCases_right]
    have matchSum : sumFin (fun j : Fin d =>
        Evaluation.evalMatrix z matrix (Fin.natAdd k r) (Fin.natAdd k j) *
          Rectangular.mul (Evaluation.evalMatrix z invData.inverse) (evalRect z (blockBA matrix)) j col) =
        Rectangular.mul (Evaluation.evalMatrix z (blockBB matrix))
          (Rectangular.mul (Evaluation.evalMatrix z invData.inverse) (evalRect z (blockBA matrix))) r col := by
      rw [Rectangular.mul_at]
      apply sumFin_congr; intro j
      rw [Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, blockBB, SquareMatrix.matrixOfFn_apply]
    rw [matchSum, ← Rectangular.mul_assoc]
    have rightSpec := (products.specializations z).2
    change Evaluation.evalMatrix z matrix (Fin.natAdd k r) (Fin.castAdd d col) * invData.scalar.eval z +
      -(Rectangular.mul (Multiplication.mul (Evaluation.evalMatrix z (blockBB matrix))
          (Evaluation.evalMatrix z invData.inverse))
        (evalRect z (blockBA matrix)) r col) = 0
    rw [rightSpec, Rectangular.mul_at]
    have diagSum : sumFin (fun j : Fin d =>
        Multiplication.scaleIdentity (invData.scalar.eval z) r j * evalRect z (blockBA matrix) j col) =
        invData.scalar.eval z * Evaluation.evalMatrix z matrix (Fin.natAdd k r) (Fin.castAdd d col) := by
      calc
        _ = sumFin (fun j : Fin d => if j = r then
              invData.scalar.eval z * evalRect z (blockBA matrix) j col else 0) := by
            apply sumFin_congr; intro j
            rw [Multiplication.scaleIdentity_apply]
            by_cases h : j = r
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
        _ = invData.scalar.eval z * evalRect z (blockBA matrix) r col :=
            sumFin_ite_eq r _
        _ = _ := by rw [evalRect_apply, blockBA, Rectangular.ofFn_apply, Evaluation.evalMatrix_apply]
    rw [diagSum]
    ring1

/-- Exact polynomial crossing-form congruence at every root `z` of `q` (rational or irrational algebraic!).

Using `N = δ A - B M B* = q R` and `D M = δ I`, differentiating at any root `z` of `q` gives
`K*(z) H_π'(z) K(z) = δ(z) q'(z) R(z)` directly without evaluation extensionality. -/
theorem eval_crossingForm_at_root {k d : Nat} (matrix : PolyMatrix (k + d))
    (invData : Basic.ScaledInverseData Canonical d)
    (products : Coefficients.Products (blockBB matrix) invData)
    {q : Poly} {reduced : PolyMatrix k}
    (div : ExactPolyMatrixDiv (polySchurNumerator matrix invData) q reduced)
    (z : Canonical) (isRoot : q.eval z = 0) :
    Rectangular.mul (evalRect z (polyKernelAdjoint matrix invData))
      (Rectangular.mul (Evaluation.evalMatrix z (polyDerivative matrix))
        (evalRect z (polyKernelBasis matrix invData))) =
      SquareMatrix.Arithmetic.scale (invData.scalar.eval z * (derivative q).eval z)
        (Evaluation.evalMatrix z reduced) := by
  have derivPolySumFin : ∀ {m : Nat} (values : Fin m → Poly),
      (derivative (PolynomialMatrix.Basic.sumFin values)).eval z =
        sumFin (fun i => (derivative (values i)).eval z) := by
    intro m values
    have aux : ∀ (xs : List Poly) (acc : Poly),
        (derivative (xs.foldl (fun a b => a + b) acc)).eval z =
          (xs.map fun p => (derivative p).eval z).foldl (fun a b => a + b) ((derivative acc).eval z) := by
      intro xs
      induction xs with
      | nil => intro acc; rfl
      | cons h t ih =>
          intro acc
          change (derivative (t.foldl (fun a b => a + b) (acc + h))).eval z =
            (t.map fun p => (derivative p).eval z).foldl (fun a b => a + b)
              ((derivative acc).eval z + (derivative h).eval z)
          rw [ih, eval_derivative_add]
    unfold PolynomialMatrix.Basic.sumFin sumFin
    have hFold := aux (List.ofFn values) 0
    rw [derivative_zero, DensePolynomial.eval_zero] at hFold
    rw [hFold]
    have listEq : (List.ofFn values).map (fun p => (derivative p).eval z) =
        List.ofFn (fun i => (derivative (values i)).eval z) := by
      rw [Purelib.Data.List.OfFn.Basic.map_ofFn]; rfl
    rw [listEq]
  let aa := blockAA matrix
  let ab := blockAB matrix
  let ba := blockBA matrix
  let bb := blockBB matrix
  let dA := Evaluation.evalMatrix z (polyDerivative aa)
  let dB : Rectangular Canonical k d := Rectangular.ofFn fun i j => (derivative (ab i j)).eval z
  let dBs : Rectangular Canonical d k := Rectangular.ofFn fun i j => (derivative (ba i j)).eval z
  let dD := Evaluation.evalMatrix z (polyDerivative bb)
  let dM := Evaluation.evalMatrix z (polyDerivative invData.inverse)
  let eA := Evaluation.evalMatrix z aa
  let eB := evalRect z ab
  let eBs := evalRect z ba
  let eD := Evaluation.evalMatrix z bb
  let eM := Evaluation.evalMatrix z invData.inverse
  let δ := invData.scalar.eval z
  let dδ := (derivative invData.scalar).eval z
  -- Derivative of `D * M = δ I` at `z`: `dD * eM + eD * dM = dδ * I`
  have dmDeriv (r c : Fin d) :
      Rectangular.mul dD eM r c + Rectangular.mul eD dM r c =
        Multiplication.scaleIdentity dδ r c := by
    have hSub := eval_derivative_eq_of_sub_isZero
      (products.right_identity r c) z
    rw [products.right_eq, products.identity_eq, PolynomialMatrix.Basic.mul,
      PolynomialMatrix.Basic.scaleIdentity, SquareMatrix.matrixOfFn_apply, SquareMatrix.matrixOfFn_apply] at hSub
    unfold PolynomialMatrix.Basic.dot at hSub
    rw [derivPolySumFin] at hSub
    have lhsEq : sumFin (fun mid : Fin d =>
        (derivative (bb r mid * (Data.Vector.Basic.vectorOfFn fun m => invData.inverse m c) mid)).eval z) =
        Rectangular.mul dD eM r c + Rectangular.mul eD dM r c := by
      rw [Rectangular.mul_at, Rectangular.mul_at, ← sumFin_add]
      apply sumFin_congr; intro mid
      rw [Data.Vector.Basic.vectorOfFn_apply, eval_derivative_mul,
        Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply,
        Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply,
        polyDerivative, SquareMatrix.matrixOfFn_apply]
    have rhsEq : (derivative (if r = c then invData.scalar else 0)).eval z =
        Multiplication.scaleIdentity dδ r c := by
      rw [Multiplication.scaleIdentity_apply]
      by_cases h : r = c
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, derivative_zero, DensePolynomial.eval_zero]
    rw [lhsEq, rhsEq] at hSub
    exact hSub
  -- Multiply on left by `eB * eM` and on right by `eBs`, using `eM * eD = δ I`:
  -- `eB * eM * dD * eM * eBs + δ * eB * dM * eBs = dδ * eB * eM * eBs`
  have middleIdentity (row col : Fin k) :
      Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul dD (Rectangular.mul eM eBs)) row col +
        δ * Rectangular.mul eB (Rectangular.mul dM eBs) row col =
      dδ * Rectangular.mul eB (Rectangular.mul eM eBs) row col := by
    have stepAdd : Rectangular.mul (Rectangular.mul eB eM)
        (Rectangular.mul (Rectangular.ofFn fun r c =>
          Rectangular.mul dD eM r c + Rectangular.mul eD dM r c) eBs) row col =
        Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul dD (Rectangular.mul eM eBs)) row col +
          δ * Rectangular.mul eB (Rectangular.mul dM eBs) row col := by
      have splitLhs : Rectangular.mul (Rectangular.mul eB eM)
          (Rectangular.mul (Rectangular.ofFn fun r c =>
            Rectangular.mul dD eM r c + Rectangular.mul eD dM r c) eBs) row col =
          Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul (Rectangular.mul dD eM) eBs) row col +
            Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul (Rectangular.mul eD dM) eBs) row col := by
        rw [Rectangular.mul_at, Rectangular.mul_at, Rectangular.mul_at, ← sumFin_add]
        apply sumFin_congr; intro p
        rw [← mul_add]
        congr 1
        rw [Rectangular.mul_at, Rectangular.mul_at, Rectangular.mul_at, ← sumFin_add]
        apply sumFin_congr; intro qIdx
        rw [Rectangular.ofFn_apply, add_mul]
      rw [splitLhs, Rectangular.mul_assoc dD eM eBs]
      have term2Eq : Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul (Rectangular.mul eD dM) eBs) row col =
          δ * Rectangular.mul eB (Rectangular.mul dM eBs) row col := by
        rw [Rectangular.mul_assoc eB eM, ← Rectangular.mul_assoc eM (Rectangular.mul eD dM) eBs,
          ← Rectangular.mul_assoc eM eD dM]
        have leftSpec : Rectangular.mul eM eD = Multiplication.scaleIdentity δ :=
          (products.specializations z).1
        rw [leftSpec]
        have scaleMul : Rectangular.mul (Multiplication.scaleIdentity δ) dM =
            SquareMatrix.Arithmetic.scale δ dM := by
          apply Rectangular.ext; intro r c
          rw [Rectangular.mul_at, SquareMatrix.Arithmetic.scale_apply]
          calc
            sumFin (fun j : Fin d => Multiplication.scaleIdentity δ r j * dM j c) =
                sumFin (fun j : Fin d => if j = r then δ * dM j c else 0) := by
              apply sumFin_congr; intro j
              rw [Multiplication.scaleIdentity_apply]
              by_cases h : j = r
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
              · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
            _ = δ * dM r c := sumFin_ite_eq r _
        rw [scaleMul, Rectangular.mul_at, Rectangular.mul_at, ← sumFin_mul_left]
        apply sumFin_congr; intro p
        rw [Rectangular.mul_at, Rectangular.mul_at]
        have inner : sumFin (fun qIdx : Fin d => SquareMatrix.Arithmetic.scale δ dM p qIdx * eBs qIdx col) =
            δ * sumFin (fun qIdx : Fin d => dM p qIdx * eBs qIdx col) := by
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro qIdx
          rw [SquareMatrix.Arithmetic.scale_apply]
          ring1
        rw [inner]
        ring1
      rw [term2Eq]
    have stepRhs : Rectangular.mul (Rectangular.mul eB eM)
        (Rectangular.mul (Rectangular.ofFn fun r c =>
          Rectangular.mul dD eM r c + Rectangular.mul eD dM r c) eBs) row col =
        dδ * Rectangular.mul eB (Rectangular.mul eM eBs) row col := by
      have eqId : Rectangular.ofFn (fun r c : Fin d =>
          Rectangular.mul dD eM r c + Rectangular.mul eD dM r c) = Multiplication.scaleIdentity dδ := by
        apply Rectangular.ext; intro r c; rw [Rectangular.ofFn_apply]; exact dmDeriv r c
      rw [eqId, ← Rectangular.mul_assoc eB eM]
      rw [Rectangular.mul_at, Rectangular.mul_at, ← sumFin_mul_left]
      apply sumFin_congr; intro p
      rw [Rectangular.mul_at (Multiplication.scaleIdentity dδ) eBs]
      have inner : sumFin (fun c : Fin d => Multiplication.scaleIdentity dδ p c * eBs c col) =
          dδ * eBs p col := by
        calc
          _ = sumFin (fun c : Fin d => if c = p then dδ * eBs c col else 0) := by
              apply sumFin_congr; intro c
              rw [Multiplication.scaleIdentity_apply]
              by_cases h : c = p
              · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
              · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
          _ = dδ * eBs p col := sumFin_ite_eq p _
      rw [inner]
      ring1
    exact stepAdd.symm.trans stepRhs
  -- Compute derivative of `N row col` at `z` directly
  have derivN (row col : Fin k) :
      (derivative (polySchurNumerator matrix invData row col)).eval z =
        dδ * eA row col + δ * dA row col -
          (Rectangular.mul dB (Rectangular.mul eM eBs) row col +
            Rectangular.mul eB (Rectangular.mul dM eBs) row col +
            Rectangular.mul eB (Rectangular.mul eM dBs) row col) := by
    rw [polySchurNumerator, SquareMatrix.matrixOfFn_apply,
      eval_derivative_sub,
      eval_derivative_mul]
    congr 1
    · rw [Evaluation.evalMatrix_apply, Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply]
    · unfold polyRectMul
      rw [Rectangular.ofFn_apply, derivPolySumFin]
      have split1 : sumFin (fun p : Fin d =>
          (derivative (ab row p * (Rectangular.ofFn fun r c =>
            PolynomialMatrix.Basic.sumFin fun m => invData.inverse r m * ba m c) p col)).eval z) =
          sumFin (fun p : Fin d =>
            (derivative (ab row p)).eval z *
              ((Rectangular.ofFn fun r c =>
                PolynomialMatrix.Basic.sumFin fun m => invData.inverse r m * ba m c) p col).eval z) +
          sumFin (fun p : Fin d =>
            (ab row p).eval z *
              (derivative ((Rectangular.ofFn fun r c =>
                PolynomialMatrix.Basic.sumFin fun m => invData.inverse r m * ba m c) p col)).eval z) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro p
        exact eval_derivative_mul _ _ z
      rw [split1]
      have firstTerm : sumFin (fun p : Fin d =>
          (derivative (ab row p)).eval z *
            ((Rectangular.ofFn fun r c =>
              PolynomialMatrix.Basic.sumFin fun m => invData.inverse r m * ba m c) p col).eval z) =
          Rectangular.mul dB (Rectangular.mul eM eBs) row col := by
        rw [Rectangular.mul_at]
        apply sumFin_congr; intro p
        rw [Rectangular.ofFn_apply, Rectangular.ofFn_apply, eval_polySumFin, Rectangular.mul_at]
        congr 1
        apply sumFin_congr; intro m
        rw [DensePolynomial.eval_mul, Evaluation.evalMatrix_apply, evalRect_apply]
      have secondTerm : sumFin (fun p : Fin d =>
          (ab row p).eval z *
            (derivative ((Rectangular.ofFn fun r c =>
              PolynomialMatrix.Basic.sumFin fun m => invData.inverse r m * ba m c) p col)).eval z) =
          Rectangular.mul eB (Rectangular.mul dM eBs) row col +
            Rectangular.mul eB (Rectangular.mul eM dBs) row col := by
        rw [Rectangular.mul_at, Rectangular.mul_at, ← sumFin_add]
        apply sumFin_congr; intro p
        rw [← mul_add, evalRect_apply, Rectangular.ofFn_apply, derivPolySumFin,
          Rectangular.mul_at, Rectangular.mul_at, ← sumFin_add]
        congr 1
        apply sumFin_congr; intro m
        rw [eval_derivative_mul,
          Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply,
          evalRect_apply, Evaluation.evalMatrix_apply, Rectangular.ofFn_apply]
      rw [firstTerm, secondTerm]
      ring1
  -- Expand the `2 × 2` block product `K*(z) H'(z) K(z)` entrywise
  apply Rectangular.ext
  intro row col
  have rhsEq : (derivative (polySchurNumerator matrix invData row col)).eval z =
      (derivative q).eval z * (reduced row col).eval z := by
    rw [eval_derivative_eq_of_sub_isZero (div row col) z,
      eval_derivative_mul, isRoot, zero_mul, add_zero]
  have nZero : δ * eA row col - Rectangular.mul eB (Rectangular.mul eM eBs) row col = 0 := by
    have h0 := div.eval_eq z
    have ent := congrArg (fun M : SquareMatrix Canonical k => M row col) h0
    rw [Evaluation.evalMatrix_apply, polySchurNumerator, SquareMatrix.matrixOfFn_apply,
      DensePolynomial.eval_sub, DensePolynomial.eval_mul, SquareMatrix.Arithmetic.scale_apply,
      isRoot, zero_mul] at ent
    have prodEq : (polyRectMul ab (polyRectMul invData.inverse ba) row col).eval z =
        Rectangular.mul eB (Rectangular.mul eM eBs) row col := by
      have h1 := congrArg (fun M : Rectangular Canonical k k => M row col)
        (evalRect_polyRectMul z ab (polyRectMul invData.inverse ba))
      rw [evalRect_apply] at h1
      rw [h1, evalRect_polyRectMul]
      have invEq : evalRect z invData.inverse = eM := by
        apply Rectangular.ext; intro a b; rw [evalRect_apply, Evaluation.evalMatrix_apply]
      rw [invEq]
    rw [prodEq] at ent
    change δ * eA row col - Rectangular.mul eB (Rectangular.mul eM eBs) row col = 0
    rw [Evaluation.evalMatrix_apply]
    exact ent
  have expandK : Rectangular.mul (evalRect z (polyKernelAdjoint matrix invData))
      (Rectangular.mul (Evaluation.evalMatrix z (polyDerivative matrix))
        (evalRect z (polyKernelBasis matrix invData))) row col =
      δ * (δ * dA row col - Rectangular.mul dB (Rectangular.mul eM eBs) row col -
        Rectangular.mul eB (Rectangular.mul eM dBs) row col) +
      Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul dD (Rectangular.mul eM eBs)) row col := by
    rw [Rectangular.mul_at, sumFin_addCases_eq]
    have invEq : evalRect z invData.inverse = eM := by
      apply Rectangular.ext; intro a b; rw [evalRect_apply, Evaluation.evalMatrix_apply]
    have part1 : sumFin (fun i : Fin k =>
        evalRect z (polyKernelAdjoint matrix invData) row (Fin.castAdd d i) *
          Rectangular.mul (Evaluation.evalMatrix z (polyDerivative matrix))
            (evalRect z (polyKernelBasis matrix invData)) (Fin.castAdd d i) col) =
        δ * (δ * dA row col - Rectangular.mul dB (Rectangular.mul eM eBs) row col) := by
      calc
        _ = sumFin (fun i : Fin k => if i = row then
              δ * Rectangular.mul (Evaluation.evalMatrix z (polyDerivative matrix))
                (evalRect z (polyKernelBasis matrix invData)) (Fin.castAdd d i) col else 0) := by
            apply sumFin_congr; intro i
            rw [evalRect_apply, polyKernelAdjoint, Rectangular.ofFn_apply, addCases_left]
            by_cases h : i = row
            · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right (Ne.symm h), ite_eq_right h, DensePolynomial.eval_zero, zero_mul]
        _ = δ * Rectangular.mul (Evaluation.evalMatrix z (polyDerivative matrix))
              (evalRect z (polyKernelBasis matrix invData)) (Fin.castAdd d row) col :=
            sumFin_ite_eq row _
        _ = _ := by
            congr 1
            rw [Rectangular.mul_at, sumFin_addCases_eq]
            have sub1 : sumFin (fun p : Fin k =>
                Evaluation.evalMatrix z (polyDerivative matrix) (Fin.castAdd d row) (Fin.castAdd d p) *
                  evalRect z (polyKernelBasis matrix invData) (Fin.castAdd d p) col) =
                δ * dA row col := by
              calc
                _ = sumFin (fun p : Fin k => if p = col then
                      Evaluation.evalMatrix z (polyDerivative matrix) (Fin.castAdd d row) (Fin.castAdd d p) * δ
                    else 0) := by
                    apply sumFin_congr; intro p
                    rw [evalRect_apply, polyKernelBasis, Rectangular.ofFn_apply, addCases_left]
                    by_cases h : p = col
                    · rw [ite_eq_left h, ite_eq_left h]
                    · rw [ite_eq_right h, ite_eq_right h, DensePolynomial.eval_zero, mul_zero]
                _ = Evaluation.evalMatrix z (polyDerivative matrix) (Fin.castAdd d row) (Fin.castAdd d col) * δ :=
                    sumFin_ite_eq col _
                _ = δ * dA row col := by
                    dsimp only [dA, aa]
                    rw [Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply,
                      Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply,
                      blockAA, SquareMatrix.matrixOfFn_apply, mul_comm]
            have sub2 : sumFin (fun qIdx : Fin d =>
                Evaluation.evalMatrix z (polyDerivative matrix) (Fin.castAdd d row) (Fin.natAdd k qIdx) *
                  evalRect z (polyKernelBasis matrix invData) (Fin.natAdd k qIdx) col) =
                -Rectangular.mul dB (Rectangular.mul eM eBs) row col := by
              rw [Rectangular.mul_at, ← sumFin_neg]
              apply sumFin_congr; intro qIdx
              rw [evalRect_apply, polyKernelBasis, Rectangular.ofFn_apply, addCases_right,
                DensePolynomial.eval_neg, mul_neg]
              congr 1
              have hProd := congrArg (fun M : Rectangular Canonical d k => M qIdx col)
                (evalRect_polyRectMul z invData.inverse ba)
              rw [evalRect_apply] at hProd
              dsimp only [dB, ab]
              rw [hProd, invEq, Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply,
                Rectangular.ofFn_apply, blockAB, Rectangular.ofFn_apply]
            rw [sub1, sub2]
            ring1
    have part2 : sumFin (fun j : Fin d =>
        evalRect z (polyKernelAdjoint matrix invData) row (Fin.natAdd k j) *
          Rectangular.mul (Evaluation.evalMatrix z (polyDerivative matrix))
            (evalRect z (polyKernelBasis matrix invData)) (Fin.natAdd k j) col) =
        -(δ * Rectangular.mul eB (Rectangular.mul eM dBs) row col) +
          Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul dD (Rectangular.mul eM eBs)) row col := by
      have innerSplit : sumFin (fun j : Fin d =>
          evalRect z (polyKernelAdjoint matrix invData) row (Fin.natAdd k j) *
            Rectangular.mul (Evaluation.evalMatrix z (polyDerivative matrix))
              (evalRect z (polyKernelBasis matrix invData)) (Fin.natAdd k j) col) =
          sumFin (fun j : Fin d =>
            -(Rectangular.mul eB eM row j) *
              (δ * dBs j col - Rectangular.mul dD (Rectangular.mul eM eBs) j col)) := by
        apply sumFin_congr; intro j
        have kaVal : evalRect z (polyKernelAdjoint matrix invData) row (Fin.natAdd k j) =
            -(Rectangular.mul eB eM row j) := by
          rw [evalRect_apply, polyKernelAdjoint, Rectangular.ofFn_apply, addCases_right, DensePolynomial.eval_neg]
          congr 1
          have hProd := congrArg (fun M : Rectangular Canonical k d => M row j)
            (evalRect_polyRectMul z ab invData.inverse)
          rw [evalRect_apply] at hProd
          rw [hProd, invEq]
        rw [kaVal]
        congr 1
        rw [Rectangular.mul_at, sumFin_addCases_eq]
        have s1 : sumFin (fun p : Fin k =>
            Evaluation.evalMatrix z (polyDerivative matrix) (Fin.natAdd k j) (Fin.castAdd d p) *
              evalRect z (polyKernelBasis matrix invData) (Fin.castAdd d p) col) =
            δ * dBs j col := by
          calc
            _ = sumFin (fun p : Fin k => if p = col then
                  Evaluation.evalMatrix z (polyDerivative matrix) (Fin.natAdd k j) (Fin.castAdd d p) * δ else 0) := by
                apply sumFin_congr; intro p
                rw [evalRect_apply, polyKernelBasis, Rectangular.ofFn_apply, addCases_left]
                by_cases h : p = col
                · rw [ite_eq_left h, ite_eq_left h]
                · rw [ite_eq_right h, ite_eq_right h, DensePolynomial.eval_zero, mul_zero]
            _ = Evaluation.evalMatrix z (polyDerivative matrix) (Fin.natAdd k j) (Fin.castAdd d col) * δ :=
                sumFin_ite_eq col _
            _ = δ * dBs j col := by
                dsimp only [dBs, ba]
                rw [Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply,
                  Rectangular.ofFn_apply, blockBA, Rectangular.ofFn_apply, mul_comm]
        have s2 : sumFin (fun qIdx : Fin d =>
            Evaluation.evalMatrix z (polyDerivative matrix) (Fin.natAdd k j) (Fin.natAdd k qIdx) *
              evalRect z (polyKernelBasis matrix invData) (Fin.natAdd k qIdx) col) =
            -Rectangular.mul dD (Rectangular.mul eM eBs) j col := by
          rw [Rectangular.mul_at, ← sumFin_neg]
          apply sumFin_congr; intro qIdx
          rw [evalRect_apply, polyKernelBasis, Rectangular.ofFn_apply, addCases_right,
            DensePolynomial.eval_neg, mul_neg]
          congr 1
          have hProd := congrArg (fun M : Rectangular Canonical d k => M qIdx col)
            (evalRect_polyRectMul z invData.inverse ba)
          rw [evalRect_apply] at hProd
          dsimp only [dD, bb]
          rw [hProd, invEq, Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply,
            Evaluation.evalMatrix_apply, polyDerivative, SquareMatrix.matrixOfFn_apply,
            blockBB, SquareMatrix.matrixOfFn_apply]
        rw [s1, s2]
        ring1
      rw [innerSplit]
      have splitSum : sumFin (fun j : Fin d =>
          -(Rectangular.mul eB eM row j) * (δ * dBs j col - Rectangular.mul dD (Rectangular.mul eM eBs) j col)) =
          sumFin (fun j : Fin d => -(δ * (Rectangular.mul eB eM row j * dBs j col))) +
            sumFin (fun j : Fin d =>
              Rectangular.mul eB eM row j * Rectangular.mul dD (Rectangular.mul eM eBs) j col) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro j
        ring1
      rw [splitSum, sumFin_neg, sumFin_mul_left]
      congr 1
      · congr 2
        rw [← Rectangular.mul_assoc, Rectangular.mul_at]
      · rw [Rectangular.mul_at]
    rw [part1, part2]
    ring1
  rw [expandK, SquareMatrix.Arithmetic.scale_apply, Evaluation.evalMatrix_apply z reduced]
  have mid := middleIdentity row col
  have dn := derivN row col
  rw [rhsEq] at dn
  -- Combine `dn`, `mid`, and `nZero`!
  have scaledDn : δ * ((derivative q).eval z * (reduced row col).eval z) =
      δ * (dδ * eA row col + δ * dA row col -
        (Rectangular.mul dB (Rectangular.mul eM eBs) row col +
          Rectangular.mul eB (Rectangular.mul dM eBs) row col +
          Rectangular.mul eB (Rectangular.mul eM dBs) row col)) := congrArg (δ * ·) dn
  change _ = (δ * (derivative q).eval z) * (reduced row col).eval z
  calc
    δ * (δ * dA row col - Rectangular.mul dB (Rectangular.mul eM eBs) row col -
          Rectangular.mul eB (Rectangular.mul eM dBs) row col) +
        Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul dD (Rectangular.mul eM eBs)) row col =
        δ * (dδ * eA row col + δ * dA row col -
          (Rectangular.mul dB (Rectangular.mul eM eBs) row col +
            Rectangular.mul eB (Rectangular.mul dM eBs) row col +
            Rectangular.mul eB (Rectangular.mul eM dBs) row col)) +
        (Rectangular.mul (Rectangular.mul eB eM) (Rectangular.mul dD (Rectangular.mul eM eBs)) row col +
          δ * Rectangular.mul eB (Rectangular.mul dM eBs) row col -
          dδ * Rectangular.mul eB (Rectangular.mul eM eBs) row col) -
        dδ * (δ * eA row col - Rectangular.mul eB (Rectangular.mul eM eBs) row col) := by ring1
    _ = δ * ((derivative q).eval z * (reduced row col).eval z) +
        (dδ * Rectangular.mul eB (Rectangular.mul eM eBs) row col -
          dδ * Rectangular.mul eB (Rectangular.mul eM eBs) row col) -
        dδ * 0 := by rw [← scaledDn, mid, nZero]
    _ = (δ * (derivative q).eval z) * (reduced row col).eval z := by ring1

private theorem scalarDeterminant_scale_eq {k : Nat} (c : Canonical) (matrix : SquareMatrix Canonical k) :
    Laplace.scalarDeterminant k (SquareMatrix.Arithmetic.scale c matrix) =
      c ^ k * Laplace.scalarDeterminant k matrix := by
  have eqMul : SquareMatrix.Arithmetic.scale c matrix =
      Multiplication.mul (Multiplication.scaleIdentity c) matrix := by
    apply SquareMatrix.matrix_ext
    intro row column
    rw [SquareMatrix.Arithmetic.scale_apply, Multiplication.mul_apply]
    calc
      c * matrix row column =
          sumFin (fun j : Fin k => if j = row then c * matrix j column else 0) :=
        (sumFin_ite_eq row (fun j => c * matrix j column)).symm
      _ = sumFin (fun j : Fin k => Multiplication.scaleIdentity c row j * matrix j column) := by
        apply sumFin_congr; intro j
        rw [Multiplication.scaleIdentity_apply]
        by_cases h : j = row
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
  rw [eqMul, Laplace.scalarDeterminant_mul, Laplace.scalarDeterminant_scaleIdentity]

/-- Local determinant factorization `δ(z)^k det(H(z)) = q(z)^k det(R(z)) det(D(z))` when `δ(z) ≠ 0`. -/
theorem eval_determinant_factor {n k d : Nat} (bijection : Bijection (k + d) n) (dimEq : k + d = n)
    (matrix : PolyMatrix n)
    (invData : Basic.ScaledInverseData Canonical d)
    (products : Coefficients.Products (blockBB (polyPermute bijection matrix)) invData)
    {q : Poly} {reduced : PolyMatrix k}
    (div : ExactPolyMatrixDiv (polySchurNumerator (polyPermute bijection matrix) invData) q reduced)
    (z : Canonical) (nz : invData.scalar.eval z ≠ 0) :
    (invData.scalar.eval z) ^ k * Laplace.scalarDeterminant n (Evaluation.evalMatrix z matrix) =
      (q.eval z) ^ k * Laplace.scalarDeterminant k (Evaluation.evalMatrix z reduced) *
        Laplace.scalarDeterminant d (Evaluation.evalMatrix z (blockBB (polyPermute bijection matrix))) := by
  let perm := polyPermute bijection matrix
  have permDet : Laplace.scalarDeterminant (k + d) (Evaluation.evalMatrix z perm) =
      Laplace.scalarDeterminant n (Evaluation.evalMatrix z matrix) := by
    rw [evalMatrix_polyPermute]
    exact scalarDeterminant_permute bijection dimEq (Evaluation.evalMatrix z matrix)
  rw [← permDet, evalMatrix_blocks z perm]
  let spec := products.specializations z
  let scaledInv : Inverse.Scaled.Basic.ScaledInverse (Evaluation.evalMatrix z (blockBB perm)) :=
    ⟨invData.scalar.eval z, Evaluation.evalMatrix z invData.inverse, spec.1, spec.2⟩
  rw [Laplace.scalarDeterminant_blockSchur_scaled _ _ _ _ scaledInv nz]
  have schurScaled := eval_polySchurNumerator perm invData products z nz
  have divEq := div.eval_eq z
  have sameMat : SquareMatrix.Arithmetic.scale (invData.scalar.eval z)
      (Rectangular.ofFn fun i j =>
        Evaluation.evalMatrix z (blockAA perm) i j -
          Rectangular.mul (evalRect z (blockAB perm))
            (Rectangular.mul (scaledInv.normalize nz).inverse (evalRect z (blockBA perm))) i j) =
      SquareMatrix.Arithmetic.scale (q.eval z) (Evaluation.evalMatrix z reduced) :=
    schurScaled.symm.trans divEq
  have detEq := congrArg (Laplace.scalarDeterminant k) sameMat
  rw [scalarDeterminant_scale_eq, scalarDeterminant_scale_eq] at detEq
  calc
    (invData.scalar.eval z) ^ k *
        (Laplace.scalarDeterminant k
          (Rectangular.ofFn fun i j =>
            Evaluation.evalMatrix z (blockAA perm) i j -
              Rectangular.mul (evalRect z (blockAB perm))
                (Rectangular.mul (scaledInv.normalize nz).inverse (evalRect z (blockBA perm))) i j) *
          Laplace.scalarDeterminant d (Evaluation.evalMatrix z (blockBB perm))) =
        ((invData.scalar.eval z) ^ k *
          Laplace.scalarDeterminant k
            (Rectangular.ofFn fun i j =>
              Evaluation.evalMatrix z (blockAA perm) i j -
                Rectangular.mul (evalRect z (blockAB perm))
                  (Rectangular.mul (scaledInv.normalize nz).inverse (evalRect z (blockBA perm))) i j)) *
          Laplace.scalarDeterminant d (Evaluation.evalMatrix z (blockBB perm)) := by ring1
    _ = ((q.eval z) ^ k * Laplace.scalarDeterminant k (Evaluation.evalMatrix z reduced)) *
          Laplace.scalarDeterminant d (Evaluation.evalMatrix z (blockBB perm)) := by rw [detEq]

set_option genInjectivity false in
/-- Multiplicity positivity, dimension-partition and real-scalar endpoint positivity laws for a Schur complement. -/
structure SchurComplementLaws (n : Nat) (lower upper : Rational) (multiplicity complement : Nat)
    (invData : Basic.ScaledInverseData Canonical complement) : Prop where
  /-- Positive multiplicity witness. -/
  multiplicity_pos : 0 < multiplicity
  /-- Partition dimension equality. -/
  dim_eq : multiplicity + complement = n
  /-- Real-valued scalar polynomial proof for `δ`. -/
  scalarReal : IsRealPoly invData.scalar
  /-- Positive `δ` at `lower`. -/
  scalarPosLower : 0 < (invData.scalar.eval ⟨lower, 0⟩).re
  /-- Positive `δ` at `upper`. -/
  scalarPosUpper : 0 < (invData.scalar.eval ⟨upper, 0⟩).re

set_option genInjectivity false in
/-- Block permutation `(k, d)`, certified scaled inverse `(δ, M)` of the complementary block `D`,
positive endpoint signs of `δ`, and constant-inertia clearance of `D` on `[lower, upper]`. -/
structure SchurComplement {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) where
  /-- Crossing multiplicity (size of the vanishing Schur block). -/
  multiplicity : Nat
  /-- Complementary invertible block dimension. -/
  complement : Nat
  /-- Explicit index bijection placing the vanishing block first. -/
  bijection : Bijection (multiplicity + complement) n
  /-- Certified polynomial scaled inverse of the complementary block `D`. -/
  invData : Basic.ScaledInverseData Canonical complement
  /-- Coefficientwise proof that `invData` is a two-sided scaled inverse of `D`. -/
  invProducts : Coefficients.Products (blockBB (polyPermute bijection piece.entries)) invData
  /-- Constant-inertia clearance of the complementary block `D` on `[lower, upper]`. -/
  complementClear : IntervalClearance
    ⟨piece.start, piece.stop, blockBB (polyPermute bijection piece.entries)⟩
    (blockBB_hermitian (polyPermute_hermitian bijection hermitian)) lower upper ordered
  /-- Multiplicity positivity, dimension-partition and endpoint scalar positivity laws. -/
  laws : SchurComplementLaws n lower upper multiplicity complement invData

constructive_injectivity SchurComplement

namespace SchurComplement

/-- Positive multiplicity witness. -/
theorem multiplicity_pos {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (schur : SchurComplement piece hermitian lower upper ordered) : 0 < schur.multiplicity :=
  schur.laws.multiplicity_pos

/-- Partition dimension equality. -/
theorem dim_eq {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (schur : SchurComplement piece hermitian lower upper ordered) :
    schur.multiplicity + schur.complement = n :=
  schur.laws.dim_eq

/-- Real-valued scalar polynomial proof for `δ`. -/
theorem scalarReal {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (schur : SchurComplement piece hermitian lower upper ordered) : IsRealPoly schur.invData.scalar :=
  schur.laws.scalarReal

/-- Positive `δ` at `lower`. -/
theorem scalarPosLower {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (schur : SchurComplement piece hermitian lower upper ordered) :
    0 < (schur.invData.scalar.eval ⟨lower, 0⟩).re :=
  schur.laws.scalarPosLower

/-- Positive `δ` at `upper`. -/
theorem scalarPosUpper {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (schur : SchurComplement piece hermitian lower upper ordered) :
    0 < (schur.invData.scalar.eval ⟨upper, 0⟩).re :=
  schur.laws.scalarPosUpper

end SchurComplement

set_option genInjectivity false in
/-- Squarefree real crossing factor `q` together with its opposite endpoint signs across `[lower, upper]`. -/
structure CrossingFactor (lower upper : Rational) where
  /-- Squarefree real factor `q` whose sign changes across `[lower, upper]`. -/
  factor : Poly
  /-- Real-valued polynomial proof for `q`. -/
  factorReal : IsRealPoly factor
  /-- Crossing direction of `q`: `true` means `q(lower) < 0 < q(upper)`, `false` means `q(upper) < 0 < q(lower)`. -/
  factorRising : Bool
  /-- Sign certificate of `q` at the two endpoints. -/
  factorSigns :
    if factorRising then (factor.eval ⟨lower, 0⟩).re < 0 ∧ 0 < (factor.eval ⟨upper, 0⟩).re
    else 0 < (factor.eval ⟨lower, 0⟩).re ∧ (factor.eval ⟨upper, 0⟩).re < 0

constructive_injectivity CrossingFactor

set_option genInjectivity false in
/-- Certified local principal-block transverse crossing model on `[lower, upper]` for a Hermitian piece.

The model retains the complementary block Schur data `(k, d, δ, M)`, the sign-changing real factor `q`
dividing the Schur numerator `N = δ A - B M B* = q R`, and constant-inertia clearance of `R` over `[lower, upper]`. -/
structure TransverseModel {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) where
  /-- Block permutation, certified scaled inverse, and constant-inertia clearance of `D`. -/
  schur : SchurComplement piece hermitian lower upper ordered
  /-- Sign-changing real crossing factor `q` on `[lower, upper]`. -/
  crossing : CrossingFactor lower upper
  /-- Reduced polynomial crossing-form matrix `R` satisfying `N = q * R`. -/
  reduced : PolyMatrix schur.multiplicity
  /-- Coefficientwise proof of exact division `N = q * R`. -/
  exactDiv : ExactPolyMatrixDiv
    (polySchurNumerator (polyPermute schur.bijection piece.entries) schur.invData) crossing.factor reduced
  /-- Hermitian certificate for the reduced matrix piece `R`. -/
  reducedHermitian : CoefficientHermitian ⟨piece.start, piece.stop, reduced⟩
  /-- Constant-inertia clearance of the reduced crossing matrix `R` on `[lower, upper]`. -/
  reducedClear : IntervalClearance ⟨piece.start, piece.stop, reduced⟩ reducedHermitian lower upper ordered

constructive_injectivity TransverseModel

namespace TransverseModel

/-- Retained Hermitian diagonalization of the reduced crossing matrix `R` at `upper`. -/
@[expose] def reducedDiag {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) :
    Diagonalization (RawPiece.eval ⟨piece.start, piece.stop, model.reduced⟩ upper) :=
  Diagonalization.build _ (RawPiece.eval_hermitian _ model.reducedHermitian upper)

/-- Number of eigenvalues crossing upward (`-` to `+`) across `[lower, upper]`. -/
@[expose] def upward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) : Nat :=
  if model.crossing.factorRising then model.reducedDiag.signCounts.positive
  else model.reducedDiag.signCounts.negative

/-- Number of eigenvalues crossing downward (`+` to `-`) across `[lower, upper]`. -/
@[expose] def downward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) : Nat :=
  if model.crossing.factorRising then model.reducedDiag.signCounts.negative
  else model.reducedDiag.signCounts.positive

/-- Signed local spectral flow contribution `upward - downward`. -/
@[expose] def signedJump {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) : Int :=
  (model.upward : Int) - (model.downward : Int)

/-- Upward and downward crossing counts sum to the crossing multiplicity `k`. -/
theorem upward_add_downward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) :
    model.upward + model.downward = model.schur.multiplicity := by
  have zeroEq : model.reducedDiag.signCounts.zero = 0 :=
    model.reducedClear.zero_count_at upper ⟨ordered, Basic.le_refl _⟩
  have total := model.reducedDiag.signCounts_total
  unfold upward downward
  cases model.crossing.factorRising with
  | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      omega0
  | false =>
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      omega0

private theorem endpoint_signCounts_decomp {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) (t : Rational)
    (deltaPos : 0 < (model.schur.invData.scalar.eval ⟨t, 0⟩).re) :
    let permPiece : RawPiece (model.schur.multiplicity + model.schur.complement) :=
      ⟨piece.start, piece.stop, polyPermute model.schur.bijection piece.entries⟩
    let permHerm := polyPermute_hermitian model.schur.bijection hermitian
    let dPiece : RawPiece model.schur.complement := ⟨piece.start, piece.stop, blockBB permPiece.entries⟩
    let dHerm := blockBB_hermitian permHerm
    let rPiece : RawPiece model.schur.multiplicity := ⟨piece.start, piece.stop, model.reduced⟩
    let hDiag := Diagonalization.build (piece.eval t) (piece.eval_hermitian hermitian t)
    let dDiag := Diagonalization.build (dPiece.eval t) (dPiece.eval_hermitian dHerm t)
    let rDiag := Diagonalization.build (rPiece.eval t) (rPiece.eval_hermitian model.reducedHermitian t)
    (0 < (model.crossing.factor.eval ⟨t, 0⟩).re →
      hDiag.signCounts = SignCounts.add rDiag.signCounts dDiag.signCounts) ∧
    ((model.crossing.factor.eval ⟨t, 0⟩).re < 0 →
      hDiag.signCounts = SignCounts.add
        ⟨rDiag.signCounts.negative, rDiag.signCounts.positive, rDiag.signCounts.zero⟩ dDiag.signCounts) := by
  dsimp only
  let permPiece : RawPiece (model.schur.multiplicity + model.schur.complement) :=
    ⟨piece.start, piece.stop, polyPermute model.schur.bijection piece.entries⟩
  let permHerm := polyPermute_hermitian model.schur.bijection hermitian
  let dPiece : RawPiece model.schur.complement := ⟨piece.start, piece.stop, blockBB permPiece.entries⟩
  let dHerm := blockBB_hermitian permHerm
  let rPiece : RawPiece model.schur.multiplicity := ⟨piece.start, piece.stop, model.reduced⟩
  let hDiag := Diagonalization.build (piece.eval t) (piece.eval_hermitian hermitian t)
  let dDiag := Diagonalization.build (dPiece.eval t) (dPiece.eval_hermitian dHerm t)
  let rDiag := Diagonalization.build (rPiece.eval t) (rPiece.eval_hermitian model.reducedHermitian t)
  have deltaEq : model.schur.invData.scalar.eval ⟨t, 0⟩ = ⟨(model.schur.invData.scalar.eval ⟨t, 0⟩).re, 0⟩ :=
    model.schur.scalarReal.eval_eq_real t
  have deltaNe : model.schur.invData.scalar.eval ⟨t, 0⟩ ≠ 0 := by
    intro eq0
    have re0 : (model.schur.invData.scalar.eval ⟨t, 0⟩).re = 0 := by rw [eq0]; rfl
    rw [re0] at deltaPos
    exact (by decide : ¬ (0 : Rational) < 0) deltaPos
  have factorEq : model.crossing.factor.eval ⟨t, 0⟩ = ⟨(model.crossing.factor.eval ⟨t, 0⟩).re, 0⟩ :=
    model.crossing.factorReal.eval_eq_real t
  let spec := model.schur.invProducts.specializations ⟨t, 0⟩
  let scaledInv : Inverse.Scaled.Basic.ScaledInverse (dPiece.eval t) :=
    ⟨model.schur.invData.scalar.eval ⟨t, 0⟩, Evaluation.evalMatrix ⟨t, 0⟩ model.schur.invData.inverse, spec.1, spec.2⟩
  let unitInv := scaledInv.normalize deltaNe
  let aaMat := Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permPiece.entries)
  let abMat := evalRect ⟨t, 0⟩ (blockAB permPiece.entries)
  let schurMat : SquareMatrix Canonical model.schur.multiplicity :=
    Rectangular.ofFn fun i j =>
      aaMat i j - Rectangular.mul abMat (Rectangular.mul unitInv.inverse (rectangularAdjoint abMat)) i j
  have aaHerm : IsHermitian aaMat :=
    RawPiece.eval_hermitian ⟨piece.start, piece.stop, blockAA permPiece.entries⟩ (blockAA_hermitian permHerm) t
  have schurHerm : IsHermitian schurMat :=
    blockSchur_hermitian aaMat abMat (dPiece.eval t) aaHerm (dPiece.eval_hermitian dHerm t) unitInv rfl
  let schurDiag := Diagonalization.build schurMat schurHerm
  have permEq : permPiece.eval t = permuteMatrix model.schur.bijection (piece.eval t) :=
    evalMatrix_polyPermute model.schur.bijection piece.entries ⟨t, 0⟩
  have permBlocks : permPiece.eval t = Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t) := by
    have b := evalMatrix_blocks ⟨t, 0⟩ permPiece.entries
    rw [eval_blockBA_eq_adjoint_blockAB permHerm t] at b
    exact b
  let permDiag := Diagonalization.build (Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t))
    (permBlocks ▸ permPiece.eval_hermitian permHerm t)
  have hPermCounts : hDiag.signCounts = permDiag.signCounts := by
    have pEq : permuteMatrix model.schur.bijection (piece.eval t) =
        Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t) := permEq.symm.trans permBlocks
    have c1 := Diagonalization.signCounts_permute model.schur.bijection model.schur.dim_eq
      (piece.eval_hermitian hermitian t) hDiag (pEq.symm ▸ permDiag)
    have transp : ∀ {A B : SquareMatrix Canonical (model.schur.multiplicity + model.schur.complement)}
        (eq : A = B) (d : Diagonalization A), (eq ▸ d).signCounts = d.signCounts := by
      intro A B eq d; cases eq; rfl
    rw [transp pEq.symm permDiag] at c1
    exact c1.symm
  have schurSplit : permDiag.signCounts = SignCounts.add schurDiag.signCounts dDiag.signCounts :=
    Diagonalization.signCounts_blockSchur aaMat abMat (dPiece.eval t) aaHerm
      (dPiece.eval_hermitian dHerm t) unitInv rfl permDiag schurDiag dDiag
  have scaleRel : SquareMatrix.Arithmetic.scale (⟨(model.schur.invData.scalar.eval ⟨t, 0⟩).re, 0⟩ : Canonical)
      schurMat =
      SquareMatrix.Arithmetic.scale (⟨(model.crossing.factor.eval ⟨t, 0⟩).re, 0⟩ : Canonical) (rPiece.eval t) := by
    have s1 := eval_polySchurNumerator permPiece.entries model.schur.invData model.schur.invProducts ⟨t, 0⟩ deltaNe
    rw [eval_blockBA_eq_adjoint_blockAB permHerm t] at s1
    have s2 := model.exactDiv.eval_eq ⟨t, 0⟩
    rw [← deltaEq, ← factorEq]
    exact s1.symm.trans s2
  have schurCountEq :
      (Diagonalization.build
        (SquareMatrix.Arithmetic.scale (⟨(model.schur.invData.scalar.eval ⟨t, 0⟩).re, 0⟩ : Canonical) schurMat)
        (isHermitian_scale_real schurHerm _)).signCounts = schurDiag.signCounts :=
    Diagonalization.signCounts_scale_pos schurHerm deltaPos schurDiag _
  constructor
  · intro qPos
    have rScaleCount :
        (Diagonalization.build
          (SquareMatrix.Arithmetic.scale (⟨(model.crossing.factor.eval ⟨t, 0⟩).re, 0⟩ : Canonical) (rPiece.eval t))
          (isHermitian_scale_real (rPiece.eval_hermitian model.reducedHermitian t) _)).signCounts =
          rDiag.signCounts :=
      Diagonalization.signCounts_scale_pos (rPiece.eval_hermitian model.reducedHermitian t) qPos rDiag _
    have sameScaled :
        (Diagonalization.build
          (SquareMatrix.Arithmetic.scale (⟨(model.schur.invData.scalar.eval ⟨t, 0⟩).re, 0⟩ : Canonical) schurMat)
          (isHermitian_scale_real schurHerm _)).signCounts =
        (Diagonalization.build
          (SquareMatrix.Arithmetic.scale (⟨(model.crossing.factor.eval ⟨t, 0⟩).re, 0⟩ : Canonical) (rPiece.eval t))
          (isHermitian_scale_real (rPiece.eval_hermitian model.reducedHermitian t) _)).signCounts :=
      signCounts_eq_of_matrix_eq scaleRel _ _
    rw [hPermCounts, schurSplit, ← schurCountEq, sameScaled, rScaleCount]
  · intro qNeg
    have rScaleCount :
        (Diagonalization.build
          (SquareMatrix.Arithmetic.scale (⟨(model.crossing.factor.eval ⟨t, 0⟩).re, 0⟩ : Canonical) (rPiece.eval t))
          (isHermitian_scale_real (rPiece.eval_hermitian model.reducedHermitian t) _)).signCounts =
          ⟨rDiag.signCounts.negative, rDiag.signCounts.positive, rDiag.signCounts.zero⟩ :=
      Diagonalization.signCounts_scale_neg (rPiece.eval_hermitian model.reducedHermitian t) qNeg rDiag _
    have sameScaled :
        (Diagonalization.build
          (SquareMatrix.Arithmetic.scale (⟨(model.schur.invData.scalar.eval ⟨t, 0⟩).re, 0⟩ : Canonical) schurMat)
          (isHermitian_scale_real schurHerm _)).signCounts =
        (Diagonalization.build
          (SquareMatrix.Arithmetic.scale (⟨(model.crossing.factor.eval ⟨t, 0⟩).re, 0⟩ : Canonical) (rPiece.eval t))
          (isHermitian_scale_real (rPiece.eval_hermitian model.reducedHermitian t) _)).signCounts :=
      signCounts_eq_of_matrix_eq scaleRel _ _
    rw [hPermCounts, schurSplit, ← schurCountEq, sameScaled, rScaleCount]

/-- Local spectral-flow jump law: `negInertia(H(lower)) - negInertia(H(upper)) = upward - downward`. -/
theorem local_jump {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) :
    ((Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.negative : Int) -
      ((Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.negative : Int) =
      model.signedJump := by
  have decompLower := model.endpoint_signCounts_decomp lower model.schur.scalarPosLower
  have decompUpper := model.endpoint_signCounts_decomp upper model.schur.scalarPosUpper
  have dConst := model.schur.complementClear.signCounts_endpoints
  have rConst := model.reducedClear.signCounts_endpoints
  have hSigns := model.crossing.factorSigns
  unfold signedJump upward downward reducedDiag
  cases hDir : model.crossing.factorRising with
  | true =>
      rw [hDir] at hSigns
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have cL := decompLower.2 hSigns.1
      have cU := decompUpper.1 hSigns.2
      rw [cL, cU]
      unfold SignCounts.add
      dsimp only
      rw [dConst, rConst]
      omega0
  | false =>
      rw [hDir] at hSigns
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      have cL := decompLower.1 hSigns.1
      have cU := decompUpper.2 hSigns.2
      rw [cL, cU]
      unfold SignCounts.add
      dsimp only
      rw [dConst, rConst]
      omega0

/-- The left boundary matrix of a certified `TransverseModel` has zero Hermitian nullity. -/
theorem lower_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.zero = 0 := by
  have decomp := model.endpoint_signCounts_decomp lower model.schur.scalarPosLower
  have dZero := model.schur.complementClear.zero_count_at lower ⟨Basic.le_refl _, ordered⟩
  have rZero := model.reducedClear.zero_count_at lower ⟨Basic.le_refl _, ordered⟩
  have hSigns := model.crossing.factorSigns
  cases hDir : model.crossing.factorRising with
  | true =>
      rw [hDir] at hSigns
      rw [decomp.2 hSigns.1]
      change _ + _ = 0
      rw [rZero, dZero]
  | false =>
      rw [hDir] at hSigns
      rw [decomp.1 hSigns.1]
      change _ + _ = 0
      rw [rZero, dZero]

/-- The right boundary matrix of a certified `TransverseModel` has zero Hermitian nullity. -/
theorem upper_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.zero = 0 := by
  have decomp := model.endpoint_signCounts_decomp upper model.schur.scalarPosUpper
  have dZero := model.schur.complementClear.zero_count_at upper ⟨ordered, Basic.le_refl _⟩
  have rZero := model.reducedClear.zero_count_at upper ⟨ordered, Basic.le_refl _⟩
  have hSigns := model.crossing.factorSigns
  cases hDir : model.crossing.factorRising with
  | true =>
      rw [hDir] at hSigns
      rw [decomp.1 hSigns.2]
      change _ + _ = 0
      rw [rZero, dZero]
  | false =>
      rw [hDir] at hSigns
      rw [decomp.2 hSigns.2]
      change _ + _ = 0
      rw [rZero, dZero]

end TransverseModel

end Purelib.LinearAlgebra.SpectralFlow.Crossings
