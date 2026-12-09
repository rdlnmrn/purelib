module

public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Inventory
public import Purelib.LinearAlgebra.SpectralFlow.Computation
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-! Higher-order isolated crossings, mixed-order iterated Schur peeling, and `prepareIsolated`. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Crossings

open Purelib.Data
open Purelib.Algebra.Field (ExplicitField)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical conj)
open Purelib.Data.Fin (Bijection)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Derivative (derivative)

/-! ## 1. Polynomial powers and exact matrix power divisibility -/

/-- Repeated polynomial multiplication `q^m` with `q^0 = 1`. -/
@[expose] def polyPow (q : Poly) : Nat → Poly
  | 0 => DensePolynomial.constant 1
  | m + 1 => q * polyPow q m

/-- Evaluating `polyPow q m` at `z` equals `(q.eval z) ^ m`. -/
theorem eval_polyPow (q : Poly) (m : Nat) (z : Canonical) :
    (polyPow q m).eval z = (q.eval z) ^ m := by
  induction m with
  | zero =>
      unfold polyPow
      rw [DensePolynomial.eval_constant]
      rfl
  | succ k ih =>
      unfold polyPow
      rw [DensePolynomial.eval_mul, ih, pow_succ]
      ring1

/-- Any natural power of a real Gaussian polynomial is real-valued on the real line. -/
theorem isRealPoly_polyPow {q : Poly} (hReal : IsRealPoly q) (m : Nat) :
    IsRealPoly (polyPow q m) := by
  have evalZero : ∀ z : Canonical, (polyPow q m - Conjugate.polynomial (polyPow q m)).eval z = 0 := by
    intro z
    rw [DensePolynomial.eval_sub, Conjugate.eval, eval_polyPow, eval_polyPow]
    have hq : q.eval z = (q.eval z.conj).conj := by
      have hz := DensePolynomial.eval_eq_zero_of_isZero hReal z
      rw [DensePolynomial.eval_sub, Conjugate.eval] at hz
      calc
        q.eval z = (q.eval z - (q.eval z.conj).conj) + (q.eval z.conj).conj := by ring1
        _ = 0 + (q.eval z.conj).conj := by rw [hz]
        _ = (q.eval z.conj).conj := zero_add _
    have conjPow : ∀ (w : Canonical) (k : Nat), (w ^ k).conj = w.conj ^ k := by
      intro w k
      induction k with
      | zero => rfl
      | succ j ih =>
          rw [pow_succ, pow_succ]
          have cm : ∀ a b : Canonical, (a * b).conj = a.conj * b.conj := fun a b => by
            apply Gaussian.Basic.ext
            · change a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im); ring1
            · change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re; ring1
          rw [cm, ih]
    rw [conjPow, ← hq]
    ring1
  have normEq := Purelib.Polynomial.Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
    (DensePolynomial.normalize_normalize (polyPow q m - Conjugate.polynomial (polyPow q m)))
    (DensePolynomial.normalize_normalize (0 : Poly))
    (fun z => by
      rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_zero]
      exact evalZero z)
  have normZero : (polyPow q m - Conjugate.polynomial (polyPow q m)).normalize = ⟨[]⟩ := normEq
  unfold IsRealPoly DensePolynomial.isZero
  rw [normZero]
  rfl

/-- Exact entrywise divisibility `numerator = q^order * quotient`. -/
@[expose] def ExactPolyMatrixPowDiv {k : Nat} (numerator : PolyMatrix k) (q : Poly) (order : Nat)
    (quotient : PolyMatrix k) : Prop :=
  ExactPolyMatrixDiv numerator (polyPow q order) quotient

/-- Exact power divisibility specializes to `(q.eval z)^order`-scaling at every Gaussian point. -/
theorem ExactPolyMatrixPowDiv.eval_eq {k : Nat} {numerator quotient : PolyMatrix k}
    {q : Poly} {order : Nat}
    (div : ExactPolyMatrixPowDiv numerator q order quotient) (z : Canonical) :
    Evaluation.evalMatrix z numerator =
      SquareMatrix.Arithmetic.scale ((q.eval z) ^ order) (Evaluation.evalMatrix z quotient) := by
  rw [← eval_polyPow]
  exact ExactPolyMatrixDiv.eval_eq div z

/-- Maximum polynomial degree across all entries of a polynomial matrix. -/
@[expose] def maxEntryDegree {k : Nat} (matrix : PolyMatrix k) : Nat :=
  let entries : List Poly := (List.ofFn fun r : Fin k => List.ofFn fun c : Fin k => matrix r c).flatten
  entries.foldl (fun acc p => Nat.max acc p.natDegree) 0

/-- Find the highest exact power `1 ≤ order ≤ maxOrder` of `q` dividing every entry of `numerator`. -/
def maxPolyMatrixDiv {k : Nat} (numerator : PolyMatrix k) (q : Poly) (maxOrder : Nat) :
    Option ((order : Nat) ×' (0 < order) ×' (quotient : PolyMatrix k) ×'
      ExactPolyMatrixPowDiv numerator q order quotient) :=
  let rec go (best : Option ((order : Nat) ×' (0 < order) ×' (quotient : PolyMatrix k) ×'
      ExactPolyMatrixPowDiv numerator q order quotient)) (nextOrder remaining : Nat)
      (hPos : 0 < nextOrder) :
      Option ((order : Nat) ×' (0 < order) ×' (quotient : PolyMatrix k) ×'
        ExactPolyMatrixPowDiv numerator q order quotient) :=
    match remaining with
    | 0 => best
    | rem + 1 =>
        match dividePolyMatrixCertified numerator (polyPow q nextOrder) with
        | none => best
        | some ⟨quot, div⟩ => go (some ⟨nextOrder, hPos, quot, div⟩) (nextOrder + 1) rem (Nat.zero_lt_succ _)
  go none 1 maxOrder (Nat.zero_lt_succ 0)

/-! ## 2. Sign laws for rational powers and real-scaled Hermitian matrices -/

/-- A positive rational raised to any natural power is strictly positive. -/
private theorem rat_pow_pos_of_pos {x : Rational} (hx : 0 < x) : ∀ (m : Nat), 0 < x ^ m
  | 0 => by rw [pow_zero]; decide
  | k + 1 => by
      rw [pow_succ]
      exact mul_pos_direct (rat_pow_pos_of_pos hx k) hx

/-- Parity sign of a negative rational raised to a natural power: positive for even `m`, negative for odd `m`. -/
private theorem rat_pow_neg_sign {x : Rational} (hx : x < 0) :
    ∀ (m : Nat), (m % 2 = 0 → 0 < x ^ m) ∧ (m % 2 = 1 → x ^ m < 0)
  | 0 => ⟨fun _ => by rw [pow_zero]; decide, fun h => by omega0⟩
  | k + 1 => by
      have ih := rat_pow_neg_sign hx k
      constructor
      · intro hEven
        have hkOdd : k % 2 = 1 := by omega0
        have hPrev := ih.2 hkOdd
        rw [pow_succ]
        have neg1 : 0 < -(x ^ k) := by
          have h := neg_lt_neg_direct hPrev; rwa [neg_zero] at h
        have neg2 : 0 < -x := by
          have h := neg_lt_neg_direct hx; rwa [neg_zero] at h
        exact (mul_pos_direct neg1 neg2).trans_eq (by ring1)
      · intro hOdd
        have hkEven : k % 2 = 0 := by omega0
        have hPrev := ih.1 hkEven
        rw [pow_succ]
        have neg2 : 0 < -x := by
          have h := neg_lt_neg_direct hx; rwa [neg_zero] at h
        have posProd : 0 < x ^ k * (-x) := mul_pos_direct hPrev neg2
        have negProd := neg_lt_neg_direct posProd
        rw [neg_zero] at negProd
        exact negProd.trans_eq' (by ring1)

/-- Strict sign of `(q.eval ⟨t, 0⟩).re ^ m` determined by the sign of `(q.eval ⟨t, 0⟩).re` and parity of `m`. -/
private theorem real_poly_pow_eval_re {q : Poly} (qReal : IsRealPoly q) (m : Nat) (t : Rational) :
    ((q.eval ⟨t, 0⟩) ^ m) = ⟨((q.eval ⟨t, 0⟩).re) ^ m, 0⟩ := by
  have qEq := qReal.eval_eq_real t
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ, ih, qEq]
      apply Gaussian.Basic.ext
      · change (q.eval ⟨t, 0⟩).re ^ k * (q.eval ⟨t, 0⟩).re - 0 * 0 = (q.eval ⟨t, 0⟩).re ^ (k + 1)
        rw [pow_succ]; ring1
      · change (q.eval ⟨t, 0⟩).re ^ k * 0 + 0 * (q.eval ⟨t, 0⟩).re = 0
        ring1

/-- Pointwise Hermitian inertia splitting under a block-Schur exact power factorization `N = q^m * R`. -/
private theorem point_schur_pow_signCounts {n k d : Nat} {piece : RawPiece n}
    (hermitian : CoefficientHermitian piece) (dim_eq : k + d = n) (bijection : Bijection (k + d) n)
    (invData : Basic.ScaledInverseData Canonical d)
    (invProducts : Coefficients.Products (blockBB (polyPermute bijection piece.entries)) invData)
    (scalarReal : IsRealPoly invData.scalar)
    {q : Poly} (qReal : IsRealPoly q) (order : Nat) {reduced : PolyMatrix k}
    (exactDiv : ExactPolyMatrixPowDiv
      (polySchurNumerator (polyPermute bijection piece.entries) invData) q order reduced)
    (reducedHermitian : CoefficientHermitian ⟨piece.start, piece.stop, reduced⟩)
    (t : Rational) (dPos : 0 < (invData.scalar.eval ⟨t, 0⟩).re) :
    let dPiece : RawPiece d := ⟨piece.start, piece.stop, blockBB (polyPermute bijection piece.entries)⟩
    let dHerm := blockBB_hermitian (polyPermute_hermitian bijection hermitian)
    let rPiece : RawPiece k := ⟨piece.start, piece.stop, reduced⟩
    let hD := Diagonalization.build (piece.eval t) (piece.eval_hermitian hermitian t)
    let dD := Diagonalization.build (dPiece.eval t) (dPiece.eval_hermitian dHerm t)
    let rD := Diagonalization.build (rPiece.eval t) (rPiece.eval_hermitian reducedHermitian t)
    (0 < ((q.eval ⟨t, 0⟩).re) ^ order → hD.signCounts = SignCounts.add rD.signCounts dD.signCounts) ∧
    (((q.eval ⟨t, 0⟩).re) ^ order < 0 → hD.signCounts = SignCounts.add
      ⟨rD.signCounts.negative, rD.signCounts.positive, rD.signCounts.zero⟩ dD.signCounts) := by
  let permPiece : RawPiece (k + d) := ⟨piece.start, piece.stop, polyPermute bijection piece.entries⟩
  let permHerm := polyPermute_hermitian bijection hermitian
  let dPiece : RawPiece d := ⟨piece.start, piece.stop, blockBB permPiece.entries⟩
  let dHerm := blockBB_hermitian permHerm
  let rPiece : RawPiece k := ⟨piece.start, piece.stop, reduced⟩
  let hD := Diagonalization.build (piece.eval t) (piece.eval_hermitian hermitian t)
  let dD := Diagonalization.build (dPiece.eval t) (dPiece.eval_hermitian dHerm t)
  let rD := Diagonalization.build (rPiece.eval t) (rPiece.eval_hermitian reducedHermitian t)
  have deltaEq : invData.scalar.eval ⟨t, 0⟩ = ⟨(invData.scalar.eval ⟨t, 0⟩).re, 0⟩ := scalarReal.eval_eq_real t
  have deltaNe : invData.scalar.eval ⟨t, 0⟩ ≠ 0 := by
    intro eq0
    have re0 : (invData.scalar.eval ⟨t, 0⟩).re = 0 := by rw [eq0]; rfl
    rw [re0] at dPos
    exact (by decide : ¬ (0 : Rational) < 0) dPos
  have qPowEq : (q.eval ⟨t, 0⟩) ^ order = ⟨((q.eval ⟨t, 0⟩).re) ^ order, 0⟩ :=
    real_poly_pow_eval_re qReal order t
  let spec := invProducts.specializations ⟨t, 0⟩
  let scaledInv : Matrix.Inverse.Scaled.Basic.ScaledInverse (dPiece.eval t) :=
    ⟨invData.scalar.eval ⟨t, 0⟩, Evaluation.evalMatrix ⟨t, 0⟩ invData.inverse, spec.1, spec.2⟩
  let unitInv := scaledInv.normalize deltaNe
  let aaMat := Evaluation.evalMatrix ⟨t, 0⟩ (blockAA permPiece.entries)
  let abMat := evalRect ⟨t, 0⟩ (blockAB permPiece.entries)
  let schurMat : SquareMatrix Canonical k :=
    Rectangular.ofFn fun i j =>
      aaMat i j - Rectangular.mul abMat (Rectangular.mul unitInv.inverse (rectangularAdjoint abMat)) i j
  have aaHerm : IsHermitian aaMat :=
    RawPiece.eval_hermitian ⟨piece.start, piece.stop, blockAA permPiece.entries⟩ (blockAA_hermitian permHerm) t
  have schurHerm : IsHermitian schurMat :=
    blockSchur_hermitian aaMat abMat (dPiece.eval t) aaHerm (dPiece.eval_hermitian dHerm t) unitInv rfl
  let schurDiag := Diagonalization.build schurMat schurHerm
  have permEq : permPiece.eval t = permuteMatrix bijection (piece.eval t) :=
    evalMatrix_polyPermute bijection piece.entries ⟨t, 0⟩
  have permBlocks : permPiece.eval t = Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t) := by
    have b := evalMatrix_blocks ⟨t, 0⟩ permPiece.entries
    rw [eval_blockBA_eq_adjoint_blockAB permHerm t] at b
    exact b
  let permDiag := Diagonalization.build (Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t))
    (permBlocks ▸ permPiece.eval_hermitian permHerm t)
  have hPermCounts : hD.signCounts = permDiag.signCounts := by
    have pEq : permuteMatrix bijection (piece.eval t) =
        Blocks.block aaMat abMat (rectangularAdjoint abMat) (dPiece.eval t) := permEq.symm.trans permBlocks
    have c1 := Diagonalization.signCounts_permute bijection dim_eq
      (piece.eval_hermitian hermitian t) hD (pEq.symm ▸ permDiag)
    have transp : ∀ {A B : SquareMatrix Canonical (k + d)}
        (eq : A = B) (diag : Diagonalization A), (eq ▸ diag).signCounts = diag.signCounts := by
      intro A B eq diag; cases eq; rfl
    rw [transp pEq.symm permDiag] at c1
    exact c1.symm
  have schurSplit : permDiag.signCounts = SignCounts.add schurDiag.signCounts dD.signCounts :=
    Diagonalization.signCounts_blockSchur aaMat abMat (dPiece.eval t) aaHerm
      (dPiece.eval_hermitian dHerm t) unitInv rfl permDiag schurDiag dD
  have scaleRel : SquareMatrix.Arithmetic.scale (⟨(invData.scalar.eval ⟨t, 0⟩).re, 0⟩ : Canonical) schurMat =
      SquareMatrix.Arithmetic.scale (⟨((q.eval ⟨t, 0⟩).re) ^ order, 0⟩ : Canonical) (rPiece.eval t) := by
    have s1 := eval_polySchurNumerator permPiece.entries invData invProducts ⟨t, 0⟩ deltaNe
    rw [eval_blockBA_eq_adjoint_blockAB permHerm t] at s1
    have s2 := exactDiv.eval_eq ⟨t, 0⟩
    rw [← deltaEq, ← qPowEq]
    exact s1.symm.trans s2
  have schurCountEq := Diagonalization.signCounts_scale_pos schurHerm dPos schurDiag
    (Diagonalization.build _ (isHermitian_scale_real schurHerm (invData.scalar.eval ⟨t, 0⟩).re))
  have sameScaled : ∀ (hA : IsHermitian _) (hB : IsHermitian _),
      (Diagonalization.build
        (SquareMatrix.Arithmetic.scale (⟨(invData.scalar.eval ⟨t, 0⟩).re, 0⟩ : Canonical) schurMat) hA).signCounts =
      (Diagonalization.build
        (SquareMatrix.Arithmetic.scale (⟨((q.eval ⟨t, 0⟩).re) ^ order, 0⟩ : Canonical)
          (rPiece.eval t)) hB).signCounts :=
    fun hA hB => signCounts_eq_of_matrix_eq scaleRel hA hB
  constructor
  · intro qPos
    have rScale := Diagonalization.signCounts_scale_pos (rPiece.eval_hermitian reducedHermitian t) qPos rD
      (Diagonalization.build _ (isHermitian_scale_real (rPiece.eval_hermitian reducedHermitian t) _))
    rw [hPermCounts, schurSplit, ← schurCountEq,
      sameScaled (isHermitian_scale_real schurHerm _)
        (isHermitian_scale_real (rPiece.eval_hermitian reducedHermitian t) _),
      rScale]
  · intro qNeg
    have rScale := Diagonalization.signCounts_scale_neg (rPiece.eval_hermitian reducedHermitian t) qNeg rD
      (Diagonalization.build _ (isHermitian_scale_real (rPiece.eval_hermitian reducedHermitian t) _))
    rw [hPermCounts, schurSplit, ← schurCountEq,
      sameScaled (isHermitian_scale_real schurHerm _)
        (isHermitian_scale_real (rPiece.eval_hermitian reducedHermitian t) _),
      rScale]

/-- Determinant factorization for an exact power Schur division `N = q^order * R`. -/
theorem eval_determinant_pow_factor {n k d : Nat} (bijection : Bijection (k + d) n) (dimEq : k + d = n)
    (matrix : PolyMatrix n)
    (invData : Basic.ScaledInverseData Canonical d)
    (products : Coefficients.Products (blockBB (polyPermute bijection matrix)) invData)
    {q : Poly} {order : Nat} {reduced : PolyMatrix k}
    (div : ExactPolyMatrixPowDiv (polySchurNumerator (polyPermute bijection matrix) invData) q order reduced)
    (z : Canonical) (nz : invData.scalar.eval z ≠ 0) :
    (invData.scalar.eval z) ^ k * Laplace.scalarDeterminant n (Evaluation.evalMatrix z matrix) =
      (q.eval z) ^ (order * k) * Laplace.scalarDeterminant k (Evaluation.evalMatrix z reduced) *
        Laplace.scalarDeterminant d (Evaluation.evalMatrix z (blockBB (polyPermute bijection matrix))) := by
  have h := eval_determinant_factor bijection dimEq matrix invData products div z nz
  rw [eval_polyPow, ← pow_mul] at h
  exact h

/-! ## 3. Uniform finite-order local crossing model (`HigherOrderModel`) -/

set_option genInjectivity false in
/-- Certified local principal-block crossing model of uniform finite order `m ≥ 1` on `[lower, upper]`.

Generalizes `TransverseModel` (`m = 1`) to exact Schur factorizations `N = q^m * R` with `R` gap-clear.
Even orders (`m % 2 = 0`) certify tangencies/bounces with zero net spectral jump while retaining `order`
and the definite inertia/curvature of `R`; odd orders (`m % 2 = 1`) certify nonzero jumps. -/
structure HigherOrderModel {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) where
  /-- Block permutation, certified scaled inverse, and constant-inertia clearance of `D`. -/
  schur : SchurComplement piece hermitian lower upper ordered
  /-- Sign-changing real crossing factor `q` on `[lower, upper]`. -/
  crossing : CrossingFactor lower upper
  /-- Exact vanishing order `m ≥ 1` of the Schur numerator in `q`. -/
  order : Nat
  /-- Positive order witness. -/
  order_pos : 0 < order
  /-- Reduced polynomial matrix `R` satisfying `N = q^order * R`. -/
  reduced : PolyMatrix schur.multiplicity
  /-- Coefficientwise proof of exact power division `N = q^order * R`. -/
  exactDiv : ExactPolyMatrixPowDiv
    (polySchurNumerator (polyPermute schur.bijection piece.entries) schur.invData) crossing.factor order reduced
  /-- Hermitian certificate for the reduced matrix piece `R`. -/
  reducedHermitian : CoefficientHermitian ⟨piece.start, piece.stop, reduced⟩
  /-- Constant-inertia clearance of the reduced matrix `R` on `[lower, upper]`. -/
  reducedClear : IntervalClearance ⟨piece.start, piece.stop, reduced⟩ reducedHermitian lower upper ordered

constructive_injectivity HigherOrderModel

namespace HigherOrderModel

/-- Embed any transverse model (`m = 1`) as a `HigherOrderModel` of order `1`. -/
@[expose] def ofTransverse {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : TransverseModel piece hermitian lower upper ordered) :
    HigherOrderModel piece hermitian lower upper ordered where
  schur := model.schur
  crossing := model.crossing
  order := 1
  order_pos := Nat.zero_lt_succ 0
  reduced := model.reduced
  exactDiv := fun r c => by
    have h0 := model.exactDiv r c
    have evalEq : ∀ z : Canonical,
        (polySchurNumerator (polyPermute model.schur.bijection piece.entries) model.schur.invData r c -
          polyPow model.crossing.factor 1 * model.reduced r c).eval z = 0 := by
      intro z
      have hz := DensePolynomial.eval_eq_zero_of_isZero h0 z
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul] at hz
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, eval_polyPow, pow_one]
      exact hz
    have normEq := Purelib.Polynomial.Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_normalize
        (polySchurNumerator (polyPermute model.schur.bijection piece.entries) model.schur.invData r c -
          polyPow model.crossing.factor 1 * model.reduced r c))
      (DensePolynomial.normalize_normalize (0 : Poly))
      (fun z => by
        rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_zero]
        exact evalEq z)
    have normZero : (polySchurNumerator (polyPermute model.schur.bijection piece.entries) model.schur.invData r c -
        polyPow model.crossing.factor 1 * model.reduced r c).normalize = ⟨[]⟩ := normEq
    unfold DensePolynomial.isZero
    rw [normZero]
    rfl
  reducedHermitian := model.reducedHermitian
  reducedClear := model.reducedClear

/-- Retained Hermitian diagonalization of the reduced matrix `R` at `upper`. -/
@[expose] def reducedDiag {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered) :
    Diagonalization (RawPiece.eval ⟨piece.start, piece.stop, model.reduced⟩ upper) :=
  Diagonalization.build _ (RawPiece.eval_hermitian _ model.reducedHermitian upper)

/-- Number of eigenvalues crossing upward (`-` to `+`) across `[lower, upper]` (`0` for even tangencies). -/
@[expose] def upward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered) : Nat :=
  if model.order % 2 == 0 then 0
  else if model.crossing.factorRising then model.reducedDiag.signCounts.positive
  else model.reducedDiag.signCounts.negative

/-- Number of eigenvalues crossing downward (`+` to `-`) across `[lower, upper]` (`0` for even tangencies). -/
@[expose] def downward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered) : Nat :=
  if model.order % 2 == 0 then 0
  else if model.crossing.factorRising then model.reducedDiag.signCounts.negative
  else model.reducedDiag.signCounts.positive

/-- Signed local spectral flow contribution `upward - downward` (`0` for even orders). -/
@[expose] def signedJump {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered) : Int :=
  (model.upward : Int) - (model.downward : Int)

/-- Determinant vanishing order `order * multiplicity` at the crossing factor `q`. -/
@[expose] def detVanishingOrder {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered) : Nat :=
  model.order * model.schur.multiplicity

/-- Exact local jump law for uniform finite-order crossings:
zero jump for even `order`, and `upward - downward` for odd `order`. -/
theorem local_jump {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered) :
    ((Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.negative : Int) -
      ((Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.negative : Int) =
      model.signedJump := by
  have hL := point_schur_pow_signCounts hermitian model.schur.dim_eq model.schur.bijection model.schur.invData
    model.schur.invProducts model.schur.scalarReal model.crossing.factorReal model.order model.exactDiv
    model.reducedHermitian lower model.schur.scalarPosLower
  have hU := point_schur_pow_signCounts hermitian model.schur.dim_eq model.schur.bijection model.schur.invData
    model.schur.invProducts model.schur.scalarReal model.crossing.factorReal model.order model.exactDiv
    model.reducedHermitian upper model.schur.scalarPosUpper
  have dConst := model.schur.complementClear.signCounts_endpoints
  have rConst := model.reducedClear.signCounts_endpoints
  have hParity : model.order % 2 = 0 ∨ model.order % 2 = 1 := by omega0
  rcases hParity with hEven | hOdd
  · have hBeq : (model.order % 2 == 0) = true := by rw [hEven]; rfl
    have qLPos : 0 < ((model.crossing.factor.eval ⟨lower, 0⟩).re) ^ model.order := by
      cases hR : model.crossing.factorRising with
      | true =>
          have hs := model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
          exact (rat_pow_neg_sign hs.1 model.order).1 hEven
      | false =>
          have hs := model.crossing.factorSigns; rw [hR, ite_eq_right (by decide)] at hs
          exact rat_pow_pos_of_pos hs.1 model.order
    have qUPos : 0 < ((model.crossing.factor.eval ⟨upper, 0⟩).re) ^ model.order := by
      cases hR : model.crossing.factorRising with
      | true =>
          have hs := model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
          exact rat_pow_pos_of_pos hs.2 model.order
      | false =>
          have hs := model.crossing.factorSigns; rw [hR, ite_eq_right (by decide)] at hs
          exact (rat_pow_neg_sign hs.2 model.order).1 hEven
    rw [hL.1 qLPos, hU.1 qUPos]
    unfold SignCounts.add signedJump upward downward
    rw [hBeq, ite_eq_left rfl, ite_eq_left rfl]
    dsimp only
    rw [dConst, rConst]
    omega0
  · have hBeq : (model.order % 2 == 0) = false := by rw [hOdd]; rfl
    have hFNe : (false = true) → False := fun h => Bool.noConfusion h
    cases hR : model.crossing.factorRising with
    | true =>
        have hs := model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
        have qLNeg := (rat_pow_neg_sign hs.1 model.order).2 hOdd
        have qUPos := rat_pow_pos_of_pos hs.2 model.order
        rw [hL.2 qLNeg, hU.1 qUPos]
        unfold SignCounts.add signedJump upward downward reducedDiag
        rw [hBeq, hR, ite_eq_right hFNe, ite_eq_right hFNe, ite_eq_left rfl, ite_eq_left rfl]
        dsimp only
        rw [dConst, rConst]
        omega0
    | false =>
        have hs := model.crossing.factorSigns; rw [hR, ite_eq_right (by decide)] at hs
        have qLPos := rat_pow_pos_of_pos hs.1 model.order
        have qUNeg := (rat_pow_neg_sign hs.2 model.order).2 hOdd
        rw [hL.1 qLPos, hU.2 qUNeg]
        unfold SignCounts.add signedJump upward downward reducedDiag
        rw [hBeq, hR, ite_eq_right hFNe, ite_eq_right hFNe, ite_eq_right hFNe, ite_eq_right hFNe]
        dsimp only
        rw [dConst, rConst]
        omega0

/-- The left endpoint of a `HigherOrderModel` has zero Hermitian nullity. -/
theorem lower_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.zero = 0 := by
  have hL := point_schur_pow_signCounts hermitian model.schur.dim_eq model.schur.bijection model.schur.invData
    model.schur.invProducts model.schur.scalarReal model.crossing.factorReal model.order model.exactDiv
    model.reducedHermitian lower model.schur.scalarPosLower
  have dZero := model.schur.complementClear.zero_count_at lower ⟨Basic.le_refl _, ordered⟩
  have rZero := model.reducedClear.zero_count_at lower ⟨Basic.le_refl _, ordered⟩
  have hParity : model.order % 2 = 0 ∨ model.order % 2 = 1 := by omega0
  rcases hParity with hEven | hOdd
  · have qLPos : 0 < ((model.crossing.factor.eval ⟨lower, 0⟩).re) ^ model.order := by
      cases hR : model.crossing.factorRising with
      | true =>
          have hs := model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
          exact (rat_pow_neg_sign hs.1 model.order).1 hEven
      | false =>
          have hs := model.crossing.factorSigns; rw [hR, ite_eq_right (by decide)] at hs
          exact rat_pow_pos_of_pos hs.1 model.order
    rw [hL.1 qLPos]; unfold SignCounts.add; dsimp only; rw [rZero, dZero]
  · cases hR : model.crossing.factorRising with
    | true =>
        have hs := model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
        rw [hL.2 ((rat_pow_neg_sign hs.1 model.order).2 hOdd)]
        unfold SignCounts.add; dsimp only; rw [rZero, dZero]
    | false =>
        have hs := model.crossing.factorSigns; rw [hR, ite_eq_right (by decide)] at hs
        rw [hL.1 (rat_pow_pos_of_pos hs.1 model.order)]
        unfold SignCounts.add; dsimp only; rw [rZero, dZero]

/-- The right endpoint of a `HigherOrderModel` has zero Hermitian nullity. -/
theorem upper_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.zero = 0 := by
  have hU := point_schur_pow_signCounts hermitian model.schur.dim_eq model.schur.bijection model.schur.invData
    model.schur.invProducts model.schur.scalarReal model.crossing.factorReal model.order model.exactDiv
    model.reducedHermitian upper model.schur.scalarPosUpper
  have dZero := model.schur.complementClear.zero_count_at upper ⟨ordered, Basic.le_refl _⟩
  have rZero := model.reducedClear.zero_count_at upper ⟨ordered, Basic.le_refl _⟩
  have hParity : model.order % 2 = 0 ∨ model.order % 2 = 1 := by omega0
  rcases hParity with hEven | hOdd
  · have qUPos : 0 < ((model.crossing.factor.eval ⟨upper, 0⟩).re) ^ model.order := by
      cases hR : model.crossing.factorRising with
      | true =>
          have hs := model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
          exact rat_pow_pos_of_pos hs.2 model.order
      | false =>
          have hs := model.crossing.factorSigns; rw [hR, ite_eq_right (by decide)] at hs
          exact (rat_pow_neg_sign hs.2 model.order).1 hEven
    rw [hU.1 qUPos]; unfold SignCounts.add; dsimp only; rw [rZero, dZero]
  · cases hR : model.crossing.factorRising with
    | true =>
        have hs := model.crossing.factorSigns; rw [hR, ite_eq_left rfl] at hs
        rw [hU.1 (rat_pow_pos_of_pos hs.2 model.order)]
        unfold SignCounts.add; dsimp only; rw [rZero, dZero]
    | false =>
        have hs := model.crossing.factorSigns; rw [hR, ite_eq_right (by decide)] at hs
        rw [hU.2 ((rat_pow_neg_sign hs.2 model.order).2 hOdd)]
        unfold SignCounts.add; dsimp only; rw [rZero, dZero]

end HigherOrderModel

/-! ## 4. Iterated Schur peeling for mixed-order simultaneous crossings -/

set_option genInjectivity false in
/-- One Schur-peeling layer isolating a clear complementary block with positive scalar `δ` on `[lower, upper]`
and dividing the Schur numerator `N = δ A - B M B*` by `q^order` (`order ≥ 1`). -/
structure PeelStep {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (factor : Poly) where
  /-- Block permutation, certified scaled inverse, and constant-inertia clearance of `D`. -/
  schur : SchurComplement piece hermitian lower upper ordered
  /-- Strict positivity of the real scalar `δ` throughout `[lower, upper]`. -/
  scalarPos : RealPolyPos schur.invData.scalar lower upper ordered
  /-- Exact vanishing order `m ≥ 1` of the Schur numerator in `q`. -/
  order : Nat
  /-- Positive order witness. -/
  order_pos : 0 < order
  /-- Reduced polynomial matrix `R` satisfying `N = q^order * R`. -/
  reduced : PolyMatrix schur.multiplicity
  /-- Coefficientwise proof of exact power division `N = q^order * R`. -/
  exactDiv : ExactPolyMatrixPowDiv
    (polySchurNumerator (polyPermute schur.bijection piece.entries) schur.invData) factor order reduced
  /-- Hermitian certificate for the reduced matrix piece `R`. -/
  reducedHermitian : CoefficientHermitian ⟨piece.start, piece.stop, reduced⟩

constructive_injectivity PeelStep

set_option genInjectivity false in
/-- Recursive iterated Schur-peeling certificate for a mixed-order simultaneous crossing on `[lower, upper]`.

Handles arbitrary blocks such as `diag(t, t², t³)` at `t = 0`: each `.peel` step isolates a clear
complementary block `D`, divides the polynomial Schur numerator `N = δ A - B M B*` by `q^order` (`order ≥ 1`),
and recursively peels the reduced Hermitian matrix `R` until a clear terminal block `.clear` is reached. -/
inductive PeeledCrossingModel :
    {n : Nat} → (piece : RawPiece n) → (hermitian : CoefficientHermitian piece) →
    (lower upper : Rational) → (ordered : lower ≤ upper) →
    (factor : Poly) → (factorReal : IsRealPoly factor) → (factorRising : Bool) →
    (factorSigns :
      if factorRising then (factor.eval ⟨lower, 0⟩).re < 0 ∧ 0 < (factor.eval ⟨upper, 0⟩).re
      else 0 < (factor.eval ⟨lower, 0⟩).re ∧ (factor.eval ⟨upper, 0⟩).re < 0) → Type where
  /-- Terminal base case: the remaining reduced Hermitian matrix is gap-clear on `[lower, upper]`. -/
  | clear {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
      {lower upper : Rational} {ordered : lower ≤ upper}
      {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool}
      {factorSigns :
        if factorRising then (factor.eval ⟨lower, 0⟩).re < 0 ∧ 0 < (factor.eval ⟨upper, 0⟩).re
        else 0 < (factor.eval ⟨lower, 0⟩).re ∧ (factor.eval ⟨upper, 0⟩).re < 0}
      (cert : IntervalClearance piece hermitian lower upper ordered) :
      PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns
  /-- One Schur-peeling layer dividing out `q^order` (`order ≥ 1`) and recursing on `step.reduced`. -/
  | peel {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
      {lower upper : Rational} {ordered : lower ≤ upper}
      {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool}
      {factorSigns :
        if factorRising then (factor.eval ⟨lower, 0⟩).re < 0 ∧ 0 < (factor.eval ⟨upper, 0⟩).re
        else 0 < (factor.eval ⟨lower, 0⟩).re ∧ (factor.eval ⟨upper, 0⟩).re < 0}
      (step : PeelStep piece hermitian lower upper ordered factor)
      (rest : PeeledCrossingModel ⟨piece.start, piece.stop, step.reduced⟩ step.reducedHermitian
        lower upper ordered factor factorReal factorRising factorSigns) :
      PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns

constructive_injectivity PeeledCrossingModel

namespace PeeledCrossingModel

/-- Embed a uniform `HigherOrderModel` with positive scalar on `[lower, upper]` as a 1-step `PeeledCrossingModel`. -/
@[expose] def ofHigherOrder {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (model : HigherOrderModel piece hermitian lower upper ordered)
    (scalarPos : RealPolyPos model.schur.invData.scalar lower upper ordered) :
    PeeledCrossingModel piece hermitian lower upper ordered
      model.crossing.factor model.crossing.factorReal model.crossing.factorRising model.crossing.factorSigns :=
  .peel ⟨model.schur, scalarPos, model.order, model.order_pos, model.reduced, model.exactDiv, model.reducedHermitian⟩
    (.clear model.reducedClear)

/-- Total kernel dimension at `q = 0`: the vanishing block size `k₀` of the outermost peel (`0` if clear). -/
@[expose] def kernelMultiplicity {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _} :
    PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns → Nat
  | .clear _ => 0
  | .peel step _ => step.schur.multiplicity

/-- Total algebraic order of vanishing of `det(H)` at `q = 0`: `∑_step step.order * step.multiplicity`. -/
@[expose] def detVanishingOrder {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _} :
    PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns → Nat
  | .clear _ => 0
  | .peel step rest => step.order * step.schur.multiplicity + rest.detVanishingOrder

/-- List of peeled layers `(cumulativeOrder, layerDimension)` for all vanishing kernel modes. -/
@[expose] def vanishingLayersAux {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (cumOrder : Nat) :
    PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns →
    List (Nat × Nat)
  | .clear _ => if cumOrder == 0 then [] else [(cumOrder, n)]
  | .peel step rest =>
      let here := if cumOrder == 0 || step.schur.complement == 0 then [] else [(cumOrder, step.schur.complement)]
      here ++ rest.vanishingLayersAux (cumOrder + step.order)

/-- Vanishing mode spectrum `(order, dimension)` sorted by ascending order of vanishing. -/
@[expose] def vanishingLayers {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns) :
    List (Nat × Nat) :=
  model.vanishingLayersAux 0

/-- Upward crossing count contributed by a peeled model under cumulative parity `cumOdd`
(`true` when the cumulative `q`-power dividing this layer is odd). -/
@[expose] def upwardWith {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (cumOdd : Bool) :
    PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns → Nat
  | .clear _ =>
      match cumOdd, factorRising with
      | false, _ => 0
      | true, true =>
          (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.positive
      | true, false =>
          (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.negative
  | .peel step rest =>
      let dCounts := (Diagonalization.build
        (RawPiece.eval ⟨piece.start, piece.stop, blockBB (polyPermute step.schur.bijection piece.entries)⟩ upper)
        (RawPiece.eval_hermitian _ (blockBB_hermitian (polyPermute_hermitian step.schur.bijection hermitian))
          upper)).signCounts
      let here :=
        match cumOdd, factorRising with
        | false, _ => 0
        | true, true => dCounts.positive
        | true, false => dCounts.negative
      let nextOdd :=
        match step.order % 2 == 1 with
        | true => !cumOdd
        | false => cumOdd
      here + rest.upwardWith nextOdd

/-- Downward crossing count contributed by a peeled model under cumulative parity `cumOdd`. -/
@[expose] def downwardWith {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (cumOdd : Bool) :
    PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns → Nat
  | .clear _ =>
      match cumOdd, factorRising with
      | false, _ => 0
      | true, true =>
          (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.negative
      | true, false =>
          (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.positive
  | .peel step rest =>
      let dCounts := (Diagonalization.build
        (RawPiece.eval ⟨piece.start, piece.stop, blockBB (polyPermute step.schur.bijection piece.entries)⟩ upper)
        (RawPiece.eval_hermitian _ (blockBB_hermitian (polyPermute_hermitian step.schur.bijection hermitian))
          upper)).signCounts
      let here :=
        match cumOdd, factorRising with
        | false, _ => 0
        | true, true => dCounts.negative
        | true, false => dCounts.positive
      let nextOdd :=
        match step.order % 2 == 1 with
        | true => !cumOdd
        | false => cumOdd
      here + rest.downwardWith nextOdd

/-- Total upward crossings across all odd-order layers of a peeled crossing model. -/
@[expose] def upward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered
      factor factorReal factorRising factorSigns) : Nat :=
  model.upwardWith false

/-- Total downward crossings across all odd-order layers of a peeled crossing model. -/
@[expose] def downward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered
      factor factorReal factorRising factorSigns) : Nat :=
  model.downwardWith false

/-- Signed local spectral jump `upward - downward` summed over all odd-order peeled layers. -/
@[expose] def signedJump {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered
      factor factorReal factorRising factorSigns) : Int :=
  (model.upward : Int) - (model.downward : Int)

/-- Parity-indexed endpoint inertia difference helper:
for `cumOdd = false`, computes `neg(lower) - neg(upper)`;
for `cumOdd = true` and `factorRising = true`, computes `pos(lower) - neg(upper)`;
for `cumOdd = true` and `factorRising = false`, computes `neg(lower) - pos(upper)`. -/
private def parityInertiaDiff (sL sU : SignCounts) (cumOdd factorRising : Bool) : Int :=
  match cumOdd, factorRising with
  | false, _ => (sL.negative : Int) - (sU.negative : Int)
  | true, true => (sL.positive : Int) - (sU.negative : Int)
  | true, false => (sL.negative : Int) - (sU.positive : Int)

/-- Recursive parity-generalized local jump identity for `PeeledCrossingModel`. -/
private theorem local_jump_with {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns)
    (cumOdd : Bool) :
    parityInertiaDiff
      (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts
      (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts
      cumOdd factorRising =
    (model.upwardWith cumOdd : Int) - (model.downwardWith cumOdd : Int) := by
  induction model generalizing cumOdd with
  | @clear _ p hP l u ord _ _ fR _ cert =>
      have eqC := cert.signCounts_endpoints
      cases cumOdd with
      | false =>
          unfold parityInertiaDiff upwardWith downwardWith; dsimp only; rw [eqC]; omega0
      | true =>
          cases fR <;> (unfold parityInertiaDiff upwardWith downwardWith; dsimp only; rw [eqC])
  | @peel m p hP l u ord q qReal fR fSigns step rest ih =>
      have dPosL := step.scalarPos.pos_at l ⟨Basic.le_refl _, ord⟩
      have dPosU := step.scalarPos.pos_at u ⟨ord, Basic.le_refl _⟩
      have hL := point_schur_pow_signCounts hP step.schur.dim_eq step.schur.bijection step.schur.invData
        step.schur.invProducts step.schur.scalarReal qReal step.order step.exactDiv step.reducedHermitian l dPosL
      have hU := point_schur_pow_signCounts hP step.schur.dim_eq step.schur.bijection step.schur.invData
        step.schur.invProducts step.schur.scalarReal qReal step.order step.exactDiv step.reducedHermitian u dPosU
      have dConst := step.schur.complementClear.signCounts_endpoints
      have hParity : step.order % 2 = 0 ∨ step.order % 2 = 1 := by omega0
      rcases hParity with hEven | hOdd
      · have hOddB : (step.order % 2 == 1) = false := by rw [hEven]; rfl
        have qLPos : 0 < ((q.eval ⟨l, 0⟩).re) ^ step.order := by
          cases fR with
          | true => exact (rat_pow_neg_sign fSigns.1 step.order).1 hEven
          | false => exact rat_pow_pos_of_pos fSigns.1 step.order
        have qUPos : 0 < ((q.eval ⟨u, 0⟩).re) ^ step.order := by
          cases fR with
          | true => exact rat_pow_pos_of_pos fSigns.2 step.order
          | false => exact (rat_pow_neg_sign fSigns.2 step.order).1 hEven
        have hRest := ih cumOdd
        unfold upwardWith downwardWith
        rw [hOddB]
        rw [hL.1 qLPos, hU.1 qUPos]
        cases cumOdd <;> cases fR <;>
          (unfold parityInertiaDiff at hRest ⊢; unfold SignCounts.add; dsimp only at hRest ⊢; rw [dConst]; omega0)
      · have hOddB : (step.order % 2 == 1) = true := by rw [hOdd]; rfl
        cases cumOdd with
        | false =>
            have hRest := ih true
            unfold upwardWith downwardWith
            rw [hOddB]
            dsimp only
            rw [Bool.not_false]
            cases fR with
            | true =>
                have qLNeg := (rat_pow_neg_sign fSigns.1 step.order).2 hOdd
                have qUPos := rat_pow_pos_of_pos fSigns.2 step.order
                rw [hL.2 qLNeg, hU.1 qUPos]
                unfold parityInertiaDiff at hRest ⊢; unfold SignCounts.add
                dsimp only at hRest ⊢; rw [dConst]; omega0
            | false =>
                have qLPos := rat_pow_pos_of_pos fSigns.1 step.order
                have qUNeg := (rat_pow_neg_sign fSigns.2 step.order).2 hOdd
                rw [hL.1 qLPos, hU.2 qUNeg]
                unfold parityInertiaDiff at hRest ⊢; unfold SignCounts.add
                dsimp only at hRest ⊢; rw [dConst]; omega0
        | true =>
            have hRest := ih false
            unfold upwardWith downwardWith
            rw [hOddB]
            dsimp only
            rw [Bool.not_true]
            cases fR with
            | true =>
                have qLNeg := (rat_pow_neg_sign fSigns.1 step.order).2 hOdd
                have qUPos := rat_pow_pos_of_pos fSigns.2 step.order
                rw [hL.2 qLNeg, hU.1 qUPos]
                unfold parityInertiaDiff at hRest ⊢; unfold SignCounts.add
                dsimp only at hRest ⊢; rw [dConst]; omega0
            | false =>
                have qLPos := rat_pow_pos_of_pos fSigns.1 step.order
                have qUNeg := (rat_pow_neg_sign fSigns.2 step.order).2 hOdd
                rw [hL.1 qLPos, hU.2 qUNeg]
                unfold parityInertiaDiff at hRest ⊢; unfold SignCounts.add
                dsimp only at hRest ⊢; rw [dConst]; omega0

/-- Global local-jump theorem for mixed-order peeled crossings:
`negInertia(H(lower)) - negInertia(H(upper)) = model.signedJump`. -/
theorem local_jump {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns) :
    ((Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.negative : Int) -
      ((Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.negative : Int) =
      model.signedJump :=
  model.local_jump_with false

/-- The left endpoint of a `PeeledCrossingModel` has zero Hermitian nullity. -/
theorem lower_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns) :
    (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.zero = 0 := by
  induction model with
  | @clear _ _ _ l u ord _ _ _ _ cert => exact cert.zero_count_at l ⟨Basic.le_refl _, ord⟩
  | @peel _ p hP l u ord q qReal fR fSigns step _ ih =>
      have dPosL := step.scalarPos.pos_at l ⟨Basic.le_refl _, ord⟩
      have hL := point_schur_pow_signCounts hP step.schur.dim_eq step.schur.bijection step.schur.invData
        step.schur.invProducts step.schur.scalarReal qReal step.order step.exactDiv step.reducedHermitian l dPosL
      have dZero := step.schur.complementClear.zero_count_at l ⟨Basic.le_refl _, ord⟩
      have hParity : step.order % 2 = 0 ∨ step.order % 2 = 1 := by omega0
      rcases hParity with hEven | hOdd
      · have qLPos : 0 < ((q.eval ⟨l, 0⟩).re) ^ step.order := by
          cases fR with
          | true => exact (rat_pow_neg_sign fSigns.1 step.order).1 hEven
          | false => exact rat_pow_pos_of_pos fSigns.1 step.order
        rw [hL.1 qLPos]; unfold SignCounts.add; dsimp only; rw [ih, dZero]
      · cases fR with
        | true =>
            rw [hL.2 ((rat_pow_neg_sign fSigns.1 step.order).2 hOdd)]
            unfold SignCounts.add; dsimp only; rw [ih, dZero]
        | false =>
            rw [hL.1 (rat_pow_pos_of_pos fSigns.1 step.order)]
            unfold SignCounts.add; dsimp only; rw [ih, dZero]

/-- The right endpoint of a `PeeledCrossingModel` has zero Hermitian nullity. -/
theorem upper_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns) :
    (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.zero = 0 := by
  induction model with
  | @clear _ _ _ l u ord _ _ _ _ cert => exact cert.zero_count_at u ⟨ord, Basic.le_refl _⟩
  | @peel _ p hP l u ord q qReal fR fSigns step _ ih =>
      have dPosU := step.scalarPos.pos_at u ⟨ord, Basic.le_refl _⟩
      have hU := point_schur_pow_signCounts hP step.schur.dim_eq step.schur.bijection step.schur.invData
        step.schur.invProducts step.schur.scalarReal qReal step.order step.exactDiv step.reducedHermitian u dPosU
      have dZero := step.schur.complementClear.zero_count_at u ⟨ord, Basic.le_refl _⟩
      have hParity : step.order % 2 = 0 ∨ step.order % 2 = 1 := by omega0
      rcases hParity with hEven | hOdd
      · have qUPos : 0 < ((q.eval ⟨u, 0⟩).re) ^ step.order := by
          cases fR with
          | true => exact rat_pow_pos_of_pos fSigns.2 step.order
          | false => exact (rat_pow_neg_sign fSigns.2 step.order).1 hEven
        rw [hU.1 qUPos]; unfold SignCounts.add; dsimp only; rw [ih, dZero]
      · cases fR with
        | true =>
            rw [hU.1 (rat_pow_pos_of_pos fSigns.2 step.order)]
            unfold SignCounts.add; dsimp only; rw [ih, dZero]
        | false =>
            rw [hU.2 ((rat_pow_neg_sign fSigns.2 step.order).2 hOdd)]
            unfold SignCounts.add; dsimp only; rw [ih, dZero]

/-- Product of all peeling denominators `∏ δ_j(z)^k_j` across the recursive layers. -/
@[expose] def denomProduct {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (z : Canonical) :
    PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns → Canonical
  | .clear _ => 1
  | .peel step rest =>
      (step.schur.invData.scalar.eval z) ^ step.schur.multiplicity * rest.denomProduct z

/-- Product of all clear complementary determinants and the final clear reduced determinant. -/
@[expose] def unitDetProduct {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (z : Canonical) :
    PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns → Canonical
  | .clear _ => Laplace.scalarDeterminant n (Evaluation.evalMatrix z piece.entries)
  | .peel step rest =>
      rest.unitDetProduct z *
        Laplace.scalarDeterminant step.schur.complement
          (Evaluation.evalMatrix z (blockBB (polyPermute step.schur.bijection piece.entries)))

/-- Exact determinant-order factorization on `[lower, upper]`:
`denomProduct(t) * det(H(t)) = q(t)^(detVanishingOrder) * unitDetProduct(t)` with `unitDetProduct(t) ≠ 0`. -/
theorem determinant_order_at {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper) :
    model.denomProduct ⟨t, 0⟩ * Laplace.scalarDeterminant n (piece.eval t) =
      (factor.eval ⟨t, 0⟩) ^ model.detVanishingOrder * model.unitDetProduct ⟨t, 0⟩ ∧
      model.unitDetProduct ⟨t, 0⟩ ≠ 0 := by
  induction model with
  | @clear m p hP l u ord _ _ _ _ cert =>
      constructor
      · unfold denomProduct detVanishingOrder unitDetProduct RawPiece.eval
        rw [pow_zero, one_mul]
      · exact cert.determinant_ne_zero_at t inside
  | @peel m p hP l u ord q _ _ _ step rest ih =>
      have ⟨hEq, hRestNe⟩ := ih inside
      have dPos := step.scalarPos.pos_at t inside
      have dNe : step.schur.invData.scalar.eval ⟨t, 0⟩ ≠ 0 := by
        intro eq0; have re0 : (step.schur.invData.scalar.eval ⟨t, 0⟩).re = 0 := by rw [eq0]; rfl
        rw [re0] at dPos; exact (by decide : ¬ (0 : Rational) < 0) dPos
      have hFact := eval_determinant_pow_factor step.schur.bijection step.schur.dim_eq p.entries
        step.schur.invData step.schur.invProducts step.exactDiv ⟨t, 0⟩ dNe
      have dDetNe := step.schur.complementClear.determinant_ne_zero_at t inside
      constructor
      · unfold denomProduct detVanishingOrder unitDetProduct
        rw [pow_add]
        change rest.denomProduct ⟨t, 0⟩ *
            Laplace.scalarDeterminant step.schur.multiplicity (Evaluation.evalMatrix ⟨t, 0⟩ step.reduced) = _ at hEq
        change ((step.schur.invData.scalar.eval ⟨t, 0⟩) ^ step.schur.multiplicity * rest.denomProduct ⟨t, 0⟩) *
            Laplace.scalarDeterminant m (Evaluation.evalMatrix ⟨t, 0⟩ p.entries) = _
        calc
          ((step.schur.invData.scalar.eval ⟨t, 0⟩) ^ step.schur.multiplicity * rest.denomProduct ⟨t, 0⟩) *
              Laplace.scalarDeterminant m (Evaluation.evalMatrix ⟨t, 0⟩ p.entries) =
              rest.denomProduct ⟨t, 0⟩ *
                ((step.schur.invData.scalar.eval ⟨t, 0⟩) ^ step.schur.multiplicity *
                  Laplace.scalarDeterminant m (Evaluation.evalMatrix ⟨t, 0⟩ p.entries)) := by ring1
          _ = rest.denomProduct ⟨t, 0⟩ *
                ((q.eval ⟨t, 0⟩) ^ (step.order * step.schur.multiplicity) *
                  Laplace.scalarDeterminant step.schur.multiplicity (Evaluation.evalMatrix ⟨t, 0⟩ step.reduced) *
                  Laplace.scalarDeterminant step.schur.complement
                    (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute step.schur.bijection p.entries)))) := by
                rw [hFact]
          _ = (q.eval ⟨t, 0⟩) ^ (step.order * step.schur.multiplicity) *
                (rest.denomProduct ⟨t, 0⟩ *
                  Laplace.scalarDeterminant step.schur.multiplicity (Evaluation.evalMatrix ⟨t, 0⟩ step.reduced)) *
                Laplace.scalarDeterminant step.schur.complement
                  (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute step.schur.bijection p.entries))) := by ring1
          _ = (q.eval ⟨t, 0⟩) ^ (step.order * step.schur.multiplicity) *
                ((q.eval ⟨t, 0⟩) ^ rest.detVanishingOrder * rest.unitDetProduct ⟨t, 0⟩) *
                Laplace.scalarDeterminant step.schur.complement
                  (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute step.schur.bijection p.entries))) := by rw [hEq]
          _ = (q.eval ⟨t, 0⟩) ^ (step.order * step.schur.multiplicity) * (q.eval ⟨t, 0⟩) ^ rest.detVanishingOrder *
                (rest.unitDetProduct ⟨t, 0⟩ *
                  Laplace.scalarDeterminant step.schur.complement
                    (Evaluation.evalMatrix ⟨t, 0⟩ (blockBB (polyPermute step.schur.bijection p.entries)))) := by ring1
      · unfold unitDetProduct
        exact ExplicitField.mul_ne_zero hRestNe dDetNe

/-- Inside a certified peeled crossing cell, `det(H(t)) = 0` implies `q(t) = 0`. -/
theorem factor_zero_of_det_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    {factor : Poly} {factorReal : IsRealPoly factor} {factorRising : Bool} {factorSigns : _}
    (model : PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper)
    (detZero : Laplace.scalarDeterminant n (piece.eval t) = 0) :
    factor.eval ⟨t, 0⟩ = 0 := by
  have ⟨hEq, hUnitNe⟩ := model.determinant_order_at t inside
  rw [detZero, mul_zero] at hEq
  have powZero : (factor.eval ⟨t, 0⟩) ^ model.detVanishingOrder = 0 := by
    by_cases hp : (factor.eval ⟨t, 0⟩) ^ model.detVanishingOrder = 0
    · exact hp
    · exact (ExplicitField.mul_ne_zero hp hUnitNe hEq.symm).elim
  by_cases hq : factor.eval ⟨t, 0⟩ = 0
  · exact hq
  · exact (ExplicitField.pow_ne_zero_of_ne_zero hq model.detVanishingOrder powZero).elim

end PeeledCrossingModel

/-! ## 5. Executable iterated peeling search, isolated segment inventory, and `prepareIsolated` -/

/-- Structural first-match finder over a list without mutual recursion. -/
private def findSomeOption {α β : Type _} (f : α → Option β) : List α → Option β
  | [] => none
  | a :: rest =>
      match f a with
      | some b => some b
      | none => findSomeOption f rest

/-- Recursive executable search for a `PeeledCrossingModel` on `[lower, upper]` for real sign-changing factor `q`.

Bounded structurally by `peelFuel` (calling with `2 * n + 2` suffices because maximal power division
forces either immediate clearance or strict dimension drop `k < n` on alternate steps). -/
def searchPeeledModel :
    (fuel : Nat) → {n : Nat} → (piece : RawPiece n) → (hermitian : CoefficientHermitian piece) →
    (lower upper : Rational) → (ordered : lower ≤ upper) →
    (factor : Poly) → (factorReal : IsRealPoly factor) → (factorRising : Bool) →
    (factorSigns :
      if factorRising then (factor.eval ⟨lower, 0⟩).re < 0 ∧ 0 < (factor.eval ⟨upper, 0⟩).re
      else 0 < (factor.eval ⟨lower, 0⟩).re ∧ (factor.eval ⟨upper, 0⟩).re < 0) →
    (clearanceBudget : Nat) →
    Option (PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => none
  | fuel + 1, n, piece, hermitian, lower, upper, ordered, factor, factorReal, factorRising, factorSigns,
      clearanceBudget =>
      match certifyIntervalClearance piece hermitian clearanceBudget lower upper ordered with
      | .certified cert => some (.clear cert)
      | _ =>
          findSomeOption (fun mask =>
            match subsetSplit mask with
            | ⟨k, d, dimEq, bijection⟩ =>
              if hk : 0 < k then
                match preparePositiveScaledInverse (blockBB (polyPermute bijection piece.entries)) lower upper with
                | none => none
                | some ⟨invData, invProds, scalarReal, scalarPosL, scalarPosU⟩ =>
                    match certifyRealPolyPos invData.scalar clearanceBudget lower upper ordered with
                    | none => none
                    | some scalarPos =>
                        let num := polySchurNumerator (polyPermute bijection piece.entries) invData
                        match maxPolyMatrixDiv num factor (maxEntryDegree num + 1) with
                        | none => none
                        | some ⟨order, orderPos, reduced, exactDiv⟩ =>
                            match certifyIntervalClearance
                                ⟨piece.start, piece.stop, blockBB (polyPermute bijection piece.entries)⟩
                                (blockBB_hermitian (polyPermute_hermitian bijection hermitian))
                                clearanceBudget lower upper ordered with
                            | .certified dClear =>
                                match checkPolyMatrixHermitian reduced with
                                | none => none
                                | some ⟨rHerm⟩ =>
                                    match searchPeeledModel fuel ⟨piece.start, piece.stop, reduced⟩ rHerm
                                        lower upper ordered factor factorReal factorRising factorSigns
                                        clearanceBudget with
                                    | some restModel =>
                                        let schur : SchurComplement piece hermitian lower upper ordered :=
                                          { multiplicity := k
                                            complement := d
                                            bijection := bijection
                                            invData := invData
                                            invProducts := invProds
                                            complementClear := dClear
                                            laws :=
                                              { multiplicity_pos := hk
                                                dim_eq := dimEq
                                                scalarReal := scalarReal
                                                scalarPosLower := scalarPosL
                                                scalarPosUpper := scalarPosU } }
                                        some (.peel ⟨schur, scalarPos, order, orderPos, reduced, exactDiv, rHerm⟩
                                          restModel)
                                    | none => none
                            | _ => none
              else
                none) (orderedNonemptyMasks n)

set_option genInjectivity false in
/-- One certified isolated finite-order interior crossing or tangency on `[lower, upper]`. -/
structure IsolatedCrossing {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) where
  /-- Left boundary of the isolating crossing cell. -/
  lower : Rational
  /-- Right boundary of the isolating crossing cell. -/
  upper : Rational
  /-- Ordering of the isolating cell boundaries. -/
  ordered : lower ≤ upper
  /-- Squarefree real factor `q` whose sign changes across `[lower, upper]`. -/
  factor : Poly
  /-- Real-valued polynomial proof for `q`. -/
  factorReal : IsRealPoly factor
  /-- Crossing direction of `q`. -/
  factorRising : Bool
  /-- Endpoint signs of `q`. -/
  factorSigns :
    if factorRising then (factor.eval ⟨lower, 0⟩).re < 0 ∧ 0 < (factor.eval ⟨upper, 0⟩).re
    else 0 < (factor.eval ⟨lower, 0⟩).re ∧ (factor.eval ⟨upper, 0⟩).re < 0
  /-- Strict monotonicity of the real factor `q` throughout `[lower, upper]`. -/
  factorMonotone :
    if factorRising then RealPolyPos (derivative factor) lower upper ordered
    else RealPolyPos (-derivative factor) lower upper ordered
  /-- Certified iterated Schur-peeling model on `[lower, upper]`. -/
  model : PeeledCrossingModel piece hermitian lower upper ordered factor factorReal factorRising factorSigns

constructive_injectivity IsolatedCrossing

set_option genInjectivity false in
/-- Complete contiguous partition of `[lower, upper]` into gap-clear cells and isolated finite-order crossing cells. -/
inductive IsolatedSegment {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece) :
    (lower upper : Rational) → lower ≤ upper → Type where
  /-- A certified gap-clear subinterval containing no zero crossings. -/
  | clear {lower upper : Rational} (ordered : lower ≤ upper)
      (cert : IntervalClearance piece hermitian lower upper ordered) :
      IsolatedSegment piece hermitian lower upper ordered
  /-- A certified isolating cell containing a finite-order crossing or tangency. -/
  | crossing {lower upper : Rational} (ordered : lower ≤ upper)
      (event : IsolatedCrossing piece hermitian)
      (lower_eq : event.lower = lower) (upper_eq : event.upper = upper) :
      IsolatedSegment piece hermitian lower upper ordered
  /-- Concatenation of two adjacent certified isolated segments sharing a rational boundary `mid`. -/
  | append {lower mid upper : Rational} (ordered : lower ≤ upper)
      (leftOrdered : lower ≤ mid) (rightOrdered : mid ≤ upper)
      (left : IsolatedSegment piece hermitian lower mid leftOrdered)
      (right : IsolatedSegment piece hermitian mid upper rightOrdered) :
      IsolatedSegment piece hermitian lower upper ordered

constructive_injectivity IsolatedSegment

namespace IsolatedSegment

/-- Collect all certified isolated crossing events in ascending parameter order. -/
@[expose] def events {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    IsolatedSegment piece hermitian lower upper ordered → List (IsolatedCrossing piece hermitian)
  | _, _, _, .clear _ _ => []
  | _, _, _, .crossing _ event _ _ => [event]
  | _, _, _, .append _ _ _ left right => left.events ++ right.events

/-- Signed spectral flow summed over all certified isolated events in the segment. -/
@[expose] def signedFlow {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    IsolatedSegment piece hermitian lower upper ordered → Int
  | _, _, _, .clear _ _ => 0
  | _, _, _, .crossing _ event _ _ => event.model.signedJump
  | _, _, _, .append _ _ _ left right => left.signedFlow + right.signedFlow

/-- Total upward crossings across all isolated events in the segment. -/
@[expose] def totalUpward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    IsolatedSegment piece hermitian lower upper ordered → Nat
  | _, _, _, .clear _ _ => 0
  | _, _, _, .crossing _ event _ _ => event.model.upward
  | _, _, _, .append _ _ _ left right => left.totalUpward + right.totalUpward

/-- Total downward crossings across all isolated events in the segment. -/
@[expose] def totalDownward {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece} :
    {lower upper : Rational} → {ordered : lower ≤ upper} →
    IsolatedSegment piece hermitian lower upper ordered → Nat
  | _, _, _, .clear _ _ => 0
  | _, _, _, .crossing _ event _ _ => event.model.downward
  | _, _, _, .append _ _ _ left right => left.totalDownward + right.totalDownward

/-- Telescoping law for isolated finite-order segments:
`seg.signedFlow = negInertia(H(lower)) - negInertia(H(upper))`. -/
theorem signedFlow_eq_inertia_diff {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : IsolatedSegment piece hermitian lower upper ordered) :
    seg.signedFlow =
      ((Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.negative : Int) -
        ((Diagonalization.build (piece.eval upper)
          (piece.eval_hermitian hermitian upper)).signCounts.negative : Int) := by
  induction seg with
  | @clear l u ord cert =>
      have eqCounts := cert.signCounts_endpoints
      change (0 : Int) = _
      rw [eqCounts]
      omega0
  | @crossing l u ord event lEq uEq =>
      subst lEq; subst uEq
      exact event.model.local_jump.symm
  | @append l m u ord _ _ left right ihLeft ihRight =>
      change left.signedFlow + right.signedFlow = _
      rw [ihLeft, ihRight]
      omega0

/-- Completeness: every singular point `t ∈ [lower, upper]` lies in a listed isolated crossing cell. -/
theorem completeness {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : IsolatedSegment piece hermitian lower upper ordered)
    (t : Rational) (inside : lower ≤ t ∧ t ≤ upper)
    (detZero : Laplace.scalarDeterminant n (piece.eval t) = 0) :
    ∃ event ∈ seg.events, event.lower ≤ t ∧ t ≤ event.upper ∧ event.factor.eval ⟨t, 0⟩ = 0 := by
  induction seg with
  | @clear l u ord cert => exact (cert.determinant_ne_zero_at t inside detZero).elim
  | @crossing l u ord event lEq uEq =>
      have tIn : event.lower ≤ t ∧ t ≤ event.upper := by rw [lEq, uEq]; exact inside
      exact ⟨event, List.Mem.head _, tIn.1, tIn.2, event.model.factor_zero_of_det_zero t tIn detZero⟩
  | @append l m u ord _ _ left right ihLeft ihRight =>
      have memLeft : ∀ {α : Type _} {a : α} {xs ys : List α}, a ∈ xs → a ∈ xs ++ ys := by
        intro α a xs ys h
        induction xs with
        | nil => cases h
        | cons x tx ih =>
            cases h with
            | head => exact List.Mem.head _
            | tail _ ht => exact List.Mem.tail _ (ih ht)
      have memRight : ∀ {α : Type _} {a : α} {xs ys : List α}, a ∈ ys → a ∈ xs ++ ys := by
        intro α a xs ys h
        induction xs with
        | nil => exact h
        | cons _ tx ih => exact List.Mem.tail _ ih
      by_cases hLeft : t ≤ m
      · obtain ⟨ev, mem, b1, b2, hq⟩ := ihLeft ⟨inside.1, hLeft⟩
        exact ⟨ev, memLeft mem, b1, b2, hq⟩
      · obtain ⟨ev, mem, b1, b2, hq⟩ := ihRight ⟨(lt_of_not_ge_direct hLeft).le, inside.2⟩
        exact ⟨ev, memRight mem, b1, b2, hq⟩

/-- Left endpoint of a certified `IsolatedSegment` has zero Hermitian nullity. -/
theorem start_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : IsolatedSegment piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval lower) (piece.eval_hermitian hermitian lower)).signCounts.zero = 0 := by
  induction seg with
  | @clear l u ord cert => exact cert.zero_count_at l ⟨Basic.le_refl _, ord⟩
  | @crossing l u ord event lEq uEq =>
      subst lEq; subst uEq
      exact event.model.lower_zero_eq_zero
  | @append _ _ _ _ _ _ _ _ ihLeft _ => exact ihLeft

/-- Right endpoint of a certified `IsolatedSegment` has zero Hermitian nullity. -/
theorem stop_zero_eq_zero {n : Nat} {piece : RawPiece n} {hermitian : CoefficientHermitian piece}
    {lower upper : Rational} {ordered : lower ≤ upper}
    (seg : IsolatedSegment piece hermitian lower upper ordered) :
    (Diagonalization.build (piece.eval upper) (piece.eval_hermitian hermitian upper)).signCounts.zero = 0 := by
  induction seg with
  | @clear l u ord cert => exact cert.zero_count_at u ⟨ord, Basic.le_refl _⟩
  | @crossing l u ord event lEq uEq =>
      subst lEq; subst uEq
      exact event.model.upper_zero_eq_zero
  | @append _ _ _ _ _ _ _ _ _ ihRight => exact ihRight

end IsolatedSegment

set_option genInjectivity false in
/-- Typed outcome of resolving a piece subinterval into an `IsolatedSegment`. -/
inductive IsolatedSegmentOutcome {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) where
  /-- The entire interval is resolved into gap-clear and finite-order isolated crossing cells. -/
  | certified (segment : IsolatedSegment piece hermitian lower upper ordered)
  /-- Finite budget exhausted, retaining all unresolved subintervals and stopping reason. -/
  | inconclusive (unresolved : List (Rational × Rational)) (budget : Nat) (reason : SearchStopReason)

constructive_injectivity IsolatedSegmentOutcome

/-- Try one candidate and retain the original factor and interval of a successful crossing. -/
private def isolatedFactor {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (clearanceBudget : Nat) (q : Poly) :
    Option {e : IsolatedCrossing piece hermitian // e.lower = lower ∧ e.upper = upper ∧ e.factor = q} :=
  if hReal : IsRealPoly q then
    let vL := (q.eval ⟨lower, 0⟩).re
    let vU := (q.eval ⟨upper, 0⟩).re
    if hRise : vL < 0 ∧ 0 < vU then
      match certifyRealPolyPos (derivative q) clearanceBudget lower upper ordered with
      | none => none
      | some mPos =>
          match searchPeeledModel (2 * n + 2) piece hermitian lower upper ordered q hReal true hRise
              clearanceBudget with
          | some model =>
              let ev : IsolatedCrossing piece hermitian :=
                ⟨lower, upper, ordered, q, hReal, true, hRise, mPos, model⟩
              some ⟨ev, rfl, rfl, rfl⟩
          | none => none
    else if hFall : 0 < vL ∧ vU < 0 then
      match certifyRealPolyPos (-derivative q) clearanceBudget lower upper ordered with
      | none => none
      | some mPos =>
          match searchPeeledModel (2 * n + 2) piece hermitian lower upper ordered q hReal false hFall
              clearanceBudget with
          | some model =>
              let ev : IsolatedCrossing piece hermitian :=
                ⟨lower, upper, ordered, q, hReal, false, hFall, mPos, model⟩
              some ⟨ev, rfl, rfl, rfl⟩
          | none => none
    else
      none
  else
    none

/-- Try certifying `[lower, upper]` as a single finite-order isolated crossing using a candidate factor list. -/
def tryFactorsIsolated {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (clearanceBudget : Nat) :
    List Poly → IsolatedSegmentOutcome piece hermitian lower upper ordered
  | [] => .inconclusive [(lower, upper)] clearanceBudget .noPrincipalBlockResolved
  | q :: rest =>
    match isolatedFactor piece hermitian lower upper ordered clearanceBudget q with
    | none => tryFactorsIsolated piece hermitian lower upper ordered clearanceBudget rest
    | some e => .certified (.crossing ordered e.val e.property.1 e.property.2.1)

/-- Every event returned by the finite local factor search uses a member of its supplied candidate list. -/
theorem tryFactorsIsolated_factor_mem {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    {l u : Rational} {le : l ≤ u} {budget : Nat} {fs : List Poly} {seg : IsolatedSegment p h l u le}
    (found : tryFactorsIsolated p h l u le budget fs = .certified seg)
    {event : IsolatedCrossing p h} (mem : event ∈ seg.events) : event.factor ∈ fs := by
  induction fs with
  | nil => cases found
  | cons q rest ih =>
    rw [tryFactorsIsolated] at found
    cases candidate : isolatedFactor p h l u le budget q with
    | none =>
      rw [candidate] at found
      exact .tail _ (ih found)
    | some e =>
      rw [candidate] at found
      cases found
      cases mem with
      | head => rw [e.property.2.2]; exact .head _
      | tail _ m => cases m

/-- Recursively partition `[lower, upper]` into gap-clear cells and isolated finite-order crossing cells. -/
def resolveIsolatedSegment {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (detPoly : Poly) (factors : List Poly) (clearanceBudget : Nat) :
    (depth : Nat) → (lower upper : Rational) → (ordered : lower ≤ upper) →
    IsolatedSegmentOutcome piece hermitian lower upper ordered
  | 0, lower, upper, ordered =>
      match certifyIntervalClearance piece hermitian 0 lower upper ordered with
      | .certified cert => .certified (.clear ordered cert)
      | _ =>
          match tryFactorsIsolated piece hermitian lower upper ordered clearanceBudget factors with
          | .certified seg => .certified seg
          | .inconclusive _ _ _ =>
              match certifyIntervalClearance piece hermitian clearanceBudget lower upper ordered with
              | .certified cert => .certified (.clear ordered cert)
              | _ => .inconclusive [(lower, upper)] clearanceBudget .refinementBudgetExhausted
  | nextDepth + 1, lower, upper, ordered =>
      match certifyIntervalClearance piece hermitian 0 lower upper ordered with
      | .certified cert => .certified (.clear ordered cert)
      | _ =>
          match tryFactorsIsolated piece hermitian lower upper ordered clearanceBudget factors with
          | .certified seg => .certified seg
          | .inconclusive _ _ _ =>
              if hLt : lower < upper then
                match findClearCut detPoly lower upper hLt with
                | none => .inconclusive [(lower, upper)] clearanceBudget .refinementBudgetExhausted
                | some ⟨mid, lLt, mLt, _⟩ =>
                    match resolveIsolatedSegment piece hermitian detPoly factors clearanceBudget
                        nextDepth lower mid lLt.le with
                    | .inconclusive leftUnres _ reason =>
                        match resolveIsolatedSegment piece hermitian detPoly factors clearanceBudget
                            nextDepth mid upper mLt.le with
                        | .inconclusive rightUnres _ _ =>
                            .inconclusive (leftUnres ++ rightUnres) clearanceBudget reason
                        | .certified _ =>
                            .inconclusive leftUnres clearanceBudget reason
                    | .certified leftSeg =>
                        match resolveIsolatedSegment piece hermitian detPoly factors clearanceBudget
                            nextDepth mid upper mLt.le with
                        | .inconclusive rightUnres _ reason =>
                            .inconclusive rightUnres clearanceBudget reason
                        | .certified rightSeg =>
                            .certified (.append ordered lLt.le mLt.le leftSeg rightSeg)
              else
                match certifyIntervalClearance piece hermitian clearanceBudget lower upper ordered with
                | .certified cert => .certified (.clear ordered cert)
                | _ => .inconclusive [(lower, upper)] clearanceBudget .clearanceBudgetExhausted

/-- At depth zero every reported event comes from the factor search on this interval. -/
theorem resolveIsolatedSegment_zero_factor_mem {n : Nat} {p : RawPiece n} {h : CoefficientHermitian p}
    {l u : Rational} {le : l ≤ u} {budget : Nat} {det : Poly} {fs : List Poly}
    {seg : IsolatedSegment p h l u le}
    (found : resolveIsolatedSegment p h det fs budget 0 l u le = .certified seg)
    {event : IsolatedCrossing p h} (mem : event ∈ seg.events) : event.factor ∈ fs := by
  rw [resolveIsolatedSegment] at found
  split at found
  · cases found
    cases mem
  · split at found
    · cases found
      exact tryFactorsIsolated_factor_mem (by assumption) mem
    · split at found <;> cases found
      cases mem

/-- If zero-budget clearance certifies `[l, u]`, `resolveIsolatedSegment` immediately returns `.clear`. -/
theorem resolveIsolatedSegment_eq_certified_of_clear0 {n : Nat}
    (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (detPoly : Poly) (factors : List Poly) (clearanceBudget depth : Nat)
    (l u : Rational) (ord : l ≤ u)
    (cert : IntervalClearance piece hermitian l u ord)
    (hClear : certifyIntervalClearance piece hermitian 0 l u ord = .certified cert) :
    resolveIsolatedSegment piece hermitian detPoly factors clearanceBudget depth l u ord =
      .certified (.clear ord cert) := by
  cases depth with
  | zero => unfold resolveIsolatedSegment; rw [hClear]
  | succ nextDepth => unfold resolveIsolatedSegment; rw [hClear]

/-- If zero-budget clearance does not certify `[l, u]` and `tryFactorsIsolated` certifies `seg`,
`resolveIsolatedSegment` returns `.certified seg`. -/
theorem resolveIsolatedSegment_eq_certified_of_factors {n : Nat}
    (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (detPoly : Poly) (factors : List Poly) (clearanceBudget depth : Nat)
    (l u : Rational) (ord : l ≤ u)
    (hNotClear0 : ∀ cert, certifyIntervalClearance piece hermitian 0 l u ord ≠ .certified cert)
    (seg : IsolatedSegment piece hermitian l u ord)
    (hFac : tryFactorsIsolated piece hermitian l u ord clearanceBudget factors = .certified seg) :
    resolveIsolatedSegment piece hermitian detPoly factors clearanceBudget depth l u ord =
      .certified seg := by
  cases depth with
  | zero =>
      unfold resolveIsolatedSegment
      cases hC : certifyIntervalClearance piece hermitian 0 l u ord with
      | certified cert => exact (hNotClear0 cert hC).elim
      | singular _ _ _ _ _ _ => rw [hFac]
      | inconclusive _ _ => rw [hFac]
  | succ nextDepth =>
      unfold resolveIsolatedSegment
      cases hC : certifyIntervalClearance piece hermitian 0 l u ord with
      | certified cert => exact (hNotClear0 cert hC).elim
      | singular _ _ _ _ _ _ => rw [hFac]
      | inconclusive _ _ => rw [hFac]

/-- Recursive subdivision step for `resolveIsolatedSegment`: if `findClearCut` returns `mid` and
both halves certify at `nextDepth`, then `resolveIsolatedSegment` certifies `[l, u]` at `nextDepth + 1`. -/
theorem resolveIsolatedSegment_step_subdivide {n : Nat}
    (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (detPoly : Poly) (factors : List Poly) (clearanceBudget nextDepth : Nat)
    (l u : Rational) (hLt : l < u)
    (mid : Rational) (lLt : l < mid) (mLt : mid < u) (midNe : detPoly.eval ⟨mid, 0⟩ ≠ 0)
    (hCut : findClearCut detPoly l u hLt = some ⟨mid, lLt, mLt, midNe⟩)
    (leftSeg : IsolatedSegment piece hermitian l mid lLt.le)
    (rightSeg : IsolatedSegment piece hermitian mid u mLt.le)
    (hLeft : resolveIsolatedSegment piece hermitian detPoly factors clearanceBudget
      nextDepth l mid lLt.le = .certified leftSeg)
    (hRight : resolveIsolatedSegment piece hermitian detPoly factors clearanceBudget
      nextDepth mid u mLt.le = .certified rightSeg) :
    ∃ seg : IsolatedSegment piece hermitian l u hLt.le,
      resolveIsolatedSegment piece hermitian detPoly factors clearanceBudget
        (nextDepth + 1) l u hLt.le = .certified seg :=
  match hC : certifyIntervalClearance piece hermitian 0 l u hLt.le with
  | .certified cert =>
      ⟨.clear hLt.le cert,
        resolveIsolatedSegment_eq_certified_of_clear0 piece hermitian detPoly factors clearanceBudget
          (nextDepth + 1) l u hLt.le cert hC⟩
  | .singular _ _ _ _ _ _ =>
      match hF : tryFactorsIsolated piece hermitian l u hLt.le clearanceBudget factors with
      | .certified seg => ⟨seg, by unfold resolveIsolatedSegment; rw [hC]; dsimp only; rw [hF]⟩
      | .inconclusive _ _ _ =>
          ⟨.append hLt.le lLt.le mLt.le leftSeg rightSeg, by
            unfold resolveIsolatedSegment
            rw [hC]; dsimp only; rw [hF]; dsimp only
            rw [dite_eq_left hLt, hCut]; dsimp only; rw [hLeft, hRight]⟩
  | .inconclusive _ _ =>
      match hF : tryFactorsIsolated piece hermitian l u hLt.le clearanceBudget factors with
      | .certified seg => ⟨seg, by unfold resolveIsolatedSegment; rw [hC]; dsimp only; rw [hF]⟩
      | .inconclusive _ _ _ =>
          ⟨.append hLt.le lLt.le mLt.le leftSeg rightSeg, by
            unfold resolveIsolatedSegment
            rw [hC]; dsimp only; rw [hF]; dsimp only
            rw [dite_eq_left hLt, hCut]; dsimp only; rw [hLeft, hRight]⟩

end Purelib.LinearAlgebra.SpectralFlow.Crossings

namespace Purelib.LinearAlgebra.SpectralFlow

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Gaussian.Basic (Canonical)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.LinearAlgebra.SpectralFlow.Crossings

set_option genInjectivity false in
/-- Complete isolated finite-order crossing inventory for a checked chain starting at `startPoint`. -/
inductive IsolatedPathInventoryFrom {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → Chain (piece :: tail) →
    (startPoint : Rational) → piece.start ≤ startPoint → startPoint < piece.stop → Type where
  /-- Single final piece resolved into isolated finite-order crossing cells. -/
  | single {piece : RawPiece n} {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (segment : IsolatedSegment piece hermitian startPoint piece.stop startLt.le) :
      IsolatedPathInventoryFrom (Chain.single ordered hermitian) startPoint startGe startLt
  /-- Smooth clear join between two isolated segments. -/
  | clearJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (headSegment : IsolatedSegment piece hermitian startPoint piece.stop startLt.le)
      (tailInventory : IsolatedPathInventoryFrom rest next.start (Basic.le_refl _) (chainHeadOrdered rest)) :
      IsolatedPathInventoryFrom (Chain.cons ordered hermitian bounds entries rest) startPoint startGe startLt
  /-- Singular transverse join deduplicated via `JoinCrossingModel`. -/
  | singularJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (joinModel : JoinCrossingModel piece next hermitian rest.headHermitian bounds entries)
      (cutBounds : JoinCutBounds startPoint joinModel)
      (headSegment : IsolatedSegment piece hermitian startPoint joinModel.cuts.leftCut cutBounds.startLeCut)
      (tailInventory : IsolatedPathInventoryFrom rest joinModel.cuts.rightCut
        joinModel.cuts.rightCut_gt.le cutBounds.rightCutLtStop) :
      IsolatedPathInventoryFrom (Chain.cons ordered hermitian bounds entries rest) startPoint startGe startLt

constructive_injectivity IsolatedPathInventoryFrom

/-- Complete certified isolated finite-order crossing inventory of a checked Hermitian chain. -/
abbrev IsolatedPathInventory {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) : Type :=
  IsolatedPathInventoryFrom chain piece.start (Basic.le_refl _) (chainHeadOrdered chain)

namespace IsolatedPathInventoryFrom

/-- Total signed spectral flow summed over all isolated crossing events in the inventory. -/
@[expose] def signedFlow {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    IsolatedPathInventoryFrom chain startPoint startGe startLt → Int
  | _, _, _, _, _, _, .single _ _ seg => seg.signedFlow
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv => headSeg.signedFlow + tailInv.signedFlow
  | _, _, _, _, _, _, .singularJoin _ _ joinModel _ headSeg tailInv =>
      headSeg.signedFlow + joinModel.signedJump + tailInv.signedFlow

/-- Total count of isolated crossing/tangency events in the inventory. -/
@[expose] def eventCount {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    IsolatedPathInventoryFrom chain startPoint startGe startLt → Nat
  | _, _, _, _, _, _, .single _ _ seg => seg.events.length
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv => headSeg.events.length + tailInv.eventCount
  | _, _, _, _, _, _, .singularJoin _ _ _ _ headSeg tailInv => headSeg.events.length + 1 + tailInv.eventCount

/-- Total upward crossings across all odd-order layers of the inventory. -/
@[expose] def totalUpward {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    IsolatedPathInventoryFrom chain startPoint startGe startLt → Nat
  | _, _, _, _, _, _, .single _ _ seg => seg.totalUpward
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv => headSeg.totalUpward + tailInv.totalUpward
  | _, _, _, _, _, _, .singularJoin _ _ joinModel _ headSeg tailInv =>
      headSeg.totalUpward + joinModel.upward + tailInv.totalUpward

/-- Total downward crossings across all odd-order layers of the inventory. -/
@[expose] def totalDownward {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    IsolatedPathInventoryFrom chain startPoint startGe startLt → Nat
  | _, _, _, _, _, _, .single _ _ seg => seg.totalDownward
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv => headSeg.totalDownward + tailInv.totalDownward
  | _, _, _, _, _, _, .singularJoin _ _ joinModel _ headSeg tailInv =>
      headSeg.totalDownward + joinModel.downward + tailInv.totalDownward

/-- Total determinant vanishing order summed over all isolated events in the inventory. -/
@[expose] def totalDetVanishingOrder {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    IsolatedPathInventoryFrom chain startPoint startGe startLt → Nat
  | _, _, _, _, _, _, .single _ _ seg =>
      (seg.events.map fun e => e.model.detVanishingOrder).foldl (· + ·) 0
  | _, _, _, _, _, _, .clearJoin _ _ headSeg tailInv =>
      (headSeg.events.map fun e => e.model.detVanishingOrder).foldl (· + ·) 0 + tailInv.totalDetVanishingOrder
  | _, _, _, _, _, _, .singularJoin _ _ joinModel _ headSeg tailInv =>
      (headSeg.events.map fun e => e.model.detVanishingOrder).foldl (· + ·) 0 +
        joinModel.split.multiplicity + tailInv.totalDetVanishingOrder

/-- Global telescoping theorem for any isolated finite-order inventory:
`inventory.signedFlow = negInertia(H(startPoint)) - negInertia(H(stop))`. -/
theorem signedFlow_eq_inertia_diff {n : Nat} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    (inv : IsolatedPathInventoryFrom chain startPoint startGe startLt) →
    inv.signedFlow =
      ((Diagonalization.build (piece.eval startPoint)
          (piece.eval_hermitian chain.headHermitian startPoint)).signCounts.negative : Int) -
        ((Diagonalization.build (chain.lastPiece.eval chain.lastPiece.stop)
          (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop)).signCounts.negative : Int)
  | _, _, .single _ _, _, _, _, .single _ _ seg => seg.signedFlow_eq_inertia_diff
  | piece, next :: _, .cons _ hP _ entries rest, _, _, _, .clearJoin _ _ headSeg tailInv => by
      change headSeg.signedFlow + tailInv.signedFlow = _
      rw [headSeg.signedFlow_eq_inertia_diff, tailInv.signedFlow_eq_inertia_diff]
      have joinEq : piece.eval piece.stop = next.eval next.start :=
        Purelib.LinearAlgebra.Matrix.matrix_ext entries
      have hSame : (Diagonalization.build (piece.eval piece.stop) (piece.eval_hermitian hP piece.stop)).signCounts =
          (Diagonalization.build (next.eval next.start)
            (next.eval_hermitian rest.headHermitian next.start)).signCounts :=
        Crossings.signCounts_eq_of_matrix_eq joinEq _ _
      change _ - ((Diagonalization.build (piece.eval piece.stop) _).signCounts.negative : Int) +
          (((Diagonalization.build (next.eval next.start) _).signCounts.negative : Int) -
            ((Diagonalization.build (rest.lastPiece.eval rest.lastPiece.stop) _).signCounts.negative : Int)) =
          _ - ((Diagonalization.build (rest.lastPiece.eval rest.lastPiece.stop) _).signCounts.negative : Int)
      rw [hSame]
      omega0
  | _, _ :: _, .cons _ _ _ _ rest, _, _, _, .singularJoin _ _ joinModel _ headSeg tailInv => by
      change headSeg.signedFlow + joinModel.signedJump + tailInv.signedFlow = _
      rw [headSeg.signedFlow_eq_inertia_diff, ← joinModel.local_jump, tailInv.signedFlow_eq_inertia_diff]
      change _ + (_ - _) +
          (_ - ((Diagonalization.build (rest.lastPiece.eval rest.lastPiece.stop) _).signCounts.negative : Int)) =
          _ - ((Diagonalization.build (rest.lastPiece.eval rest.lastPiece.stop) _).signCounts.negative : Int)
      omega0

end IsolatedPathInventoryFrom

set_option genInjectivity false in
/-- Complete typed outcome of `prepareIsolated` allowing arbitrary finite-order isolated crossings and tangencies. -/
inductive IsolatedFlowOutcome {n : Nat} (pieces : List (RawPiece n)) (request : FlowRequest) where
  /-- The raw path failed piece ordering, Hermitian symmetry or join validation. -/
  | invalidPath (failure : ChainFailure pieces) (checked : checkChain pieces = .error failure)
  /-- The initial endpoint matrix `H(a)` is singular. -/
  | singularStart {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (endpoint : Diagonalization.EndpointPreparation (piece.eval piece.start)
        (piece.eval_hermitian chain.headHermitian piece.start))
      (index : Fin n) (zero : endpoint.diagonalization.diagonal index index = 0)
      (outcome_eq : endpoint.outcome = .singular index zero)
  /-- The final endpoint matrix `H(b)` is singular. -/
  | singularEnd {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (endpoint : Diagonalization.EndpointPreparation (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop))
      (index : Fin n) (zero : endpoint.diagonalization.diagonal index index = 0)
      (outcome_eq : endpoint.outcome = .singular index zero)
  /-- A piece has an identically zero determinant polynomial. -/
  | identicallySingular {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (badPiece : RawPiece n) (member : badPiece ∈ piece :: tail)
      (detZero : badPiece.determinant.isZero = true)
      (allZero : ∀ t : Rational, Laplace.scalarDeterminant n (badPiece.eval t) = 0)
  /-- A proved nontransverse or derivative-mismatch obstruction was found at a singular join. -/
  | obstructedJoin {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (leftPiece rightPiece : RawPiece n)
      (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
      (joinTime : leftPiece.stop = rightPiece.start)
      (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
      (obstruction : JoinObstruction leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
  /-- Finite budget exhausted; retains all unresolved subintervals and stopping reason. -/
  | inconclusive {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (unresolved : List (Rational × Rational)) (reason : SearchStopReason)
  /-- Complete certified isolated finite-order crossing inventory with clear endpoints. -/
  | success {piece tail} (chain : Chain (piece :: tail)) (pieces_eq : pieces = piece :: tail)
      (startEndpoint : Diagonalization.EndpointPreparation (piece.eval piece.start)
        (piece.eval_hermitian chain.headHermitian piece.start))
      (startClear : Diagonalization.EndpointClear startEndpoint.diagonalization)
      (startClear_eq : startEndpoint.outcome = .clear startClear)
      (endEndpoint : Diagonalization.EndpointPreparation (chain.lastPiece.eval chain.lastPiece.stop)
        (chain.lastPiece.eval_hermitian chain.lastHermitian chain.lastPiece.stop))
      (endClear : Diagonalization.EndpointClear endEndpoint.diagonalization)
      (endClear_eq : endEndpoint.outcome = .clear endClear)
      (inventory : IsolatedPathInventory chain)

constructive_injectivity IsolatedFlowOutcome

set_option genInjectivity false in
/-- Helper outcome for resolving a chain tail in `prepareIsolated`. -/
private inductive IsolatedTailOutcome {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) (startPoint : Rational)
    (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop) where
  | identicallySingular (badPiece : RawPiece n) (member : badPiece ∈ piece :: tail)
      (detZero : badPiece.determinant.isZero = true)
      (allZero : ∀ t : Rational, Laplace.scalarDeterminant n (badPiece.eval t) = 0)
  | obstructedJoin (leftPiece rightPiece : RawPiece n)
      (leftHerm : CoefficientHermitian leftPiece) (rightHerm : CoefficientHermitian rightPiece)
      (joinTime : leftPiece.stop = rightPiece.start)
      (joinEntries : ∀ r c, leftPiece.eval leftPiece.stop r c = rightPiece.eval rightPiece.start r c)
      (obstruction : JoinObstruction leftPiece rightPiece leftHerm rightHerm joinTime joinEntries)
  | inconclusive (unresolved : List (Rational × Rational)) (reason : SearchStopReason)
  | certified (inventory : IsolatedPathInventoryFrom chain startPoint startGe startLt)

/-- Recursively resolve a checked Hermitian chain into an `IsolatedPathInventoryFrom`. -/
private def prepareIsolatedTail {n : Nat} (request : FlowRequest) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    (startPoint : Rational) → (startGe : piece.start ≤ startPoint) → (startLt : startPoint < piece.stop) →
    IsolatedTailOutcome chain startPoint startGe startLt
  | piece, [], .single ordered hermitian, startPoint, startGe, startLt =>
      let detPoly := piece.determinant
      if hZero : detPoly.isZero = true then
        .identicallySingular piece (List.Mem.head _) hZero (fun t => by
          have hz := Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_eq_zero_of_isZero hZero ⟨t, 0⟩
          rw [RawPiece.eval_determinant] at hz
          exact hz)
      else
        let factors := extractRealSquarefreeFactors detPoly
        match resolveIsolatedSegment piece hermitian detPoly factors request.clearanceBudget
            request.searchDepth startPoint piece.stop startLt.le with
        | .inconclusive unres _ reason => .inconclusive unres reason
        | .certified seg => .certified (.single startGe startLt seg)
  | piece, next :: rest, .cons ordered hermitian bounds entries tailChain, startPoint, startGe, startLt =>
      let detPoly := piece.determinant
      if hZero : detPoly.isZero = true then
        .identicallySingular piece (List.Mem.head _) hZero (fun t => by
          have hz := Purelib.Polynomial.Dense.Basic.DensePolynomial.eval_eq_zero_of_isZero hZero ⟨t, 0⟩
          rw [RawPiece.eval_determinant] at hz
          exact hz)
      else
        let factors := extractRealSquarefreeFactors detPoly
        let joinEp := piece.prepareAt hermitian piece.stop
        match joinEp.outcome with
        | .clear _ =>
            match resolveIsolatedSegment piece hermitian detPoly factors request.clearanceBudget
                request.searchDepth startPoint piece.stop startLt.le with
            | .inconclusive unres _ reason => .inconclusive unres reason
            | .certified headSeg =>
                match prepareIsolatedTail request tailChain next.start (Basic.le_refl _)
                    (chainHeadOrdered tailChain) with
                | .identicallySingular bp mem dz az => .identicallySingular bp (List.Mem.tail _ mem) dz az
                | .obstructedJoin lp rp lh rh jt je obs => .obstructedJoin lp rp lh rh jt je obs
                | .inconclusive unres reason => .inconclusive unres reason
                | .certified tailInv => .certified (.clearJoin startGe startLt headSeg tailInv)
        | .singular _ _ =>
            let nextOrd := chainHeadOrdered tailChain
            match findClearCut detPoly startPoint piece.stop startLt,
                findClearCut next.determinant next.start next.stop nextOrd with
            | some ⟨lCut, startLtLCut, lCutLtStop, _⟩, some ⟨rCut, startLtRCut, rCutLtStop, _⟩ =>
                match resolveJoinCrossing piece next hermitian tailChain.headHermitian bounds entries
                    request.clearanceBudget request.joinRefineBudget lCut rCut
                    (startGe.trans startLtLCut.le) lCutLtStop startLtRCut rCutLtStop.le with
                | .obstructed obs =>
                    .obstructedJoin piece next hermitian tailChain.headHermitian bounds entries obs
                | .inconclusive unres _ reason => .inconclusive unres reason
                | .transverse joinModel =>
                    if hStartLe : startPoint ≤ joinModel.cuts.leftCut then
                      if hRightLt : joinModel.cuts.rightCut < next.stop then
                        match resolveIsolatedSegment piece hermitian detPoly factors request.clearanceBudget
                            request.searchDepth startPoint joinModel.cuts.leftCut hStartLe with
                        | .inconclusive unres _ reason => .inconclusive unres reason
                        | .certified headSeg =>
                            match prepareIsolatedTail request tailChain joinModel.cuts.rightCut
                                joinModel.cuts.rightCut_gt.le hRightLt with
                            | .identicallySingular bp mem dz az =>
                                .identicallySingular bp (List.Mem.tail _ mem) dz az
                            | .obstructedJoin lp rp lh rh jt je obs => .obstructedJoin lp rp lh rh jt je obs
                            | .inconclusive unres reason => .inconclusive unres reason
                            | .certified tailInv =>
                                .certified (.singularJoin startGe startLt joinModel ⟨hStartLe, hRightLt⟩
                                  headSeg tailInv)
                      else
                        .inconclusive [(next.start, next.stop)] .refinementBudgetExhausted
                    else
                      .inconclusive [(startPoint, piece.stop)] .refinementBudgetExhausted
            | _, _ =>
                .inconclusive [(startPoint, piece.stop), (next.start, next.stop)] .refinementBudgetExhausted

/-- Executable finite spectral flow preparation accepting arbitrary finite-order isolated crossings and tangencies.

Unlike strict `SpectralFlow.prepare` (which requires transversality `m = 1` and rejects higher-order
vanishing as `.obstructedInterior`), `prepareIsolated` peels uniform and mixed-order isolated crossings
(`t²`, `t³`, `t⁴`, `diag(t, t², t³)`) into certified `PeeledCrossingModel` events while retaining exact
orders, kernel multiplicities, and the global telescoping inertia identity. -/
def prepareIsolated {n : Nat} (pieces : List (RawPiece n)) (request : FlowRequest) :
    IsolatedFlowOutcome pieces request :=
  match hCheck : checkChain pieces with
  | .error failure => .invalidPath failure hCheck
  | .ok checked =>
      match pieces, checked with
      | [], chain => nomatch chain
      | piece :: _, chain =>
          let startEp := chain.prepareStart
          match hStart : startEp.outcome with
          | .singular idx zero => .singularStart chain rfl startEp idx zero hStart
          | .clear startClear =>
              let endEp := chain.prepareEnd
              match hEnd : endEp.outcome with
              | .singular idx zero => .singularEnd chain rfl endEp idx zero hEnd
              | .clear endClear =>
                  match prepareIsolatedTail request chain piece.start (Basic.le_refl _) (chainHeadOrdered chain) with
                  | .identicallySingular bp mem dz az => .identicallySingular chain rfl bp mem dz az
                  | .obstructedJoin lp rp lh rh jt je obs => .obstructedJoin chain rfl lp rp lh rh jt je obs
                  | .inconclusive unres reason => .inconclusive chain rfl unres reason
                  | .certified inv => .success chain rfl startEp startClear hStart endEp endClear hEnd inv

set_option genInjectivity false in
/-- Certified clear-join head resolution step for `IsolatedChainResolutionPlan.clearJoin`. -/
structure IsolatedClearJoinStep {n : Nat} (request : FlowRequest) (piece : RawPiece n)
    (hermitian : CoefficientHermitian piece) (startPoint : Rational) (startLt : startPoint < piece.stop) where
  /-- Proof that the piece determinant is not identically zero. -/
  detNe : piece.determinant.isZero = false
  /-- Clear-endpoint certificate at the join `piece.stop`. -/
  joinClear : Diagonalization.EndpointClear (piece.prepareAt hermitian piece.stop).diagonalization
  /-- Proof that `prepareAt` produces `.clear joinClear`. -/
  joinClear_eq : (piece.prepareAt hermitian piece.stop).outcome = .clear joinClear
  /-- Certified isolated segment from `startPoint` to `piece.stop`. -/
  headSegment : IsolatedSegment piece hermitian startPoint piece.stop startLt.le
  /-- Proof that `resolveIsolatedSegment` returns `.certified headSegment`. -/
  head_eq : resolveIsolatedSegment piece hermitian piece.determinant
    (extractRealSquarefreeFactors piece.determinant) request.clearanceBudget request.searchDepth
    startPoint piece.stop startLt.le = .certified headSegment

constructive_injectivity IsolatedClearJoinStep

set_option genInjectivity false in
/-- Certified singular-join resolution and isolated head segment step for
`IsolatedChainResolutionPlan.singularJoin`. -/
structure IsolatedSingularJoinStep {n : Nat} (request : FlowRequest) {piece next : RawPiece n}
    (hermitian : CoefficientHermitian piece) (nextHermitian : CoefficientHermitian next)
    (bounds : piece.stop = next.start) (entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c)
    (startPoint : Rational) (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
    (nextOrdered : next.start < next.stop) where
  /-- Certified singular-join cuts and transverse `JoinCrossingModel`. -/
  join : SingularJoinResolution request hermitian nextHermitian bounds entries startPoint startGe startLt nextOrdered
  /-- Certified isolated segment from `startPoint` to `join.joinModel.cuts.leftCut`. -/
  headSegment : IsolatedSegment piece hermitian startPoint join.joinModel.cuts.leftCut join.startLeCut
  /-- Proof that `resolveIsolatedSegment` returns `.certified headSegment`. -/
  head_eq : resolveIsolatedSegment piece hermitian piece.determinant
    (extractRealSquarefreeFactors piece.determinant) request.clearanceBudget request.searchDepth
    startPoint join.joinModel.cuts.leftCut join.startLeCut = .certified headSegment

constructive_injectivity IsolatedSingularJoinStep

set_option genInjectivity false in
/-- Complete inductive resolution plan certifying that `prepareIsolatedTail` returns `.certified` on a chain. -/
inductive IsolatedChainResolutionPlan {n : Nat} (request : FlowRequest) :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → (chain : Chain (piece :: tail)) →
    (startPoint : Rational) → piece.start ≤ startPoint → startPoint < piece.stop → Type where
  /-- Final piece resolved by `resolveIsolatedSegment`. -/
  | single {piece : RawPiece n} {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (detNe : piece.determinant.isZero = false)
      (segment : IsolatedSegment piece hermitian startPoint piece.stop startLt.le)
      (seg_eq : resolveIsolatedSegment piece hermitian piece.determinant
        (extractRealSquarefreeFactors piece.determinant) request.clearanceBudget request.searchDepth
        startPoint piece.stop startLt.le = .certified segment) :
      IsolatedChainResolutionPlan request (Chain.single ordered hermitian) startPoint startGe startLt
  /-- Clear join followed by a plan for the tail chain. -/
  | clearJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (step : IsolatedClearJoinStep request piece hermitian startPoint startLt)
      (tailPlan : IsolatedChainResolutionPlan request rest next.start (Basic.le_refl _) (chainHeadOrdered rest)) :
      IsolatedChainResolutionPlan request (Chain.cons ordered hermitian bounds entries rest)
        startPoint startGe startLt
  /-- Singular transverse join deduplicated via `resolveJoinCrossing`, followed by a tail plan. -/
  | singularJoin {piece next : RawPiece n} {tail : List (RawPiece n)}
      {ordered : piece.start < piece.stop} {hermitian : CoefficientHermitian piece}
      {bounds : piece.stop = next.start}
      {entries : ∀ r c, piece.eval piece.stop r c = next.eval next.start r c}
      {rest : Chain (next :: tail)}
      {startPoint : Rational} (startGe : piece.start ≤ startPoint) (startLt : startPoint < piece.stop)
      (step : IsolatedSingularJoinStep request hermitian rest.headHermitian bounds entries
        startPoint startGe startLt (chainHeadOrdered rest))
      (tailPlan : IsolatedChainResolutionPlan request rest step.join.joinModel.cuts.rightCut
        step.join.joinModel.cuts.rightCut_gt.le step.join.rightCutLtStop) :
      IsolatedChainResolutionPlan request (Chain.cons ordered hermitian bounds entries rest)
        startPoint startGe startLt

constructive_injectivity IsolatedChainResolutionPlan

/-- Extract the certified `IsolatedPathInventoryFrom` assembled by an `IsolatedChainResolutionPlan`. -/
@[expose] def IsolatedChainResolutionPlan.inventory {n : Nat} {request : FlowRequest} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    IsolatedChainResolutionPlan request chain startPoint startGe startLt →
    IsolatedPathInventoryFrom chain startPoint startGe startLt
  | _, _, _, _, _, _, .single startGe startLt _ seg _ => .single startGe startLt seg
  | _, _, _, _, _, _, .clearJoin startGe startLt step tailPlan =>
      .clearJoin startGe startLt step.headSegment tailPlan.inventory
  | _, _, _, _, _, _, .singularJoin startGe startLt step tailPlan =>
      .singularJoin startGe startLt step.join.joinModel ⟨step.join.startLeCut, step.join.rightCutLtStop⟩
        step.headSegment tailPlan.inventory

private theorem prepareIsolatedTail_eq_certified_of_plan {n : Nat} {request : FlowRequest} :
    {piece : RawPiece n} → {tail : List (RawPiece n)} → {chain : Chain (piece :: tail)} →
    {startPoint : Rational} → {startGe : piece.start ≤ startPoint} → {startLt : startPoint < piece.stop} →
    (plan : IsolatedChainResolutionPlan request chain startPoint startGe startLt) →
    prepareIsolatedTail request chain startPoint startGe startLt = .certified plan.inventory
  | p, [], .single ord herm, sP, sGe, sLt, .single _ _ detNe seg segEq => by
      change (if hZero : p.determinant.isZero = true then _ else _) = _
      dsimp only [IsolatedChainResolutionPlan.inventory]
      rw [dite_eq_right (by rw [detNe]; decide), segEq]
  | p, nxt :: tl, .cons ord herm bounds entries rest, sP, sGe, sLt,
      .clearJoin _ _ step tailPlan => by
      have ihTail := prepareIsolatedTail_eq_certified_of_plan tailPlan
      change (if hZero : p.determinant.isZero = true then _ else _) = _
      dsimp only [IsolatedChainResolutionPlan.inventory]
      rw [dite_eq_right (by rw [step.detNe]; decide), step.joinClear_eq]
      dsimp only
      rw [step.head_eq]
      dsimp only
      rw [ihTail]
  | p, nxt :: tl, .cons ord herm bounds entries rest, sP, sGe, sLt,
      .singularJoin _ _ step tailPlan => by
      have ihTail := prepareIsolatedTail_eq_certified_of_plan tailPlan
      change (if hZero : p.determinant.isZero = true then _ else _) = _
      dsimp only [IsolatedChainResolutionPlan.inventory]
      rw [dite_eq_right (by rw [step.join.detNeZero]; decide), step.join.joinSing_eq]
      dsimp only
      rw [step.join.leftCut.find_eq, step.join.rightCut.find_eq]
      dsimp only
      rw [step.join.join_eq]
      dsimp only
      rw [dite_eq_left step.join.startLeCut, dite_eq_left step.join.rightCutLtStop, step.head_eq]
      dsimp only
      rw [ihTail]

/-- Bridge theorem: any checked chain with clear endpoints and an `IsolatedChainResolutionPlan`
causes `prepareIsolated` to return `.success` with `plan.inventory`. -/
theorem prepareIsolated_eq_success_of_plan {n : Nat} {piece : RawPiece n} {tail : List (RawPiece n)}
    (chain : Chain (piece :: tail)) (request : FlowRequest)
    (startClear : Diagonalization.EndpointClear chain.prepareStart.diagonalization)
    (endClear : Diagonalization.EndpointClear chain.prepareEnd.diagonalization)
    (plan : IsolatedChainResolutionPlan request chain piece.start (Basic.le_refl _) (chainHeadOrdered chain)) :
    prepareIsolated (piece :: tail) request =
      .success chain rfl chain.prepareStart startClear (endpointClear_outcome_eq chain.prepareStart startClear)
        chain.prepareEnd endClear (endpointClear_outcome_eq chain.prepareEnd endClear)
        plan.inventory := by
  have checked := checkChain_eq_ok_of_chain chain
  have startClear_eq := endpointClear_outcome_eq chain.prepareStart startClear
  have endClear_eq := endpointClear_outcome_eq chain.prepareEnd endClear
  unfold prepareIsolated
  split
  · next _ hErr => rw [checked] at hErr; cases hErr
  · next chain' hOk =>
      have hChainEq : chain' = chain := Except.ok.inj (hOk.symm.trans checked)
      subst hChainEq
      dsimp only
      split
      · next _ _ hS => rw [startClear_eq] at hS; cases hS
      · next startClear' hStart =>
          have hSEq : startClear' = startClear :=
            Diagonalization.EndpointOutcome.clear.inj (hStart.symm.trans startClear_eq)
          subst hSEq
          split
          · next _ _ hE => rw [endClear_eq] at hE; cases hE
          · next endClear' hEnd =>
              have hEEq : endClear' = endClear :=
                Diagonalization.EndpointOutcome.clear.inj (hEnd.symm.trans endClear_eq)
              subst hEEq
              rw [prepareIsolatedTail_eq_certified_of_plan plan]

end Purelib.LinearAlgebra.SpectralFlow
