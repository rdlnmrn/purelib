module

public import Purelib.LinearAlgebra.SpectralFlow.Crossings.Schur
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Executable principal-block search, nontransverse obstruction certification and crossing resolution. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Crossings

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Gaussian.Basic (Canonical)
open Purelib.Data.Fin (Bijection)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Hermitian.Path
open Purelib.LinearAlgebra.Matrix.Determinant
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.PolynomialMatrix.Inverse.Scaled
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian

/-- Enumerate all Boolean masks on `Fin n` constructively. -/
def allMasks : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      let prev := allMasks n
      (prev.map fun f => Fin.cases false f) ++ (prev.map fun f => Fin.cases true f)

/-- Count how many entries of a Boolean mask are `true`. -/
def maskCount : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + maskCount (fun i => f i.succ)

/-- Collect all non-empty masks ordered by ascending selected cardinality `1, 2, ..., n`. -/
def orderedNonemptyMasks (n : Nat) : List (Fin n → Bool) :=
  let all := allMasks n
  let rec bySize (k : Nat) : List (Fin n → Bool) :=
    match k with
    | 0 => []
    | m + 1 => bySize m ++ all.filter (fun f => decide (maskCount f = m + 1))
  bySize n

/-- Decidability of real-valuedness for a dense Gaussian polynomial. -/
instance decidableIsRealPoly (p : Poly) : Decidable (IsRealPoly p) :=
  inferInstanceAs (Decidable ((p - Conjugate.polynomial p).isZero = true))

/-- Check coefficientwise Hermitian symmetry of a polynomial matrix without requiring ordered piece bounds. -/
def checkPolyMatrixHermitian {n : Nat} (matrix : PolyMatrix n) :
    Option (PLift (∀ row column,
      (matrix row column).normalize = (Conjugate.polynomial (matrix column row)).normalize)) :=
  let mismatch := fun row column : Fin n =>
    if (matrix row column).normalize = (Conjugate.polynomial (matrix column row)).normalize then (0 : Nat) else 1
  match Matrix.Pivot.scan mismatch with
  | .found _ _ _ => none
  | .zero allZero =>
      some ⟨fun row column => by
        by_cases eq : (matrix row column).normalize = (Conjugate.polynomial (matrix column row)).normalize
        · exact eq
        · have h := allZero row column
          change (if (matrix row column).normalize =
            (Conjugate.polynomial (matrix column row)).normalize then (0 : Nat) else 1) = 0 at h
          rw [ite_eq_right eq] at h
          exact Nat.noConfusion h⟩

/-- Negate a polynomial scaled-inverse candidate `(δ, M) ↦ (-δ, -M)`. -/
def negateScaledInverse {d : Nat} (data : Basic.ScaledInverseData Canonical d) :
    Basic.ScaledInverseData Canonical d :=
  ⟨-data.scalar, SquareMatrix.matrixOfFn fun row column => -(data.inverse row column)⟩

/-- Multiply a polynomial scaled-inverse candidate by `conj(δ)` so the scalar is nonnegative real on ℝ. -/
def realPositiveScaledInverse {d : Nat} (data : Basic.ScaledInverseData Canonical d) :
    Basic.ScaledInverseData Canonical d :=
  let factor := Conjugate.polynomial data.scalar
  ⟨factor * data.scalar, SquareMatrix.matrixOfFn fun row column => factor * data.inverse row column⟩

/-- Compute and certify a real-valued polynomial scaled inverse of `D` with positive scalar at `lower` and `upper`. -/
def preparePositiveScaledInverse {d : Nat} (D : PolyMatrix d) (lower upper : Rational) :
    Option ((data : Basic.ScaledInverseData Canonical d) ×'
      Coefficients.Products D data ×'
      IsRealPoly data.scalar ×'
      (0 < (data.scalar.eval ⟨lower, 0⟩).re) ×'
      (0 < (data.scalar.eval ⟨upper, 0⟩).re)) :=
  let raw := Adjugate.compute D
  let candidates : List (Basic.ScaledInverseData Canonical d) :=
    [raw, negateScaledInverse raw, realPositiveScaledInverse raw]
  let rec tryList : List (Basic.ScaledInverseData Canonical d) →
      Option ((data : Basic.ScaledInverseData Canonical d) ×'
        Coefficients.Products D data ×'
        IsRealPoly data.scalar ×'
        (0 < (data.scalar.eval ⟨lower, 0⟩).re) ×'
        (0 < (data.scalar.eval ⟨upper, 0⟩).re))
    | [] => none
    | cand :: rest =>
        if hReal : IsRealPoly cand.scalar then
          if hPosL : 0 < (cand.scalar.eval ⟨lower, 0⟩).re then
            if hPosU : 0 < (cand.scalar.eval ⟨upper, 0⟩).re then
              match Coefficients.check D cand with
              | .ok prods => some ⟨cand, prods, hReal, hPosL, hPosU⟩
              | .error _ => tryList rest
            else tryList rest
          else tryList rest
        else tryList rest
  tryList candidates

set_option genInjectivity false in
/-- Block permutation `(k, d)`, certified complementary scaled inverse `(δ, M)`,
constant-inertia clearance of `D`, and exact Schur quotient `N = q * R` on `[lower, upper]`. -/
structure SchurReduction {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (factor : Poly) where
  /-- Vanishing Schur block dimension `k`. -/
  multiplicity : Nat
  /-- Complementary invertible block dimension `d`. -/
  complement : Nat
  /-- Positive multiplicity witness. -/
  multiplicity_pos : 0 < multiplicity
  /-- Partition dimension equality `k + d = n`. -/
  dim_eq : multiplicity + complement = n
  /-- Explicit index bijection placing the vanishing block first. -/
  bijection : Bijection (multiplicity + complement) n
  /-- Certified polynomial scaled inverse of the complementary block `D`. -/
  invData : Basic.ScaledInverseData Canonical complement
  /-- Coefficientwise proof that `invData` is a two-sided scaled inverse of `D`. -/
  invProducts : Coefficients.Products (blockBB (polyPermute bijection piece.entries)) invData
  /-- Reduced polynomial matrix `R` satisfying `N = q * R`. -/
  reduced : PolyMatrix multiplicity
  /-- Coefficientwise proof of exact division `N = q * R`. -/
  exactDiv : ExactPolyMatrixDiv (polySchurNumerator (polyPermute bijection piece.entries) invData) factor reduced
  /-- Constant-inertia clearance of the complementary block `D` on `[lower, upper]`. -/
  complementClear : IntervalClearance
    ⟨piece.start, piece.stop, blockBB (polyPermute bijection piece.entries)⟩
    (blockBB_hermitian (polyPermute_hermitian bijection hermitian)) lower upper ordered

constructive_injectivity SchurReduction

set_option genInjectivity false in
/-- Proved nontransverse crossing obstruction on `[lower, upper]` for a Hermitian piece and real factor `q`.

Retains the original piece, factor `q`, block permutation `(k, d)`, certified complementary inverse `(δ, M)`,
exact Schur quotient `N = q * R`, and an explicit proof that `R` is singular at every root of `q`
(either via `q ∣ det(R)` or at an explicit rational root `point ∈ [lower, upper]` of `q`). -/
inductive NontransverseObstruction {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (factor : Poly) where
  /-- Algebraic obstruction: `q` divides `det(R)` while `D` is clear on `[lower, upper]`, so `det(R(z)) = 0`
  at every root `z` of `q`, making the crossing form `K*(z) H_π'(z) K(z) = δ(z) q'(z) R(z)` singular. -/
  | factorDividesReducedDet
      (reduction : SchurReduction piece hermitian lower upper ordered factor)
      (detQuot : Poly)
      (detDiv : (Determinant.determinant reduction.multiplicity reduction.reduced - factor * detQuot).isZero = true)
  /-- Rational-root obstruction: `q(point) = 0` at a rational point inside `[lower, upper]` where `R(point)` has
  a proved singular diagonalization coordinate. -/
  | rationalSingularReduced
      (reduction : SchurReduction piece hermitian lower upper ordered factor)
      (reducedHermitian : CoefficientHermitian ⟨piece.start, piece.stop, reduction.reduced⟩)
      (point : Rational) (inside : lower ≤ point ∧ point ≤ upper) (isRoot : factor.eval ⟨point, 0⟩ = 0)
      (endpoint : Diagonalization.EndpointPreparation
        (RawPiece.eval ⟨piece.start, piece.stop, reduction.reduced⟩ point)
        (RawPiece.eval_hermitian ⟨piece.start, piece.stop, reduction.reduced⟩ reducedHermitian point))
      (index : Fin reduction.multiplicity) (zero : endpoint.diagonalization.diagonal index index = 0)
      (outcome_eq : endpoint.outcome = .singular index zero)

constructive_injectivity NontransverseObstruction

/-- A `factorDividesReducedDet` obstruction proves `det(R(z)) = 0` at every root `z` of `q`. -/
theorem NontransverseObstruction.det_reduced_zero_of_div {k : Nat} {factor detQuot : Poly}
    {reduced : PolyMatrix k}
    (detDiv : (Determinant.determinant k reduced - factor * detQuot).isZero = true)
    (z : Canonical) (isRoot : factor.eval z = 0) :
    Laplace.scalarDeterminant k (Evaluation.evalMatrix z reduced) = 0 := by
  have zeroEval := DensePolynomial.eval_eq_zero_of_isZero detDiv z
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, isRoot, zero_mul, Gaussian.Basic.sub_zero,
    Determinant.eval_determinant] at zeroEval
  exact zeroEval

set_option genInjectivity false in
/-- Stopping reason when a finite crossing-model search ends inconclusively. -/
inductive SearchStopReason where
  /-- The clearance bisection budget was exhausted before certifying `D` and `R`. -/
  | clearanceBudgetExhausted
  /-- No principal block admitted a certified inverse and exact Schur quotient within the current interval. -/
  | noPrincipalBlockResolved
  /-- The root-interval refinement budget was exhausted. -/
  | refinementBudgetExhausted

constructive_injectivity SearchStopReason

set_option genInjectivity false in
/-- Typed outcome of searching for a transverse model or obstruction on `[lower, upper]` for factor `q`. -/
inductive LocalModelOutcome {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper) (factor : Poly) where
  /-- A certified transverse principal-block model on `[lower, upper]`. -/
  | transverse (model : TransverseModel piece hermitian lower upper ordered)
      (factor_eq : model.crossing.factor = factor)
  /-- A proved nontransverse obstruction on `[lower, upper]`. -/
  | obstructed (obstruction : NontransverseObstruction piece hermitian lower upper ordered factor)
  /-- Finite search stopped without certifying either a transverse model or an obstruction. -/
  | inconclusive (unresolved : List (Rational × Rational)) (budget : Nat) (reason : SearchStopReason)

constructive_injectivity LocalModelOutcome

/-- Return both the exact polynomial matrix quotient and its exact-divisibility proof. -/
def dividePolyMatrixCertified {k : Nat} (numerator : PolyMatrix k) (q : Poly) :
    Option { quotient : PolyMatrix k // ExactPolyMatrixDiv numerator q quotient } :=
  match h : dividePolyMatrix numerator q with
  | none => none
  | some quot => some ⟨quot, dividePolyMatrix_correct h⟩

/-- Try one specific principal subset mask on `[lower, upper]` for a real sign-changing factor `q`. -/
def tryMask {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper)
    (factor : Poly) (factorReal : IsRealPoly factor) (factorRising : Bool)
    (factorSigns :
      if factorRising then (factor.eval ⟨lower, 0⟩).re < 0 ∧ 0 < (factor.eval ⟨upper, 0⟩).re
      else 0 < (factor.eval ⟨lower, 0⟩).re ∧ (factor.eval ⟨upper, 0⟩).re < 0)
    (budget : Nat) (mask : Fin n → Bool) :
    LocalModelOutcome piece hermitian lower upper ordered factor :=
  match subsetSplit mask with
  | ⟨k, d, dimEq, bijection⟩ =>
    if hk : 0 < k then
      match preparePositiveScaledInverse (blockBB (polyPermute bijection piece.entries)) lower upper with
      | none => .inconclusive [(lower, upper)] budget .noPrincipalBlockResolved
      | some ⟨invData, invProds, scalarReal, scalarPosL, scalarPosU⟩ =>
          match dividePolyMatrixCertified (polySchurNumerator (polyPermute bijection piece.entries) invData) factor with
          | none => .inconclusive [(lower, upper)] budget .noPrincipalBlockResolved
          | some ⟨reduced, exactDiv⟩ =>
              match certifyIntervalClearance
                  ⟨piece.start, piece.stop, blockBB (polyPermute bijection piece.entries)⟩
                  (blockBB_hermitian (polyPermute_hermitian bijection hermitian))
                  budget lower upper ordered with
              | .singular _ _ _ _ _ _ => .inconclusive [(lower, upper)] budget .noPrincipalBlockResolved
              | .inconclusive unres _ => .inconclusive unres budget .clearanceBudgetExhausted
              | .certified dClear =>
                  let reduction : SchurReduction piece hermitian lower upper ordered factor :=
                    ⟨k, d, hk, dimEq, bijection, invData, invProds, reduced, exactDiv, dClear⟩
                  let rDet := Determinant.determinant k reduced
                  let detDivRes := rDet.divMod factor
                  if hDetDiv : (rDet - factor * detDivRes.quotient).isZero = true then
                    .obstructed (.factorDividesReducedDet reduction detDivRes.quotient hDetDiv)
                  else
                    match checkPolyMatrixHermitian reduced with
                    | none => .inconclusive [(lower, upper)] budget .noPrincipalBlockResolved
                    | some ⟨rHerm⟩ =>
                        match certifyIntervalClearance ⟨piece.start, piece.stop, reduced⟩ rHerm
                            budget lower upper ordered with
                        | .certified rClear =>
                            .transverse
                              { schur :=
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
                                crossing :=
                                  { factor := factor
                                    factorReal := factorReal
                                    factorRising := factorRising
                                    factorSigns := factorSigns }
                                reduced := reduced
                                exactDiv := exactDiv
                                reducedHermitian := rHerm
                                reducedClear := rClear }
                              rfl
                        | .singular point inside ep idx zero outEq =>
                            if hRoot : factor.eval ⟨point, 0⟩ = 0 then
                              .obstructed (.rationalSingularReduced reduction rHerm
                                point inside hRoot ep idx zero outEq)
                            else
                              .inconclusive [(lower, upper)] budget .clearanceBudgetExhausted
                        | .inconclusive unres _ =>
                            .inconclusive unres budget .clearanceBudgetExhausted
    else
      .inconclusive [(lower, upper)] budget .noPrincipalBlockResolved

/-- Search all nonempty principal masks (ascending in multiplicity `k = 1..n`) on `[lower, upper]`. -/
def searchMasks {n : Nat} (piece : RawPiece n) (hermitian : CoefficientHermitian piece)
    (lower upper : Rational) (ordered : lower ≤ upper)
    (factor : Poly) (factorReal : IsRealPoly factor) (factorRising : Bool)
    (factorSigns :
      if factorRising then (factor.eval ⟨lower, 0⟩).re < 0 ∧ 0 < (factor.eval ⟨upper, 0⟩).re
      else 0 < (factor.eval ⟨lower, 0⟩).re ∧ (factor.eval ⟨upper, 0⟩).re < 0)
    (budget : Nat) : LocalModelOutcome piece hermitian lower upper ordered factor :=
  let rec go (masks : List (Fin n → Bool)) (lastUnres : List (Rational × Rational))
      (lastReason : SearchStopReason) : LocalModelOutcome piece hermitian lower upper ordered factor :=
    match masks with
    | [] => .inconclusive lastUnres budget lastReason
    | mask :: rest =>
        match tryMask piece hermitian lower upper ordered factor factorReal factorRising factorSigns budget mask with
        | .transverse model hEq => .transverse model hEq
        | .obstructed obs => .obstructed obs
        | .inconclusive unres _ reason => go rest unres reason
  go (orderedNonemptyMasks n) [(lower, upper)] .noPrincipalBlockResolved

end Purelib.LinearAlgebra.SpectralFlow.Crossings
