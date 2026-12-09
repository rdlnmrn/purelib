module

public import Purelib.LinearAlgebra.SpectralFlow.Maslov.Algebraic.SturmLiouville
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Interlacing
public import Purelib.LinearAlgebra.SpectralFlow.Algebraic.PrincipalVariation
public import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.LinearAlgebra.SpectralFlow.Algebraic.Determinant
import Purelib.LinearAlgebra.SpectralFlow.Branches.SpectralCuts
import Purelib.LinearAlgebra.SpectralFlow.Crossings.Clearance
import Purelib.LinearAlgebra.Matrix.Hermitian.Principal
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Rational.Extensionality
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! General-energy discrete Sturm–Liouville / Jacobi operators: spatial Maslov index at
arbitrary rational energy `E`, continuant characteristic minor polynomials, strict Cauchy
interlacing, and simplicity of all Jacobi eigenvalues. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Jacobi

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.Algebra.Galois
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace (scalarDeterminant scalarDeterminant_one)
open Purelib.LinearAlgebra.SpectralFlow.Maslov
open Purelib.LinearAlgebra.SpectralFlow.Branches
open Purelib.LinearAlgebra.SpectralFlow.Algebraic (detPoly detPoly_eval leadingMinor)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.RootIsolation.Sturm.Cut

/-! ## 1. General-energy shift and leading principal restrictions of Jacobi matrices -/

private theorem jacobi_entry_cases {n : Nat} (i j : Fin n) :
    i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val + 1 < j.val ∨ j.val + 1 < i.val) := by
  by_cases h0 : i = j
  · exact .inl h0
  · have hNe : i.val ≠ j.val := fun e => h0 (Fin.ext e)
    by_cases h1 : i.val + 1 = j.val
    · exact .inr (.inl h1)
    · by_cases h2 : j.val + 1 = i.val
      · exact .inr (.inr (.inl h2))
      · exact .inr (.inr (.inr (by omega0)))

/-- Shifting a Jacobi matrix by a rational energy `E` subtracts `E` from every diagonal entry. -/
theorem shiftHermitian_jacobiMatrix {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (E : Rational) :
    shiftHermitian (jacobiMatrix b c) E = jacobiMatrix (fun i => b i - E) c := by
  apply SquareMatrix.matrix_ext
  intro i j
  unfold shiftHermitian
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Multiplication.scaleIdentity_apply]
  rcases jacobi_entry_cases i j with rfl | hUp | hDn | hFar
  · rw [ite_eq_left rfl, jacobiMatrix_diagonal, jacobiMatrix_diagonal]
    apply Gaussian.Basic.ext
    · change b i + -E = b i - E; ring1
    · change (0 : Rational) + -0 = 0; ring1
  · have hNe : i ≠ j := fun e => by have v := congrArg Fin.val e; omega0
    rw [ite_eq_right hNe, (jacobiMatrix_edge b c i j hUp).1,
      (jacobiMatrix_edge (fun k => b k - E) c i j hUp).1]
    apply Gaussian.Basic.ext
    · change c ⟨i.val, _⟩ + -0 = c ⟨i.val, _⟩; ring1
    · change (0 : Rational) + -0 = 0; ring1
  · have hNe : i ≠ j := fun e => by have v := congrArg Fin.val e; omega0
    rw [ite_eq_right hNe, (jacobiMatrix_edge b c j i hDn).2,
      (jacobiMatrix_edge (fun k => b k - E) c j i hDn).2]
    apply Gaussian.Basic.ext
    · change c ⟨j.val, _⟩ + -0 = c ⟨j.val, _⟩; ring1
    · change (0 : Rational) + -0 = 0; ring1
  · have hNe : i ≠ j := fun e => by have v := congrArg Fin.val e; rcases hFar with lt | gt <;> omega0
    rw [ite_eq_right hNe, jacobiMatrix_sparse b c i j hFar,
      jacobiMatrix_sparse (fun k => b k - E) c i j hFar]
    apply Gaussian.Basic.ext
    · change (0 : Rational) + -0 = 0; ring1
    · change (0 : Rational) + -0 = 0; ring1

/-- Leading principal `m × m` restriction of a Jacobi matrix is the truncated Jacobi matrix. -/
theorem leadingPrincipal_jacobiMatrix {n m : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hm : m ≤ n) :
    leadingPrincipal (jacobiMatrix b c) m hm =
      jacobiMatrix (fun i : Fin m => b (Fin.castLE hm i))
        (fun i : Fin (m - 1) => c ⟨i.val, by have := i.isLt; omega0⟩) := by
  apply SquareMatrix.matrix_ext
  intro i j
  rw [leadingPrincipal, matrixOfFn_apply]
  rcases jacobi_entry_cases i j with rfl | hUp | hDn | hFar
  · rw [jacobiMatrix_diagonal, jacobiMatrix_diagonal]
  · rw [(jacobiMatrix_edge b c (Fin.castLE hm i) (Fin.castLE hm j) hUp).1,
      (jacobiMatrix_edge _ _ i j hUp).1]; rfl
  · rw [(jacobiMatrix_edge b c (Fin.castLE hm j) (Fin.castLE hm i) hDn).2,
      (jacobiMatrix_edge _ _ j i hDn).2]; rfl
  · rw [jacobiMatrix_sparse b c (Fin.castLE hm i) (Fin.castLE hm j) hFar,
      jacobiMatrix_sparse _ _ i j hFar]

/-! ## 2. General-energy spatial Maslov atlas and discrete Morse–Maslov theorem -/

/-- Spatial Maslov atlas for a finite Dirichlet Jacobi operator at arbitrary rational energy `E`. -/
def sturmLiouvilleAtlasAt {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) (E : Rational) : SymplecticAtlas 1 :=
  sturmLiouvilleAtlas (fun i => b i - E) c hc

/-- Signed spatial Maslov index for a finite Dirichlet Jacobi operator at arbitrary rational energy `E`. -/
def sturmLiouvilleMaslovTotalAt {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ k, c k ≠ 0) (E : Rational) : Int :=
  sturmLiouvilleMaslovTotal (fun i => b i - E) c hc

private theorem propagatedValues_shift (E : Rational) :
    ∀ (sites : List (Rational × Rational)) (u : Rational × Rational),
      Maslov.Jacobi.propagatedValues 0 u (sites.map fun p => (p.1 - E, p.2)) =
        Maslov.Jacobi.propagatedValues E u sites
  | [], _ => rfl
  | (b, c) :: rest, u => by
    rw [List.map_cons, Maslov.Jacobi.propagatedValues, Maslov.Jacobi.propagatedValues]
    dsimp only
    rw [Maslov.Jacobi.transfer_shift b c E u, propagatedValues_shift E rest]

private theorem siteData_shift {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (E : Rational) :
    Maslov.Jacobi.siteData (fun i => b i - E) c =
      (Maslov.Jacobi.siteData b c).map (fun p => (p.1 - E, p.2)) := by
  unfold Maslov.Jacobi.siteData
  rw [Purelib.Data.List.OfFn.Basic.map_ofFn]
  exact Purelib.Data.List.OfFn.Basic.ofFn_congr fun _ => rfl

/-- At any rational energy `E`, the spatial Maslov index equals half the doubled sign variation
of the Dirichlet transfer solution propagated at energy `E`. -/
theorem sturmLiouvilleMaslovTotalAt_eq_node_variation {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ k, c k ≠ 0) (E : Rational) :
    sturmLiouvilleMaslovTotalAt b c hc E =
      (Purelib.Data.Rat.Sign.Variation.variation2
        (1 :: Maslov.Jacobi.propagatedValues E (1, 0) (Maslov.Jacobi.siteData b c)) : Int) / 2 := by
  unfold sturmLiouvilleMaslovTotalAt
  rw [sturmLiouvilleMaslovTotal_eq_node_variation, siteData_shift, propagatedValues_shift]

/-- **General-energy discrete Morse–Maslov theorem:**
at every regular rational energy `E` (`det(J - E I) ≠ 0`), the spatial Maslov index equals the
negative inertia `negInertiaAt J E` and the spectral cut count `spectralCuts.below J E`. -/
theorem discrete_morse_maslov_at_energy {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) (E : Rational)
    (reg : scalarDeterminant n (shiftHermitian (jacobiMatrix b c) E) ≠ 0) :
    sturmLiouvilleMaslovTotalAt b c hc E =
      (negInertiaAt (jacobiMatrix b c) (jacobiMatrix_hermitian b c) E : Int) ∧
    sturmLiouvilleMaslovTotalAt b c hc E =
      (spectralCuts.below (jacobiMatrix b c) (jacobiMatrix_hermitian b c) E : Int) := by
  have reg' : scalarDeterminant n (jacobiMatrix (fun i => b i - E) c) ≠ 0 := by
    rwa [← shiftHermitian_jacobiMatrix b c E]
  have hM := discrete_morse_maslov_eq_negative_inertia (fun i => b i - E) c hc reg'
  have hCnt : (Diagonalization.build (jacobiMatrix (fun i => b i - E) c)
      (jacobiMatrix_hermitian (fun i => b i - E) c)).signCounts.negative =
      negInertiaAt (jacobiMatrix b c) (jacobiMatrix_hermitian b c) E :=
    congrArg SignCounts.negative
      (Crossings.signCounts_eq_of_matrix_eq (shiftHermitian_jacobiMatrix b c E).symm _ _)
  have h1 : sturmLiouvilleMaslovTotalAt b c hc E =
      (negInertiaAt (jacobiMatrix b c) (jacobiMatrix_hermitian b c) E : Int) := by
    unfold sturmLiouvilleMaslovTotalAt; rw [hM, hCnt]
  exact ⟨h1, h1.trans (congrArg Int.ofNat (spectralCuts.below_eq _ _ E).symm)⟩

/-! ## 3. Continuant minor polynomials and non-coincidence of consecutive minors -/

/-- Linear factor `a - X` as a descending dense polynomial over `ℚ`. -/
@[expose] def linearSubX (a : Rational) : CoordinatePolynomial := ⟨[-1, a]⟩

/-- Evaluating `linearSubX a` at a rational `t` gives `a - t`. -/
theorem eval_linearSubX (a t : Rational) : (linearSubX a).eval t = a - t := by
  change ((0 * t + -1) * t + a) = a - t; ring1

/-- Evaluating `linearSubX a` in any commutative ring extension gives `φ a - x`. -/
theorem evalPolyRing_linearSubX {K : Type*} [CommRing K] (φ : RingMap Rational K) (a : Rational) (x : K) :
    evalPolyRing φ (linearSubX a) x = φ.toFun a - x := by
  change (0 * x + φ.toFun (-1)) * x + φ.toFun a = φ.toFun a - x
  rw [φ.map_neg, φ.map_one]; ring1

/-- Exact continuant polynomial `P_k(λ) = det(J_k - λ I_k)` for the `k`-th leading principal minor
of a finite Jacobi matrix (`k ≤ n`). -/
def jacobiMinorPoly {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) :
    (k : Nat) → k ≤ n → CoordinatePolynomial
  | 0, _ => DensePolynomial.constant 1
  | 1, hk => linearSubX (b ⟨0, hk⟩)
  | k + 2, hk =>
    let edge := c ⟨k, by omega0⟩
    linearSubX (b ⟨k + 1, by omega0⟩) * jacobiMinorPoly b c (k + 1) (by omega0) -
      DensePolynomial.constant (edge * edge) * jacobiMinorPoly b c k (by omega0)

/-- Zero-th continuant minor polynomial is the constant polynomial `1`. -/
theorem jacobiMinorPoly_zero {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (h : 0 ≤ n) :
    jacobiMinorPoly b c 0 h = DensePolynomial.constant 1 := by rfl

/-- First continuant minor polynomial is `b_0 - X`. -/
theorem jacobiMinorPoly_one {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (h : 1 ≤ n) :
    jacobiMinorPoly b c 1 h = linearSubX (b ⟨0, h⟩) := by rfl

/-- Three-term continuant recurrence for `jacobiMinorPoly`. -/
theorem jacobiMinorPoly_succ_succ {n k : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hk : k + 2 ≤ n) :
    let edge := c ⟨k, by omega0⟩
    jacobiMinorPoly b c (k + 2) hk =
      linearSubX (b ⟨k + 1, by omega0⟩) * jacobiMinorPoly b c (k + 1) (by omega0) -
        DensePolynomial.constant (edge * edge) * jacobiMinorPoly b c k (by omega0) := by rfl

/-- Index-congruence transport for `jacobiMinorPoly`. -/
theorem jacobiMinorPoly_congr {n m₁ m₂ : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (h₁ : m₁ ≤ n) (h₂ : m₂ ≤ n) (hEq : m₁ = m₂) :
    jacobiMinorPoly b c m₁ h₁ = jacobiMinorPoly b c m₂ h₂ := by
  subst hEq; rfl

/-- Three-term continuant recurrence evaluated in any commutative ring extension of `ℚ`. -/
theorem evalPolyRing_jacobiMinorPoly_succ_succ {n k : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hk : k + 2 ≤ n)
    {K : Type*} [CommRing K] (φ : RingMap Rational K) (x : K) :
    evalPolyRing φ (jacobiMinorPoly b c (k + 2) hk) x =
      (φ.toFun (b ⟨k + 1, by omega0⟩) - x) * evalPolyRing φ (jacobiMinorPoly b c (k + 1) (by omega0)) x -
      φ.toFun (c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩) * evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) x := by
  rw [jacobiMinorPoly_succ_succ, evalPolyRing_sub charZero_rational,
    evalPolyRing_mul charZero_rational, evalPolyRing_mul charZero_rational,
    evalPolyRing_linearSubX, evalPolyRing_constant]

/-- Three-term recurrence for leading principal minors of a real Jacobi matrix. -/
theorem jacobi_minor_recurrence {n k : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) (hk : k + 2 ≤ n) :
    let A := jacobiMatrix b c
    let edge := c ⟨k, by omega0⟩
    leadingMinor A (k + 2) hk =
      b ⟨k + 1, by omega0⟩ * leadingMinor A (k + 1) (by omega0) - edge * edge * leadingMinor A k (by omega0) := by
  let A := jacobiMatrix b c
  have hStep := leadingPrincipal_tridiagonal_step A hk (jacobiMatrix_sparse b c)
  dsimp only at hStep
  have hEdges := jacobiMatrix_edge b c ⟨k, by omega0⟩ ⟨k + 1, by omega0⟩ rfl
  rw [jacobiMatrix_diagonal, hEdges.1, hEdges.2] at hStep
  have hRe := congrArg Canonical.re hStep
  simp only [Gaussian.Basic.sub_re, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
    zero_mul, mul_zero, add_zero, Purelib.Algebra.Ring.Normalization.sub_zero] at hRe
  exact hRe

/-- An interior zero leading principal minor of an irreducible Jacobi matrix is flanked by
minors of strictly opposite sign. -/
theorem jacobi_opposite_at_zero {n k : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational)
    (hc : ∀ i, c i ≠ 0) (hk : k + 2 ≤ n)
    (hPrev : leadingMinor (jacobiMatrix b c) k (by omega0) ≠ 0)
    (hZero : leadingMinor (jacobiMatrix b c) (k + 1) (by omega0) = 0) :
    leadingMinor (jacobiMatrix b c) k (by omega0) * leadingMinor (jacobiMatrix b c) (k + 2) hk < 0 := by
  have hRec := jacobi_minor_recurrence b c hk
  dsimp only at hRec
  rw [hRec, hZero, mul_zero,
    show leadingMinor (jacobiMatrix b c) k (by omega0) *
      (0 - c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩ * leadingMinor (jacobiMatrix b c) k (by omega0)) =
      -((c ⟨k, by omega0⟩ * leadingMinor (jacobiMatrix b c) k (by omega0)) ^ 2) by ring1]
  have hPos := Rat.Fraction.Order.Arithmetic.exact_rational_sq_pos
    (Rat.Fraction.mul_ne_zero (hc ⟨k, by omega0⟩) hPrev)
  have hNeg := Rat.Fraction.Order.Arithmetic.neg_lt_neg_direct hPos
  rwa [show -(0 : Rational) = 0 by decide] at hNeg

/-- The continuant minor polynomial `jacobiMinorPoly b c k hk` evaluates at any rational `E`
to the exact real leading principal determinant `leadingMinor (J - E I) k hk`. -/
theorem jacobiMinorPoly_eval {n : Nat} (b : Fin n → Rational) (c : Fin (n - 1) → Rational) :
    ∀ (k : Nat) (hk : k ≤ n) (E : Rational),
      (jacobiMinorPoly b c k hk).eval E = leadingMinor (shiftHermitian (jacobiMatrix b c) E) k hk
  | 0, _, _ => by
    rw [jacobiMinorPoly, DensePolynomial.eval_constant]; rfl
  | 1, hk, E => by
    rw [jacobiMinorPoly, eval_linearSubX, leadingMinor, shiftHermitian_jacobiMatrix,
      scalarDeterminant_one, leadingPrincipal, matrixOfFn_apply, jacobiMatrix_diagonal]
    rfl
  | k + 2, hk, E => by
    rw [jacobiMinorPoly, DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      eval_linearSubX, DensePolynomial.eval_constant,
      jacobiMinorPoly_eval b c (k + 1) (by omega0) E,
      jacobiMinorPoly_eval b c k (by omega0) E,
      shiftHermitian_jacobiMatrix]
    exact (jacobi_minor_recurrence (fun i => b i - E) c hk).symm

/-- `jacobiMinorPoly b c k hk` agrees with `detPoly (spectralPencil (leadingPrincipal J k hk))`
in every commutative ring extension of `ℚ`. -/
theorem evalPolyRing_jacobiMinorPoly_eq_detPoly {n k : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hk : k ≤ n)
    {K : Type*} [CommRing K] (φ : RingMap Rational K) (x : K) :
    evalPolyRing φ (jacobiMinorPoly b c k hk) x =
      evalPolyRing φ (detPoly (spectralPencil (leadingPrincipal (jacobiMatrix b c) k hk))) x := by
  let p := jacobiMinorPoly b c k hk
  let q := detPoly (spectralPencil (leadingPrincipal (jacobiMatrix b c) k hk))
  have hEvalEq : ∀ t : Rational, p.normalize.eval t = q.normalize.eval t := fun t => by
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
    dsimp only [p, q]
    rw [jacobiMinorPoly_eval b c k hk t, detPoly_eval, spectralPencil.eval]
    unfold leadingMinor
    rw [leadingPrincipal_shiftHermitian]
  have hNormEq : p.normalize = q.normalize :=
    Purelib.Polynomial.Dense.Rational.Extensionality.rational_normalized_eq_of_eval_eq
      p.normalize_normalize q.normalize_normalize hEvalEq
  rw [← evalPolyRing_normalize φ p x, ← evalPolyRing_normalize φ q x, hNormEq]

/-- **Consecutive Jacobi minor non-coincidence:**
when all off-diagonal couplings are nonzero, no element `lam` in any nontrivial explicit field
extension `L` (`(1 : L) ≠ 0`) can annihilate two consecutive continuant polynomials `P_k` and `P_{k+1}`. -/
theorem jacobi_consecutive_minors_not_both_zero {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0)
    {L : Type*} [Purelib.Algebra.Field.ExplicitField L] (φ : RingMap Rational L)
    (hOneNe : (1 : L) ≠ 0)
    (lam : L) (k : Nat) (hk : k + 1 ≤ n)
    (h1 : evalPolyRing φ (jacobiMinorPoly b c (k + 1) hk) lam = 0)
    (h0 : evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) lam = 0) : False := by
  have hInj : ∀ q : Rational, φ.toFun q = 0 → q = 0 := by
    intro q hq
    by_cases hz : q = 0
    · exact hz
    · exfalso
      have hOneZero : (1 : L) = 0 := by
        calc
          (1 : L) = φ.toFun 1 := φ.map_one.symm
          _ = φ.toFun (q * q⁻¹) := by rw [Rat.Fraction.Field.mul_inv_cancel q hz]
          _ = φ.toFun q * φ.toFun q⁻¹ := φ.map_mul q q⁻¹
          _ = 0 * φ.toFun q⁻¹ := by rw [hq]
          _ = 0 := zero_mul _
      exact hOneNe hOneZero
  suffices aux : ∀ (k : Nat) (hk : k + 1 ≤ n),
      evalPolyRing φ (jacobiMinorPoly b c (k + 1) hk) lam = 0 →
      evalPolyRing φ (jacobiMinorPoly b c k (by omega0)) lam = 0 → False from
    aux k hk h1 h0
  intro k
  induction k with
  | zero =>
    intro _ _ hZ0
    rw [jacobiMinorPoly, evalPolyRing_constant] at hZ0
    exact (by decide : (1 : Rational) ≠ 0) (hInj 1 hZ0)
  | succ k ih =>
    intro hk h2 h1'
    rw [evalPolyRing_jacobiMinorPoly_succ_succ b c hk φ lam, h1', mul_zero, zero_sub] at h2
    have hProd0 := Purelib.Algebra.Group.eq_zero_of_neg_eq_zero h2
    have hEdgeNe : φ.toFun (c ⟨k, by omega0⟩ * c ⟨k, by omega0⟩) ≠ 0 := fun z =>
      Rat.Fraction.mul_ne_zero (hc ⟨k, by omega0⟩) (hc ⟨k, by omega0⟩) (hInj _ z)
    have hZ0 := Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left hEdgeNe hProd0
    exact ih (by omega0) h1' hZ0

/-! ## 4. Strict Cauchy interlacing and simplicity of all Jacobi eigenvalues -/

/-- Every realization of the `k`-th eigenvalue of `jacobiMatrix b c` annihilates `jacobiMinorPoly b c n`. -/
theorem eigenvalueCuts_vanishes_minor {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (k : Fin n)
    (r : (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) k).Root) :
    evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c n (Nat.le_refl n)) r.point = 0 := by
  let J := jacobiMatrix b c
  let hJ := jacobiMatrix_hermitian b c
  have hPoly : (eigenvalueCuts J hJ k).poly = detPoly (spectralPencil J) :=
    spectralCuts.cuts_poly J hJ (eigenvalueCuts_mem_cuts J hJ k)
  have hDet : evalPolyRing r.embedding.ringMap (detPoly (spectralPencil J)) r.point = 0 := by
    rw [← hPoly]; exact r.is_root
  have hEq := evalPolyRing_jacobiMinorPoly_eq_detPoly b c (Nat.le_refl n) r.embedding.ringMap r.point
  rw [leadingPrincipal_self] at hEq
  exact hEq.trans hDet

/-- For an irreducible Jacobi matrix (`∀ i, c i ≠ 0`), no eigenvalue annihilates the `(n - 1)`-th
leading principal minor polynomial `jacobiMinorPoly b c (n - 1)`. -/
theorem eigenvalueCuts_prev_minor_ne_zero {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) (k : Fin n)
    (r : (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) k).Root) :
    evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c (n - 1) (Nat.sub_le n 1)) r.point ≠ 0 := by
  intro hZeroPrev
  have hnPos : 1 ≤ n := by have := k.isLt; omega0
  have hZeroN : evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c ((n - 1) + 1) (by omega0)) r.point = 0 := by
    rw [jacobiMinorPoly_congr b c _ (Nat.le_refl n) (Nat.sub_add_cancel hnPos)]
    exact eigenvalueCuts_vanishes_minor b c k r
  exact jacobi_consecutive_minors_not_both_zero b c hc r.embedding.ringMap
    (r.order.pos_ne_zero r.order.pos_one) r.point (n - 1) (by omega0) hZeroN hZeroPrev

/-- **Strict Cauchy interlacing for irreducible Jacobi matrices:**
if `∀ i, c i ≠ 0`, then the eigenvalues of the `(n - 1) × (n - 1)` leading principal minor
strictly interlace those of the `n × n` Jacobi matrix:
`λ_k(J_n) < λ_k(J_{n-1}) < λ_{k+1}(J_n)` for every `k : Fin (n - 1)`. -/
theorem jacobi_strict_interlacing {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) (k : Fin (n - 1)) :
    let J := jacobiMatrix b c
    let hJ := jacobiMatrix_hermitian b c
    let J' := leadingPrincipal J (n - 1) (Nat.sub_le n 1)
    let hJ' := leadingPrincipal_hermitian hJ (Nat.sub_le n 1)
    CutLt (eigenvalueCuts J hJ ⟨k.val, by have := k.isLt; omega0⟩) (eigenvalueCuts J' hJ' k) ∧
    CutLt (eigenvalueCuts J' hJ' k) (eigenvalueCuts J hJ ⟨k.val + 1, by have := k.isLt; omega0⟩) := by
  let J := jacobiMatrix b c
  let hJ := jacobiMatrix_hermitian b c
  let J' := leadingPrincipal J (n - 1) (Nat.sub_le n 1)
  let hJ' := leadingPrincipal_hermitian hJ (Nat.sub_le n 1)
  have hInt := cauchy_interlacing_one_step hJ k
  have hNoSame : ∀ (idx : Fin n),
      ¬ SameCut (eigenvalueCuts J hJ idx) (eigenvalueCuts J' hJ' k) := by
    intro idx hSame
    obtain ⟨r⟩ := (eigenvalueCuts J hJ idx).inhabited
    have hPoly' : (eigenvalueCuts J' hJ' k).poly = detPoly (spectralPencil J') :=
      spectralCuts.cuts_poly J' hJ' (eigenvalueCuts_mem_cuts J' hJ' k)
    have hZeroDet' : evalPolyRing r.embedding.ringMap (detPoly (spectralPencil J')) r.point = 0 := by
      have hSign : (eigenvalueCuts J hJ idx).evalSign (detPoly (spectralPencil J')) = .zero := by
        rw [evalSign_congr hSame, ← hPoly']
        obtain ⟨r'⟩ := (eigenvalueCuts J' hJ' k).inhabited
        exact ((eigenvalueCuts J' hJ' k).evalSign_eq_zero_iff _ r').mpr r'.is_root
      exact ((eigenvalueCuts J hJ idx).evalSign_eq_zero_iff _ r).mp hSign
    have hZeroPrev : evalPolyRing r.embedding.ringMap (jacobiMinorPoly b c (n - 1) (Nat.sub_le n 1)) r.point = 0 :=
      (evalPolyRing_jacobiMinorPoly_eq_detPoly b c (Nat.sub_le n 1) r.embedding.ringMap r.point).trans hZeroDet'
    exact eigenvalueCuts_prev_minor_ne_zero b c hc idx r hZeroPrev
  constructor
  · rcases hInt.1 with lt | eq
    · exact lt
    · exact (hNoSame ⟨k.val, by have := k.isLt; omega0⟩ eq).elim
  · rcases hInt.2 with lt | eq
    · exact lt
    · exact (hNoSame ⟨k.val + 1, by have := k.isLt; omega0⟩ (sameCut_symm eq)).elim

/-- **Simplicity of all irreducible Jacobi eigenvalues:**
every distinct spectral cut has multiplicity `1` and there are exactly `n` distinct eigenvalue cuts. -/
theorem jacobi_eigenvalues_simple {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) :
    (∀ cut ∈ spectralCuts.cuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c), cut.multiplicity = 1) ∧
    (spectralCuts.cuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c)).length = n := by
  let J := jacobiMatrix b c
  let hJ := jacobiMatrix_hermitian b c
  have hAllOne : ∀ cut ∈ spectralCuts.cuts J hJ, cut.multiplicity = 1 := by
    intro cut mCut
    obtain ⟨rc⟩ := cut.inhabited
    have hPos : 0 < cut.multiplicity := (cut.multiplicity_spec rc).1
    by_cases h1 : cut.multiplicity = 1
    · exact h1
    · exfalso
      obtain ⟨i, hi0, hi1⟩ := exists_adj_eq_of_multiplicity_ge_two J hJ mCut (by omega0)
      have hInt := jacobi_strict_interlacing b c hc i
      have hLt := cutLt_trans hInt.1 hInt.2
      rw [hi0, hi1] at hLt
      exact (sameCut_refl cut).not_lt hLt
  refine ⟨hAllOne, ?_⟩
  have hLenEq : ∀ (cs : List SingletonCut), (∀ d ∈ cs, d.multiplicity = 1) →
      (cs.map SingletonCut.multiplicity).sum = cs.length := by
    intro cs hOne
    induction cs with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, List.sum_cons, hOne d (.head _), ih (fun x mx => hOne x (.tail _ mx)), List.length_cons]
      omega0
  rw [← hLenEq _ hAllOne, spectralCuts.sum_eq J hJ]

/-- **Strict monotonicity of irreducible Jacobi eigenvalues:**
if `∀ i, c i ≠ 0`, then `i < j → CutLt (λ_i J) (λ_j J)`. -/
theorem jacobi_eigenvalues_strict_mono {n : Nat} (b : Fin n → Rational)
    (c : Fin (n - 1) → Rational) (hc : ∀ i, c i ≠ 0) {i j : Fin n} (hij : i < j) :
    CutLt (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) i)
      (eigenvalueCuts (jacobiMatrix b c) (jacobiMatrix_hermitian b c) j) :=
  eigenvalueCuts_strict_mono_of_simple (jacobiMatrix b c) (jacobiMatrix_hermitian b c)
    (jacobi_eigenvalues_simple b c hc).1 hij

end Purelib.LinearAlgebra.SpectralFlow.Jacobi

end
