module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.Interlacing
public import Purelib.LinearAlgebra.Symplectic.Lagrangian
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Comparison
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.Filter
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.CountWhere
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! Matrix (block) Jacobi operators: `m` Hermitian blocks of size `d × d` with invertible
off-diagonal coupling blocks, `Sp(2d)` symplectic transfer recurrence, block Cauchy interlacing,
and eigenvalue multiplicity bound `≤ d`. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Jacobi

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical conj)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_zero sumFin_add sumFin_neg sumFin_swap)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular)
open Purelib.LinearAlgebra.Matrix.Multiplication (mul matrixVector matrixVector_apply scaleIdentity scaleIdentity_apply)
open Purelib.LinearAlgebra.Matrix.Hermitian
open Purelib.LinearAlgebra.Symplectic (IsIsotropic)
open Purelib.LinearAlgebra.SpectralFlow.Branches
open Purelib.RootIsolation.Sturm.Cut

/-! ## 1. Block Jacobi operator data and matrix realization -/

set_option genInjectivity false in
/-- A finite `m`-site block Jacobi operator with `d × d` Hermitian diagonal blocks and
explicitly invertible `d × d` off-diagonal coupling blocks. -/
structure BlockJacobi (d m : Nat) where
  /-- Diagonal `d × d` Hermitian blocks at each site. -/
  diag : Fin m → SquareMatrix Canonical d
  /-- Hermiticity of every diagonal block. -/
  diag_herm : ∀ s : Fin m, IsHermitian (diag s)
  /-- Upper off-diagonal coupling block `C_s` between site `s` and site `s + 1`. -/
  off : Fin (m - 1) → SquareMatrix Canonical d
  /-- Explicit inverse `C_s⁻¹` of each off-diagonal coupling block. -/
  offInv : Fin (m - 1) → SquareMatrix Canonical d
  /-- Right inverse law `C_s C_s⁻¹ = I_d`. -/
  off_mul_inv : ∀ s : Fin (m - 1), mul (off s) (offInv s) = scaleIdentity (n := d) 1
  /-- Left inverse law `C_s⁻¹ C_s = I_d`. -/
  inv_mul_off : ∀ s : Fin (m - 1), mul (offInv s) (off s) = scaleIdentity (n := d) 1

constructive_injectivity BlockJacobi

namespace BlockJacobi

/-- Site index `0 ≤ s < m` of a flattened block-vector coordinate `i : Fin (m * d)`. -/
@[expose] def siteIdx {d m : Nat} (i : Fin (m * d)) : Fin m :=
  ⟨i.val / d,
    Purelib.Data.Nat.Division.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m d))⟩

/-- Intra-block coordinate `0 ≤ a < d` of a flattened block-vector coordinate `i : Fin (m * d)`. -/
@[expose] def localIdx {d m : Nat} (i : Fin (m * d)) : Fin d :=
  ⟨i.val % d, by
    have hd : 0 < d := by
      cases d with
      | zero => rw [Nat.mul_zero] at i; exact Fin.elim0 i
      | succ d' => exact Nat.succ_pos d'
    exact Nat.mod_lt i.val hd⟩

/-- Combine a site index `s : Fin m` and local index `a : Fin d` into a flattened index `Fin (m * d)`. -/
@[expose] def joinIdx {d m : Nat} (s : Fin m) (a : Fin d) : Fin (m * d) :=
  ⟨s.val * d + a.val, by
    have h1 : s.val + 1 ≤ m := s.isLt
    have h2 : (s.val + 1) * d ≤ m * d := Nat.mul_le_mul_right d h1
    have h3 : s.val * d + d ≤ m * d := by rw [Nat.succ_mul] at h2; exact h2
    have ha := a.isLt
    omega0⟩

theorem siteIdx_joinIdx {d m : Nat} (s : Fin m) (a : Fin d) :
    siteIdx (joinIdx s a) = s := by
  apply Fin.ext
  change (s.val * d + a.val) / d = s.val
  have ha := a.isLt
  have hd : 0 < d := by omega0
  rw [Nat.mul_comm, Purelib.Data.Nat.Division.mul_add_div hd,
    Purelib.Data.Nat.Division.div_eq_of_lt ha, Nat.add_zero]

theorem localIdx_joinIdx {d m : Nat} (s : Fin m) (a : Fin d) :
    localIdx (joinIdx s a) = a := by
  apply Fin.ext
  change (s.val * d + a.val) % d = a.val
  have ha := a.isLt
  rw [Nat.mul_comm, Purelib.Data.Nat.Remainder.mul_add_mod,
    Purelib.Data.Nat.Remainder.mod_eq_of_lt ha]

theorem joinIdx_siteIdx_localIdx {d m : Nat} (i : Fin (m * d)) :
    joinIdx (siteIdx i) (localIdx i) = i := by
  apply Fin.ext
  change i.val / d * d + i.val % d = i.val
  rw [Nat.mul_comm, Nat.add_comm]
  exact Purelib.Data.Nat.Division.mod_add_div i.val d

/-- Realize a `BlockJacobi d m` operator as an `(m * d) × (m * d)` block-tridiagonal Gaussian matrix. -/
def matrix {d m : Nat} (J : BlockJacobi d m) : SquareMatrix Canonical (m * d) :=
  matrixOfFn fun i j =>
    let si := siteIdx i
    let sj := siteIdx j
    let ai := localIdx i
    let aj := localIdx j
    if hEq : si = sj then J.diag si ai aj
    else if hUp : si.val + 1 = sj.val then J.off ⟨si.val, by have := sj.isLt; omega0⟩ ai aj
    else if hDn : sj.val + 1 = si.val then adjoint (J.off ⟨sj.val, by have := si.isLt; omega0⟩) ai aj
    else 0

/-- The assembled block Jacobi matrix is Hermitian. -/
theorem matrix_hermitian {d m : Nat} (J : BlockJacobi d m) : IsHermitian J.matrix := by
  intro i j
  unfold matrix
  rw [matrixOfFn_apply, matrixOfFn_apply]
  let si := siteIdx i
  let sj := siteIdx j
  let ai := localIdx i
  let aj := localIdx j
  by_cases hEq : si = sj
  · rw [dite_eq_left hEq, dite_eq_left hEq.symm]
    have hD := J.diag_herm si ai aj
    have hEq' : J.diag sj aj ai = J.diag si aj ai := by rw [hEq]
    rw [hEq']; exact hD
  · have hNeq : sj ≠ si := fun e => hEq e.symm
    rw [dite_eq_right hEq, dite_eq_right hNeq]
    by_cases hUp : si.val + 1 = sj.val
    · have hNotUp' : ¬ sj.val + 1 = si.val := by omega0
      rw [dite_eq_left hUp, dite_eq_right hNotUp', dite_eq_left hUp, adjoint_apply, Gaussian.Basic.conj_conj]
    · by_cases hDn : sj.val + 1 = si.val
      · rw [dite_eq_right hUp, dite_eq_left hDn, dite_eq_left hDn, adjoint_apply]
      · rw [dite_eq_right hUp, dite_eq_right hDn, dite_eq_right hDn, dite_eq_right hUp,
          Gaussian.Basic.conj_zero]

/-! ## 2. `Sp(2d)` matrix transfer recurrence -/

/-- One-site `Sp(2d)` matrix transfer step: given diagonal block `B`, coupling `C` with inverse `Cinv`,
rational energy `E`, and frame `(U, P)`, compute `(U', P') = (C⁻¹ ((E I - B) U - P), C* U)`. -/
@[expose] def blockTransfer {d : Nat} (B C Cinv : SquareMatrix Canonical d) (energy : Rational)
    (U P : SquareMatrix Canonical d) : SquareMatrix Canonical d × SquareMatrix Canonical d :=
  let diff := SquareMatrix.Arithmetic.add (scaleIdentity (n := d) ⟨energy, 0⟩) (SquareMatrix.Arithmetic.neg B)
  let rhs := SquareMatrix.Arithmetic.add (mul diff U) (SquareMatrix.Arithmetic.neg P)
  (mul Cinv rhs, mul (adjoint C) U)

/-- The matrix transfer solves the exact `d × d` three-term block Jacobi equation
`P + B U + C U' = E U`. -/
theorem blockTransfer_equation {d : Nat} (B C Cinv : SquareMatrix Canonical d) (energy : Rational)
    (hInv : mul C Cinv = scaleIdentity (n := d) 1) (U P : SquareMatrix Canonical d) :
    SquareMatrix.Arithmetic.add (SquareMatrix.Arithmetic.add P (mul B U))
        (mul C (blockTransfer B C Cinv energy U P).1) =
      mul (scaleIdentity (n := d) ⟨energy, 0⟩) U := by
  unfold blockTransfer
  dsimp only
  rw [← SquareMatrix.Multiplication.mul_assoc, hInv, SquareMatrix.Multiplication.unit_mul]
  apply SquareMatrix.matrix_ext
  intro i j
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply,
    SquareMatrix.Multiplication.mul_apply]
  have hDiff : sumFin (fun k => (SquareMatrix.Arithmetic.add (scaleIdentity (n := d) ⟨energy, 0⟩)
      (SquareMatrix.Arithmetic.neg B)) i k * U k j) =
      sumFin (fun k => scaleIdentity (n := d) ⟨energy, 0⟩ i k * U k j) +
      -sumFin (fun k => B i k * U k j) := by
    rw [← sumFin_neg, ← sumFin_add]
    apply sumFin_congr; intro k
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]; ring1
  rw [hDiff]; ring1

/-- The `Sp(2d)` transfer preserves the Hermitian symplectic pairing `U* P' - P* U'`. -/
theorem blockTransfer_symplectic {d : Nat} (B C Cinv : SquareMatrix Canonical d) (energy : Rational)
    (hB : IsHermitian B) (hInv : mul C Cinv = scaleIdentity (n := d) 1)
    (U1 P1 U2 P2 : SquareMatrix Canonical d) :
    let t1 := blockTransfer B C Cinv energy U1 P1
    let t2 := blockTransfer B C Cinv energy U2 P2
    SquareMatrix.Arithmetic.add (mul (adjoint t1.1) t2.2)
        (SquareMatrix.Arithmetic.neg (mul (adjoint t1.2) t2.1)) =
      SquareMatrix.Arithmetic.add (mul (adjoint U1) P2)
        (SquareMatrix.Arithmetic.neg (mul (adjoint P1) U2)) := by
  intro t1 t2
  let S := SquareMatrix.Arithmetic.add (scaleIdentity (n := d) ⟨energy, 0⟩) (SquareMatrix.Arithmetic.neg B)
  have hS1' : mul C t1.1 = SquareMatrix.Arithmetic.add (mul S U1) (SquareMatrix.Arithmetic.neg P1) := by
    dsimp only [t1, blockTransfer, S]
    rw [← SquareMatrix.Multiplication.mul_assoc, hInv, SquareMatrix.Multiplication.unit_mul]
  have hS2' : mul C t2.1 = SquareMatrix.Arithmetic.add (mul S U2) (SquareMatrix.Arithmetic.neg P2) := by
    dsimp only [t2, blockTransfer, S]
    rw [← SquareMatrix.Multiplication.mul_assoc, hInv, SquareMatrix.Multiplication.unit_mul]
  have hT12 : mul (adjoint t1.1) t2.2 = mul (adjoint (mul C t1.1)) U2 := by
    dsimp only [t2, blockTransfer]
    rw [adjoint_mul, SquareMatrix.Multiplication.mul_assoc]
  have hT21 : mul (adjoint t1.2) t2.1 = mul (adjoint U1) (mul C t2.1) := by
    dsimp only [t1, blockTransfer]
    rw [adjoint_mul, adjoint_adjoint, SquareMatrix.Multiplication.mul_assoc]
  have hHermS : IsHermitian S := by
    intro r c
    dsimp only [S]
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.add_apply,
      SquareMatrix.Arithmetic.neg_apply, SquareMatrix.Arithmetic.neg_apply,
      Gaussian.Basic.conj_add, show conj (-B c r) = -conj (B c r) from rfl, hB r c,
      scaleIdentity_apply, scaleIdentity_apply]
    by_cases eq : r = c
    · subst eq; rw [ite_eq_left rfl]; rfl
    · rw [ite_eq_right eq, ite_eq_right (fun h => eq h.symm), Gaussian.Basic.conj_zero]
  have hAdjS : adjoint S = S := (isHermitian_iff_adjoint S).mp hHermS
  rw [hT12, hT21, hS1', hS2']
  apply SquareMatrix.matrix_ext
  intro r c
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]
  have hL : mul (adjoint (SquareMatrix.Arithmetic.add (mul S U1) (SquareMatrix.Arithmetic.neg P1))) U2 r c =
      mul (mul (adjoint U1) S) U2 r c - mul (adjoint P1) U2 r c := by
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply,
      SquareMatrix.Multiplication.mul_apply]
    have hTerm : ∀ k, adjoint (SquareMatrix.Arithmetic.add (mul S U1) (SquareMatrix.Arithmetic.neg P1)) r k * U2 k c =
        mul (adjoint U1) S r k * U2 k c + -(adjoint P1 r k * U2 k c) := fun k => by
      rw [adjoint_apply, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
        Gaussian.Basic.conj_add, show conj (-P1 k r) = -conj (P1 k r) from rfl]
      have hSU : conj (mul S U1 k r) = mul (adjoint U1) S r k := by
        rw [← adjoint_apply, adjoint_mul, hAdjS]
      rw [hSU, ← adjoint_apply]; ring1
    rw [sumFin_congr hTerm, sumFin_add, sumFin_neg]; ring1
  have hR : mul (adjoint U1) (SquareMatrix.Arithmetic.add (mul S U2) (SquareMatrix.Arithmetic.neg P2)) r c =
      mul (adjoint U1) (mul S U2) r c - mul (adjoint U1) P2 r c := by
    rw [SquareMatrix.Multiplication.mul_apply, SquareMatrix.Multiplication.mul_apply,
      SquareMatrix.Multiplication.mul_apply]
    have hTerm : ∀ k, adjoint U1 r k *
          (SquareMatrix.Arithmetic.add (mul S U2) (SquareMatrix.Arithmetic.neg P2)) k c =
        adjoint U1 r k * mul S U2 k c + -(adjoint U1 r k * P2 k c) := fun k => by
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply]; ring1
    rw [sumFin_congr hTerm, sumFin_add, sumFin_neg]; ring1
  rw [hL, hR, SquareMatrix.Multiplication.mul_assoc]
  ring1

/-- The `Sp(2d)` matrix transfer maps every isotropic `d`-plane to an isotropic `d`-plane. -/
theorem blockTransfer_isotropic {d : Nat} (B C Cinv : SquareMatrix Canonical d) (energy : Rational)
    (hB : IsHermitian B) (hInv : mul C Cinv = scaleIdentity (n := d) 1)
    {U P : SquareMatrix Canonical d} (hIso : IsIsotropic U P) :
    let t := blockTransfer B C Cinv energy U P
    IsIsotropic t.1 t.2 := by
  intro t
  have hSym := blockTransfer_symplectic B C Cinv energy hB hInv U P U P
  dsimp only at hSym
  have hZero : SquareMatrix.Arithmetic.add (mul (adjoint U) P)
      (SquareMatrix.Arithmetic.neg (mul (adjoint P) U)) = matrixOfFn fun _ _ => 0 := by
    apply SquareMatrix.matrix_ext; intro r c
    rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply, hIso]
    ring1
  rw [hZero] at hSym
  apply SquareMatrix.matrix_ext; intro r c
  have hAt := congrArg (fun M => M r c) hSym
  rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, matrixOfFn_apply] at hAt
  calc
    mul (adjoint t.1) t.2 r c =
        (mul (adjoint t.1) t.2 r c + -(mul (adjoint t.2) t.1 r c)) + mul (adjoint t.2) t.1 r c := by ring1
    _ = 0 + mul (adjoint t.2) t.1 r c := by rw [hAt]
    _ = mul (adjoint t.2) t.1 r c := zero_add _

/-! ## 3. Block truncation and block Cauchy interlacing -/

/-- Truncate a `BlockJacobi d m` operator to its first `k ≤ m` blocks. -/
def truncate {d m : Nat} (J : BlockJacobi d m) (k : Nat) (hk : k ≤ m) : BlockJacobi d k where
  diag s := J.diag (Fin.castLE hk s)
  diag_herm s := J.diag_herm (Fin.castLE hk s)
  off s := J.off ⟨s.val, by have := s.isLt; omega0⟩
  offInv s := J.offInv ⟨s.val, by have := s.isLt; omega0⟩
  off_mul_inv s := J.off_mul_inv ⟨s.val, by have := s.isLt; omega0⟩
  inv_mul_off s := J.inv_mul_off ⟨s.val, by have := s.isLt; omega0⟩

/-- Leading `(k * d) × (k * d)` principal submatrix of a block Jacobi matrix equals its `k`-block truncation. -/
theorem leadingPrincipal_eq_truncate {d m : Nat} (J : BlockJacobi d m) (k : Nat) (hk : k ≤ m) :
    leadingPrincipal J.matrix (k * d) (Nat.mul_le_mul_right d hk) = (J.truncate k hk).matrix := by
  apply SquareMatrix.matrix_ext
  intro i j
  unfold leadingPrincipal matrix truncate
  rw [matrixOfFn_apply, matrixOfFn_apply, matrixOfFn_apply]
  have hSiteI : (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i)).val = (siteIdx i).val := rfl
  have hSiteJ : (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) j)).val = (siteIdx j).val := rfl
  have hLocI : localIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i) = localIdx i := Fin.ext rfl
  have hLocJ : localIdx (Fin.castLE (Nat.mul_le_mul_right d hk) j) = localIdx j := Fin.ext rfl
  by_cases hEq : siteIdx i = siteIdx j
  · have hEq' : siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i) =
        siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) j) :=
      Fin.ext (by rw [hSiteI, hSiteJ, hEq])
    rw [dite_eq_left hEq', dite_eq_left hEq, hLocI, hLocJ]
    have hCast : siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i) = Fin.castLE hk (siteIdx i) :=
      Fin.ext rfl
    rw [hCast]
  · have hNeq' : siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i) ≠
        siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) j) := fun e =>
      hEq (Fin.ext (show (siteIdx i).val = (siteIdx j).val from congrArg (Fin.val (n := m)) e))
    rw [dite_eq_right hNeq', dite_eq_right hEq]
    by_cases hUp : (siteIdx i).val + 1 = (siteIdx j).val
    · have hUp' : (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i)).val + 1 =
          (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) j)).val := hUp
      rw [dite_eq_left hUp', dite_eq_left hUp, hLocI, hLocJ]; rfl
    · have hNotUp' : ¬ (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i)).val + 1 =
          (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) j)).val := hUp
      by_cases hDn : (siteIdx j).val + 1 = (siteIdx i).val
      · have hDn' : (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) j)).val + 1 =
            (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i)).val := hDn
        rw [dite_eq_right hNotUp', dite_eq_left hDn', dite_eq_right hUp, dite_eq_left hDn, hLocI, hLocJ]; rfl
      · have hNotDn' : ¬ (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) j)).val + 1 =
            (siteIdx (Fin.castLE (Nat.mul_le_mul_right d hk) i)).val := hDn
        rw [dite_eq_right hNotUp', dite_eq_right hNotDn', dite_eq_right hUp, dite_eq_right hDn]

/-- **Block Cauchy interlacing theorem:**
for any block truncation `k ≤ m` and every `idx : Fin (k * d)`,
`λ_{idx}(J_m) ≤ λ_{idx}(J_k) ≤ λ_{idx + (m * d - k * d)}(J_m)` (where `m * d - k * d = (m - k) * d`). -/
theorem blockJacobi_cauchy_interlacing {d m : Nat} (J : BlockJacobi d m) (k : Nat) (hk : k ≤ m)
    (idx : Fin (k * d)) :
    CutLe (eigenvalueCuts J.matrix J.matrix_hermitian
        ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.mul_le_mul_right d hk)⟩)
      (eigenvalueCuts (J.truncate k hk).matrix (J.truncate k hk).matrix_hermitian idx) ∧
    CutLe (eigenvalueCuts (J.truncate k hk).matrix (J.truncate k hk).matrix_hermitian idx)
      (eigenvalueCuts J.matrix J.matrix_hermitian
        ⟨idx.val + (m * d - k * d), by have := idx.isLt; have := Nat.mul_le_mul_right d hk; omega0⟩) := by
  have hInt := cauchy_interlacing_leadingPrincipal J.matrix_hermitian (Nat.mul_le_mul_right d hk) idx
  have hSame := eigenvalueCuts_congr (leadingPrincipal_hermitian J.matrix_hermitian (Nat.mul_le_mul_right d hk))
    (J.truncate k hk).matrix_hermitian (leadingPrincipal_eq_truncate J k hk) idx
  exact ⟨cutLe_trans hInt.1 (.inr hSame), cutLe_trans (.inr (sameCut_symm hSame)) hInt.2⟩

/-- One-step block Cauchy interlacing for the `(m - 1)`-block leading principal truncation:
for every `idx : Fin ((m - 1) * d)`, `λ_{idx}(J_m) ≤ λ_{idx}(J_{m-1}) ≤ λ_{idx + d}(J_m)`. -/
theorem blockJacobi_interlacing_one_step {d m : Nat} (J : BlockJacobi d m)
    (idx : Fin ((m - 1) * d)) :
    CutLe (eigenvalueCuts J.matrix J.matrix_hermitian
        ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.mul_le_mul_right d (Nat.sub_le m 1))⟩)
      (eigenvalueCuts (J.truncate (m - 1) (Nat.sub_le m 1)).matrix
        (J.truncate (m - 1) (Nat.sub_le m 1)).matrix_hermitian idx) ∧
    CutLe (eigenvalueCuts (J.truncate (m - 1) (Nat.sub_le m 1)).matrix
        (J.truncate (m - 1) (Nat.sub_le m 1)).matrix_hermitian idx)
      (eigenvalueCuts J.matrix J.matrix_hermitian
        ⟨idx.val + d, by
          have hStep : (m - 1) * d + d = m * d := by
            cases m with
            | zero => rw [Nat.zero_sub, Nat.zero_mul] at idx; exact Fin.elim0 idx
            | succ m' => exact (Nat.succ_mul m' d).symm
          have := idx.isLt; omega0⟩) := by
  have hStep : (m - 1) * d + d = m * d := by
    cases m with
    | zero => rw [Nat.zero_sub, Nat.zero_mul] at idx; exact Fin.elim0 idx
    | succ m' => exact (Nat.succ_mul m' d).symm
  have hInt := blockJacobi_cauchy_interlacing J (m - 1) (Nat.sub_le m 1) idx
  have hIdx : (⟨idx.val + (m * d - (m - 1) * d), by
      have := idx.isLt; have := Nat.mul_le_mul_right d (Nat.sub_le m 1); omega0⟩ : Fin (m * d)) =
      ⟨idx.val + d, by have := idx.isLt; omega0⟩ :=
    Fin.ext (by change idx.val + (m * d - (m - 1) * d) = idx.val + d; omega0)
  exact ⟨hInt.1, by simpa only [hIdx] using hInt.2⟩

/-! ## 4. Initial-value uniqueness and eigenvalue multiplicity bound `≤ d` -/

private theorem matrixVector_id {n : Nat} (w : Data.Vector Canonical n) :
    matrixVector (scaleIdentity (n := n) 1) w = w := by
  rw [SquareMatrix.Multiplication.matrixVector_scaleIdentity]
  exact vector_ext fun i => by rw [vectorOfFn_apply, one_mul]

private theorem matrixVector_zero {n : Nat} (M : SquareMatrix Canonical n) :
    matrixVector M (vectorOfFn fun _ => 0) = vectorOfFn fun _ => 0 := by
  apply vector_ext; intro i
  rw [matrixVector_apply, vectorOfFn_apply]
  exact (sumFin_congr (right := fun _ => 0) fun j => by rw [vectorOfFn_apply, mul_zero]).trans sumFin_zero

private theorem matrix_apply_block_row {d m : Nat} (J : BlockJacobi d m) (v : Data.Vector Canonical (m * d))
    (s : Fin m) (a : Fin d) :
    let blockSlice (t : Fin m) : Data.Vector Canonical d := vectorOfFn fun b => v (joinIdx t b)
    matrixVector J.matrix v (joinIdx s a) =
      (if hPrev : 0 < s.val then
          matrixVector (adjoint (J.off ⟨s.val - 1, by have := s.isLt; omega0⟩))
            (blockSlice ⟨s.val - 1, by have := s.isLt; omega0⟩) a else 0) +
      matrixVector (J.diag s) (blockSlice s) a +
      (if hNext : s.val + 1 < m then
          matrixVector (J.off ⟨s.val, by omega0⟩) (blockSlice ⟨s.val + 1, hNext⟩) a else 0) := by
  intro blockSlice
  rw [matrixVector_apply]
  have hEntry : ∀ j : Fin (m * d),
      J.matrix (joinIdx s a) j * v j =
        (if siteIdx j = s then J.diag s a (localIdx j) * v j else 0) +
        (if h1 : s.val + 1 = (siteIdx j).val then
            J.off ⟨s.val, by have := (siteIdx j).isLt; omega0⟩ a (localIdx j) * v j else 0) +
        (if h2 : (siteIdx j).val + 1 = s.val then
            adjoint (J.off ⟨(siteIdx j).val, by have := s.isLt; omega0⟩) a (localIdx j) * v j else 0) := by
    intro j
    unfold matrix
    rw [matrixOfFn_apply]
    have hSJ : siteIdx (joinIdx s a) = s := siteIdx_joinIdx s a
    have hLJ : localIdx (joinIdx s a) = a := localIdx_joinIdx s a
    by_cases hEq : s = siteIdx j
    · have hEq' : siteIdx (joinIdx s a) = siteIdx j := hSJ.trans hEq
      have h1 : ¬ s.val + 1 = (siteIdx j).val := by rw [hEq]; omega0
      have h2 : ¬ (siteIdx j).val + 1 = s.val := by rw [hEq]; omega0
      rw [dite_eq_left hEq', ite_eq_left hEq.symm, dite_eq_right h1, dite_eq_right h2, add_zero, add_zero, hSJ, hLJ]
    · have hNeq' : siteIdx j ≠ s := fun e => hEq e.symm
      have hNeqL : siteIdx (joinIdx s a) ≠ siteIdx j := fun e => hEq (hSJ.symm.trans e)
      rw [dite_eq_right hNeqL, ite_eq_right hNeq', zero_add]
      by_cases h1 : s.val + 1 = (siteIdx j).val
      · have h1' : (siteIdx (joinIdx s a)).val + 1 = (siteIdx j).val := by rw [hSJ]; exact h1
        have h2 : ¬ (siteIdx j).val + 1 = s.val := by omega0
        rw [dite_eq_left h1', dite_eq_left h1, dite_eq_right h2, add_zero, hLJ]
        have hIdx : (⟨(siteIdx (joinIdx s a)).val, by have := (siteIdx j).isLt; omega0⟩ : Fin (m - 1)) =
            ⟨s.val, by have := (siteIdx j).isLt; omega0⟩ := Fin.ext (congrArg (Fin.val (n := m)) hSJ)
        rw [hIdx]
      · have hNot1' : ¬ (siteIdx (joinIdx s a)).val + 1 = (siteIdx j).val := by rw [hSJ]; exact h1
        by_cases h2 : (siteIdx j).val + 1 = s.val
        · have h2' : (siteIdx j).val + 1 = (siteIdx (joinIdx s a)).val := by rw [hSJ]; exact h2
          rw [dite_eq_right hNot1', dite_eq_left h2', dite_eq_right h1, dite_eq_left h2, zero_add, hLJ]
        · have hNot2' : ¬ (siteIdx j).val + 1 = (siteIdx (joinIdx s a)).val := by rw [hSJ]; exact h2
          rw [dite_eq_right hNot1', dite_eq_right hNot2', dite_eq_right h1, dite_eq_right h2, zero_add, zero_mul]
  rw [sumFin_congr hEntry, sumFin_add, sumFin_add]
  -- Collapse each site-filtered `Fin (m * d)` sum into a `Fin d` sum via `joinIdx`.
  have hSiteSum : ∀ (t : Fin m) (f : Fin d → Canonical),
      sumFin (fun j : Fin (m * d) => if siteIdx j = t then f (localIdx j) else 0) = sumFin f := by
    intro t f
    -- Biject `j = joinIdx t b` with `b : Fin d` by induction on `b` via double-sum swap!
    have hDbl : sumFin (fun j : Fin (m * d) => if siteIdx j = t then f (localIdx j) else 0) =
        sumFin (fun j : Fin (m * d) => sumFin (fun b : Fin d => if j = joinIdx t b then f b else 0)) := by
      apply sumFin_congr; intro j
      by_cases ht : siteIdx j = t
      · rw [ite_eq_left ht]
        have hEqJ : ∀ b : Fin d, (if j = joinIdx t b then f b else 0) =
            if b = localIdx j then f b else 0 := fun b => by
          by_cases hb : b = localIdx j
          · subst hb
            have hJoin : j = joinIdx t (localIdx j) := by rw [← ht, joinIdx_siteIdx_localIdx]
            rw [ite_eq_left hJoin, ite_eq_left rfl]
          · have hNeq : j ≠ joinIdx t b := fun h => by
              have hL := congrArg localIdx h
              rw [localIdx_joinIdx] at hL
              exact hb hL.symm
            rw [ite_eq_right hNeq, ite_eq_right hb]
        rw [sumFin_congr hEqJ, sumFin_ite_eq (localIdx j) f]
      · rw [ite_eq_right ht]
        exact (sumFin_congr (right := fun _ => 0) fun b => by
          have hNeq : j ≠ joinIdx t b := fun h => by
            have hS := congrArg siteIdx h
            rw [siteIdx_joinIdx] at hS
            exact ht hS
          rw [ite_eq_right hNeq]).trans sumFin_zero |>.symm
    rw [hDbl, sumFin_swap]
    apply sumFin_congr; intro b
    exact sumFin_ite_eq (joinIdx t b) (fun _ => f b)
  have hDiag : sumFin (fun j : Fin (m * d) => if siteIdx j = s then J.diag s a (localIdx j) * v j else 0) =
      matrixVector (J.diag s) (blockSlice s) a := by
    rw [matrixVector_apply]
    have hCong : ∀ j : Fin (m * d),
        (if siteIdx j = s then J.diag s a (localIdx j) * v j else 0) =
        (if siteIdx j = s then J.diag s a (localIdx j) * blockSlice s (localIdx j) else 0) := fun j => by
      by_cases h : siteIdx j = s
      · rw [ite_eq_left h, ite_eq_left h]
        dsimp only [blockSlice]
        rw [vectorOfFn_apply, ← h, joinIdx_siteIdx_localIdx]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [sumFin_congr hCong, hSiteSum s (fun b => J.diag s a b * blockSlice s b)]
  have hUp : sumFin (fun j : Fin (m * d) =>
        if h1 : s.val + 1 = (siteIdx j).val then
          J.off ⟨s.val, by have := (siteIdx j).isLt; omega0⟩ a (localIdx j) * v j else 0) =
      if hNext : s.val + 1 < m then
        matrixVector (J.off ⟨s.val, by omega0⟩) (blockSlice ⟨s.val + 1, hNext⟩) a else 0 := by
    by_cases hNext : s.val + 1 < m
    · rw [dite_eq_left hNext, matrixVector_apply]
      let t : Fin m := ⟨s.val + 1, hNext⟩
      have hCong : ∀ j : Fin (m * d),
          (if h1 : s.val + 1 = (siteIdx j).val then
              J.off ⟨s.val, by have := (siteIdx j).isLt; omega0⟩ a (localIdx j) * v j else 0) =
          (if siteIdx j = t then J.off ⟨s.val, by omega0⟩ a (localIdx j) * blockSlice t (localIdx j) else 0) := by
        intro j
        by_cases h : siteIdx j = t
        · have h1 : s.val + 1 = (siteIdx j).val := by rw [h]
          rw [dite_eq_left h1, ite_eq_left h]
          dsimp only [blockSlice]
          rw [vectorOfFn_apply, ← h, joinIdx_siteIdx_localIdx]
        · have h1 : ¬ s.val + 1 = (siteIdx j).val := fun e => h (Fin.ext e.symm)
          rw [dite_eq_right h1, ite_eq_right h]
      rw [sumFin_congr hCong]
      exact hSiteSum t (fun b => J.off ⟨s.val, by omega0⟩ a b * blockSlice t b)
    · rw [dite_eq_right hNext]
      exact (sumFin_congr (right := fun _ => 0) fun j => by
        have h1 : ¬ s.val + 1 = (siteIdx j).val := fun e => by have := (siteIdx j).isLt; omega0
        rw [dite_eq_right h1]).trans sumFin_zero
  have hDn : sumFin (fun j : Fin (m * d) =>
        if h2 : (siteIdx j).val + 1 = s.val then
          adjoint (J.off ⟨(siteIdx j).val, by have := s.isLt; omega0⟩) a (localIdx j) * v j else 0) =
      if hPrev : 0 < s.val then
        matrixVector (adjoint (J.off ⟨s.val - 1, by have := s.isLt; omega0⟩))
          (blockSlice ⟨s.val - 1, by have := s.isLt; omega0⟩) a else 0 := by
    by_cases hPrev : 0 < s.val
    · rw [dite_eq_left hPrev, matrixVector_apply]
      let t : Fin m := ⟨s.val - 1, by have := s.isLt; omega0⟩
      have hCong : ∀ j : Fin (m * d),
          (if h2 : (siteIdx j).val + 1 = s.val then
              adjoint (J.off ⟨(siteIdx j).val, by have := s.isLt; omega0⟩) a (localIdx j) * v j else 0) =
          (if siteIdx j = t then
              adjoint (J.off ⟨s.val - 1, by have := s.isLt; omega0⟩) a (localIdx j) *
                blockSlice t (localIdx j) else 0) := by
        intro j
        by_cases h : siteIdx j = t
        · have h2 : (siteIdx j).val + 1 = s.val := by rw [h]; change s.val - 1 + 1 = s.val; omega0
          rw [dite_eq_left h2, ite_eq_left h]
          have hIdx : (⟨(siteIdx j).val, by have := s.isLt; omega0⟩ : Fin (m - 1)) =
              ⟨s.val - 1, by have := s.isLt; omega0⟩ := Fin.ext (show (siteIdx j).val = s.val - 1 by rw [h])
          rw [hIdx]
          dsimp only [blockSlice]
          rw [vectorOfFn_apply, ← h, joinIdx_siteIdx_localIdx]
        · have h2 : ¬ (siteIdx j).val + 1 = s.val := fun e =>
            h (Fin.ext (by change (siteIdx j).val = s.val - 1; omega0))
          rw [dite_eq_right h2, ite_eq_right h]
      rw [sumFin_congr hCong]
      exact hSiteSum t (fun b => adjoint (J.off ⟨s.val - 1, by have := s.isLt; omega0⟩) a b * blockSlice t b)
    · rw [dite_eq_right hPrev]
      exact (sumFin_congr (right := fun _ => 0) fun j => by
        have h2 : ¬ (siteIdx j).val + 1 = s.val := by omega0
        rw [dite_eq_right h2]).trans sumFin_zero
  rw [hDiag, hUp, hDn]
  ring1

/-- **Block Jacobi IVP uniqueness:** any vector in `ker(J - E I)` whose initial block (site `0`)
vanishes is identically zero across all `m` sites. -/
theorem kernel_eq_zero_of_first_block_zero {d m : Nat} (J : BlockJacobi d m) (E : Rational)
    (v : Data.Vector Canonical (m * d))
    (hKer : matrixVector (shiftHermitian J.matrix E) v = vectorOfFn fun _ => 0)
    (hFirst : ∀ (hm : 0 < m) (a : Fin d), v (joinIdx ⟨0, hm⟩ a) = 0) :
    v = vectorOfFn fun _ => 0 := by
  have hRow : ∀ (s : Fin m) (a : Fin d),
      matrixVector J.matrix v (joinIdx s a) = (⟨E, 0⟩ : Canonical) * v (joinIdx s a) := by
    intro s a
    have hAt := congrArg (fun vec => vec (joinIdx s a)) hKer
    rw [vectorOfFn_apply, matrixVector_apply] at hAt
    have hSplit : sumFin (fun j => shiftHermitian J.matrix E (joinIdx s a) j * v j) =
        matrixVector J.matrix v (joinIdx s a) - (⟨E, 0⟩ : Canonical) * v (joinIdx s a) := by
      rw [matrixVector_apply]
      have hTerm : ∀ j, shiftHermitian J.matrix E (joinIdx s a) j * v j =
          J.matrix (joinIdx s a) j * v j +
          (if j = joinIdx s a then -((⟨E, 0⟩ : Canonical) * v j) else 0) := fun j => by
        unfold shiftHermitian
        rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply]
        by_cases eq : joinIdx s a = j
        · subst eq; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
        · have neq : j ≠ joinIdx s a := fun h => eq h.symm
          rw [ite_eq_right eq, ite_eq_right neq]; ring1
      rw [sumFin_congr hTerm, sumFin_add,
        sumFin_ite_eq (joinIdx s a) (fun j => -((⟨E, 0⟩ : Canonical) * v j))]
      ring1
    rw [hSplit] at hAt
    calc
      matrixVector J.matrix v (joinIdx s a) =
          (matrixVector J.matrix v (joinIdx s a) - (⟨E, 0⟩ : Canonical) * v (joinIdx s a)) +
            (⟨E, 0⟩ : Canonical) * v (joinIdx s a) := by ring1
      _ = 0 + (⟨E, 0⟩ : Canonical) * v (joinIdx s a) := by rw [hAt]
      _ = (⟨E, 0⟩ : Canonical) * v (joinIdx s a) := zero_add _
  have hZeroSite : ∀ (k : Nat) (hk : k < m) (a : Fin d), v (joinIdx ⟨k, hk⟩ a) = 0 := by
    suffices aux : ∀ (fuel k : Nat), k ≤ fuel → ∀ (hk : k < m) (a : Fin d), v (joinIdx ⟨k, hk⟩ a) = 0 from
      fun k => aux k k (Nat.le_refl k)
    intro fuel
    induction fuel with
    | zero =>
      intro k hle hk a
      cases k with
      | zero => exact hFirst hk a
      | succ _ => exact (Nat.not_succ_le_zero _ hle).elim
    | succ fuel ih =>
      intro k hle hk a
      cases k with
      | zero => exact hFirst hk a
      | succ k' =>
        have hk'Le : k' ≤ fuel := Nat.le_of_succ_le_succ hle
        -- Use block row `k'`: `C_{k'-1}^* v_{k'-1} + B_{k'} v_{k'} + C_{k'} v_{k'+1} = E v_{k'}`.
        let s : Fin m := ⟨k', by omega0⟩
        have hBlockEq : matrixVector (J.off ⟨k', by omega0⟩)
            (vectorOfFn fun b => v (joinIdx ⟨k' + 1, hk⟩ b)) = vectorOfFn fun _ => 0 := by
          apply vector_ext; intro b
          rw [vectorOfFn_apply]
          have hR := hRow s b
          have hS0 : v (joinIdx s b) = 0 := ih k' hk'Le (by omega0) b
          rw [hS0, mul_zero, matrix_apply_block_row] at hR
          have hDiag0 : matrixVector (J.diag s) (vectorOfFn fun c => v (joinIdx s c)) b = 0 := by
            rw [matrixVector_apply]
            exact (sumFin_congr (right := fun _ => 0) fun c => by
              rw [vectorOfFn_apply, ih k' hk'Le (by omega0) c, mul_zero]).trans sumFin_zero
          have hPrev0 : (if hPrev : 0 < s.val then
              matrixVector (adjoint (J.off ⟨s.val - 1, by have := s.isLt; omega0⟩))
                (vectorOfFn fun c => v (joinIdx ⟨s.val - 1, by have := s.isLt; omega0⟩ c)) b else 0) = 0 := by
            by_cases hPrev : 0 < s.val
            · rw [dite_eq_left hPrev, matrixVector_apply]
              exact (sumFin_congr (right := fun _ => 0) fun c => by
                rw [vectorOfFn_apply, ih (k' - 1) (by omega0) (by omega0) c,
                  mul_zero]).trans sumFin_zero
            · rw [dite_eq_right hPrev]
          rw [hPrev0, hDiag0, zero_add, zero_add, dite_eq_left hk] at hR
          exact hR
        have hInv := congrArg (matrixVector (J.offInv ⟨k', by omega0⟩)) hBlockEq
        rw [← SquareMatrix.Multiplication.matrixVector_mul, J.inv_mul_off,
          matrixVector_id, matrixVector_zero] at hInv
        have hAt := congrArg (fun vec => vec a) hInv
        rw [vectorOfFn_apply, vectorOfFn_apply] at hAt
        exact hAt
  apply vector_ext; intro i
  rw [vectorOfFn_apply, ← joinIdx_siteIdx_localIdx i]
  exact hZeroSite (siteIdx i).val (siteIdx i).isLt (localIdx i)

private def zeroIndices {n : Nat} (f : Fin n → Rational) : List (Fin n) :=
  (List.ofFn fun i : Fin n => i).filter fun i => decide (f i = 0)

private theorem zeroIndices_length {n : Nat} (f : Fin n → Rational) :
    (zeroIndices f).length = (SignCounts.ofFamily f).zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold zeroIndices
    rw [Purelib.Data.List.OfFn.Basic.ofFn_succ, Purelib.Data.List.Filter.filter_cons]
    have hTail : ((List.ofFn fun i : Fin k => i.succ).filter fun i => decide (f i = 0)).length =
        (zeroIndices fun j : Fin k => f j.succ).length := by
      change Purelib.Data.List.CountWhere.listCountWhere (List.ofFn fun i : Fin k => i.succ) _ = _
      have hMap : List.ofFn (fun i : Fin k => i.succ) = (List.ofFn fun j : Fin k => j).map Fin.succ := by
        change List.ofFn (Fin.succ ∘ fun j : Fin k => j) = _
        exact (Purelib.Data.List.OfFn.Basic.map_ofFn (function := fun j : Fin k => j)
          (transform := Fin.succ)).symm
      rw [hMap]
      exact Purelib.Data.List.CountWhere.listCountWhere_map _ _ _
    change _ = (if f 0 < 0 then _ else if 0 < f 0 then _ else _ : SignCounts).zero
    by_cases hNeg : f 0 < 0
    · have hNe : f 0 ≠ 0 := hNeg.ne
      rw [decide_eq_false hNe, ite_eq_left hNeg]
      exact hTail.trans (ih (fun j => f j.succ))
    · by_cases hPos : 0 < f 0
      · have hNe : f 0 ≠ 0 := hPos.ne'
        rw [decide_eq_false hNe, ite_eq_right hNeg, ite_eq_left hPos]
        exact hTail.trans (ih (fun j => f j.succ))
      · have hEq : f 0 = 0 := SignCounts.eq_zero_of_neither (f 0) hNeg hPos
        rw [decide_eq_true hEq, ite_eq_right hNeg, ite_eq_right hPos]
        change ((List.ofFn fun i : Fin k => i.succ).filter fun i => decide (f i = 0)).length + 1 =
          (SignCounts.ofFamily fun j : Fin k => f j.succ).zero + 1
        rw [hTail, ih (fun j => f j.succ)]

/-- **Block Jacobi eigenvalue multiplicity bound (`≤ d`):**
at every rational energy `E`, the geometric nullity `zeroInertiaAt J E` and spectral cut
multiplicity `spectralCuts.atThreshold J E` are bounded above by the block size `d`. -/
theorem blockJacobi_zeroInertia_le {d m : Nat} (J : BlockJacobi d m) (E : Rational) :
    zeroInertiaAt J.matrix J.matrix_hermitian E ≤ d ∧
    spectralCuts.atThreshold J.matrix J.matrix_hermitian E ≤ d := by
  have hZero : zeroInertiaAt J.matrix J.matrix_hermitian E ≤ d := by
    let A := shiftHermitian J.matrix E
    have hA := isHermitian_shiftHermitian J.matrix_hermitian E
    let diag := Diagonalization.build A hA
    let f := fun i => (diag.diagonal i i).re
    change diag.signCounts.zero ≤ d
    by_cases hLe : diag.signCounts.zero ≤ d
    · exact hLe
    · exfalso
      have hWide : d < diag.signCounts.zero := Nat.lt_of_not_ge hLe
      have hmPos : 0 < m := by
        cases m with
        | zero =>
          have hTot := diag.signCounts_total.trans (Nat.zero_mul d)
          omega0
        | succ _ => exact Nat.succ_pos _
      let zs := zeroIndices f
      have hZLen : zs.length = diag.signCounts.zero := zeroIndices_length f
      have hZNodup : zs.Nodup := Purelib.Data.List.Filter.pairwise_filter _
        (Purelib.Data.List.OfFn.Nodup.nodup_ofFn_of_injective fun _ _ h => h)
      let emb : Rectangular Canonical (m * d) zs.length :=
        Rectangular.ofFn fun row col => if row = zs[col.val]'col.isLt then 1 else 0
      let proj0 : Rectangular Canonical d (m * d) :=
        Rectangular.ofFn fun a j => if j = joinIdx ⟨0, hmPos⟩ a then 1 else 0
      let comp := Rectangular.mul proj0 (Rectangular.mul diag.basis emb)
      have hWide' : d < zs.length := by rw [hZLen]; exact hWide
      let coords := Purelib.LinearAlgebra.Matrix.NormalForm.computeWideKernel comp hWide'
      have coordsNz : coords ≠ vectorOfFn fun _ => 0 :=
        Purelib.LinearAlgebra.Matrix.NormalForm.computeWideKernel_ne_zero comp hWide' (by decide +kernel)
      let u := Rectangular.apply emb coords
      have uNz : u ≠ vectorOfFn fun _ => 0 := by
        intro h0
        apply coordsNz
        apply vector_ext; intro pos
        rw [vectorOfFn_apply]
        have hAt := congrArg (fun vec => vec (zs[pos.val]'pos.isLt)) h0
        rw [vectorOfFn_apply, Rectangular.apply_at] at hAt
        have hRead : sumFin (fun col => emb (zs[pos.val]'pos.isLt) col * coords col) = coords pos := by
          calc
            _ = sumFin (fun col => if col = pos then coords col else 0) := by
              apply sumFin_congr; intro col
              dsimp only [emb]; rw [Rectangular.ofFn_apply]
              by_cases same : col = pos
              · subst same; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
              · have diff : zs[pos.val]'pos.isLt ≠ zs[col.val]'col.isLt := fun eq =>
                  same (Fin.ext (Purelib.Data.List.Nodup.getElem_index_injective hZNodup _ _ eq).symm)
                rw [ite_eq_right diff, ite_eq_right same, zero_mul]
            _ = coords pos := sumFin_ite_eq pos _
        exact hRead.symm.trans hAt
      let v := matrixVector diag.basis u
      have vNz : v ≠ vectorOfFn fun _ => 0 := fun h0 => by
        apply uNz
        have h1 := congrArg (matrixVector diag.basisInverse.inverse) h0
        dsimp only [v] at h1
        rw [← SquareMatrix.Multiplication.matrixVector_mul, diag.basisInverse.left_identity,
          diag.basisInverse_scalar, matrixVector_id, matrixVector_zero] at h1
        exact h1
      -- Show `A v = 0` because `diag.diagonal u = 0` and `B* A B = D` with `B` invertible!
      have hDu : matrixVector diag.diagonal u = vectorOfFn fun _ => 0 := by
        apply vector_ext; intro i
        rw [matrixVector_apply, vectorOfFn_apply]
        calc
          sumFin (fun j => diag.diagonal i j * u j) =
              sumFin (fun j => if j = i then diag.diagonal i i * u i else 0) := by
            apply sumFin_congr; intro j
            by_cases eq : i = j
            · subst eq; rw [ite_eq_left rfl]
            · have neq : j ≠ i := fun h => eq h.symm
              rw [diag.diagonal_valid i j eq, zero_mul, ite_eq_right neq]
          _ = diag.diagonal i i * u i := sumFin_ite_eq i _
          _ = 0 := by
            by_cases hz : f i = 0
            · have hZeroEntry : diag.diagonal i i = 0 :=
                Gaussian.Basic.ext hz (diag.diagonal_entry_im_zero hA i)
              rw [hZeroEntry, zero_mul]
            · have hUi0 : u i = 0 := by
                dsimp only [u]; rw [Rectangular.apply_at]
                exact (sumFin_congr (right := fun _ => 0) fun col => by
                  dsimp only [emb]; rw [Rectangular.ofFn_apply]
                  have diff : i ≠ zs[col.val]'col.isLt := fun eq => by
                    have hm : i ∈ zs := eq ▸ List.getElem_mem _
                    have hDec := (Purelib.Data.List.Filter.mem_filter.mp hm).2
                    exact hz (of_decide_eq_true hDec)
                  rw [ite_eq_right diff, zero_mul]).trans sumFin_zero
              rw [hUi0, mul_zero]
      have hAv : matrixVector A v = vectorOfFn fun _ => 0 := by
        have hInvCong : A = mul (mul (adjoint diag.basisInverse.inverse) diag.diagonal)
            diag.basisInverse.inverse := diag.inverse_congruence.symm
        have hBv : matrixVector diag.basisInverse.inverse v = u := by
          dsimp only [v]
          rw [← SquareMatrix.Multiplication.matrixVector_mul, diag.basisInverse.left_identity,
            diag.basisInverse_scalar, matrixVector_id]
        rw [hInvCong, SquareMatrix.Multiplication.matrixVector_mul,
          SquareMatrix.Multiplication.matrixVector_mul, hBv, hDu, matrixVector_zero]
      -- Show first block of `v` is zero from `proj0 v = 0`.
      have hFirst : ∀ (hm : 0 < m) (a : Fin d), v (joinIdx ⟨0, hm⟩ a) = 0 := by
        intro _ a
        have hK := Purelib.LinearAlgebra.Matrix.NormalForm.matrix_computeWideKernel comp hWide'
        have hAt := congrArg (fun vec => vec a) hK
        dsimp only [comp] at hAt
        rw [Rectangular.apply_mul, Rectangular.apply_mul,
          ← matrixVector_eq_rectangular diag.basis, vectorOfFn_apply] at hAt
        change Rectangular.apply proj0 v a = 0 at hAt
        rw [Rectangular.apply_at] at hAt
        have hRead : sumFin (fun j => proj0 a j * v j) = v (joinIdx ⟨0, hmPos⟩ a) := by
          calc
            _ = sumFin (fun j => if j = joinIdx ⟨0, hmPos⟩ a then v j else 0) := by
              apply sumFin_congr; intro j; dsimp only [proj0]; rw [Rectangular.ofFn_apply]
              by_cases eq : j = joinIdx ⟨0, hmPos⟩ a
              · rw [ite_eq_left eq, ite_eq_left eq, one_mul]
              · rw [ite_eq_right eq, ite_eq_right eq, zero_mul]
            _ = v (joinIdx ⟨0, hmPos⟩ a) := sumFin_ite_eq _ _
        exact hRead.symm.trans hAt
      exact vNz (kernel_eq_zero_of_first_block_zero J E v hAv hFirst)
  exact ⟨hZero, (spectralCuts.atThreshold_eq J.matrix J.matrix_hermitian E).trans_le hZero⟩

end BlockJacobi

end Purelib.LinearAlgebra.SpectralFlow.Jacobi

end
