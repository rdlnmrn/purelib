module

public import Purelib.LinearAlgebra.SpectralFlow.Branches.EigenvalueOrder
public import Purelib.LinearAlgebra.Matrix.Hermitian.Pullback
public import Purelib.LinearAlgebra.Matrix.Hermitian.Principal
import Purelib.LinearAlgebra.Matrix.Rectangular.Blocks
import Purelib.LinearAlgebra.Matrix.NormalForm.Kernel
import Purelib.Data.Gaussian.Field
import Purelib.LinearAlgebra.SpectralFlow.Branches.InertiaShift
import Purelib.LinearAlgebra.Matrix.Hermitian.Inertia.Positive
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! Cauchy interlacing theorem for isometric pullbacks `V* H V`, leading principal submatrices,
and unitary eigenvalue invariance. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Rat.Fraction (Rational)
open Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Multiplication (scaleIdentity scaleIdentity_apply)
open Hermitian
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.SpectralFlow.Algebra
open Purelib.RootIsolation.Sturm.Cut

/-! ## 1. Isometric pullbacks and inertia inequalities -/

/-- A rectangular Gaussian map `V : K^{n × m}` is isometric when `V* V = I_m`. -/
@[expose] def IsIsometry {n m : Nat} (V : Rectangular Canonical n m) : Prop :=
  Rectangular.mul (Rectangular.adjoint V) V = scaleIdentity (n := m) 1

/-- Every isometric matrix `V : K^{n × m}` (`V* V = I_m`) has at most as many columns as rows (`m ≤ n`). -/
theorem le_of_isIsometry {n m : Nat} {V : Rectangular Canonical n m} (hIso : IsIsometry V) : m ≤ n := by
  by_cases hLe : m ≤ n
  · exact hLe
  · exfalso
    have hWide : n < m := Nat.lt_of_not_ge hLe
    let u := NormalForm.computeWideKernel V hWide
    have huNz : u ≠ Data.Vector.Basic.vectorOfFn (fun _ => 0) :=
      NormalForm.computeWideKernel_ne_zero V hWide (by decide +kernel)
    have hVu : Rectangular.apply V u = Data.Vector.Basic.vectorOfFn (fun _ => 0) :=
      NormalForm.matrix_computeWideKernel V hWide
    have hId : Rectangular.apply (scaleIdentity (n := m) (1 : Canonical)) u = u := by
      apply Data.Vector.Basic.vector_ext; intro i
      rw [Rectangular.apply_at]
      calc
        sumFin (fun j => scaleIdentity (n := m) (1 : Canonical) i j * u j) =
            sumFin (fun j => if j = i then u j else 0) :=
          sumFin_congr fun j => by
            rw [scaleIdentity_apply]
            by_cases eq : j = i
            · subst eq; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
            · rw [ite_eq_right (fun h => eq h.symm), ite_eq_right eq, zero_mul]
        _ = u i := sumFin_ite_eq i _
    have huEq : u = Data.Vector.Basic.vectorOfFn (fun _ => 0) := by
      calc
        u = Rectangular.apply (scaleIdentity (n := m) (1 : Canonical)) u := hId.symm
        _ = Rectangular.apply (Rectangular.mul (Rectangular.adjoint V) V) u := by rw [← hIso]
        _ = Rectangular.apply (Rectangular.adjoint V) (Rectangular.apply V u) := Rectangular.apply_mul _ _ _
        _ = Rectangular.apply (Rectangular.adjoint V) (Data.Vector.Basic.vectorOfFn (fun _ => 0)) := by rw [hVu]
        _ = Data.Vector.Basic.vectorOfFn (fun _ => 0) := Rectangular.apply_zero _
    exact huNz huEq

/-- Pullback of a shifted Hermitian matrix along an isometry equals the shifted pullback:
`V* (H - t I_n) V = (V* H V) - t I_m`. -/
theorem pullback_shiftHermitian_of_isometry {n m : Nat} (H : SquareMatrix Canonical n)
    {V : Rectangular Canonical n m} (hIso : IsIsometry V) (t : Rational) :
    pullback (shiftHermitian H t) V = shiftHermitian (pullback H V) t := by
  apply SquareMatrix.matrix_ext
  intro i j
  unfold pullback shiftHermitian
  have hIsoAt := congrArg (fun M => M i j) hIso
  rw [Rectangular.mul_at, scaleIdentity_apply] at hIsoAt
  rw [Rectangular.mul_at, SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply,
    Rectangular.mul_at, scaleIdentity_apply]
  have hInner (k : Fin n) :
      Rectangular.mul (SquareMatrix.Arithmetic.add H (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨t, 0⟩)))
        V k j = Rectangular.mul H V k j - (⟨t, 0⟩ : Canonical) * V k j := by
    rw [Rectangular.mul_at, Rectangular.mul_at]
    have hSplit : sumFin (fun l =>
          (SquareMatrix.Arithmetic.add H (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨t, 0⟩)) k l) * V l j) =
        sumFin (fun l => H k l * V l j) +
        sumFin (fun l => if l = k then -((⟨t, 0⟩ : Canonical) * V l j) else 0) := by
      rw [← Purelib.Algebra.FiniteSum.Fin.sumFin_add]
      apply sumFin_congr
      intro l
      rw [SquareMatrix.Arithmetic.add_apply, SquareMatrix.Arithmetic.neg_apply, scaleIdentity_apply]
      by_cases eq : k = l
      · subst eq; rw [ite_eq_left rfl, ite_eq_left rfl]; ring1
      · have neq : l ≠ k := fun h => eq h.symm
        rw [ite_eq_right eq, ite_eq_right neq]; ring1
    rw [hSplit, sumFin_ite_eq k (fun l => -((⟨t, 0⟩ : Canonical) * V l j))]
    ring1
  calc
    sumFin (fun k => Rectangular.adjoint V i k *
        Rectangular.mul (SquareMatrix.Arithmetic.add H
          (SquareMatrix.Arithmetic.neg (scaleIdentity (n := n) ⟨t, 0⟩))) V k j) =
        sumFin (fun k => Rectangular.adjoint V i k * Rectangular.mul H V k j +
          -((⟨t, 0⟩ : Canonical) * (Rectangular.adjoint V i k * V k j))) := by
      apply sumFin_congr
      intro k
      rw [hInner k]
      ring1
    _ = sumFin (fun k => Rectangular.adjoint V i k * Rectangular.mul H V k j) +
        sumFin (fun k => (-(⟨t, 0⟩ : Canonical)) * (Rectangular.adjoint V i k * V k j)) := by
      rw [Purelib.Algebra.FiniteSum.Fin.sumFin_add]
      congr 1
      apply sumFin_congr; intro k; ring1
    _ = sumFin (fun k => Rectangular.adjoint V i k * Rectangular.mul H V k j) +
        (-(⟨t, 0⟩ : Canonical)) * sumFin (fun k => Rectangular.adjoint V i k * V k j) := by
      rw [Purelib.Algebra.FiniteSum.Fin.sumFin_mul_left]
    _ = sumFin (fun k => Rectangular.adjoint V i k * Rectangular.mul H V k j) +
        (-(⟨t, 0⟩ : Canonical)) * (if i = j then (1 : Canonical) else 0) := by rw [hIsoAt]
    _ = sumFin (fun k => Rectangular.adjoint V i k * Rectangular.mul H V k j) +
        -(if i = j then (⟨t, 0⟩ : Canonical) else 0) := by
      by_cases eq : i = j
      · rw [ite_eq_left eq, ite_eq_left eq, mul_one]
      · rw [ite_eq_right eq, ite_eq_right eq, mul_zero, neg_zero]

/-- Positive inertia cannot increase under an isometric pullback `V* H V`. -/
theorem posInertiaAt_pullback_le {n m : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    {V : Rectangular Canonical n m} (hIso : IsIsometry V) (t : Rational) :
    posInertiaAt (pullback H V) (pullback_hermitian h V) t ≤ posInertiaAt H h t := by
  let B := shiftHermitian (pullback H V) t
  let A := shiftHermitian H t
  have hB := isHermitian_shiftHermitian (pullback_hermitian h V) t
  have hA := isHermitian_shiftHermitian h t
  have hEq : shiftHermitian (pullback H V) t = pullback (shiftHermitian H t) V :=
    (pullback_shiftHermitian_of_isometry H hIso t).symm
  exact Diagonalization.positiveCount_le_of_rectangular_form_le hB hA
    (Diagonalization.build B hB) (Diagonalization.build A hA) V
    (fun v => by rw [hEq, quadraticForm_pullback])

/-- Negative inertia cannot increase under an isometric pullback `V* H V`. -/
theorem negInertiaAt_pullback_le {n m : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    {V : Rectangular Canonical n m} (hIso : IsIsometry V) (t : Rational) :
    negInertiaAt (pullback H V) (pullback_hermitian h V) t ≤ negInertiaAt H h t := by
  let B := shiftHermitian (pullback H V) t
  let A := shiftHermitian H t
  have hB := isHermitian_shiftHermitian (pullback_hermitian h V) t
  have hA := isHermitian_shiftHermitian h t
  have hEq : shiftHermitian (pullback H V) t = pullback (shiftHermitian H t) V :=
    (pullback_shiftHermitian_of_isometry H hIso t).symm
  let negB := isHermitian_scale_real hB (-1)
  let negA := isHermitian_scale_real hA (-1)
  let sb := Diagonalization.build _ negB
  let la := Diagonalization.build _ negA
  have hPos := Diagonalization.positiveCount_le_of_rectangular_form_le negB negA sb la V (fun v => by
    rw [quadraticForm_scale, quadraticForm_scale, hEq, quadraticForm_pullback])
  have hScaleB := Diagonalization.signCounts_scale_neg hB (by decide : (-1 : Rational) < 0)
    (Diagonalization.build B hB) sb
  have hScaleA := Diagonalization.signCounts_scale_neg hA (by decide : (-1 : Rational) < 0)
    (Diagonalization.build A hA) la
  rw [congrArg SignCounts.positive hScaleB, congrArg SignCounts.positive hScaleA] at hPos
  exact hPos

/-- Negative inertia drops by at most the codimension `n - m` under an isometric pullback,
at EVERY rational threshold `t` (singular or regular). -/
theorem negInertiaAt_le_pullback_add_codim {n m : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    {V : Rectangular Canonical n m} (hIso : IsIsometry V) (t : Rational) :
    negInertiaAt H h t ≤ negInertiaAt (pullback H V) (pullback_hermitian h V) t + (n - m) := by
  have hm : m ≤ n := le_of_isIsometry hIso
  obtain ⟨s, hst, hSame⟩ := exists_left_same_negInertiaAt H h t
  have hPos := posInertiaAt_pullback_le h hIso s
  have hTotH := inertiaAt_total H h s
  have hTotP := inertiaAt_total (pullback H V) (pullback_hermitian h V) s
  have hStrict := negInertiaAt_add_zero_le (pullback H V) (pullback_hermitian h V) hst
  omega0

/-! ## 2. Cauchy interlacing and unitary invariance -/

/-- **Cauchy interlacing theorem (general isometric compression `V* H V`):**
for any isometry `V : K^{n × m}` (`V* V = I_m`) and every `k : Fin m`,
`λ_k(H) ≤ λ_k(V* H V) ≤ λ_{k + (n - m)}(H)`. -/
theorem cauchy_interlacing {n m : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    {V : Rectangular Canonical n m} (hIso : IsIsometry V) (k : Fin m) :
    CutLe (eigenvalueCuts H h ⟨k.val, Nat.lt_of_lt_of_le k.isLt (le_of_isIsometry hIso)⟩)
      (eigenvalueCuts (pullback H V) (pullback_hermitian h V) k) ∧
    CutLe (eigenvalueCuts (pullback H V) (pullback_hermitian h V) k)
      (eigenvalueCuts H h ⟨k.val + (n - m), by have := k.isLt; have := le_of_isIsometry hIso; omega0⟩) := by
  constructor
  · apply eigenvalueCuts_le_of_negInertia_imp h (pullback_hermitian h V)
    intro t hLt
    exact Nat.lt_of_lt_of_le hLt (negInertiaAt_pullback_le h hIso t)
  · apply eigenvalueCuts_le_of_negInertia_imp (pullback_hermitian h V) h
    intro t hLt
    have hBound := negInertiaAt_le_pullback_add_codim h hIso t
    dsimp only at hLt
    omega0

/-- Unitary congruence `U* H U` (`U* U = I_n`) preserves every ordered eigenvalue cut. -/
theorem eigenvalueCuts_unitary_congruence {n : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    {U : SquareMatrix Canonical n} (hUnit : IsIsometry U) (k : Fin n) :
    SameCut (eigenvalueCuts (pullback H U) (pullback_hermitian h U) k) (eigenvalueCuts H h k) := by
  have hInt := cauchy_interlacing h hUnit k
  have h1 : CutLe (eigenvalueCuts H h k) (eigenvalueCuts (pullback H U) (pullback_hermitian h U) k) := hInt.1
  have hIdx : (⟨k.val + (n - n), by have := k.isLt; omega0⟩ : Fin n) = k := by
    apply Fin.ext; change k.val + (n - n) = k.val; omega0
  have h2 : CutLe (eigenvalueCuts (pullback H U) (pullback_hermitian h U) k) (eigenvalueCuts H h k) := by
    have hR := hInt.2
    rw [hIdx] at hR
    exact hR
  exact cutLe_antisymm h2 h1

/-! ## 3. Leading principal submatrix specialization -/

/-- Zero-extension `T = (reindex (Fin.castLE bound))*` is an isometry `K^{n × m}`. -/
private theorem leadingPrincipal_isometry {n m : Nat} (bound : m ≤ n) :
    IsIsometry (Rectangular.adjoint (Rectangular.reindex (K := Canonical) (Fin.castLE bound))) := by
  unfold IsIsometry
  rw [Rectangular.adjoint_adjoint]
  apply SquareMatrix.matrix_ext
  intro i j
  rw [Rectangular.mul_at, scaleIdentity_apply]
  calc
    sumFin (fun k => Rectangular.reindex (K := Canonical) (Fin.castLE bound) i k *
        Rectangular.adjoint (Rectangular.reindex (K := Canonical) (Fin.castLE bound)) k j) =
        sumFin (fun k => if k = Fin.castLE bound i then
          if k = Fin.castLE bound j then (1 : Canonical) else 0 else 0) := by
      apply sumFin_congr
      intro k
      rw [Rectangular.reindex, Rectangular.adjoint_at, Rectangular.ofFn_apply, Rectangular.ofFn_apply]
      by_cases h1 : k = Fin.castLE bound i
      · rw [ite_eq_left h1, ite_eq_left h1, one_mul]
        by_cases h2 : k = Fin.castLE bound j
        · rw [ite_eq_left h2]; rfl
        · rw [ite_eq_right h2, Gaussian.Basic.conj_zero]
      · rw [ite_eq_right h1, ite_eq_right h1, zero_mul]
    _ = if Fin.castLE bound i = Fin.castLE bound j then (1 : Canonical) else 0 :=
      sumFin_ite_eq (Fin.castLE bound i) (fun k => if k = Fin.castLE bound j then (1 : Canonical) else 0)
    _ = if i = j then 1 else 0 := by
      by_cases eq : i = j
      · subst eq; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have neq : Fin.castLE bound i ≠ Fin.castLE bound j := fun h =>
          eq (Fin.ext (show i.val = j.val from congrArg (Fin.val (n := n)) h))
        rw [ite_eq_right neq, ite_eq_right eq]

/-- Leading principal submatrix equals the isometric pullback along zero-extension. -/
private theorem leadingPrincipal_eq_pullback {n m : Nat} (A : SquareMatrix Canonical n) (bound : m ≤ n) :
    leadingPrincipal A m bound =
      pullback A (Rectangular.adjoint (Rectangular.reindex (K := Canonical) (Fin.castLE bound))) := by
  let R := Rectangular.reindex (K := Canonical) (Fin.castLE bound)
  let T := Rectangular.adjoint R
  have act (i : Fin n) (j : Fin m) : Rectangular.mul A T i j = A i (Fin.castLE bound j) := by
    rw [Rectangular.mul_at]
    calc
      _ = sumFin (fun k => if k = Fin.castLE bound j then A i k else 0) := by
        apply sumFin_congr
        intro k
        dsimp only [T, R]
        rw [Rectangular.adjoint_at, Rectangular.reindex, Rectangular.ofFn_apply]
        by_cases eq : k = Fin.castLE bound j
        · rw [ite_eq_left eq, ite_eq_left eq, show Gaussian.Basic.conj (1 : Canonical) = 1 from rfl, mul_one]
        · rw [ite_eq_right eq, ite_eq_right eq, Gaussian.Basic.conj_zero, mul_zero]
      _ = _ := sumFin_ite_eq _ _
  change leadingPrincipal A m bound = pullback A (Rectangular.adjoint R)
  rw [pullback, Rectangular.adjoint_adjoint]
  apply SquareMatrix.matrix_ext
  intro i j
  rw [leadingPrincipal, SquareMatrix.matrixOfFn_apply, Rectangular.mul_at]
  symm
  calc
    _ = sumFin (fun k => if k = Fin.castLE bound i then A k (Fin.castLE bound j) else 0) := by
      apply sumFin_congr
      intro k
      change R i k * Rectangular.mul A T k j = _
      rw [act]
      dsimp only [R, Rectangular.reindex]
      rw [Rectangular.ofFn_apply]
      by_cases eq : k = Fin.castLE bound i
      · rw [ite_eq_left eq, ite_eq_left eq, one_mul]
      · rw [ite_eq_right eq, ite_eq_right eq, zero_mul]
    _ = _ := sumFin_ite_eq _ _

/-- Taking a leading principal submatrix commutes with rational scalar shifts:
`leadingPrincipal (shiftHermitian A t) m hm = shiftHermitian (leadingPrincipal A m hm) t`. -/
theorem leadingPrincipal_shiftHermitian {n m : Nat} (A : SquareMatrix Canonical n)
    (hm : m ≤ n) (t : Rational) :
    leadingPrincipal (shiftHermitian A t) m hm = shiftHermitian (leadingPrincipal A m hm) t := by
  rw [leadingPrincipal_eq_pullback, leadingPrincipal_eq_pullback]
  exact pullback_shiftHermitian_of_isometry A (leadingPrincipal_isometry hm) t

/-- **Cauchy interlacing for leading principal submatrices:**
for any `m ≤ n` and `k : Fin m`, `λ_k(H) ≤ λ_k(H_m) ≤ λ_{k + (n - m)}(H)`. -/
theorem cauchy_interlacing_leadingPrincipal {n m : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    (hm : m ≤ n) (k : Fin m) :
    CutLe (eigenvalueCuts H h ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩)
      (eigenvalueCuts (leadingPrincipal H m hm) (leadingPrincipal_hermitian h hm) k) ∧
    CutLe (eigenvalueCuts (leadingPrincipal H m hm) (leadingPrincipal_hermitian h hm) k)
      (eigenvalueCuts H h ⟨k.val + (n - m), by have := k.isLt; omega0⟩) := by
  let T := Rectangular.adjoint (Rectangular.reindex (K := Canonical) (Fin.castLE hm))
  have hInt := cauchy_interlacing h (leadingPrincipal_isometry hm) k
  have hSame := eigenvalueCuts_congr (pullback_hermitian h T) (leadingPrincipal_hermitian h hm)
    (leadingPrincipal_eq_pullback H hm).symm k
  exact ⟨cutLe_trans hInt.1 (.inr hSame), cutLe_trans (.inr (sameCut_symm hSame)) hInt.2⟩

/-- One-step Cauchy interlacing for the `(n - 1) × (n - 1)` leading principal minor:
`λ_k(H) ≤ λ_k(H_{n-1}) ≤ λ_{k+1}(H)` for every `k : Fin (n - 1)`. -/
theorem cauchy_interlacing_one_step {n : Nat} {H : SquareMatrix Canonical n} (h : IsHermitian H)
    (k : Fin (n - 1)) :
    CutLe (eigenvalueCuts H h ⟨k.val, by have := k.isLt; omega0⟩)
      (eigenvalueCuts (leadingPrincipal H (n - 1) (Nat.sub_le n 1))
        (leadingPrincipal_hermitian h (Nat.sub_le n 1)) k) ∧
    CutLe (eigenvalueCuts (leadingPrincipal H (n - 1) (Nat.sub_le n 1))
        (leadingPrincipal_hermitian h (Nat.sub_le n 1)) k)
      (eigenvalueCuts H h ⟨k.val + 1, by have := k.isLt; omega0⟩) := by
  have hInt := cauchy_interlacing_leadingPrincipal h (Nat.sub_le n 1) k
  have hIdx : (⟨k.val + (n - (n - 1)), by have := k.isLt; omega0⟩ : Fin n) =
      ⟨k.val + 1, by have := k.isLt; omega0⟩ := by
    apply Fin.ext; change k.val + (n - (n - 1)) = k.val + 1; have := k.isLt; omega0
  exact ⟨hInt.1, by simpa only [hIdx] using hInt.2⟩

end Purelib.LinearAlgebra.SpectralFlow.Branches

end
