module

public import Purelib.Data.Relation.Loop
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Continuation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Collision-free Hermitian loop monodromy and non-Hermitian contrast

Constructs `Purelib.Data.Relation.Loop.CollisionFreeLoop` for closed
collision-free Hermitian continuation chains and proves that the induced
`Permutation` on ordered real eigenvalues is always the identity. Contrasts
this with a genuine 2×2 non-Hermitian loop around a branch point whose
`CollisionFreeLoop.permutation` is the nontrivial transposition `(0 1)`.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Relation
open Purelib.Data.Relation.Loop
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix
open Purelib.LinearAlgebra.Matrix.Multiplication
open Purelib.LinearAlgebra.Matrix.Hermitian

/-! ## 1. Order-preserving finite bijections are the identity -/

/-- Any strictly order-preserving function `f : Fin m → Fin m` satisfies `i.val ≤ (f i).val`. -/
private theorem le_of_strictMono_fin {m : Nat} (f : Fin m → Fin m)
    (hMono : ∀ i j : Fin m, i.val < j.val → (f i).val < (f j).val) :
    ∀ i : Fin m, i.val ≤ (f i).val := by
  intro i
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k' ih =>
      have hk' : k' < m := Nat.lt_of_succ_lt hk
      have hPrev : k' ≤ (f ⟨k', hk'⟩).val := ih hk'
      have hStep := hMono ⟨k', hk'⟩ ⟨k' + 1, hk⟩ (Nat.lt_succ_self k')
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hPrev hStep)

/-- Any strictly order-preserving finite `Permutation m` is the identity permutation. -/
theorem orderPreserving_permutation_eq_id {m : Nat} (perm : Bijection.Basic.Permutation m)
    (hMono : ∀ i j : Fin m, i.val < j.val → (perm.forward i).val < (perm.forward j).val) :
    ∀ i : Fin m, perm.forward i = i := by
  have hBackMono : ∀ i j : Fin m, i.val < j.val → (perm.backward i).val < (perm.backward j).val := by
    intro i j hLt
    by_cases hCmp : (perm.backward i).val < (perm.backward j).val
    · exact hCmp
    · exfalso
      have hGe : (perm.backward j).val ≤ (perm.backward i).val := Nat.le_of_not_lt hCmp
      by_cases hEq : (perm.backward j).val = (perm.backward i).val
      · have hFin : perm.backward j = perm.backward i := Fin.ext hEq
        have hFwd := congrArg perm.forward hFin
        rw [perm.rightInverse, perm.rightInverse] at hFwd
        have hVal := congrArg Fin.val hFwd
        omega0
      · have hGt : (perm.backward j).val < (perm.backward i).val := by omega0
        have hStep := hMono (perm.backward j) (perm.backward i) hGt
        rw [perm.rightInverse, perm.rightInverse] at hStep
        omega0
  have hFwdLe := le_of_strictMono_fin perm.forward hMono
  have hBackLe := le_of_strictMono_fin perm.backward hBackMono
  intro i
  have h1 : i.val ≤ (perm.forward i).val := hFwdLe i
  have h2 : (perm.forward i).val ≤ i.val := by
    have h := hBackLe (perm.forward i)
    rw [perm.leftInverse] at h
    exact h
  exact Fin.ext (Nat.le_antisymm h2 h1)

/-- Any `CollisionFreeLoop` whose forward map is strictly order-preserving induces the identity permutation. -/
theorem orderedCollisionFreeLoop_eq_id
    {Output : Type u} {Separated : Output → Output → Type v} {Witness : Output → Type w}
    {fibre : Fibre Output Separated Witness} {Continues : Output → Output → Prop}
    {ref : Refinement fibre fibre Continues} (loop : CollisionFreeLoop ref)
    (hMono : ∀ i j : Fin fibre.count, i.val < j.val → (loop.forward i).val < (loop.forward j).val) :
    ∀ i : Fin fibre.count, loop.permutation.forward i = i :=
  orderPreserving_permutation_eq_id loop.permutation hMono

/-! ## 2. Closed collision-free Hermitian loops -/

/-- Every `ContinuationChain` preserves cluster multiplicities at matching indices. -/
theorem continuationChain_mult_eq {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    {pA : SpectralPartition A hA} {pB : SpectralPartition B hB}
    (chain : ContinuationChain hA hB pA pB) (i : Fin pB.windows.length) :
    (pB.windows[i.val]).candidate.multiplicity =
      (pA.windows[i.val]'(chain.length_eq.symm.subst
        (motive := fun m => i.val < m) i.isLt)).candidate.multiplicity := by
  let iA : Fin pA.toPathFibre.count :=
    ⟨i.val, chain.length_eq.symm.subst (motive := fun m => i.val < m) i.isLt⟩
  have hMem : i ∈ chain.toRefinement.continues iA := by
    rw [chain.toRefinement_continues iA]
    have hEq : (⟨iA.val, chain.length_eq ▸ iA.isLt⟩ : Fin pB.toPathFibre.count) = i := Fin.ext rfl
    rw [hEq]
    exact List.Mem.head _
  exact (chain.toRefinement.persists iA i hMem).symm

/-- Closed-loop `Relation.Refinement` obtained by closing any `ContinuationChain` back to its
starting fibre (length and multiplicity preservation are derived automatically from `chain`). -/
@[expose] def closedHermitianRefinement {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    {pA : SpectralPartition A hA} {pB : SpectralPartition B hB}
    (chain : ContinuationChain hA hB pA pB) :
    Refinement pA.toPathFibre pA.toPathFibre SameMultiplicity :=
  Refinement.compose chain.toRefinement
    (regridAtSharedPoint pB pA chain.length_eq.symm (continuationChain_mult_eq chain))
    SameMultiplicity.trans

/-- Construct the `Relation.Loop.CollisionFreeLoop` certificate for any closed collision-free
Hermitian continuation chain. -/
@[expose] def hermitianClosedLoop {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    {pA : SpectralPartition A hA} {pB : SpectralPartition B hB}
    (chain : ContinuationChain hA hB pA pB) :
    CollisionFreeLoop (closedHermitianRefinement chain) where
  forward i := i
  backward i := i
  leftInverse _ := rfl
  rightInverse _ := rfl
  continues_eq i := by
    change ((chain.toRefinement.continues i).flatMap
      (regridAtSharedPoint pB pA chain.length_eq.symm (continuationChain_mult_eq chain)).continues) = [i]
    rw [chain.toRefinement_continues i]
    change [⟨i.val, i.isLt⟩] ++ [] = [i]
    rfl

/-- Trivial monodromy theorem for closed collision-free Hermitian loops: real eigenvalues cannot
braid without colliding, so the induced `CollisionFreeLoop.permutation` is the identity. -/
theorem hermitianClosedLoop_permutation_eq_id {n : Nat} {A B : SquareMatrix Canonical n}
    {hA : IsHermitian A} {hB : IsHermitian B}
    {pA : SpectralPartition A hA} {pB : SpectralPartition B hB}
    (chain : ContinuationChain hA hB pA pB)
    (label : Fin pA.toPathFibre.count) :
    (hermitianClosedLoop chain).permutation.forward label = label := rfl

/-! ## 3. Non-Hermitian contrast: nontrivial transposition monodromy on a 2×2 complex loop -/

/-- Non-Hermitian 2×2 companion matrix `[[0, 1], [z, 0]]` whose eigenvalues are `±√z`. -/
@[expose] def companion2 (z : Canonical) : SquareMatrix Canonical 2 :=
  matrixOfFn fun r c =>
    if r.val = 0 then (if c.val = 1 then 1 else 0)
    else (if c.val = 0 then z else 0)

/-- Exact eigenvector `[1, λ]` for `companion2 z` whenever `λ * λ = z`. -/
theorem companion2_eigenpair (z lam : Canonical) (hRoot : lam * lam = z) :
    let v : Data.Vector Canonical 2 := Vector.Basic.vectorOfFn fun i => if i.val = 0 then 1 else lam
    matrixVector (companion2 z) v = Vector.Basic.vectorOfFn fun i => lam * v i := by
  apply Vector.Basic.vector_ext
  intro i
  rw [matrixVector_apply, Vector.Basic.vectorOfFn_apply]
  rw [sumFin_succ, sumFin_succ]
  have hZ0 : sumFin (fun j : Fin 0 =>
      companion2 z i j.succ.succ *
        (Vector.Basic.vectorOfFn fun k : Fin 2 => if k.val = 0 then 1 else lam) j.succ.succ) = 0 := rfl
  rw [hZ0, add_zero]
  unfold companion2
  rw [matrixOfFn_apply, matrixOfFn_apply, Vector.Basic.vectorOfFn_apply,
    Vector.Basic.vectorOfFn_apply, Vector.Basic.vectorOfFn_apply]
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero =>
      change (if (0 : Nat) = 0 then (if (0 : Nat) = 1 then (1 : Canonical) else 0) else _) *
          (if (0 : Nat) = 0 then 1 else lam) +
        (if (0 : Nat) = 0 then (if (1 : Nat) = 1 then (1 : Canonical) else 0) else _) *
          (if (1 : Nat) = 0 then 1 else lam) =
        lam * (if (0 : Nat) = 0 then 1 else lam)
      rw [ite_eq_left rfl, ite_eq_right (by decide : (0 : Nat) ≠ 1),
        ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide : (1 : Nat) ≠ 0),
        ite_eq_left rfl]
      ring1
  | succ k =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hiv))
      subst hk0
      change (if (1 : Nat) = 0 then _ else if (0 : Nat) = 0 then z else 0) *
          (if (0 : Nat) = 0 then 1 else lam) +
        (if (1 : Nat) = 0 then _ else if (1 : Nat) = 0 then z else 0) *
          (if (1 : Nat) = 0 then 1 else lam) =
        lam * (if (1 : Nat) = 0 then 1 else lam)
      rw [ite_eq_right (by decide : (1 : Nat) ≠ 0), ite_eq_left rfl,
        ite_eq_right (by decide : (1 : Nat) ≠ 0), ite_eq_left rfl,
        ite_eq_right (by decide : (1 : Nat) ≠ 0), ite_eq_right (by decide : (1 : Nat) ≠ 0)]
      rw [← hRoot]
      ring1

set_option genInjectivity false in
/-- Complex eigenvalue witness for `companion2 z`: `λ` satisfies `λ * λ = z` and `λ ≠ 0`. -/
structure Companion2Witness (z lam : Canonical) : Type where
  /-- Exact characteristic root equation `λ² = z`. -/
  root_eq : lam * lam = z
  /-- Nonvanishing eigenvalue (away from the branch point `z = 0`). -/
  nonzero : lam ≠ 0

constructive_injectivity Companion2Witness

set_option genInjectivity false in
/-- Complex separation witness: two Gaussian eigenvalues have squared distance `≥ 4`. -/
structure ComplexSeparated (a b : Canonical) : Type where
  /-- Distinctness certificate `4 ≤ normSq (a - b)`. -/
  gap_ge : (4 : Rational) ≤ Gaussian.Norm.Basic.normSq (a - b)

constructive_injectivity ComplexSeparated

/-- Build the 2-element complex eigenvalue `Relation.Fibre` of `companion2 (r * r)` at `±r`
whenever `4 ≤ normSq (2 * r)` and `r ≠ 0`. -/
@[expose] def companion2Fibre (r : Canonical) (hNz : r ≠ 0)
    (hSep : (4 : Rational) ≤ Gaussian.Norm.Basic.normSq (r - -r)) :
    Fibre Canonical ComplexSeparated (Companion2Witness (r * r)) :=
  Fibre.ofPairwiseSeparated 2
    (fun i => if i.val = 0 then r else -r)
    (fun i => by
      by_cases h0 : i.val = 0
      · rw [ite_eq_left h0]; exact ⟨rfl, hNz⟩
      · rw [ite_eq_right h0]
        exact ⟨by ring1, fun hNeg => hNz (by
          have h := congrArg Neg.neg hNeg
          have h1 : -(-r) = r := by ring1
          have h2 : -(0 : Canonical) = 0 := by ring1
          rw [h1, h2] at h; exact h)⟩)
    (fun l rIdx hNe => by
      rcases l with ⟨lv, hlv⟩
      rcases rIdx with ⟨rv, hrv⟩
      cases lv with
      | zero =>
          cases rv with
          | zero => exact (hNe (Fin.ext rfl)).elim
          | succ k =>
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hrv))
              subst hk0
              exact ⟨hSep⟩
      | succ k =>
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hlv))
          subst hk0
          cases rv with
          | zero =>
              have hSym : Gaussian.Norm.Basic.normSq (-r - r) = Gaussian.Norm.Basic.normSq (r - -r) := by
                have hEq : -r - r = -(r - -r) := by ring1
                rw [hEq, Gaussian.Norm.Basic.normSq_neg]
              exact ⟨hSym.symm ▸ hSep⟩
          | succ j =>
              have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hrv))
              subst hj0
              exact (hNe (Fin.ext rfl)).elim)

/-- Transitive punctured-plane continuation relation: both eigenvalues stay nonzero away from `0`. -/
@[expose] def PuncturedNonzero (a b : Canonical) : Prop :=
  a ≠ 0 ∧ b ≠ 0

/-- Transitivity of `PuncturedNonzero`. -/
theorem PuncturedNonzero.trans {a b c : Canonical}
    (h1 : PuncturedNonzero a b) (h2 : PuncturedNonzero b c) : PuncturedNonzero a c :=
  ⟨h1.1, h2.2⟩

/-- Vertex 0 (`z = 1`, roots `±1`) of the closed branch-point loop. -/
@[expose] def loopFibre0 : Fibre Canonical ComplexSeparated (Companion2Witness ((1 : Canonical) * 1)) :=
  companion2Fibre 1 (by decide +kernel) (by decide +kernel)

/-- Vertex 1 (`z = 2i`, roots `±(1 + i)`) of the closed branch-point loop. -/
@[expose] def loopFibre1 : Fibre Canonical ComplexSeparated
    (Companion2Witness ((⟨1, 1⟩ : Canonical) * ⟨1, 1⟩)) :=
  companion2Fibre ⟨1, 1⟩ (by decide +kernel) (by decide +kernel)

/-- Vertex 2 (`z = -1`, roots `±i`) of the closed branch-point loop. -/
@[expose] def loopFibre2 : Fibre Canonical ComplexSeparated
    (Companion2Witness ((⟨0, 1⟩ : Canonical) * ⟨0, 1⟩)) :=
  companion2Fibre ⟨0, 1⟩ (by decide +kernel) (by decide +kernel)

/-- Vertex 3 (`z = -2i`, roots `±(-1 + i)`) of the closed branch-point loop. -/
@[expose] def loopFibre3 : Fibre Canonical ComplexSeparated
    (Companion2Witness ((⟨-1, 1⟩ : Canonical) * ⟨-1, 1⟩)) :=
  companion2Fibre ⟨-1, 1⟩ (by decide +kernel) (by decide +kernel)

/-- Quarter-turn continuation step `0 → 1` (`1 ↦ 1 + i`, `-1 ↦ -1 - i`, step squared distance `1`). -/
@[expose] def loopStep01 : Refinement loopFibre0 loopFibre1 PuncturedNonzero :=
  Refinement.ofLabelEquivalence id id (fun _ => rfl)
    (fun i => ⟨(loopFibre0.certified i).nonzero, (loopFibre1.certified i).nonzero⟩)

/-- Quarter-turn continuation step `1 → 2` (`1 + i ↦ i`, `-1 - i ↦ -i`, step squared distance `1`). -/
@[expose] def loopStep12 : Refinement loopFibre1 loopFibre2 PuncturedNonzero :=
  Refinement.ofLabelEquivalence id id (fun _ => rfl)
    (fun i => ⟨(loopFibre1.certified i).nonzero, (loopFibre2.certified i).nonzero⟩)

/-- Quarter-turn continuation step `2 → 3` (`i ↦ -1 + i`, `-i ↦ 1 - i`, step squared distance `1`). -/
@[expose] def loopStep23 : Refinement loopFibre2 loopFibre3 PuncturedNonzero :=
  Refinement.ofLabelEquivalence id id (fun _ => rfl)
    (fun i => ⟨(loopFibre2.certified i).nonzero, (loopFibre3.certified i).nonzero⟩)

/-- Label transposition `(0 1)` on `Fin 2`. -/
@[expose] def swapFin2 (i : Fin 2) : Fin 2 :=
  if i.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- `swapFin2` is an involution. -/
theorem swapFin2_involutive (i : Fin 2) : swapFin2 (swapFin2 i) = i := by
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero => rfl
  | succ k =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hiv))
      subst hk0
      rfl

/-- Quarter-turn closing step `3 → 0` (`-1 + i ↦ -1`, `1 - i ↦ 1`, step squared distance `1`). -/
@[expose] def loopStep30 : Refinement loopFibre3 loopFibre0 PuncturedNonzero :=
  Refinement.ofLabelEquivalence swapFin2 swapFin2 swapFin2_involutive
    (fun i => ⟨(loopFibre3.certified i).nonzero, (loopFibre0.certified (swapFin2 i)).nonzero⟩)

/-- Every quarter-turn step tracks the unique nearest neighbor (squared distance `1` vs `5` for the other sheet). -/
theorem loopSteps_nearest_neighbor :
    Gaussian.Norm.Basic.normSq (loopFibre1.candidate ⟨0, by decide⟩ - loopFibre0.candidate ⟨0, by decide⟩) = 1 ∧
    Gaussian.Norm.Basic.normSq (loopFibre2.candidate ⟨0, by decide⟩ - loopFibre1.candidate ⟨0, by decide⟩) = 1 ∧
    Gaussian.Norm.Basic.normSq (loopFibre3.candidate ⟨0, by decide⟩ - loopFibre2.candidate ⟨0, by decide⟩) = 1 ∧
    Gaussian.Norm.Basic.normSq (loopFibre0.candidate ⟨1, by decide⟩ - loopFibre3.candidate ⟨0, by decide⟩) = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Composed 4-step closed loop `Relation.Refinement` around the branch point `z = 0`. -/
@[expose] def complexSquareRootLoopRefinement :
    Refinement loopFibre0 loopFibre0 PuncturedNonzero :=
  Refinement.compose
    (Refinement.compose (Refinement.compose loopStep01 loopStep12 PuncturedNonzero.trans)
      loopStep23 PuncturedNonzero.trans)
    loopStep30 PuncturedNonzero.trans

/-- Certified `Relation.Loop.CollisionFreeLoop` on the closed non-Hermitian branch-point loop. -/
@[expose] def complexSquareRootLoop : CollisionFreeLoop complexSquareRootLoopRefinement where
  forward := swapFin2
  backward := swapFin2
  leftInverse := swapFin2_involutive
  rightInverse := swapFin2_involutive
  continues_eq i := by
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero => rfl
    | succ k =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hiv))
        subst hk0
        rfl

/-- The induced monodromy permutation on the closed non-Hermitian loop swaps the two eigenvalues
(a genuine nontrivial `Permutation 2`, contrasting with `hermitianClosedLoop_permutation_eq_id`). -/
theorem complexSquareRootLoop_swaps :
    complexSquareRootLoop.permutation.forward ⟨0, by decide⟩ = ⟨1, by decide⟩ ∧
      complexSquareRootLoop.permutation.forward ⟨1, by decide⟩ = ⟨0, by decide⟩ :=
  ⟨rfl, rfl⟩

end Purelib.LinearAlgebra.SpectralFlow.Branches
