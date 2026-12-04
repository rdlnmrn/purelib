module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Polynomial.Multivariate.Monomial
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Multivariate.Sparse.Coefficients
public import Purelib.Polynomial.Multivariate.Sparse.Ring
public import Purelib.Polynomial.Multivariate.Sparse.WeightedSum
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Commutative-ring determinants, adjugates, and Cayley–Hamilton

Constructs finite Laplace determinants, cofactors, the adjugate identity
`adj A * A = det A • I`, and the finite Cayley–Hamilton theorem for `N × N`
matrices over any commutative ring `R` using univariate canonical sparse
polynomials `Sparse R 1`. Also extracts the lowest nonzero term `X^m (e_m + X phi(X))`
from any monic characteristic polynomial without field division or quotients.
-/

public section

namespace Purelib.Algebra.Radical.CharPoly

open Purelib.Polynomial.Multivariate

/-- Finite sum of a `Fin N`-indexed family in any additive monoid with zero. -/
@[expose] def finSum {S : Type*} [Add S] [Zero S] : {N : Nat} → (Fin N → S) → S
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i => f i.succ)

section FinSumLemmas

variable {S : Type*} [CommRing S]

/-- Pointwise equal functions have equal finite sums. -/
theorem finSum_congr : {N : Nat} → {f g : Fin N → S} →
    (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h =>
      congrArg₂ (· + ·) (h 0) (finSum_congr fun i => h i.succ)

/-- The finite sum of zeros is zero. -/
theorem finSum_zero : (N : Nat) → finSum (fun _ : Fin N => (0 : S)) = 0
  | 0 => rfl
  | N + 1 => by
      change (0 : S) + finSum (fun _ : Fin N => (0 : S)) = 0
      rw [finSum_zero N, add_zero]

/-- Finite sums distribute over pointwise addition. -/
theorem finSum_add : {N : Nat} → (f g : Fin N → S) →
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => (add_zero (0 : S)).symm
  | _ + 1, f, g => by
      change (f 0 + g 0) + finSum (fun i => f i.succ + g i.succ) =
        (f 0 + finSum (fun i => f i.succ)) + (g 0 + finSum (fun i => g i.succ))
      rw [finSum_add (fun i => f i.succ) (fun i => g i.succ)]
      ring0

/-- Finite sums commute with negation. -/
theorem finSum_neg : {N : Nat} → (f : Fin N → S) →
    finSum (fun i => -f i) = -finSum f
  | 0, _ => neg_zero.symm
  | _ + 1, f => by
      change -f 0 + finSum (fun i => -f i.succ) = -(f 0 + finSum (fun i => f i.succ))
      rw [finSum_neg (fun i => f i.succ)]
      ring0

/-- Finite sums commute with left scalar multiplication. -/
theorem finSum_mul_left (c : S) : {N : Nat} → (f : Fin N → S) →
    finSum (fun i => c * f i) = c * finSum f
  | 0, _ => (mul_zero c).symm
  | _ + 1, f => by
      change c * f 0 + finSum (fun i => c * f i.succ) = c * (f 0 + finSum (fun i => f i.succ))
      rw [finSum_mul_left c (fun i => f i.succ)]
      ring0

/-- Finite sums commute with right scalar multiplication. -/
theorem finSum_mul_right (c : S) : {N : Nat} → (f : Fin N → S) →
    finSum (fun i => f i * c) = finSum f * c
  | 0, _ => (zero_mul c).symm
  | _ + 1, f => by
      change f 0 * c + finSum (fun i => f i.succ * c) = (f 0 + finSum (fun i => f i.succ)) * c
      rw [finSum_mul_right c (fun i => f i.succ)]
      ring0

/-- Swap two nested finite sums. -/
theorem finSum_swap : {M N : Nat} → (f : Fin M → Fin N → S) →
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j))
  | 0, N, _ => (finSum_zero N).symm
  | M + 1, N, f => by
      change finSum (fun j => f 0 j) + finSum (fun i : Fin M => finSum (fun j => f i.succ j)) =
        finSum (fun j => f 0 j + finSum (fun i : Fin M => f i.succ j))
      rw [finSum_swap (fun i j => f i.succ j), ← finSum_add]

/-- A Kronecker-delta finite sum picks out the single selected value. -/
theorem finSum_single : {N : Nat} → (k : Fin N) → (v : S) →
    finSum (fun i : Fin N => if i = k then v else 0) = v
  | 0, k, _ => Fin.elim0 k
  | N + 1, k, v => by
      refine Fin.cases ?_ ?_ k
      · change (if (0 : Fin (N + 1)) = 0 then v else 0) +
            finSum (fun i : Fin N => if i.succ = 0 then v else 0) = v
        rw [ite_eq_left rfl]
        have zeroRest : finSum (fun i : Fin N => if i.succ = (0 : Fin (N + 1)) then v else 0) = 0 := by
          rw [finSum_congr (fun i => ite_eq_right (Fin.succ_ne_zero i)), finSum_zero]
        rw [zeroRest, add_zero]
      · intro k'
        change (if (0 : Fin (N + 1)) = k'.succ then v else 0) +
            finSum (fun i : Fin N => if i.succ = k'.succ then v else 0) = v
        rw [ite_eq_right (Fin.succ_ne_zero k').symm, zero_add]
        have eqRest : finSum (fun i : Fin N => if i.succ = k'.succ then v else 0) =
            finSum (fun i : Fin N => if i = k' then v else 0) := by
          apply finSum_congr
          intro i
          by_cases h : i = k'
          · rw [ite_eq_left (congrArg Fin.succ h), ite_eq_left h]
          · rw [ite_eq_right (fun eq => h (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))), ite_eq_right h]
        rw [eqRest, finSum_single k' v]

/-- Split off the last element of a `Fin (N + 1)` finite sum. -/
theorem finSum_snoc : {N : Nat} → (f : Fin (N + 1) → S) →
    finSum f = finSum (fun i : Fin N => f i.castSucc) + f ⟨N, Nat.lt_succ_self N⟩
  | 0, f => by
      change f 0 + 0 = 0 + f 0
      exact (add_zero (f 0)).trans (zero_add (f 0)).symm
  | N + 1, f => by
      change f 0 + finSum (fun i : Fin (N + 1) => f i.succ) =
        (f 0 + finSum (fun i : Fin N => f i.succ.castSucc)) + f ⟨N + 1, Nat.lt_succ_self (N + 1)⟩
      rw [finSum_snoc (fun i : Fin (N + 1) => f i.succ)]
      have hLast : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).succ = ⟨N + 1, Nat.lt_succ_self (N + 1)⟩ := rfl
      have hMid : finSum (fun i : Fin N => f i.castSucc.succ) =
          finSum (fun i : Fin N => f i.succ.castSucc) :=
        finSum_congr fun i => congrArg f (Fin.ext rfl)
      rw [hLast, hMid]
      ring0

end FinSumLemmas

/-- Alternating sign `(-1)^k` in any ring with `1` and negation. -/
@[expose] def altSign {S : Type*} [One S] [Neg S] (k : Nat) : S :=
  if k % 2 = 0 then 1 else -1

section AltSignLemmas

variable {S : Type*} [CommRing S]

/-- `altSign 0 = 1`. -/
theorem altSign_zero : (altSign 0 : S) = 1 := rfl

/-- `altSign (k + 1) = - altSign k`. -/
theorem altSign_succ (k : Nat) : (altSign (k + 1) : S) = -altSign k := by
  unfold altSign
  by_cases h : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega0
    rw [ite_eq_right h1, ite_eq_left h]
  · have h1 : (k + 1) % 2 = 0 := by omega0
    rw [ite_eq_left h1, ite_eq_right h, neg_neg]

/-- `altSign (a + b) = altSign a * altSign b`. -/
theorem altSign_add (a b : Nat) : (altSign (a + b) : S) = altSign a * altSign b := by
  induction b with
  | zero => rw [Nat.add_zero, altSign_zero, mul_one]
  | succ b ih =>
      rw [← Nat.add_assoc, altSign_succ, altSign_succ, ih]
      ring0

/-- `altSign k * altSign k = 1`. -/
theorem altSign_mul_self (k : Nat) : (altSign k : S) * altSign k = 1 := by
  unfold altSign
  by_cases h : k % 2 = 0
  · rw [ite_eq_left h, one_mul]
  · rw [ite_eq_right h]; ring0

end AltSignLemmas

/-- Order-preserving injection `Fin N → Fin (N + 1)` skipping index `k`. -/
@[expose] def skipIdx {N : Nat} (k : Fin (N + 1)) (i : Fin N) : Fin (N + 1) :=
  if h : i.val < k.val then ⟨i.val, Nat.lt_trans h k.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- `skipIdx` with `k = 0` is `Fin.succ`. -/
theorem skipIdx_zero {N : Nat} (i : Fin N) : skipIdx (0 : Fin (N + 1)) i = i.succ := by
  unfold skipIdx
  have h : ¬ i.val < (0 : Fin (N + 1)).val := Nat.not_lt_zero i.val
  rw [dite_eq_right h]
  rfl

/-- `skipIdx k i` never equals `k`. -/
theorem skipIdx_ne {N : Nat} (k : Fin (N + 1)) (i : Fin N) : skipIdx k i ≠ k := by
  unfold skipIdx
  by_cases h : i.val < k.val
  · rw [dite_eq_left h]
    intro eq
    have := congrArg Fin.val eq
    dsimp only at this
    omega0
  · rw [dite_eq_right h]
    intro eq
    have := congrArg Fin.val eq
    dsimp only at this
    omega0

/-- Commutation of double index skipping for `j.val < i.val`. -/
theorem skipIdx_comm_lt {N : Nat} (i : Fin (N + 2)) (j : Fin (N + 1)) (hj : j.val < i.val)
    (r : Fin N) :
    skipIdx i (skipIdx j r) =
      skipIdx ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (N + 1))⟩
        (skipIdx ⟨i.val - 1, by omega0⟩ r) := by
  apply Fin.ext
  unfold skipIdx
  by_cases h1 : r.val < j.val
  · have h1' : r.val < i.val - 1 := by omega0
    rw [dite_eq_left h1, dite_eq_left h1']
    have h2 : r.val < i.val := by omega0
    rw [dite_eq_left h2, dite_eq_left h1]
  · rw [dite_eq_right h1]
    by_cases h2 : r.val < i.val - 1
    · rw [dite_eq_left h2]
      have h3 : r.val + 1 < i.val := by omega0
      rw [dite_eq_left h3, dite_eq_right h1]
    · rw [dite_eq_right h2]
      have h3 : ¬ r.val + 1 < i.val := by omega0
      have h4 : ¬ r.val + 1 < j.val := by omega0
      rw [dite_eq_right h3, dite_eq_right h4]

/-- Square `N × N` matrix over `S`. -/
abbrev Mat (S : Type*) (N : Nat) := Fin N → Fin N → S

/-- `(N × N)` minor obtained by deleting row `r` and column `c` from an `(N+1) × (N+1)` matrix. -/
@[expose] def minor {S : Type*} {N : Nat} (A : Mat S (N + 1))
    (r c : Fin (N + 1)) : Mat S N :=
  fun i j => A (skipIdx r i) (skipIdx c j)

/-- First-column Laplace determinant over any commutative ring `S`. -/
@[expose] def det {S : Type*} [CommRing S] : {N : Nat} → Mat S N → S
  | 0, _ => 1
  | _ + 1, A =>
      finSum fun i => altSign i.val * A i 0 * det (minor A i 0)

section DetLemmas

variable {S : Type*} [CommRing S]

/-- Entrywise equal matrices have equal determinants. -/
theorem det_congr : {N : Nat} → {A B : Mat S N} →
    (∀ i j, A i j = B i j) → det A = det B
  | 0, _, _, _ => rfl
  | _ + 1, A, B, h => by
      unfold det
      apply finSum_congr
      intro i
      rw [h i 0, det_congr (A := minor A i 0) (B := minor B i 0) (fun r c => h _ _)]

/-- Replace column `col` of matrix `A` by vector `v`. -/
@[expose] def updateCol {N : Nat} (A : Mat S N) (col : Fin N) (v : Fin N → S) : Mat S N :=
  fun i j => if j = col then v i else A i j

omit [CommRing S] in
/-- Replacing column `col` with `A · col` leaves `A` pointwise unchanged. -/
theorem updateCol_self {N : Nat} (A : Mat S N) (col : Fin N) (i j : Fin N) :
    updateCol A col (fun r => A r col) i j = A i j := by
  unfold updateCol
  by_cases h : j = col
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

/-- Determinant is additive in any column `col`. -/
theorem det_updateCol_add : {N : Nat} → (A : Mat S N) → (col : Fin N) → (u v : Fin N → S) →
    det (updateCol A col (fun i => u i + v i)) =
      det (updateCol A col u) + det (updateCol A col v)
  | 0, _, col, _, _ => Fin.elim0 col
  | N + 1, A, col, u, v => by
      refine Fin.cases ?_ ?_ col
      · unfold det
        rw [← finSum_add]
        apply finSum_congr
        intro i
        have hCol : updateCol A 0 (fun r => u r + v r) i 0 = u i + v i := by
          unfold updateCol; rw [ite_eq_left rfl]
        have hColU : updateCol A 0 u i 0 = u i := by
          unfold updateCol; rw [ite_eq_left rfl]
        have hColV : updateCol A 0 v i 0 = v i := by
          unfold updateCol; rw [ite_eq_left rfl]
        have hmU : det (minor (updateCol A 0 (fun r => u r + v r)) i 0) =
            det (minor (updateCol A 0 u) i 0) := by
          apply det_congr; intro r c
          unfold minor updateCol
          rw [skipIdx_zero, ite_eq_right (Fin.succ_ne_zero c), ite_eq_right (Fin.succ_ne_zero c)]
        have hmV : det (minor (updateCol A 0 (fun r => u r + v r)) i 0) =
            det (minor (updateCol A 0 v) i 0) := by
          apply det_congr; intro r c
          unfold minor updateCol
          rw [skipIdx_zero, ite_eq_right (Fin.succ_ne_zero c), ite_eq_right (Fin.succ_ne_zero c)]
        rw [hCol, hColU, hColV, ← hmU, ← hmV]
        ring0
      · intro col'
        unfold det
        rw [← finSum_add]
        apply finSum_congr
        intro i
        have h0 : ∀ w, updateCol A col'.succ w i 0 = A i 0 := fun w => by
          unfold updateCol; rw [ite_eq_right (Fin.succ_ne_zero col').symm]
        have hm : ∀ w, det (minor (updateCol A col'.succ w) i 0) =
            det (updateCol (minor A i 0) col' (fun r => w (skipIdx i r))) := fun w => by
          apply det_congr; intro r c
          unfold minor updateCol
          rw [skipIdx_zero]
          by_cases h : c = col'
          · rw [ite_eq_left (congrArg Fin.succ h), ite_eq_left h]
          · rw [ite_eq_right (fun eq => h (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))), ite_eq_right h]
            dsimp only
            rw [skipIdx_zero]
        rw [h0, h0, h0, hm, hm, hm,
          det_updateCol_add (minor A i 0) col' (fun r => u (skipIdx i r)) (fun r => v (skipIdx i r))]
        ring0

/-- Helper pairing off strict-lower and weak-upper entries in a `(N+2) × (N+1)` double sum. -/
private theorem finSum_upper_eq_lower {N : Nat} (G : Fin (N + 2) → Fin (N + 1) → S) :
    finSum (fun i : Fin (N + 2) => finSum (fun j : Fin (N + 1) =>
      if h : i.val ≤ j.val then G j.succ ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ else 0)) =
    finSum (fun I : Fin (N + 2) => finSum (fun J : Fin (N + 1) =>
      if J.val < I.val then G I J else 0)) := by
  rw [finSum_snoc]
  have lastZero : finSum (fun j : Fin (N + 1) =>
      if h : (⟨N + 1, Nat.lt_succ_self (N + 1)⟩ : Fin (N + 2)).val ≤ j.val then
        G j.succ ⟨N + 1, Nat.lt_of_le_of_lt h j.isLt⟩ else 0) = 0 := by
    rw [finSum_congr (fun j => dite_eq_right (by change ¬ N + 1 ≤ j.val; have := j.isLt; omega0)),
      finSum_zero]
  rw [lastZero, add_zero, finSum_swap]
  have rhsSplit : finSum (fun I : Fin (N + 2) => finSum (fun J : Fin (N + 1) =>
      if J.val < I.val then G I J else 0)) =
      finSum (fun j : Fin (N + 1) => finSum (fun J : Fin (N + 1) =>
        if J.val < j.succ.val then G j.succ J else 0)) := by
    change finSum (fun J : Fin (N + 1) => if J.val < (0 : Fin (N + 2)).val then G 0 J else 0) + _ = _
    have headZero : finSum (fun J : Fin (N + 1) => if J.val < (0 : Fin (N + 2)).val then G 0 J else 0) = 0 := by
      rw [finSum_congr (fun J => ite_eq_right (by change ¬ J.val < 0; omega0)), finSum_zero]
    rw [headZero, zero_add]
  rw [rhsSplit]
  apply finSum_congr
  intro j
  apply finSum_congr
  intro i
  change (if h : i.val ≤ j.val then G j.succ ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ else 0) =
    if i.val < j.succ.val then G j.succ i else 0
  by_cases h : i.val ≤ j.val
  · have hLt : i.val < j.succ.val := Nat.lt_succ_of_le h
    rw [dite_eq_left h, ite_eq_left hLt]
  · have hNotLt : ¬ i.val < j.succ.val := by
      change ¬ i.val < j.val + 1; omega0
    rw [dite_eq_right h, ite_eq_right hNotLt]

/-- A matrix with two equal adjacent columns has determinant zero. -/
theorem det_zero_of_adj_cols_eq : {N : Nat} → (A : Mat S N) → (k : Nat) →
    (hk : k + 1 < N) →
    (∀ i, A i ⟨k, Nat.lt_of_succ_lt hk⟩ = A i ⟨k + 1, hk⟩) → det A = 0
  | 0, _, _, hk, _ => nomatch hk
  | 1, _, _, hk, _ => False.elim (by omega0)
  | N + 2, A, k, hk, hEq => by
      cases k with
      | succ k' =>
          unfold det
          have zeroTerms : ∀ i : Fin (N + 2),
              altSign i.val * A i 0 * det (minor A i 0) = 0 := by
            intro i
            have hk' : k' + 1 < N + 1 := by omega0
            have hMinor : ∀ r : Fin (N + 1),
                minor A i 0 r ⟨k', Nat.lt_of_succ_lt hk'⟩ = minor A i 0 r ⟨k' + 1, hk'⟩ := by
              intro r
              unfold minor
              rw [skipIdx_zero, skipIdx_zero]
              exact hEq (skipIdx i r)
            rw [det_zero_of_adj_cols_eq (minor A i 0) k' hk' hMinor, mul_zero]
          rw [finSum_congr zeroTerms, finSum_zero]
      | zero =>
          let F : Fin (N + 2) → Fin (N + 1) → S := fun i j =>
            altSign (i.val + j.val) * A i 0 * A (skipIdx i j) 1 * det (minor (minor A i 0) j 0)
          have expand : det A = finSum (fun i : Fin (N + 2) => finSum (fun j : Fin (N + 1) => F i j)) := by
            unfold det
            apply finSum_congr
            intro i
            unfold det
            rw [← finSum_mul_left]
            apply finSum_congr
            intro j
            dsimp only [F]
            have hEntry : minor A i 0 j 0 = A (skipIdx i j) 1 := by
              unfold minor; rw [skipIdx_zero]; rfl
            rw [hEntry, altSign_add]
            ring0
          rw [expand]
          have splitSum : finSum (fun i : Fin (N + 2) => finSum (fun j : Fin (N + 1) => F i j)) =
              finSum (fun i => finSum (fun j => if j.val < i.val then F i j else 0)) +
              finSum (fun i => finSum (fun j => if i.val ≤ j.val then F i j else 0)) := by
            rw [← finSum_add]
            apply finSum_congr; intro i
            rw [← finSum_add]
            apply finSum_congr; intro j
            by_cases h : j.val < i.val
            · have hn : ¬ i.val ≤ j.val := Nat.not_le_of_gt h
              rw [ite_eq_left h, ite_eq_right hn, add_zero]
            · have hl : i.val ≤ j.val := Nat.le_of_not_lt h
              rw [ite_eq_right h, ite_eq_left hl, zero_add]
          rw [splitSum]
          have partnerEq : ∀ (i : Fin (N + 2)) (j : Fin (N + 1)) (h : i.val ≤ j.val),
              F i j = -F j.succ ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ := by
            intro i j h
            dsimp only [F]
            have hSkip1 : skipIdx i j = j.succ := by
              apply Fin.ext; unfold skipIdx
              rw [dite_eq_right (Nat.not_lt_of_ge h)]; rfl
            have hSkip2 : skipIdx j.succ ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ = i := by
              apply Fin.ext; unfold skipIdx
              have hLt : i.val < j.succ.val := Nat.lt_succ_of_le h
              rw [dite_eq_left hLt]
            have hMin : det (minor (minor A i 0) j 0) =
                det (minor (minor A j.succ 0) ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ 0) := by
              apply det_congr; intro r c
              unfold minor
              have hRow := skipIdx_comm_lt j.succ ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩
                (Nat.lt_succ_of_le h) r
              have hRow' : skipIdx j.succ (skipIdx ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ r) =
                  skipIdx i (skipIdx j r) := by
                rw [hRow]
                have eq1 : (⟨i.val, Nat.lt_trans (Nat.lt_of_le_of_lt h j.isLt) (Nat.lt_succ_self (N + 1))⟩ :
                    Fin (N + 2)) = i := Fin.ext rfl
                have eq2 : (⟨j.succ.val - 1, by omega0⟩ : Fin (N + 1)) = j := Fin.ext rfl
                rw [eq1, eq2]
              rw [hRow']
            have hSign : (altSign (j.succ.val + i.val) : S) = -altSign (i.val + j.val) := by
              have sumEq : j.succ.val + i.val = (i.val + j.val) + 1 := by
                change (j.val + 1) + i.val = (i.val + j.val) + 1; omega0
              rw [sumEq, altSign_succ]
            have hA0 : A i 0 = A i 1 := hEq i
            have hA1 : A j.succ 0 = A j.succ 1 := hEq j.succ
            rw [hSkip1, hSkip2, hMin, hSign, hA0, ← hA1]
            ring0
          have upperRewrite :
              finSum (fun i : Fin (N + 2) => finSum (fun j : Fin (N + 1) => if i.val ≤ j.val then F i j else 0)) =
              finSum (fun I : Fin (N + 2) => finSum (fun J : Fin (N + 1) => if J.val < I.val then -F I J else 0)) := by
            rw [← finSum_upper_eq_lower (fun I J => -F I J)]
            apply finSum_congr; intro i
            apply finSum_congr; intro j
            by_cases h : i.val ≤ j.val
            · rw [ite_eq_left h, dite_eq_left h, partnerEq i j h]
            · rw [ite_eq_right h, dite_eq_right h]
          rw [upperRewrite, ← finSum_add]
          have cancelAll : ∀ I : Fin (N + 2),
              finSum (fun J : Fin (N + 1) => if J.val < I.val then F I J else 0) +
                finSum (fun J : Fin (N + 1) => if J.val < I.val then -F I J else 0) = 0 := by
            intro I
            rw [← finSum_add]
            have z : ∀ J : Fin (N + 1),
                (if J.val < I.val then F I J else 0) + (if J.val < I.val then -F I J else 0) = 0 := by
              intro J
              by_cases h : J.val < I.val
              · rw [ite_eq_left h, ite_eq_left h]; ring0
              · rw [ite_eq_right h, ite_eq_right h, add_zero]
            rw [finSum_congr z, finSum_zero]
          rw [finSum_congr cancelAll, finSum_zero]

/-- Swap adjacent columns `k` and `k + 1` of matrix `A`. -/
@[expose] def swapAdjCols {N : Nat} (A : Mat S N) (k : Nat) (hk : k + 1 < N) : Mat S N :=
  fun i j =>
    if j.val = k then A i ⟨k + 1, hk⟩
    else if j.val = k + 1 then A i ⟨k, Nat.lt_of_succ_lt hk⟩
    else A i j

/-- Swapping two adjacent columns negates the determinant. -/
theorem det_swapAdjCols {N : Nat} (A : Mat S N) (k : Nat) (hk : k + 1 < N) :
    det (swapAdjCols A k hk) = -det A := by
  let c0 : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
  let c1 : Fin N := ⟨k + 1, hk⟩
  have c0NeC1 : c0 ≠ c1 := fun eq => by
    have := congrArg Fin.val eq; dsimp only [c0, c1] at this; omega0
  let u : Fin N → S := fun i => A i c0
  let v : Fin N → S := fun i => A i c1
  let B : Mat S N := updateCol (updateCol A c0 (fun i => u i + v i)) c1 (fun i => u i + v i)
  have hB0 : det B = 0 := by
    apply det_zero_of_adj_cols_eq B k hk
    intro i
    dsimp only [B, updateCol]
    rw [ite_eq_right c0NeC1, ite_eq_left rfl, ite_eq_left rfl]
  have expand1 : det B =
      det (updateCol (updateCol A c0 (fun i => u i + v i)) c1 u) +
      det (updateCol (updateCol A c0 (fun i => u i + v i)) c1 v) :=
    det_updateCol_add _ c1 u v
  have swapUpd : ∀ (w1 w2 : Fin N → S),
      det (updateCol (updateCol A c0 w1) c1 w2) = det (updateCol (updateCol A c1 w2) c0 w1) := by
    intro w1 w2
    apply det_congr; intro i j
    unfold updateCol
    by_cases h1 : j = c1
    · subst h1; rw [ite_eq_left rfl, ite_eq_right c0NeC1.symm, ite_eq_left rfl]
    · rw [ite_eq_right h1]
      by_cases h0 : j = c0
      · subst h0; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1]
  rw [swapUpd _ u, swapUpd _ v, det_updateCol_add _ c0 u v, det_updateCol_add _ c0 u v] at expand1
  have hUU : det (updateCol (updateCol A c1 u) c0 u) = 0 := by
    apply det_zero_of_adj_cols_eq _ k hk
    intro i; unfold updateCol
    rw [ite_eq_left rfl, ite_eq_right c0NeC1.symm, ite_eq_left rfl]
  have hVV : det (updateCol (updateCol A c1 v) c0 v) = 0 := by
    apply det_zero_of_adj_cols_eq _ k hk
    intro i; unfold updateCol
    rw [ite_eq_left rfl, ite_eq_right c0NeC1.symm, ite_eq_left rfl]
  have hUV : det (updateCol (updateCol A c1 v) c0 u) = det A := by
    apply det_congr; intro i j
    unfold updateCol
    by_cases h0 : j = c0
    · rw [ite_eq_left h0, h0]
    · rw [ite_eq_right h0]
      by_cases h1 : j = c1
      · rw [ite_eq_left h1, h1]
      · rw [ite_eq_right h1]
  have hVU : det (updateCol (updateCol A c1 u) c0 v) = det (swapAdjCols A k hk) := by
    apply det_congr; intro i j
    unfold updateCol swapAdjCols
    by_cases h0 : j.val = k
    · have hj : j = c0 := Fin.ext h0
      rw [ite_eq_left hj, ite_eq_left h0]
    · have hj : j ≠ c0 := fun eq => h0 (congrArg Fin.val eq)
      rw [ite_eq_right hj, ite_eq_right h0]
      by_cases h1 : j.val = k + 1
      · have hj1 : j = c1 := Fin.ext h1
        rw [ite_eq_left hj1, ite_eq_left h1]
      · have hj1 : j ≠ c1 := fun eq => h1 (congrArg Fin.val eq)
        rw [ite_eq_right hj1, ite_eq_right h1]
  rw [hUU, hVV, hUV, hVU, zero_add, add_zero] at expand1
  have sumZero : det (swapAdjCols A k hk) + det A = 0 := expand1.symm.trans hB0
  calc
    det (swapAdjCols A k hk) = (det (swapAdjCols A k hk) + det A) - det A := by ring0
    _ = 0 - det A := by rw [sumZero]
    _ = -det A := by ring0

/-- Move column `k` leftward by `steps` adjacent swaps (keeping `steps ≤ k`). -/
private def shiftColLeft {N : Nat} (A : Mat S N) : (k steps : Nat) → k < N → steps ≤ k → Mat S N
  | _, 0, _, _ => A
  | k, s + 1, hk, hsk =>
      let prev := shiftColLeft A k s hk (Nat.le_of_succ_le hsk)
      swapAdjCols prev (k - s - 1) (by omega0)

/-- Each leftward adjacent swap negates the determinant. -/
private theorem det_shiftColLeft {N : Nat} (A : Mat S N) :
    (k steps : Nat) → (hk : k < N) → (hsk : steps ≤ k) →
    det (shiftColLeft A k steps hk hsk) = altSign steps * det A
  | _, 0, _, _ => by unfold shiftColLeft; rw [altSign_zero, one_mul]
  | k, s + 1, hk, hsk => by
      unfold shiftColLeft
      rw [det_swapAdjCols, det_shiftColLeft A k s hk (Nat.le_of_succ_le hsk), altSign_succ]
      ring0

omit [CommRing S] in
/-- Explicit column reading after shifting column `k` left by `steps`. -/
private theorem shiftColLeft_apply {N : Nat} (A : Mat S N) :
    (k steps : Nat) → (hk : k < N) → (hsk : steps ≤ k) → (i j : Fin N) →
    shiftColLeft A k steps hk hsk i j =
      if j.val = k - steps then A i ⟨k, hk⟩
      else if k - steps < j.val ∧ j.val ≤ k then A i ⟨j.val - 1, by omega0⟩
      else A i j
  | k, 0, hk, _, i, j => by
      unfold shiftColLeft
      have sub0 : k - 0 = k := Nat.sub_zero k
      rw [sub0]
      by_cases h1 : j.val = k
      · rw [ite_eq_left h1]
        have eqFin : j = ⟨k, hk⟩ := Fin.ext h1
        rw [eqFin]
      · rw [ite_eq_right h1]
        have h2 : ¬ (k < j.val ∧ j.val ≤ k) := fun ⟨ha, hb⟩ => Nat.not_lt_of_ge hb ha
        rw [ite_eq_right h2]
  | k, s + 1, hk, hsk, i, j => by
      unfold shiftColLeft swapAdjCols
      dsimp only
      by_cases hj1 : j.val = k - s - 1
      · rw [ite_eq_left hj1]
        have hj1' : j.val = k - (s + 1) := by omega0
        rw [ite_eq_left hj1']
        rw [shiftColLeft_apply A k s hk (Nat.le_of_succ_le hsk) i ⟨k - s - 1 + 1, by omega0⟩]
        have eqks : k - s - 1 + 1 = k - s := by omega0
        rw [ite_eq_left eqks]
      · rw [ite_eq_right hj1]
        have hj1' : j.val ≠ k - (s + 1) := fun h => hj1 (by omega0)
        rw [ite_eq_right hj1']
        by_cases hj2 : j.val = k - s - 1 + 1
        · rw [ite_eq_left hj2]
          have hRange : k - (s + 1) < j.val ∧ j.val ≤ k := ⟨by omega0, by omega0⟩
          rw [ite_eq_left hRange]
          rw [shiftColLeft_apply A k s hk (Nat.le_of_succ_le hsk) i ⟨k - s - 1, by omega0⟩]
          have hNe : k - s - 1 ≠ k - s := fun h => by omega0
          have hNotR : ¬ (k - s < k - s - 1 ∧ k - s - 1 ≤ k) := fun ⟨ha, _⟩ => by omega0
          rw [ite_eq_right hNe, ite_eq_right hNotR]
          exact congrArg (A i) (Fin.ext (by dsimp only; omega0))
        · rw [ite_eq_right hj2]
          rw [shiftColLeft_apply A k s hk (Nat.le_of_succ_le hsk) i j]
          have hNe : j.val ≠ k - s := fun h => hj2 (by omega0)
          rw [ite_eq_right hNe]
          by_cases hRange : k - (s + 1) < j.val ∧ j.val ≤ k
          · have hRange' : k - s < j.val ∧ j.val ≤ k := ⟨by omega0, hRange.2⟩
            rw [ite_eq_left hRange, ite_eq_left hRange']
          · have hRange' : ¬ (k - s < j.val ∧ j.val ≤ k) := fun ⟨ha, hb⟩ =>
              hRange ⟨by omega0, hb⟩
            rw [ite_eq_right hRange, ite_eq_right hRange']

/-- Laplace expansion of `det A` along an arbitrary column `c`. -/
theorem det_eq_laplaceCol {N : Nat} (A : Mat S (N + 1)) (c : Fin (N + 1)) :
    det A = finSum fun i => altSign (i.val + c.val) * A i c * det (minor A i c) := by
  let B := shiftColLeft A c.val c.val c.isLt (Nat.le_refl c.val)
  have hDet : det B = altSign c.val * det A := det_shiftColLeft A c.val c.val c.isLt (Nat.le_refl c.val)
  have hB0 : ∀ i : Fin (N + 1), B i 0 = A i c := by
    intro i
    dsimp only [B]
    rw [shiftColLeft_apply A c.val c.val c.isLt (Nat.le_refl c.val) i 0]
    have z : (0 : Fin (N + 1)).val = c.val - c.val := (Nat.sub_self c.val).symm
    rw [ite_eq_left z]
  have hBMinor : ∀ i : Fin (N + 1), det (minor B i 0) = det (minor A i c) := by
    intro i
    apply det_congr; intro r j
    unfold minor
    dsimp only [B]
    rw [skipIdx_zero]
    rw [shiftColLeft_apply A c.val c.val c.isLt (Nat.le_refl c.val) (skipIdx i r) j.succ]
    have z : c.val - c.val = 0 := Nat.sub_self c.val
    have hNe0 : j.succ.val ≠ c.val - c.val := by rw [z]; exact Nat.succ_ne_zero j.val
    rw [ite_eq_right hNe0]
    unfold skipIdx
    by_cases hLt : j.val < c.val
    · have hR : c.val - c.val < j.succ.val ∧ j.succ.val ≤ c.val := by
        rw [z]; exact ⟨Nat.succ_pos j.val, Nat.succ_le_of_lt hLt⟩
      rw [ite_eq_left hR, dite_eq_left hLt]
      exact congrArg (A (skipIdx i r)) (Fin.ext (by change j.val + 1 - 1 = j.val; omega0))
    · have hNR : ¬ (c.val - c.val < j.succ.val ∧ j.succ.val ≤ c.val) := fun ⟨_, hb⟩ =>
        hLt (Nat.lt_of_succ_le hb)
      rw [ite_eq_right hNR, dite_eq_right hLt]
      rfl
  calc
    det A = (altSign c.val * altSign c.val) * det A := by rw [altSign_mul_self, one_mul]
    _ = altSign c.val * det B := by rw [hDet]; ring0
    _ = altSign c.val * finSum (fun i => altSign i.val * B i 0 * det (minor B i 0)) := rfl
    _ = finSum (fun i => altSign c.val * (altSign i.val * B i 0 * det (minor B i 0))) :=
        (finSum_mul_left _ _).symm
    _ = finSum (fun i => altSign (i.val + c.val) * A i c * det (minor A i c)) := by
        apply finSum_congr; intro i
        rw [hB0 i, hBMinor i, altSign_add]
        ring0

/-- A matrix with any two distinct equal columns has determinant zero. -/
theorem det_zero_of_eq_cols {N : Nat} (A : Mat S N) {c d : Fin N}
    (hne : c ≠ d) (hEq : ∀ i, A i c = A i d) : det A = 0 := by
  have wlogLt : ∀ {a b : Fin N}, a.val < b.val → (∀ i, A i a = A i b) → det A = 0 := by
    intro a b hLt hAB
    let steps := b.val - a.val - 1
    have hSteps : steps ≤ b.val := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    have hSuccLe : a.val + 1 ≤ b.val := Nat.succ_le_of_lt hLt
    have hSuccLt : a.val + 1 < N := Nat.lt_of_le_of_lt hSuccLe b.isLt
    have hAddSteps : (a.val + 1) + steps = b.val := by
      change (a.val + 1) + (b.val - a.val - 1) = b.val
      rw [Nat.sub_sub, Nat.add_comm a.val 1, Nat.add_comm 1 a.val]
      exact Nat.add_sub_of_le hSuccLe
    have h3 : a.val + 1 = b.val - steps := by
      have hSub := Nat.add_sub_cancel (a.val + 1) steps
      rw [hAddSteps] at hSub
      exact hSub.symm
    let B := shiftColLeft A b.val steps b.isLt hSteps
    have hDet := det_shiftColLeft A b.val steps b.isLt hSteps
    have hB0 : det B = 0 := by
      apply det_zero_of_adj_cols_eq B a.val hSuccLt
      intro i
      dsimp only [B]
      rw [shiftColLeft_apply A b.val steps b.isLt hSteps i ⟨a.val, a.isLt⟩]
      rw [shiftColLeft_apply A b.val steps b.isLt hSteps i ⟨a.val + 1, hSuccLt⟩]
      have h1 : a.val ≠ b.val - steps := fun h =>
        Nat.ne_of_lt (Nat.lt_succ_self a.val) (h.trans h3.symm)
      have h2 : ¬ (b.val - steps < a.val ∧ a.val ≤ b.val) := fun ⟨ha, _⟩ => by
        rw [← h3] at ha
        exact Nat.not_lt_of_ge (Nat.le_succ a.val) ha
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      exact hAB i
    calc
      det A = (altSign steps * altSign steps) * det A := by rw [altSign_mul_self, one_mul]
      _ = altSign steps * det B := by rw [hDet]; ring0
      _ = altSign steps * 0 := by rw [hB0]
      _ = 0 := mul_zero _
  by_cases hLt : c.val < d.val
  · exact wlogLt hLt hEq
  · have hGt : d.val < c.val :=
      Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (fun eq => hne (Fin.ext eq.symm))
    exact wlogLt hGt (fun i => (hEq i).symm)

/-- Classical adjugate matrix `adj A c i = (-1)^(i + c) * det (minor A i c)`. -/
@[expose] def adj : {N : Nat} → Mat S N → Mat S N
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, A, c, i => altSign (i.val + c.val) * det (minor A i c)

/-- Matrix multiplication `(A * B) i j = ∑_k A i k * B k j`. -/
@[expose] def matMul {N : Nat} (A B : Mat S N) : Mat S N :=
  fun i j => finSum fun k => A i k * B k j

/-- Identity `N × N` matrix. -/
@[expose] def matId (N : Nat) : Mat S N :=
  fun i j => if i = j then 1 else 0

/-- Adjugate identity `adj A * A = det A • I` over any commutative ring `S`. -/
theorem adj_mul_eq_det_smul : {N : Nat} → (A : Mat S N) → (c d : Fin N) →
    matMul (adj A) A c d = if c = d then det A else 0
  | 0, _, c, _ => Fin.elim0 c
  | N + 1, A, c, d => by
      let B := updateCol A c (fun i => A i d)
      have hLap : matMul (adj A) A c d = det B := by
        rw [det_eq_laplaceCol B c]
        unfold matMul adj
        apply finSum_congr
        intro i
        have hBi : B i c = A i d := by unfold B updateCol; rw [ite_eq_left rfl]
        have hMin : det (minor B i c) = det (minor A i c) := by
          apply det_congr; intro r j
          unfold minor B updateCol
          rw [ite_eq_right (skipIdx_ne c j)]
        rw [hBi, hMin]
        ring0
      rw [hLap]
      by_cases hEq : c = d
      · subst hEq
        rw [ite_eq_left rfl]
        exact det_congr (updateCol_self A c)
      · rw [ite_eq_right hEq]
        apply det_zero_of_eq_cols B hEq
        intro i
        unfold B updateCol
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hEq)]

end DetLemmas

section CayleyHamilton

variable {R : Type} [CommRing R] [DecidableEq R]

/-- Univariate canonical polynomial ring `R[X] := Sparse R 1`. -/
abbrev UniPoly (R : Type) [Zero R] := Sparse R 1

/-- Degree of a univariate monomial `Monomial 1`. -/
@[expose] def uniDeg : Monomial 1 → Nat
  | .cons e .nil => e

/-- Monomial `X^e` in `Monomial 1`. -/
@[expose] def uniMonomial (e : Nat) : Monomial 1 :=
  .cons e .nil

/-- Indeterminate `X : UniPoly R`. -/
@[expose] def varX : UniPoly R :=
  Sparse.ofTerms [⟨uniMonomial 1, 1⟩]

/-- Constant polynomial `C r : UniPoly R`. -/
@[expose] def constPoly (r : R) : UniPoly R :=
  Sparse.constant r

/-- Characteristic pencil `X • I - M` over `UniPoly R`. -/
@[expose] def charPencil {N : Nat} (M : Mat R N) : Mat (UniPoly R) N :=
  fun i j => if i = j then varX - constPoly (M i j) else constPoly (-M i j)

/-- Characteristic polynomial `chi_M(X) = det (X • I - M) : UniPoly R`. -/
@[expose] def charPoly {N : Nat} (M : Mat R N) : UniPoly R :=
  det (charPencil M)

/-- Matrix power `M ^ e` with `M ^ 0 = I` and `M ^ (e + 1) = M * M ^ e`. -/
@[expose] def matPow {N : Nat} (M : Mat R N) : Nat → Mat R N
  | 0 => matId N
  | e + 1 => matMul M (matPow M e)

omit [DecidableEq R] in
/-- `M * (A * B) = (M * A) * B` for `N × N` matrices. -/
theorem matMul_assoc {N : Nat} (A B C : Mat R N) (i j : Fin N) :
    matMul (matMul A B) C i j = matMul A (matMul B C) i j := by
  unfold matMul
  have lhs : finSum (fun k => finSum (fun r => A i r * B r k) * C k j) =
      finSum (fun k => finSum (fun r => (A i r * B r k) * C k j)) :=
    finSum_congr fun k => (finSum_mul_right (C k j) _).symm
  have rhs : finSum (fun r => A i r * finSum (fun k => B r k * C k j)) =
      finSum (fun r => finSum (fun k => A i r * (B r k * C k j))) :=
    finSum_congr fun r => (finSum_mul_left (A i r) _).symm
  rw [lhs, rhs, finSum_swap]
  apply finSum_congr; intro r
  apply finSum_congr; intro k
  ring0

/-- Evaluate a univariate polynomial `p : UniPoly R` at a matrix `M : Mat R N`. -/
@[expose] def evalPolyMat {N : Nat} (M : Mat R N) (p : UniPoly R) : Mat R N :=
  fun i j => p.weightedSum (fun m => matPow M (uniDeg m) i j)

/-- Right evaluation of a polynomial matrix `B : Mat (UniPoly R) N` at `X = M`. -/
@[expose] def evalMatRight {N : Nat} (M : Mat R N) (B : Mat (UniPoly R) N) : Mat R N :=
  fun i j => finSum fun k => (B i k).weightedSum (fun m => matPow M (uniDeg m) k j)

omit [DecidableEq R] in
/-- `Sparse.weightedSum` commutes with finite sums of weights. -/
private theorem weightedSum_finSum {N : Nat} (p : UniPoly R)
    (w : Fin N → Monomial 1 → R) :
    p.weightedSum (fun m => finSum (fun k => w k m)) =
      finSum (fun k => p.weightedSum (w k)) := by
  induction N with
  | zero =>
      change Terms.weightedSum (fun _ => 0) p.terms = 0
      induction p.terms with
      | nil => rfl
      | cons t rest ih =>
          change t.coefficient * 0 + Terms.weightedSum (fun _ => 0) rest = 0
          rw [mul_zero, zero_add]
          exact ih
  | succ N ih =>
      change p.weightedSum (fun m => w 0 m + finSum (fun k => w k.succ m)) =
        p.weightedSum (w 0) + finSum (fun k => p.weightedSum (w k.succ))
      rw [Sparse.weightedSum_add_weights, ih]

/-- `Sparse.weightedSum` commutes with `finSum` of polynomials. -/
private theorem weightedSum_finSum_poly {N : Nat} (w : Monomial 1 → R)
    (P : Fin N → UniPoly R) :
    (finSum P).weightedSum w = finSum (fun k => (P k).weightedSum w) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      change (P 0 + finSum (fun k => P k.succ)).weightedSum w =
        (P 0).weightedSum w + finSum (fun k => (P k.succ).weightedSum w)
      change Sparse.weightedSum w (Sparse.add (P 0) (finSum (fun k => P k.succ))) = _
      rw [Sparse.weightedSum_add, ih]

/-- `weightedSum` of `varX` reads the degree-1 weight. -/
private theorem weightedSum_varX (w : Monomial 1 → R) :
    (varX (R := R)).weightedSum w = w (uniMonomial 1) := by
  unfold varX
  rw [Sparse.weightedSum_ofTerms]
  change 1 * w (uniMonomial 1) + 0 = w (uniMonomial 1)
  rw [one_mul, add_zero]

/-- `weightedSum` of `p * varX` shifts every monomial exponent up by `1`. -/
private theorem weightedSum_mul_varX (w : Monomial 1 → R) (p : UniPoly R) :
    (p * varX).weightedSum w = p.weightedSum (fun m => w (uniMonomial (uniDeg m + 1))) := by
  change Sparse.weightedSum w (Sparse.mul p varX) = _
  rw [Sparse.weightedSum_mul]
  apply p.weightedSum_congr
  intro m
  rw [weightedSum_varX]
  cases m with
  | cons e tail =>
      cases tail
      rfl

/-- `weightedSum` of `p * constPoly r` multiplies every weight by `r`. -/
private theorem weightedSum_mul_constPoly (w : Monomial 1 → R) (p : UniPoly R) (r : R) :
    (p * constPoly r).weightedSum w = p.weightedSum (fun m => r * w m) := by
  change Sparse.weightedSum w (Sparse.mul p (Sparse.constant r)) = _
  rw [Sparse.weightedSum_mul]
  apply p.weightedSum_congr
  intro m
  rw [Sparse.weightedSum_constant]
  have addZero : Monomial.add m (Monomial.zero 1) = m := by
    cases m with
    | cons e tail =>
        cases tail
        exact congrArg (fun a => Monomial.cons a .nil) (Nat.add_zero e)
  rw [addZero]

/-- Right-evaluating `B * (X • I - M)` at `X = M` vanishes identically! -/
private theorem evalMatRight_mul_charPencil {N : Nat} (M : Mat R N) (B : Mat (UniPoly R) N)
    (i j : Fin N) :
    evalMatRight M (matMul B (charPencil M)) i j = 0 := by
  unfold evalMatRight matMul
  have eachCol : ∀ l : Fin N,
      (finSum fun k => B i k * charPencil M k l).weightedSum (fun m => matPow M (uniDeg m) l j) =
      (B i l).weightedSum (fun m => matPow M (uniDeg m + 1) l j) -
        finSum (fun k => (B i k).weightedSum (fun m => M k l * matPow M (uniDeg m) l j)) := by
    intro l
    rw [weightedSum_finSum_poly]
    have splitTerm : ∀ k : Fin N,
        (B i k * charPencil M k l).weightedSum (fun m => matPow M (uniDeg m) l j) =
        (if k = l then (B i l).weightedSum (fun m => matPow M (uniDeg m + 1) l j) else 0) +
          (-(B i k).weightedSum (fun m => M k l * matPow M (uniDeg m) l j)) := by
      intro k
      unfold charPencil
      by_cases h : k = l
      · subst h
        rw [ite_eq_left rfl, ite_eq_left rfl, mul_sub]
        change Sparse.weightedSum _ (Sparse.sub (B i k * varX) (B i k * constPoly (M k k))) = _
        rw [Sparse.weightedSum_sub, weightedSum_mul_varX, weightedSum_mul_constPoly]
        have eq1 : (B i k).weightedSum (fun m => matPow M (uniDeg (uniMonomial (uniDeg m + 1))) k j) =
            (B i k).weightedSum (fun m => matPow M (uniDeg m + 1) k j) :=
          (B i k).weightedSum_congr _ _ (fun _ => rfl)
        rw [eq1]
        ring0
      · rw [ite_eq_right h, ite_eq_right h, zero_add, weightedSum_mul_constPoly]
        have negW : (B i k).weightedSum (fun m => -M k l * matPow M (uniDeg m) l j) =
            -(B i k).weightedSum (fun m => M k l * matPow M (uniDeg m) l j) := by
          have eq1 : ∀ m, -M k l * matPow M (uniDeg m) l j = -(M k l * matPow M (uniDeg m) l j) :=
            fun m => by ring0
          rw [Sparse.weightedSum_congr _ _ _ eq1]
          change Terms.weightedSum (fun m => -(M k l * matPow M (uniDeg m) l j)) (B i k).terms =
            -Terms.weightedSum (fun m => M k l * matPow M (uniDeg m) l j) (B i k).terms
          induction (B i k).terms with
          | nil => exact neg_zero.symm
          | cons t rest ih =>
              change t.coefficient * -(M k l * matPow M (uniDeg t.monomial) l j) +
                Terms.weightedSum (fun m => -(M k l * matPow M (uniDeg m) l j)) rest =
                -(t.coefficient * (M k l * matPow M (uniDeg t.monomial) l j) +
                  Terms.weightedSum (fun m => M k l * matPow M (uniDeg m) l j) rest)
              rw [ih]; ring0
        exact negW
    rw [finSum_congr splitTerm, finSum_add, finSum_single, finSum_neg]
    ring0
  rw [finSum_congr eachCol]
  have splitSub : ∀ f g : Fin N → R, finSum (fun l => f l - g l) = finSum f - finSum g := by
    intro f g
    have : ∀ l, f l - g l = f l + -g l := fun l => sub_eq_add_neg _ _
    rw [finSum_congr this, finSum_add, finSum_neg, sub_eq_add_neg]
  rw [splitSub]
  have lhsExpand : finSum (fun l => (B i l).weightedSum (fun m => matPow M (uniDeg m + 1) l j)) =
      finSum (fun k => finSum (fun l => (B i k).weightedSum (fun m => M k l * matPow M (uniDeg m) l j))) := by
    apply finSum_congr
    intro k
    have powStep : ∀ m, matPow M (uniDeg m + 1) k j =
        finSum (fun l => M k l * matPow M (uniDeg m) l j) := fun _ => rfl
    rw [Sparse.weightedSum_congr _ _ _ powStep, weightedSum_finSum]
  rw [lhsExpand, finSum_swap, sub_self]

omit [DecidableEq R] in
/-- Right-evaluating `p • I` at `X = M` equals `evalPolyMat M p`. -/
private theorem evalMatRight_smul_id {N : Nat} (M : Mat R N) (p : UniPoly R) (i j : Fin N) :
    evalMatRight M (fun r c => if r = c then p else 0) i j = evalPolyMat M p i j := by
  unfold evalMatRight evalPolyMat
  have eachK : ∀ k : Fin N,
      (if i = k then p else (0 : UniPoly R)).weightedSum (fun m => matPow M (uniDeg m) k j) =
      if k = i then p.weightedSum (fun m => matPow M (uniDeg m) i j) else 0 := by
    intro k
    by_cases h : k = i
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; rfl
  rw [finSum_congr eachK, finSum_single]

/-- Finite Cayley–Hamilton theorem over any commutative ring `R`:
`chi_M(M) = 0` entrywise for every `N × N` matrix `M`. -/
theorem cayley_hamilton {N : Nat} (M : Mat R N) (i j : Fin N) :
    evalPolyMat M (charPoly M) i j = 0 := by
  have adjId : ∀ r c : Fin N,
      matMul (adj (charPencil M)) (charPencil M) r c =
        if r = c then charPoly M else 0 :=
    adj_mul_eq_det_smul (charPencil M)
  have congrEval : evalMatRight M (matMul (adj (charPencil M)) (charPencil M)) i j =
      evalMatRight M (fun r c => if r = c then charPoly M else 0) i j := by
    unfold evalMatRight
    apply finSum_congr
    intro k
    rw [adjId i k]
  rw [← evalMatRight_smul_id M (charPoly M) i j, ← congrEval]
  exact evalMatRight_mul_charPencil M (adj (charPencil M)) i j

/-- Degree bound predicate for univariate sparse polynomials: every coefficient above `d` vanishes. -/
@[expose] def UniDegLe (p : UniPoly R) (d : Nat) : Prop :=
  ∀ e, d < e → p.coefficient (uniMonomial e) = 0

/-- Helper: `Sparse.coefficient` on `UniPoly` reads the coefficient of `X^e`. -/
@[expose] def uniCoeff (p : UniPoly R) (e : Nat) : R :=
  p.coefficient (uniMonomial e)

omit [DecidableEq R] in
/-- Helper: every member of a canonical term list has nonzero coefficient and matches lookup. -/
private theorem mem_canonical_coeff_and_ne_zero :
    {terms : List (Term R 1)} → Terms.Canonical terms → ∀ t ∈ terms,
      Terms.coefficient t.monomial terms = t.coefficient ∧ t.coefficient ≠ 0
  | [], _, _, hm => nomatch hm
  | first :: rest, hCan, t, hm => by
      cases hm with
      | head => exact ⟨Terms.coefficient_head first rest, hCan.1⟩
      | tail _ hTail =>
          have ih := mem_canonical_coeff_and_ne_zero hCan.2.2 t hTail
          have neq : t.monomial ≠ first.monomial := by
            intro eq
            have aboveMem : ∀ {ls : List (Term R 1)}, Terms.Above first.monomial ls →
                ∀ x ∈ ls, Monomial.Less first.monomial x.monomial := by
              intro ls hA
              induction ls with
              | nil => intro _ hx; exact nomatch hx
              | cons a as ihA =>
                  intro x hx
                  cases hx with
                  | head => exact hA.1
                  | tail _ hT => exact ihA hA.2 x hT
            exact Monomial.less_irrefl _ (eq ▸ aboveMem hCan.2.1 t hTail)
          refine ⟨?_, ih.2⟩
          change (if t.monomial = first.monomial then first.coefficient else Terms.coefficient t.monomial rest) = _
          rw [ite_eq_right neq]
          exact ih.1

omit [DecidableEq R] in
/-- Helper: weighted sum vanishes if every member term contributes zero. -/
private theorem terms_weightedSum_zero_of_mem (terms : List (Term R 1)) (w : Monomial 1 → R)
    (h : ∀ t ∈ terms, t.coefficient * w t.monomial = 0) :
    Terms.weightedSum w terms = 0 := by
  induction terms with
  | nil => rfl
  | cons first rest ih =>
      change first.coefficient * w first.monomial + Terms.weightedSum w rest = 0
      rw [h first (List.Mem.head _), ih (fun t ht => h t (List.Mem.tail _ ht)), add_zero]

omit [DecidableEq R] in
/-- Helper: weighted sum agrees on lists whose member terms agree. -/
private theorem terms_weightedSum_congr_mem (w1 w2 : Monomial 1 → R) (terms : List (Term R 1))
    (h : ∀ t ∈ terms, w1 t.monomial = w2 t.monomial) :
    Terms.weightedSum w1 terms = Terms.weightedSum w2 terms := by
  induction terms with
  | nil => rfl
  | cons first rest ih =>
      change first.coefficient * w1 first.monomial + Terms.weightedSum w1 rest =
        first.coefficient * w2 first.monomial + Terms.weightedSum w2 rest
      rw [h first (List.Mem.head _), ih (fun t ht => h t (List.Mem.tail _ ht))]

/-- `constPoly r` has degree `≤ 0` and constant coefficient `r`. -/
theorem uniDegLe_constPoly (r : R) : UniDegLe (constPoly r) 0 := by
  intro e he
  rw [Sparse.coefficient_eq_weightedSum]
  unfold constPoly
  rw [Sparse.weightedSum_constant]
  have neq : uniMonomial e ≠ Monomial.zero 1 := by
    intro eq
    have : e = 0 := congrArg uniDeg eq
    omega0
  rw [ite_eq_right neq, mul_zero]

/-- `varX - constPoly r` has degree `≤ 1` and degree-1 coefficient `1`. -/
theorem uniDegLe_linear (r : R) : UniDegLe (varX - constPoly r) 1 := by
  intro e he
  rw [Sparse.coefficient_eq_weightedSum]
  change Sparse.weightedSum _ (Sparse.sub varX (constPoly r)) = 0
  rw [Sparse.weightedSum_sub, weightedSum_varX, constPoly, Sparse.weightedSum_constant]
  have ne1 : uniMonomial e ≠ uniMonomial 1 := fun eq => by
    have := congrArg uniDeg eq; change e = 1 at this; omega0
  have ne0 : uniMonomial e ≠ Monomial.zero 1 := fun eq => by
    have := congrArg uniDeg eq; change e = 0 at this; omega0
  rw [ite_eq_right ne1, ite_eq_right ne0, mul_zero, sub_eq_add_neg, neg_zero, add_zero]

/-- Degree-1 coefficient of `varX - constPoly r` is `1`. -/
theorem uniCoeff_linear_one (r : R) : uniCoeff (varX - constPoly r) 1 = 1 := by
  unfold uniCoeff
  rw [Sparse.coefficient_eq_weightedSum]
  change Sparse.weightedSum _ (Sparse.sub varX (constPoly r)) = 1
  rw [Sparse.weightedSum_sub, weightedSum_varX, constPoly, Sparse.weightedSum_constant]
  have ne0 : uniMonomial 1 ≠ Monomial.zero 1 := fun eq => by
    have := congrArg uniDeg eq; change 1 = 0 at this; omega0
  rw [ite_eq_left rfl, ite_eq_right ne0, mul_zero, sub_eq_add_neg, neg_zero, add_zero]

/-- `UniDegLe` is preserved by addition. -/
theorem uniDegLe_add {p q : UniPoly R} {d : Nat} (hp : UniDegLe p d) (hq : UniDegLe q d) :
    UniDegLe (p + q) d := by
  intro e he
  rw [Sparse.coefficient_eq_weightedSum]
  change Sparse.weightedSum _ (Sparse.add p q) = 0
  rw [Sparse.weightedSum_add, ← Sparse.coefficient_eq_weightedSum, ← Sparse.coefficient_eq_weightedSum,
    hp e he, hq e he, add_zero]

/-- `UniDegLe` is preserved by `finSum`. -/
theorem uniDegLe_finSum {N : Nat} {P : Fin N → UniPoly R} {d : Nat}
    (hP : ∀ i, UniDegLe (P i) d) : UniDegLe (finSum P) d := by
  induction N with
  | zero =>
      intro e _
      rfl
  | succ N ih =>
      exact uniDegLe_add (hP 0) (ih fun i => hP i.succ)

omit [DecidableEq R] in
/-- `UniDegLe` is monotone in the bound. -/
theorem uniDegLe_mono {p : UniPoly R} {d1 d2 : Nat} (h : d1 ≤ d2) (hp : UniDegLe p d1) :
    UniDegLe p d2 :=
  fun e he => hp e (Nat.lt_of_le_of_lt h he)

/-- `UniDegLe` is preserved by multiplication with degree sum `d1 + d2`. -/
theorem uniDegLe_mul {p q : UniPoly R} {d1 d2 : Nat} (hp : UniDegLe p d1) (hq : UniDegLe q d2) :
    UniDegLe (p * q) (d1 + d2) := by
  intro e he
  rw [Sparse.coefficient_eq_weightedSum]
  change Sparse.weightedSum _ (Sparse.mul p q) = 0
  rw [Sparse.weightedSum_mul]
  have zeroTerm : ∀ t ∈ p.terms,
      t.coefficient * q.weightedSum
        (fun m2 => if uniMonomial e = Monomial.add t.monomial m2 then 1 else 0) = 0 := by
    intro t ht
    by_cases h1 : d1 < uniDeg t.monomial
    · exfalso
      have hCoef := hp (uniDeg t.monomial) h1
      have hMon : uniMonomial (uniDeg t.monomial) = t.monomial := by
        cases t.monomial with
        | cons a tail => cases tail; rfl
      rw [hMon] at hCoef
      have hPair := mem_canonical_coeff_and_ne_zero p.canonical t ht
      exact hPair.2 (hPair.1.symm.trans hCoef)
    · have hqZero : q.weightedSum
          (fun m2 => if uniMonomial e = Monomial.add t.monomial m2 then 1 else 0) = 0 := by
        have hEq : ∀ m2, (if uniMonomial e = Monomial.add t.monomial m2 then (1 : R) else 0) =
            if uniMonomial (e - uniDeg t.monomial) = m2 then 1 else 0 := by
          intro m2
          cases tm : t.monomial with
          | cons a ta =>
              cases ta
              cases m2 with
              | cons b tb =>
                  cases tb
                  have haLe : a ≤ d1 := by
                    rw [tm] at h1; change ¬ d1 < a at h1; omega0
                  change (if uniMonomial e = Monomial.add (Monomial.cons a .nil) (Monomial.cons b .nil)
                      then (1 : R) else 0) =
                    if uniMonomial (e - a) = Monomial.cons b .nil then 1 else 0
                  by_cases eq : e = a + b
                  · have eq1 : uniMonomial e = Monomial.add (Monomial.cons a .nil) (Monomial.cons b .nil) := by
                      change Monomial.cons e .nil = Monomial.cons (a + b) .nil; rw [eq]
                    have eq2 : uniMonomial (e - a) = Monomial.cons b .nil :=
                      congrArg (fun x => Monomial.cons x .nil) (by omega0)
                    rw [ite_eq_left eq1, ite_eq_left eq2]
                  · have ne1 : uniMonomial e ≠ Monomial.add (Monomial.cons a .nil) (Monomial.cons b .nil) :=
                      fun h => eq (congrArg uniDeg h)
                    have ne2 : uniMonomial (e - a) ≠ Monomial.cons b .nil := fun h => by
                      have := congrArg uniDeg h
                      change e - a = b at this
                      omega0
                    rw [ite_eq_right ne1, ite_eq_right ne2]
        rw [q.weightedSum_congr _ _ hEq, ← Sparse.coefficient_eq_weightedSum]
        exact hq (e - uniDeg t.monomial) (by omega0)
      rw [hqZero, mul_zero]
  exact terms_weightedSum_zero_of_mem p.terms _ zeroTerm

/-- Top coefficient of a product of bounded-degree polynomials. -/
theorem uniCoeff_mul_top {p q : UniPoly R} {d1 d2 : Nat} (hp : UniDegLe p d1) (hq : UniDegLe q d2) :
    uniCoeff (p * q) (d1 + d2) = uniCoeff p d1 * uniCoeff q d2 := by
  unfold uniCoeff
  rw [Sparse.coefficient_eq_weightedSum]
  change Sparse.weightedSum _ (Sparse.mul p q) = _
  rw [Sparse.weightedSum_mul]
  have step : ∀ t ∈ p.terms,
      q.weightedSum (fun m2 => if uniMonomial (d1 + d2) = Monomial.add t.monomial m2 then 1 else 0) =
        if uniMonomial d1 = t.monomial then q.coefficient (uniMonomial d2) else 0 := by
    intro t ht
    have hLe : uniDeg t.monomial ≤ d1 := by
      by_cases hGt : d1 < uniDeg t.monomial
      · exfalso
        have hCoef := hp (uniDeg t.monomial) hGt
        have hMon : uniMonomial (uniDeg t.monomial) = t.monomial := by
          cases t.monomial with | cons a ta => cases ta; rfl
        rw [hMon] at hCoef
        have hPair := mem_canonical_coeff_and_ne_zero p.canonical t ht
        exact hPair.2 (hPair.1.symm.trans hCoef)
      · omega0
    by_cases hEqD1 : uniMonomial d1 = t.monomial
    · rw [← hEqD1, ite_eq_left rfl, Sparse.coefficient_eq_weightedSum]
      apply q.weightedSum_congr
      intro m2
      cases m2 with
      | cons b tb =>
          cases tb
          by_cases hb : d2 = b
          · subst hb
            have eq1 : uniMonomial (d1 + d2) = Monomial.add (uniMonomial d1) (Monomial.cons d2 .nil) := rfl
            have eq2 : uniMonomial d2 = Monomial.cons d2 .nil := rfl
            rw [ite_eq_left eq1, ite_eq_left eq2]
          · have ne1 : uniMonomial (d1 + d2) ≠
                Monomial.add (uniMonomial d1) (Monomial.cons b .nil) := fun eq => hb (by
              have := congrArg uniDeg eq; change d1 + d2 = d1 + b at this; omega0)
            have ne2 : uniMonomial d2 ≠ Monomial.cons b .nil := fun eq => hb (congrArg uniDeg eq)
            rw [ite_eq_right ne1, ite_eq_right ne2]
    · rw [ite_eq_right hEqD1]
      have hLt : uniDeg t.monomial < d1 := by
        have neq : d1 ≠ uniDeg t.monomial := fun eq => hEqD1 (by
          cases tm : t.monomial with | cons a ta => cases ta; rw [tm] at eq; exact congrArg uniMonomial eq)
        omega0
      have hEq : ∀ m2, (if uniMonomial (d1 + d2) = Monomial.add t.monomial m2 then (1 : R) else 0) =
          if uniMonomial (d1 + d2 - uniDeg t.monomial) = m2 then 1 else 0 := by
        intro m2
        cases tm : t.monomial with
        | cons a ta =>
            cases ta
            cases m2 with
            | cons b tb =>
                cases tb
                have haLt : a < d1 := by rw [tm] at hLt; exact hLt
                change (if uniMonomial (d1 + d2) = Monomial.add (Monomial.cons a .nil) (Monomial.cons b .nil)
                    then (1 : R) else 0) =
                  if uniMonomial (d1 + d2 - a) = Monomial.cons b .nil then 1 else 0
                by_cases eq : d1 + d2 = a + b
                · have eq1 : uniMonomial (d1 + d2) =
                      Monomial.add (Monomial.cons a .nil) (Monomial.cons b .nil) := by
                    change Monomial.cons (d1 + d2) .nil = Monomial.cons (a + b) .nil; rw [eq]
                  have eq2 : uniMonomial (d1 + d2 - a) = Monomial.cons b .nil :=
                    congrArg (fun x => Monomial.cons x .nil) (by omega0)
                  rw [ite_eq_left eq1, ite_eq_left eq2]
                · have ne1 : uniMonomial (d1 + d2) ≠
                      Monomial.add (Monomial.cons a .nil) (Monomial.cons b .nil) :=
                    fun h => eq (congrArg uniDeg h)
                  have ne2 : uniMonomial (d1 + d2 - a) ≠ Monomial.cons b .nil := fun h => by
                    have := congrArg uniDeg h; change d1 + d2 - a = b at this; omega0
                  rw [ite_eq_right ne1, ite_eq_right ne2]
      rw [q.weightedSum_congr _ _ hEq, ← Sparse.coefficient_eq_weightedSum]
      exact hq (d1 + d2 - uniDeg t.monomial) (by omega0)
  have rhsEq : p.weightedSum (fun m1 => q.weightedSum
      (fun m2 => if uniMonomial (d1 + d2) = Monomial.add m1 m2 then 1 else 0)) =
      p.weightedSum (fun m1 => if uniMonomial d1 = m1 then q.coefficient (uniMonomial d2) else 0) :=
    terms_weightedSum_congr_mem _ _ p.terms step
  rw [rhsEq]
  have factorOut : ∀ m1, (if uniMonomial d1 = m1 then q.coefficient (uniMonomial d2) else 0) =
      (if uniMonomial d1 = m1 then (1 : R) else 0) * q.coefficient (uniMonomial d2) := by
    intro m1
    by_cases h : uniMonomial d1 = m1
    · rw [ite_eq_left h, ite_eq_left h, one_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  rw [p.weightedSum_congr _ _ factorOut]
  have pullRight : ∀ (ts : List (Term R 1)) (w : Monomial 1 → R) (c : R),
      Terms.weightedSum (fun m => w m * c) ts = Terms.weightedSum w ts * c := by
    intro ts w c
    induction ts with
    | nil => exact (zero_mul c).symm
    | cons t rest ih =>
        change t.coefficient * (w t.monomial * c) + Terms.weightedSum (fun m => w m * c) rest =
          (t.coefficient * w t.monomial + Terms.weightedSum w rest) * c
        rw [ih]; ring0
  change Terms.weightedSum _ p.terms = _
  rw [pullRight, ← Sparse.weightedSum, ← Sparse.coefficient_eq_weightedSum]

/-- Determinant of any `N × N` matrix whose entries have degree `≤ 1` has degree `≤ N`. -/
theorem uniDegLe_det_linear : {N : Nat} → (A : Mat (UniPoly R) N) →
    (∀ i j, UniDegLe (A i j) 1) → UniDegLe (det A) N
  | 0, _, _ => uniDegLe_constPoly 1
  | N + 1, A, hA => by
      unfold det
      apply uniDegLe_finSum
      intro i
      have hSign : UniDegLe (altSign i.val : UniPoly R) 0 := by
        unfold altSign
        by_cases h : i.val % 2 = 0
        · rw [ite_eq_left h]; exact uniDegLe_constPoly 1
        · rw [ite_eq_right h]
          have eqNeg : (-1 : UniPoly R) = constPoly (-1) := by
            apply Sparse.ext_weightedSum; intro w
            change Sparse.weightedSum w (Sparse.neg (Sparse.constant 1)) =
              Sparse.weightedSum w (Sparse.constant (-1))
            rw [Sparse.weightedSum_neg, Sparse.weightedSum_constant, Sparse.weightedSum_constant]
            ring0
          rw [eqNeg]; exact uniDegLe_constPoly (-1)
      have hLeft : UniDegLe (altSign i.val * A i 0) 1 := by
        simpa only [Nat.zero_add] using uniDegLe_mul hSign (hA i 0)
      have hMinor : UniDegLe (det (minor A i 0)) N :=
        uniDegLe_det_linear (minor A i 0) (fun r c => hA _ _)
      have hProd := uniDegLe_mul hLeft hMinor
      simpa only [Nat.add_comm 1 N] using hProd

/-- Every characteristic polynomial `charPoly M` is monic of degree `N`:
`UniDegLe (charPoly M) N` and `uniCoeff (charPoly M) N = 1`. -/
theorem charPoly_monic : {N : Nat} → (M : Mat R N) →
    UniDegLe (charPoly M) N ∧ uniCoeff (charPoly M) N = 1
  | 0, _ => by
      refine ⟨uniDegLe_constPoly 1, ?_⟩
      unfold uniCoeff charPoly det
      rw [Sparse.coefficient_eq_weightedSum]
      change Sparse.weightedSum _ (Sparse.constant 1) = 1
      rw [Sparse.weightedSum_constant]
      have eq0 : uniMonomial 0 = Monomial.zero 1 := rfl
      rw [ite_eq_left eq0, mul_one]
  | N + 1, M => by
      have hEntries : ∀ i j, UniDegLe (charPencil M i j) 1 := by
        intro i j
        unfold charPencil
        by_cases h : i = j
        · rw [ite_eq_left h]; exact uniDegLe_linear (M i j)
        · rw [ite_eq_right h]; exact uniDegLe_mono (Nat.zero_le 1) (uniDegLe_constPoly _)
      have hDeg : UniDegLe (charPoly M) (N + 1) :=
        uniDegLe_det_linear (charPencil M) hEntries
      refine ⟨hDeg, ?_⟩
      unfold uniCoeff charPoly det
      rw [Sparse.coefficient_eq_weightedSum, weightedSum_finSum_poly]
      change (altSign 0 * charPencil M 0 0 * det (minor (charPencil M) 0 0)).weightedSum _ +
        finSum (fun i : Fin N => (altSign i.succ.val * charPencil M i.succ 0 *
          det (minor (charPencil M) i.succ 0)).weightedSum _) = 1
      have headEq : (altSign 0 * charPencil M 0 0 * det (minor (charPencil M) 0 0)).weightedSum
          (fun m => if uniMonomial (N + 1) = m then 1 else 0) = 1 := by
        rw [altSign_zero, one_mul, ← Sparse.coefficient_eq_weightedSum]
        have hP00 : charPencil M 0 0 = varX - constPoly (M 0 0) := by
          unfold charPencil; rw [ite_eq_left rfl]
        have hMin : det (minor (charPencil M) 0 0) = charPoly (minor M 0 0) := by
          apply det_congr; intro r c
          unfold minor charPencil
          rw [skipIdx_zero, skipIdx_zero]
          by_cases h : r = c
          · rw [ite_eq_left (congrArg Fin.succ h), ite_eq_left h]
            dsimp only; rw [skipIdx_zero, skipIdx_zero]
          · rw [ite_eq_right (fun eq => h (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))), ite_eq_right h]
            dsimp only; rw [skipIdx_zero, skipIdx_zero]
        rw [hP00, hMin]
        have ih := charPoly_monic (minor M 0 0)
        have hTop := uniCoeff_mul_top (uniDegLe_linear (M 0 0)) ih.1
        have swapDeg : 1 + N = N + 1 := Nat.add_comm 1 N
        rw [swapDeg, uniCoeff_linear_one, ih.2, one_mul] at hTop
        exact hTop
      have tailZero : ∀ i : Fin N,
          (altSign i.succ.val * charPencil M i.succ 0 * det (minor (charPencil M) i.succ 0)).weightedSum
            (fun m => if uniMonomial (N + 1) = m then 1 else 0) = 0 := by
        intro i
        rw [← Sparse.coefficient_eq_weightedSum]
        have hPi0 : charPencil M i.succ 0 = constPoly (-M i.succ 0) := by
          unfold charPencil; rw [ite_eq_right (Fin.succ_ne_zero i)]
        have hDeg0 : UniDegLe (altSign i.succ.val * charPencil M i.succ 0) 0 := by
          rw [hPi0]
          have hSign : UniDegLe (altSign i.succ.val : UniPoly R) 0 := by
            unfold altSign
            by_cases h : i.succ.val % 2 = 0
            · rw [ite_eq_left h]; exact uniDegLe_constPoly 1
            · rw [ite_eq_right h]
              have eqNeg : (-1 : UniPoly R) = constPoly (-1) := by
                apply Sparse.ext_weightedSum; intro w
                change Sparse.weightedSum w (Sparse.neg (Sparse.constant 1)) =
                  Sparse.weightedSum w (Sparse.constant (-1))
                rw [Sparse.weightedSum_neg, Sparse.weightedSum_constant, Sparse.weightedSum_constant]
                ring0
              rw [eqNeg]; exact uniDegLe_constPoly (-1)
          exact uniDegLe_mul hSign (uniDegLe_constPoly _)
        have hDegMin : UniDegLe (det (minor (charPencil M) i.succ 0)) N :=
          uniDegLe_det_linear (minor (charPencil M) i.succ 0) (fun r c => hEntries _ _)
        have hProd : UniDegLe (altSign i.succ.val * charPencil M i.succ 0 *
            det (minor (charPencil M) i.succ 0)) N := by
          simpa only [Nat.zero_add] using uniDegLe_mul hDeg0 hDegMin
        exact hProd (N + 1) (Nat.lt_succ_self N)
      rw [headEq, finSum_congr tailZero, finSum_zero, add_zero]

set_option genInjectivity false in
/-- Extract `(m, e_m, phi)` from any nonzero univariate polynomial `p` so that
`e_m ≠ 0` and `p = X^m * (C e_m + X * phi)`. -/
structure LowestTermDecomp (R : Type) [Zero R] where
  /-- Order of vanishing `m` at `0`. -/
  order : Nat
  /-- Lowest nonzero coefficient `e_m ∈ R`. -/
  coeff : R
  /-- Higher-order quotient polynomial `phi : UniPoly R`. -/
  tail : UniPoly R

/-- Shift all monomial exponents in a term list down by `shift` (used when every exponent is `≥ shift`). -/
@[expose] def shiftTermsDown (shift : Nat) : List (Term R 1) → List (Term R 1)
  | [] => []
  | t :: rest => ⟨uniMonomial (uniDeg t.monomial - shift), t.coefficient⟩ :: shiftTermsDown shift rest

/-- Helper extracting the lowest nonzero term decomposition from a nonempty term list. -/
@[expose] def lowestTermDecompTerms : (ts : List (Term R 1)) → ts ≠ [] → LowestTermDecomp R
  | [], h => False.elim (h rfl)
  | first :: rest, _ =>
      let m := uniDeg first.monomial
      ⟨m, first.coefficient, Sparse.ofTerms (shiftTermsDown (m + 1) rest)⟩

/-- Extract the lowest nonzero term decomposition from any nonempty `p : UniPoly R`. -/
@[expose] def lowestTermDecomp (p : UniPoly R) (hNz : p.terms ≠ []) : LowestTermDecomp R :=
  lowestTermDecompTerms p.terms hNz

omit [CommRing R] [DecidableEq R] in
/-- Helper: every term above `uniMonomial m` has exponent strictly greater than `m`. -/
private theorem deg_gt_of_above {m : Nat} {terms : List (Term R 1)}
    (hAbove : Terms.Above (uniMonomial m) terms) :
    ∀ t ∈ terms, m < uniDeg t.monomial := by
  induction terms with
  | nil => intro _ hm; exact nomatch hm
  | cons first rest ih =>
      intro t ht
      cases ht with
      | head =>
          cases fm : first.monomial with
          | cons e tail =>
              cases tail
              have hLess := hAbove.1
              rw [fm] at hLess
              exact hLess.elim id (fun h => nomatch h.2)
      | tail _ hMem => exact ih hAbove.2 t hMem

/-- The extracted lowest coefficient is nonzero. -/
theorem lowestTermDecomp_coeff_ne_zero (p : UniPoly R) (hNz : p.terms ≠ []) :
    (lowestTermDecomp p hNz).coeff ≠ 0 := by
  cases p with
  | mk ts hCan =>
      cases ts with
      | nil => exact False.elim (hNz rfl)
      | cons first rest => exact hCan.1

/-- Algebraic factorization `p = X^m * (constPoly e_m + varX * phi)` for `lowestTermDecomp p`. -/
theorem lowestTermDecomp_eq (p : UniPoly R) (hNz : p.terms ≠ []) :
    p = (varX ^ (lowestTermDecomp p hNz).order) *
      (constPoly (lowestTermDecomp p hNz).coeff + varX * (lowestTermDecomp p hNz).tail) := by
  cases p with
  | mk ts hCan =>
      cases ts with
      | nil => exact False.elim (hNz rfl)
      | cons first rest =>
          apply Sparse.ext_weightedSum
          intro w
          have powVarX : ∀ (k : Nat) (w' : Monomial 1 → R),
              (varX (R := R) ^ k).weightedSum w' = w' (uniMonomial k) := by
            intro k
            induction k with
            | zero =>
                intro w'
                change (Sparse.constant (1 : R)).weightedSum w' = w' (uniMonomial 0)
                rw [Sparse.weightedSum_constant, one_mul]
                rfl
            | succ k ih =>
                intro w'
                rw [pow_succ]
                change Sparse.weightedSum w' (Sparse.mul (varX ^ k) varX) = _
                rw [Sparse.weightedSum_mul, ih]
                rw [weightedSum_varX]
                rfl
          have rhsEval :
              ((varX (R := R) ^ uniDeg first.monomial) *
                (constPoly first.coefficient +
                  varX * Sparse.ofTerms (shiftTermsDown (uniDeg first.monomial + 1) rest))).weightedSum w =
              first.coefficient * w first.monomial +
                Terms.weightedSum w rest := by
            change Sparse.weightedSum w (Sparse.mul (varX ^ uniDeg first.monomial)
                (Sparse.add (constPoly first.coefficient)
                  (Sparse.mul varX (Sparse.ofTerms (shiftTermsDown (uniDeg first.monomial + 1) rest))))) = _
            rw [Sparse.weightedSum_mul, powVarX, Sparse.weightedSum_add,
              constPoly, Sparse.weightedSum_constant, Sparse.weightedSum_mul, weightedSum_varX,
              Sparse.weightedSum_ofTerms]
            have hFirst : Monomial.add (uniMonomial (uniDeg first.monomial)) (Monomial.zero 1) =
                first.monomial := by
              cases first.monomial with
              | cons e tail =>
                  cases tail
                  exact congrArg (fun a => Monomial.cons a .nil) (Nat.add_zero e)
            rw [hFirst]
            congr 1
            have hAbove := deg_gt_of_above (m := uniDeg first.monomial) (by
              have hMon : uniMonomial (uniDeg first.monomial) = first.monomial := by
                cases first.monomial with | cons e tail => cases tail; rfl
              rw [hMon]; exact hCan.2.1)
            clear hCan hNz
            induction rest with
            | nil => rfl
            | cons t ts ih =>
                change t.coefficient * w (Monomial.add (uniMonomial (uniDeg first.monomial))
                    (Monomial.add (uniMonomial 1) (uniMonomial (uniDeg t.monomial - (uniDeg first.monomial + 1))))) +
                  Terms.weightedSum _ (shiftTermsDown (uniDeg first.monomial + 1) ts) =
                  t.coefficient * w t.monomial + Terms.weightedSum w ts
                have hGt : uniDeg first.monomial < uniDeg t.monomial := hAbove t (List.Mem.head _)
                have hMon : Monomial.add (uniMonomial (uniDeg first.monomial))
                    (Monomial.add (uniMonomial 1) (uniMonomial (uniDeg t.monomial - (uniDeg first.monomial + 1)))) =
                    t.monomial := by
                  cases tm : t.monomial with
                  | cons e tail =>
                      cases tail
                      rw [tm] at hGt
                      have hGt' : uniDeg first.monomial < e := hGt
                      exact congrArg (fun a => Monomial.cons a .nil) (by
                        change uniDeg first.monomial + (1 + (e - (uniDeg first.monomial + 1))) = e
                        omega0)
                rw [hMon, ih (fun x hx => hAbove x (List.Mem.tail _ hx))]
          exact rhsEval.symm

/-- If `(1 : R) ≠ 0`, then `charPoly M` has a nonempty term list. -/
theorem charPoly_terms_ne_nil {N : Nat} (M : Mat R N) (hOne : (1 : R) ≠ 0) :
    (charPoly M).terms ≠ [] := by
  intro hNil
  have h1 := (charPoly_monic M).2
  unfold uniCoeff Sparse.coefficient at h1
  rw [hNil] at h1
  exact hOne h1.symm

/-- Helper: if the lowest term of a canonical `p` has order `≥ N`, then every coefficient `< N` is `0`. -/
private theorem coeff_zero_of_lt_lowestOrder (p : UniPoly R) (hNz : p.terms ≠ [])
    {e : Nat} (hLt : e < (lowestTermDecomp p hNz).order) :
    p.coefficient (uniMonomial e) = 0 := by
  cases p with
  | mk ts hCan =>
      cases ts with
      | nil => exact False.elim (hNz rfl)
      | cons first rest =>
          have hLess : Monomial.Less (uniMonomial e) first.monomial := by
            have hLt' : e < uniDeg first.monomial := hLt
            cases fm : first.monomial with
            | cons a ta =>
                cases ta
                rw [fm] at hLt'
                exact Or.inl hLt'
          have hAbove : Terms.Above (uniMonomial e) (first :: rest) :=
            ⟨hLess, Terms.above_trans hLess hCan.2.1⟩
          exact Terms.coefficient_zero_of_above (uniMonomial e) (first :: rest) hAbove

/-- If the lowest term of `charPoly M` has order `≥ N`, then `charPoly M = varX ^ N`. -/
theorem charPoly_eq_pow_of_order_ge {N : Nat} (M : Mat R N) (hOne : (1 : R) ≠ 0)
    (hGe : N ≤ (lowestTermDecomp (charPoly M) (charPoly_terms_ne_nil M hOne)).order) :
    charPoly M = varX ^ N := by
  have hMonic := charPoly_monic M
  apply Sparse.ext
  intro m
  cases m with
  | cons e tail =>
      cases tail
      have hPowCoeff : (varX (R := R) ^ N).coefficient (uniMonomial e) = if e = N then 1 else 0 := by
        rw [Sparse.coefficient_eq_weightedSum]
        have powVarX : ∀ (k : Nat) (w' : Monomial 1 → R),
            (varX (R := R) ^ k).weightedSum w' = w' (uniMonomial k) := by
          intro k
          induction k with
          | zero =>
              intro w'
              change (Sparse.constant (1 : R)).weightedSum w' = w' (uniMonomial 0)
              rw [Sparse.weightedSum_constant, one_mul]; rfl
          | succ k ih =>
              intro w'
              rw [pow_succ]
              change Sparse.weightedSum w' (Sparse.mul (varX ^ k) varX) = _
              rw [Sparse.weightedSum_mul, ih, weightedSum_varX]; rfl
        rw [powVarX]
        by_cases h : e = N
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have ne1 : uniMonomial e ≠ uniMonomial N := fun eq => h (congrArg uniDeg eq)
          rw [ite_eq_right ne1, ite_eq_right h]
      change (charPoly M).coefficient (uniMonomial e) = (varX (R := R) ^ N).coefficient (uniMonomial e)
      rw [hPowCoeff]
      by_cases hEq : e = N
      · subst hEq
        rw [ite_eq_left rfl]
        exact hMonic.2
      · rw [ite_eq_right hEq]
        by_cases hGt : N < e
        · exact hMonic.1 e hGt
        · exact coeff_zero_of_lt_lowestOrder (charPoly M) (charPoly_terms_ne_nil M hOne) (by omega0)

end CayleyHamilton

end Purelib.Algebra.Radical.CharPoly
