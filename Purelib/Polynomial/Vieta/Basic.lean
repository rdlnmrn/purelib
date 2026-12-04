module

public import Purelib.Data.Fin.Bijection.Transposition
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Multivariate.Sparse.Ring
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Multivariate.Gaussian.Avoidance
public import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Fin.Bijection.Generated.Decomposition
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Vieta elementary symmetric polynomials and root-space maps

Vieta's map sends a finite tuple of roots `(r_0, ..., r_(n-1))` to the
non-leading coefficients `(a_0, ..., a_(n-1))` of the monic polynomial
`G_n(z, a) = z^n + a_(n-1) z^(n-1) + ... + a_0 = prod_k (z - r_k)`. Both the
scalar map and its symbolic `Sparse` polynomial presentation are constructed
uniformly in `n`, together with full `S_n` permutation invariance and the
Vandermonde discriminant polynomial.
-/

public section

namespace Purelib.Polynomial.Vieta

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Transposition
open Purelib.Data.Fin.Bijection.Action.Generated (Word star decompositionWord decompositionWord_bijection)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Coefficient
open Purelib.Data.Gaussian.Basic (point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Gaussian.Avoidance (descendingCoeffs powerSum eval_descendingCoeffs)

/-- Finite product `∏_{k=0}^{n-1} f k` in any commutative ring. -/
@[expose] def finProd {R : Type} [CommRing R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => 1
  | _ + 1, f => f 0 * finProd (fun i => f i.succ)

/-- Pointwise equal factors give equal finite products. -/
theorem finProd_congr {R : Type} [CommRing R] :
    {n : Nat} → {f g : Fin n → R} → (∀ i, f i = g i) → finProd f = finProd g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, eq =>
      congrArg₂ (· * ·) (eq 0) (finProd_congr (fun i => eq i.succ))

/-- Replacing one entry of a finite product exchanges the outer scalar with that slot. -/
private theorem finProd_replace {R : Type} [CommRing R] :
    {n : Nat} → (f : Fin n → R) → (j : Fin n) → (a b : R) →
    b * finProd (fun k => if k = j then a else f k) =
      a * finProd (fun k => if k = j then b else f k)
  | 0, _, j, _, _ => Fin.elim0 j
  | _ + 1, f, j, a, b => by
      refine Fin.cases ?_ ?_ j
      · change b * ((if (0 : Fin _) = 0 then a else f 0) *
            finProd (fun i => if i.succ = (0 : Fin _) then a else f i.succ)) =
          a * ((if (0 : Fin _) = 0 then b else f 0) *
            finProd (fun i => if i.succ = (0 : Fin _) then b else f i.succ))
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have tailEq : finProd (fun i => if i.succ = (0 : Fin _) then a else f i.succ) =
            finProd (fun i => if i.succ = (0 : Fin _) then b else f i.succ) := by
          apply finProd_congr
          intro i
          have ne0 : i.succ ≠ 0 := fun h => Nat.noConfusion (congrArg Fin.val h)
          rw [ite_eq_right ne0, ite_eq_right ne0]
        rw [tailEq]
        ring0
      · intro j'
        have ne0 : (0 : Fin _) ≠ j'.succ := fun h => Nat.noConfusion (congrArg Fin.val h)
        change b * ((if (0 : Fin _) = j'.succ then a else f 0) *
            finProd (fun i => if i.succ = j'.succ then a else f i.succ)) =
          a * ((if (0 : Fin _) = j'.succ then b else f 0) *
            finProd (fun i => if i.succ = j'.succ then b else f i.succ))
        rw [ite_eq_right ne0, ite_eq_right ne0]
        have tailA : finProd (fun i => if i.succ = j'.succ then a else f i.succ) =
            finProd (fun i => if i = j' then a else f i.succ) := by
          apply finProd_congr; intro i
          by_cases h : i = j'
          · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
          · have hs : i.succ ≠ j'.succ := fun eq => h (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))
            rw [ite_eq_right hs, ite_eq_right h]
        have tailB : finProd (fun i => if i.succ = j'.succ then b else f i.succ) =
            finProd (fun i => if i = j' then b else f i.succ) := by
          apply finProd_congr; intro i
          by_cases h : i = j'
          · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
          · have hs : i.succ ≠ j'.succ := fun eq => h (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))
            rw [ite_eq_right hs, ite_eq_right h]
        rw [tailA, tailB]
        calc
          b * (f 0 * finProd (fun i => if i = j' then a else f i.succ)) =
              f 0 * (b * finProd (fun i => if i = j' then a else f i.succ)) := by ring0
          _ = f 0 * (a * finProd (fun i => if i = j' then b else f i.succ)) := by
              rw [finProd_replace (fun i => f i.succ) j' a b]
          _ = a * (f 0 * finProd (fun i => if i = j' then b else f i.succ)) := by ring0

/-- Swapping index `0` with `j'.succ` preserves a finite product. -/
private theorem finProd_swap_zero {R : Type} [CommRing R] {m : Nat} (f : Fin (m + 1) → R) (j' : Fin m) :
    finProd (fun k => f (swapIndices 0 j'.succ k)) = finProd f := by
  change f (swapIndices 0 j'.succ 0) * finProd (fun k => f (swapIndices 0 j'.succ k.succ)) =
    f 0 * finProd (fun k => f k.succ)
  rw [swapIndices_left]
  have tailSwap : finProd (fun k => f (swapIndices 0 j'.succ k.succ)) =
      finProd (fun k => if k = j' then f 0 else f k.succ) := by
    apply finProd_congr; intro k
    by_cases h : k = j'
    · subst h; rw [swapIndices_right, ite_eq_left rfl]
    · have ne0 : k.succ ≠ 0 := fun eq => Nat.noConfusion (congrArg Fin.val eq)
      have neJ : k.succ ≠ j'.succ := fun eq => h (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))
      rw [swapIndices_of_ne ne0 neJ, ite_eq_right h]
  have tailOrig : finProd (fun k => f k.succ) =
      finProd (fun k => if k = j' then f j'.succ else f k.succ) := by
    apply finProd_congr; intro k
    by_cases h : k = j'
    · subst h; rw [ite_eq_left rfl]
    · rw [ite_eq_right h]
  rw [tailSwap, tailOrig]
  exact finProd_replace (fun k => f k.succ) j' (f 0) (f j'.succ)

/-- Swapping any two indices preserves a finite product. -/
theorem finProd_swap {R : Type} [CommRing R] :
    {n : Nat} → (f : Fin n → R) → (i j : Fin n) →
    finProd (fun k => f (swapIndices i j k)) = finProd f
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, f, i, j => by
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · apply finProd_congr; intro k
          by_cases h : k = 0
          · subst h; rw [swapIndices_left]
          · rw [swapIndices_of_ne h h]
        · intro j'; exact finProd_swap_zero f j'
      · intro i'
        refine Fin.cases ?_ ?_ j
        · have sym : finProd (fun k => f (swapIndices i'.succ 0 k)) =
              finProd (fun k => f (swapIndices 0 i'.succ k)) :=
            finProd_congr (fun k => congrArg f (swap_symm i'.succ 0 k))
          rw [sym]
          exact finProd_swap_zero f i'
        · intro j'
          have neI : (0 : Fin _) ≠ i'.succ := fun eq => Nat.noConfusion (congrArg Fin.val eq)
          have neJ : (0 : Fin _) ≠ j'.succ := fun eq => Nat.noConfusion (congrArg Fin.val eq)
          change f (swapIndices i'.succ j'.succ 0) *
              finProd (fun k => f (swapIndices i'.succ j'.succ k.succ)) =
            f 0 * finProd (fun k => f k.succ)
          rw [swapIndices_of_ne neI neJ]
          apply congrArg (f 0 * ·)
          have tailEq : finProd (fun k => f (swapIndices i'.succ j'.succ k.succ)) =
              finProd (fun k => f (swapIndices i' j' k).succ) := by
            apply finProd_congr; intro k
            by_cases hi : k = i'
            · subst hi; rw [swapIndices_left, swapIndices_left]
            · by_cases hj : k = j'
              · subst hj; rw [swapIndices_right, swapIndices_right]
              · have hsi : k.succ ≠ i'.succ := fun eq => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))
                have hsj : k.succ ≠ j'.succ := fun eq => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val eq)))
                rw [swapIndices_of_ne hsi hsj, swapIndices_of_ne hi hj]
          rw [tailEq]
          exact finProd_swap (fun k => f k.succ) i' j'

/-- Any finite bijection preserves a finite product over any commutative ring. -/
theorem finProd_perm {R : Type} [CommRing R] :
    {n : Nat} → (f : Fin n → R) → (perm : Bijection n n) →
    finProd (fun k => f (perm.forward k)) = finProd f
  | 0, _, _ => rfl
  | m + 1, f, perm => by
      have decomp := decompositionWord_bijection (0 : Fin (m + 1)) perm
      have step : ∀ (w : Word (m + 1)) (g : Fin (m + 1) → R),
          finProd (fun k => g ((Word.bijection (star 0) w).forward k)) = finProd g := by
        intro w
        induction w with
        | nil =>
            intro g
            apply finProd_congr; intro k
            exact congrArg g (Bijection.identity_forward (m + 1) k)
        | cons entry rest ih =>
            intro g
            cases entry with
            | mk idx dir =>
                have compEq : finProd (fun k => g ((Word.bijection (star 0) ((idx, dir) :: rest)).forward k)) =
                  finProd (fun k => g ((Word.bijection (star 0) rest).forward (swapIndices 0 idx k))) := by
                  apply finProd_congr; intro k
                  cases dir <;> rfl
                rw [compEq, finProd_swap (fun k => g ((Word.bijection (star 0) rest).forward k)) 0 idx]
                exact ih g
      rw [finProd_congr (fun k => congrArg f (decomp k).symm)]
      exact step (decompositionWord 0 perm) f

/-- A finite product over `Coefficient` is nonzero iff every factor is nonzero. -/
theorem finProd_ne_zero_iff :
    {n : Nat} → (f : Fin n → Coefficient) → (finProd f ≠ 0 ↔ ∀ k, f k ≠ 0)
  | 0, _ => ⟨fun _ k => Fin.elim0 k, fun _ => by change (1 : Coefficient) ≠ 0; decide⟩
  | _ + 1, f => by
      constructor
      · intro prodNe k
        have h0 : f 0 ≠ 0 := fun z => prodNe (by change f 0 * _ = 0; rw [z, zero_mul])
        have hTail : finProd (fun i => f i.succ) ≠ 0 :=
          fun z => prodNe (by change f 0 * _ = 0; rw [z, mul_zero])
        exact Fin.cases h0 (fun i => (finProd_ne_zero_iff (fun j => f j.succ)).mp hTail i) k
      · intro allNe
        have h0 := allNe 0
        have hTail := (finProd_ne_zero_iff (fun j => f j.succ)).mpr (fun i => allNe i.succ)
        exact Purelib.Data.Gaussian.Field.mul_ne_zero_direct h0 hTail

/-- Read coefficient `k` of a monic degree-`n` polynomial given its non-leading coefficients `c`. -/
@[expose] def monicCoeff {R : Type} [Zero R] [One R] {n : Nat} (c : Fin n → R) (k : Nat) : R :=
  if h : k < n then c ⟨k, h⟩
  else if k = n then 1
  else 0

/-- Multiply a monic degree-`n` coefficient vector by `(z - r)` to obtain a monic degree-`(n+1)` vector. -/
@[expose] def vietaStep {R : Type} [CommRing R] {n : Nat} (r : R) (c : Fin n → R) : Fin (n + 1) → R :=
  fun k => (if k.val = 0 then 0 else monicCoeff c (k.val - 1)) - r * monicCoeff c k.val

/-- Vieta's elementary symmetric coefficients over any commutative ring. -/
@[expose] def vietaCoeffsRing {R : Type} [CommRing R] : {n : Nat} → (Fin n → R) → (Fin n → R)
  | 0, _ => Fin.elim0
  | _ + 1, roots => vietaStep (roots 0) (vietaCoeffsRing (fun i => roots i.succ))

/-- Scalar Vieta map sending Gaussian roots `(r_0, ..., r_(n-1))` to monic polynomial coefficients. -/
@[expose] def vietaCoeffs {n : Nat} (roots : Fin n → Coefficient) : Fin n → Coefficient :=
  vietaCoeffsRing roots

/-- Symbolic multivariate Vieta polynomials in `Sparse Coefficient n`. -/
@[expose] def vietaSparse (n : Nat) : Fin n → Sparse Coefficient n :=
  vietaCoeffsRing (fun i => Sparse.atom i)

/-- Ring homomorphisms commute with `monicCoeff`. -/
private theorem map_monicCoeff {R S : Type} [Zero R] [One R] [Zero S] [One S]
    (phi : R → S) (mapZero : phi 0 = 0) (mapOne : phi 1 = 1) {n : Nat} (c : Fin n → R) (k : Nat) :
    phi (monicCoeff c k) = monicCoeff (fun i => phi (c i)) k := by
  unfold monicCoeff
  by_cases h1 : k < n
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : k = n
    · rw [ite_eq_left h2, ite_eq_left h2]; exact mapOne
    · rw [ite_eq_right h2, ite_eq_right h2]; exact mapZero

/-- Pointwise equal root vectors produce identical Vieta coefficients. -/
theorem vietaCoeffsRing_congr {R : Type} [CommRing R] :
    {n : Nat} → {f g : Fin n → R} → (∀ i, f i = g i) → ∀ j, vietaCoeffsRing f j = vietaCoeffsRing g j
  | 0, _, _, _, j => Fin.elim0 j
  | m + 1, f, g, eq, j => by
      unfold vietaCoeffsRing vietaStep
      have eq0 := eq 0
      have eqTail : ∀ i, vietaCoeffsRing (fun k => f k.succ) i = vietaCoeffsRing (fun k => g k.succ) i :=
        vietaCoeffsRing_congr (fun k => eq k.succ)
      have mcCongr : ∀ k, monicCoeff (vietaCoeffsRing (fun i => f i.succ)) k =
          monicCoeff (vietaCoeffsRing (fun i => g i.succ)) k := by
        intro k
        unfold monicCoeff
        by_cases h1 : k < m
        · rw [dite_eq_left h1, dite_eq_left h1, eqTail]
        · rw [dite_eq_right h1, dite_eq_right h1]
      rw [eq0, mcCongr j.val]
      by_cases hj : j.val = 0
      · rw [ite_eq_left hj, ite_eq_left hj]
      · rw [ite_eq_right hj, ite_eq_right hj, mcCongr (j.val - 1)]

/-- Evaluating `vietaSparse n k` at `roots` gives `vietaCoeffs roots k`. -/
theorem eval_vietaSparse {n : Nat} (roots : Fin n → Coefficient) (k : Fin n) :
    (vietaSparse n k).eval roots = vietaCoeffs roots k := by
  suffices ∀ {m : Nat} (f : Fin m → Sparse Coefficient n) (j : Fin m),
      (vietaCoeffsRing f j).eval roots = vietaCoeffsRing (fun i => (f i).eval roots) j by
    have h := this (fun i : Fin n => Sparse.atom i) k
    exact h.trans (vietaCoeffsRing_congr (fun i => Sparse.eval_atom roots i) k)
  intro m
  induction m with
  | zero => intro _ j; exact Fin.elim0 j
  | succ m ih =>
      intro f j
      unfold vietaCoeffsRing vietaStep
      change Sparse.eval roots (Sparse.add _ (Sparse.neg (Sparse.mul _ _))) = _
      rw [Sparse.eval_add, Sparse.eval_neg, Sparse.eval_mul]
      have hSub : ∀ a b : Coefficient, a + -(b) = a - b := fun a b => by ring1
      rw [hSub]
      have hEval0 : Sparse.eval roots (0 : Sparse Coefficient n) = 0 := Sparse.eval_zero roots
      have hEval1 : Sparse.eval roots (1 : Sparse Coefficient n) = 1 := Sparse.eval_constant roots 1
      have mcStep : ∀ t, monicCoeff (fun i => (vietaCoeffsRing (fun q => f q.succ) i).eval roots) t =
          monicCoeff (vietaCoeffsRing (fun q => (f q.succ).eval roots)) t := by
        intro t
        unfold monicCoeff
        by_cases h1 : t < m
        · rw [dite_eq_left h1, dite_eq_left h1]; exact ih (fun q => f q.succ) ⟨t, h1⟩
        · rw [dite_eq_right h1, dite_eq_right h1]
      rw [map_monicCoeff (Sparse.eval roots) hEval0 hEval1 _ j.val, mcStep j.val]
      by_cases hj : j.val = 0
      · rw [ite_eq_left hj, ite_eq_left hj, hEval0]
      · rw [ite_eq_right hj, ite_eq_right hj,
          map_monicCoeff (Sparse.eval roots) hEval0 hEval1 _ (j.val - 1), mcStep (j.val - 1)]

/-- Generic monic dense polynomial `G_n(z, c) = z^n + ∑_{k=0}^{n-1} c_k z^k`. -/
@[expose] def monicPoly {n : Nat} (c : Fin n → Coefficient) : CoefficientPolynomial :=
  DensePolynomial.mk (descendingCoeffs (monicCoeff c) n)

/-- Evaluating `monicPoly c` at `z` equals `powerSum (monicCoeff c) z n`. -/
theorem eval_monicPoly {n : Nat} (c : Fin n → Coefficient) (z : Coefficient) :
    (monicPoly c).eval z = powerSum (monicCoeff c) z n :=
  eval_descendingCoeffs (monicCoeff c) n z

/-- Recurrence relating `powerSum` after one `vietaStep` to multiplication by `(z - r)`. -/
private theorem powerSum_vietaStep {n : Nat} (r : Coefficient) (c : Fin n → Coefficient) (z : Coefficient) :
    (k : Nat) → k ≤ n →
    powerSum (fun j => (if j = 0 then 0 else monicCoeff c (j - 1)) - r * monicCoeff c j) z k =
      (z - r) * powerSum (monicCoeff c) z k - monicCoeff c k * z ^ (k + 1)
  | 0, _ => by
      change ((if (0 : Nat) = 0 then 0 else monicCoeff c 0) - r * monicCoeff c 0) =
        (z - r) * monicCoeff c 0 - monicCoeff c 0 * z ^ 1
      rw [ite_eq_left rfl]
      ring1
  | k + 1, hk => by
      change ((if k + 1 = 0 then 0 else monicCoeff c k) - r * monicCoeff c (k + 1)) * z ^ (k + 1) +
        powerSum (fun j => (if j = 0 then 0 else monicCoeff c (j - 1)) - r * monicCoeff c j) z k =
        (z - r) * (monicCoeff c (k + 1) * z ^ (k + 1) + powerSum (monicCoeff c) z k) -
          monicCoeff c (k + 1) * z ^ (k + 2)
      rw [ite_eq_right (Nat.succ_ne_zero k), powerSum_vietaStep r c z k (Nat.le_of_succ_le hk)]
      ring1

/-- Evaluating `monicPoly (vietaStep r c)` multiplies `(monicPoly c).eval z` by `(z - r)`. -/
theorem eval_monicPoly_vietaStep {n : Nat} (r : Coefficient) (c : Fin n → Coefficient) (z : Coefficient) :
    (monicPoly (vietaStep r c)).eval z = (z - r) * (monicPoly c).eval z := by
  rw [eval_monicPoly, eval_monicPoly]
  have topCoeff : monicCoeff (vietaStep r c) (n + 1) = 1 := by
    unfold monicCoeff
    rw [dite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  have lowerEq : ∀ k, k ≤ n → powerSum (monicCoeff (vietaStep r c)) z k =
      powerSum (fun j => (if j = 0 then 0 else monicCoeff c (j - 1)) - r * monicCoeff c j) z k := by
    intro k
    induction k with
    | zero =>
        intro _
        change monicCoeff (vietaStep r c) 0 = _
        unfold monicCoeff
        rw [dite_eq_left (Nat.zero_lt_succ n)]
        rfl
    | succ m ih =>
        intro hm
        change monicCoeff (vietaStep r c) (m + 1) * z ^ (m + 1) + powerSum _ z m =
          _ * z ^ (m + 1) + powerSum _ z m
        rw [ih (Nat.le_of_succ_le hm)]
        unfold monicCoeff
        rw [dite_eq_left (Nat.lt_succ_of_le hm)]
        rfl
  change monicCoeff (vietaStep r c) (n + 1) * z ^ (n + 1) + powerSum (monicCoeff (vietaStep r c)) z n = _
  rw [topCoeff, one_mul, lowerEq n (Nat.le_refl n), powerSum_vietaStep r c z n (Nat.le_refl n)]
  have mcTop : monicCoeff c n = 1 := by
    unfold monicCoeff
    rw [dite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  rw [mcTop]
  ring1

/-- Evaluating `monicPoly (vietaCoeffs roots)` at `z` equals `∏_{k=0}^{n-1} (z - roots k)`. -/
theorem eval_monicPoly_vietaCoeffs :
    {n : Nat} → (roots : Fin n → Coefficient) → (z : Coefficient) →
    (monicPoly (vietaCoeffs roots)).eval z = finProd (fun k => z - roots k)
  | 0, _, _ => by
      rw [eval_monicPoly]
      change monicCoeff (vietaCoeffs Fin.elim0) 0 = 1
      unfold monicCoeff
      rw [dite_eq_right (Nat.not_lt_zero 0), ite_eq_left rfl]
  | _ + 1, roots, z => by
      change (monicPoly (vietaStep (roots 0) (vietaCoeffs (fun i => roots i.succ)))).eval z =
        (z - roots 0) * finProd (fun i => z - roots i.succ)
      rw [eval_monicPoly_vietaStep, eval_monicPoly_vietaCoeffs (fun i => roots i.succ) z]

/-- Permuting the roots preserves the monic polynomial evaluation pointwise. -/
theorem eval_monicPoly_vietaCoeffs_perm {n : Nat} (roots : Fin n → Coefficient)
    (perm : Bijection n n) (z : Coefficient) :
    (monicPoly (vietaCoeffs (fun k => roots (perm.forward k)))).eval z =
      (monicPoly (vietaCoeffs roots)).eval z := by
  rw [eval_monicPoly_vietaCoeffs, eval_monicPoly_vietaCoeffs]
  exact finProd_perm (fun k => z - roots k) perm

/-- Distinct Gaussian-rational test points `point 0 0, ..., point (k-1) 0` for uniqueness. -/
private def natPoints : Nat → List Coefficient
  | 0 => []
  | k + 1 => point ((k : Nat) : Rational) 0 :: natPoints k

private theorem natPoints_length : (k : Nat) → (natPoints k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (natPoints_length k)

private theorem natPoints_mem_lt : (k : Nat) → ∀ z ∈ natPoints k, z.re < ((k : Nat) : Rational)
  | 0, _, mem => nomatch mem
  | k + 1, z, mem => by
      cases mem with
      | head => exact Purelib.Data.Rat.Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self k)
      | tail _ h =>
          exact (natPoints_mem_lt k z h).trans
            (Purelib.Data.Rat.Fraction.Cast.Order.natCast_lt_direct (Nat.lt_succ_self k))

private theorem natPoints_nodup : (k : Nat) → (natPoints k).Nodup
  | 0 => List.Pairwise.nil
  | k + 1 => by
      apply List.pairwise_cons.mpr
      refine ⟨?_, natPoints_nodup k⟩
      intro z mem eqZ
      have lt := natPoints_mem_lt k z mem
      have reEq : z.re = ((k : Nat) : Rational) := congrArg (fun p : Coefficient => p.re) eqZ.symm
      rw [reEq] at lt
      exact lt_irrefl _ lt

/-- A dense Gaussian polynomial vanishing at every point is zero (`isZero = true`). -/
theorem isZero_of_eval_eq_zero (p : CoefficientPolynomial) (allZero : ∀ z, p.eval z = 0) :
    p.isZero = true := by
  cases hz : p.isZero with
  | true => rfl
  | false =>
      exfalso
      let pts := natPoints p.degreeCount
      have bound := Purelib.Polynomial.Dense.RootBound.Extensionality.nodup_zeros_length_lt_degreeCount
        p hz pts (natPoints_nodup p.degreeCount) (fun z _ => allZero z)
      rw [natPoints_length] at bound
      exact Nat.lt_irrefl _ bound

/-- Two monic coefficient vectors with equal `monicPoly` evaluations are identical. -/
theorem monicPoly_injective {n : Nat} {c₁ c₂ : Fin n → Coefficient}
    (eqEval : ∀ z, (monicPoly c₁).eval z = (monicPoly c₂).eval z) :
    ∀ k : Fin n, c₁ k = c₂ k := by
  have coeffDiffZero : ∀ d, (f : Nat → Coefficient) →
      (∀ z, powerSum f z d = 0) → ∀ j, j ≤ d → f j = 0 := by
    intro d
    induction d with
    | zero =>
        intro f allZ j hj
        have j0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst j0
        exact allZ 0
    | succ d ih =>
        intro f allZ
        have pZero : (DensePolynomial.mk (descendingCoeffs f (d + 1))).isZero = true := by
          apply isZero_of_eval_eq_zero
          intro z
          rw [eval_descendingCoeffs]
          exact allZ z
        have topZero : f (d + 1) = 0 := by
          by_cases h : f (d + 1) = 0
          · exact h
          · exfalso
            have normNonempty : (DensePolynomial.mk (descendingCoeffs f (d + 1))).isZero = false := by
              change (DensePolynomial.mk (f (d + 1) :: descendingCoeffs f d)).normalize.coeffs.isEmpty = false
              rw [DensePolynomial.normalize_coeffs,
                Purelib.Data.List.DropWhile.cons_of_false (fun v : Coefficient => decide (v = 0))
                  (f (d + 1)) (descendingCoeffs f d) (decide_eq_false h)]
              rfl
            rw [pZero] at normNonempty
            exact Bool.noConfusion normNonempty
        have lowerZero : ∀ z, powerSum f z d = 0 := by
          intro z
          have hz := allZ z
          change f (d + 1) * z ^ (d + 1) + powerSum f z d = 0 at hz
          rw [topZero, zero_mul, zero_add] at hz
          exact hz
        intro j hj
        by_cases top : j = d + 1
        · subst top; exact topZero
        · exact ih f lowerZero j (by omega0)
  intro k
  have diffFunZero : ∀ z, powerSum (fun j => monicCoeff c₁ j - monicCoeff c₂ j) z n = 0 := by
    intro z
    have subPow : ∀ m, powerSum (fun j => monicCoeff c₁ j - monicCoeff c₂ j) z m =
        powerSum (monicCoeff c₁) z m - powerSum (monicCoeff c₂) z m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
          change (monicCoeff c₁ (m + 1) - monicCoeff c₂ (m + 1)) * z ^ (m + 1) + _ =
            (monicCoeff c₁ (m + 1) * z ^ (m + 1) + _) - (monicCoeff c₂ (m + 1) * z ^ (m + 1) + _)
          rw [ihm]; ring1
    rw [subPow n, ← eval_monicPoly, ← eval_monicPoly, eqEval z, sub_self]
  have atK := coeffDiffZero n (fun j => monicCoeff c₁ j - monicCoeff c₂ j) diffFunZero k.val (Nat.le_of_lt k.isLt)
  unfold monicCoeff at atK
  rw [dite_eq_left k.isLt, dite_eq_left k.isLt] at atK
  have h : c₁ k = c₁ k - c₂ k + c₂ k := by ring1
  rw [atK, zero_add] at h
  exact h

/-- Vieta's elementary symmetric coefficients are invariant under every finite permutation. -/
theorem vietaCoeffs_perm {n : Nat} (roots : Fin n → Coefficient) (perm : Bijection n n) (k : Fin n) :
    vietaCoeffs (fun i => roots (perm.forward i)) k = vietaCoeffs roots k :=
  monicPoly_injective (eval_monicPoly_vietaCoeffs_perm roots perm) k

/-- Symbolic Vandermonde difference product `∏_{j < k} (x_j - x_k)` over `Sparse Coefficient n`. -/
@[expose] def pairDiffProduct (n : Nat) (j : Fin n) : Nat → Sparse Coefficient n
  | 0 => Sparse.constant 1
  | m + 1 =>
      if h : m < n then
        if j.val < m then
          Sparse.mul (Sparse.sub (Sparse.atom j) (Sparse.atom ⟨m, h⟩)) (pairDiffProduct n j m)
        else pairDiffProduct n j m
      else pairDiffProduct n j m

/-- Full symbolic Vandermonde polynomial `∏_{0 ≤ j < k < n} (x_j - x_k)` in `Sparse Coefficient n`. -/
@[expose] def discriminantAux (n : Nat) : Nat → Sparse Coefficient n
  | 0 => Sparse.constant 1
  | j + 1 =>
      if h : j < n then
        Sparse.mul (pairDiffProduct n ⟨j, h⟩ n) (discriminantAux n j)
      else discriminantAux n j

/-- The symbolic Vandermonde polynomial in `n` root variables. -/
@[expose] def discriminantSparse (n : Nat) : Sparse Coefficient n :=
  discriminantAux n n

/-- Evaluating `pairDiffProduct n j m` is nonzero iff `roots j ≠ roots k` for all `j < k < m`. -/
private theorem eval_pairDiffProduct_ne_zero {n : Nat} (roots : Fin n → Coefficient) (j : Fin n) :
    (m : Nat) → m ≤ n →
    ((pairDiffProduct n j m).eval roots ≠ 0 ↔
      ∀ k : Fin n, j.val < k.val → k.val < m → roots j ≠ roots k)
  | 0, _ => by
      constructor
      · intro _ k _ hk; exact False.elim (Nat.not_lt_zero _ hk)
      · intro _
        change (Sparse.constant (1 : Coefficient)).eval roots ≠ 0
        rw [Sparse.eval_constant]; decide
  | m + 1, hm => by
      have hmLt : m < n := Nat.lt_of_succ_le hm
      have stepUnfold : pairDiffProduct n j (m + 1) =
          if j.val < m then
            Sparse.mul (Sparse.sub (Sparse.atom j) (Sparse.atom ⟨m, hmLt⟩)) (pairDiffProduct n j m)
          else pairDiffProduct n j m := by
        change (if h : m < n then
          if j.val < m then Sparse.mul (Sparse.sub (Sparse.atom j) (Sparse.atom ⟨m, h⟩)) (pairDiffProduct n j m)
          else pairDiffProduct n j m else pairDiffProduct n j m) = _
        rw [dite_eq_left hmLt]
      rw [stepUnfold]
      by_cases hjm : j.val < m
      · rw [ite_eq_left hjm, Sparse.eval_mul, Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_atom]
        have ih := eval_pairDiffProduct_ne_zero roots j m (Nat.le_of_succ_le hm)
        constructor
        · intro prodNe k hjk hkm
          have diffNe : roots j - roots ⟨m, hmLt⟩ ≠ 0 :=
            fun z => prodNe (by rw [z, zero_mul])
          have prevNe : (pairDiffProduct n j m).eval roots ≠ 0 :=
            fun z => prodNe (by rw [z, mul_zero])
          by_cases eqM : k.val = m
          · have hkEq : k = ⟨m, hmLt⟩ := Fin.ext eqM
            subst hkEq
            intro eqR
            exact diffNe (by rw [eqR, sub_self])
          · exact ih.mp prevNe k hjk (by omega0)
        · intro allNe
          have diffNe : roots j - roots ⟨m, hmLt⟩ ≠ 0 := by
            intro z
            have eqR : roots j = roots ⟨m, hmLt⟩ := by
              have h : roots j = roots j - roots ⟨m, hmLt⟩ + roots ⟨m, hmLt⟩ := by ring1
              rw [z, zero_add] at h; exact h
            exact allNe ⟨m, hmLt⟩ hjm (Nat.lt_succ_self m) eqR
          have prevNe : (pairDiffProduct n j m).eval roots ≠ 0 :=
            ih.mpr (fun k hjk hkm => allNe k hjk (Nat.lt_succ_of_lt hkm))
          exact Purelib.Data.Gaussian.Field.mul_ne_zero_direct diffNe prevNe
      · rw [ite_eq_right hjm]
        have ih := eval_pairDiffProduct_ne_zero roots j m (Nat.le_of_succ_le hm)
        constructor
        · intro prevNe k hjk hkm
          have hkmLt : k.val < m := by omega0
          exact ih.mp prevNe k hjk hkmLt
        · intro allNe
          exact ih.mpr (fun k hjk hkm => allNe k hjk (Nat.lt_succ_of_lt hkm))

/-- The Vandermonde polynomial evaluates nonzero iff all `n` roots are pairwise distinct. -/
theorem eval_discriminantSparse_ne_zero_iff {n : Nat} (roots : Fin n → Coefficient) :
    (discriminantSparse n).eval roots ≠ 0 ↔ ∀ j k : Fin n, j ≠ k → roots j ≠ roots k := by
  have aux : ∀ m, m ≤ n →
      ((discriminantAux n m).eval roots ≠ 0 ↔
        ∀ j k : Fin n, j.val < m → j.val < k.val → roots j ≠ roots k) := by
    intro m
    induction m with
    | zero =>
        intro _
        constructor
        · intro _ j _ hj; exact False.elim (Nat.not_lt_zero _ hj)
        · intro _
          change (Sparse.constant (1 : Coefficient)).eval roots ≠ 0
          rw [Sparse.eval_constant]; decide
    | succ m ih =>
        intro hm
        have hmLt : m < n := Nat.lt_of_succ_le hm
        have stepUnfold : discriminantAux n (m + 1) =
            Sparse.mul (pairDiffProduct n ⟨m, hmLt⟩ n) (discriminantAux n m) := by
          change (if h : m < n then Sparse.mul (pairDiffProduct n ⟨m, h⟩ n) (discriminantAux n m)
            else discriminantAux n m) = _
          rw [dite_eq_left hmLt]
        rw [stepUnfold, Sparse.eval_mul]
        have pairIff := eval_pairDiffProduct_ne_zero roots ⟨m, hmLt⟩ n (Nat.le_refl n)
        have prevIff := ih (Nat.le_of_succ_le hm)
        constructor
        · intro prodNe j k hjm hjk
          have p1 : (pairDiffProduct n ⟨m, hmLt⟩ n).eval roots ≠ 0 :=
            fun z => prodNe (by rw [z, zero_mul])
          have p2 : (discriminantAux n m).eval roots ≠ 0 :=
            fun z => prodNe (by rw [z, mul_zero])
          by_cases eqM : j.val = m
          · have hjEq : j = ⟨m, hmLt⟩ := Fin.ext eqM
            subst hjEq
            exact pairIff.mp p1 k hjk k.isLt
          · exact prevIff.mp p2 j k (by omega0) hjk
        · intro allNe
          have p1 : (pairDiffProduct n ⟨m, hmLt⟩ n).eval roots ≠ 0 :=
            pairIff.mpr (fun k hmk _ => allNe ⟨m, hmLt⟩ k (Nat.lt_succ_self m) hmk)
          have p2 : (discriminantAux n m).eval roots ≠ 0 :=
            prevIff.mpr (fun j k hjm hjk => allNe j k (Nat.lt_succ_of_lt hjm) hjk)
          exact Purelib.Data.Gaussian.Field.mul_ne_zero_direct p1 p2
  have main := aux n (Nat.le_refl n)
  constructor
  · intro discNe j k neq
    by_cases hlt : j.val < k.val
    · exact main.mp discNe j k j.isLt hlt
    · have hgt : k.val < j.val := by
        have hneVal : j.val ≠ k.val := fun eq => neq (Fin.ext eq)
        omega0
      exact fun eqR => main.mp discNe k j k.isLt hgt eqR.symm
  · intro allDistinct
    exact main.mpr (fun j k _ hjk => allDistinct j k (fun eq => by rw [eq] at hjk; exact Nat.lt_irrefl _ hjk))

/-- Pairwise distinctness of roots is preserved under any finite permutation. -/
theorem eval_discriminantSparse_perm_ne_zero {n : Nat} {roots : Fin n → Coefficient}
    (distinct : (discriminantSparse n).eval roots ≠ 0) (perm : Bijection n n) :
    (discriminantSparse n).eval (fun i => roots (perm.forward i)) ≠ 0 := by
  apply (eval_discriminantSparse_ne_zero_iff _).mpr
  intro j k neq
  apply (eval_discriminantSparse_ne_zero_iff roots).mp distinct
  intro eqImg
  exact neq (perm.forward_injective eqImg)

/-- Factor out `(x_j - x_k)` from `pairDiffProduct n j m`, returning the complementary factor. -/
@[expose] def pairDiffWithout (n : Nat) (j : Fin n) (skipK : Fin n) : Nat → Sparse Coefficient n
  | 0 => Sparse.constant 1
  | m + 1 =>
      if h : m < n then
        if j.val < m ∧ m ≠ skipK.val then
          Sparse.mul (Sparse.sub (Sparse.atom j) (Sparse.atom ⟨m, h⟩)) (pairDiffWithout n j skipK m)
        else pairDiffWithout n j skipK m
      else pairDiffWithout n j skipK m

/-- Complementary cofactor of `(x_j - x_k)` in `discriminantSparse n` when `j.val < k.val`. -/
@[expose] def discriminantWithoutAux (n : Nat) (skipJ skipK : Fin n) : Nat → Sparse Coefficient n
  | 0 => Sparse.constant 1
  | j + 1 =>
      if h : j < n then
        Sparse.mul (if j = skipJ.val then pairDiffWithout n ⟨j, h⟩ skipK n else pairDiffProduct n ⟨j, h⟩ n)
          (discriminantWithoutAux n skipJ skipK j)
      else discriminantWithoutAux n skipJ skipK j

/-- Exact factorization identity `(x_j - x_k) * cofactor = discriminantSparse n` when `j.val < k.val`. -/
theorem eval_discriminantSparse_factor {n : Nat} (j k : Fin n) (hjk : j.val < k.val)
    (roots : Fin n → Coefficient) :
    (discriminantSparse n).eval roots =
      (roots j - roots k) * (discriminantWithoutAux n j k n).eval roots := by
  have pairFactor : ∀ m, m ≤ n →
      (pairDiffProduct n j m).eval roots =
        (if k.val < m then roots j - roots k else 1) * (pairDiffWithout n j k m).eval roots := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [ite_eq_right (Nat.not_lt_zero _), one_mul]
        rfl
    | succ m ih =>
        intro hm
        have hmLt : m < n := Nat.lt_of_succ_le hm
        have u1 : pairDiffProduct n j (m + 1) =
            if j.val < m then
              Sparse.mul (Sparse.sub (Sparse.atom j) (Sparse.atom ⟨m, hmLt⟩)) (pairDiffProduct n j m)
            else pairDiffProduct n j m := by
          change (if h : m < n then
            if j.val < m then Sparse.mul (Sparse.sub (Sparse.atom j) (Sparse.atom ⟨m, h⟩)) (pairDiffProduct n j m)
            else pairDiffProduct n j m else pairDiffProduct n j m) = _
          rw [dite_eq_left hmLt]
        have u2 : pairDiffWithout n j k (m + 1) =
            if j.val < m ∧ m ≠ k.val then
              Sparse.mul (Sparse.sub (Sparse.atom j) (Sparse.atom ⟨m, hmLt⟩)) (pairDiffWithout n j k m)
            else pairDiffWithout n j k m := by
          change (if h : m < n then
            if j.val < m ∧ m ≠ k.val then
              Sparse.mul (Sparse.sub (Sparse.atom j) (Sparse.atom ⟨m, h⟩)) (pairDiffWithout n j k m)
            else pairDiffWithout n j k m else pairDiffWithout n j k m) = _
          rw [dite_eq_left hmLt]
        rw [u1, u2]
        have ihM := ih (Nat.le_of_succ_le hm)
        by_cases eqK : m = k.val
        · subst eqK
          have kEq : (⟨k.val, hmLt⟩ : Fin n) = k := Fin.ext rfl
          have notBoth : ¬ (j.val < k.val ∧ k.val ≠ k.val) := fun h => h.2 rfl
          rw [ite_eq_left hjk, ite_eq_right notBoth, ite_eq_left (Nat.lt_succ_self _),
            Sparse.eval_mul, Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_atom, kEq, ihM,
            ite_eq_right (Nat.lt_irrefl _), one_mul]
        · by_cases hjm : j.val < m
          · have both : j.val < m ∧ m ≠ k.val := ⟨hjm, eqK⟩
            rw [ite_eq_left hjm, ite_eq_left both, Sparse.eval_mul, Sparse.eval_mul, ihM]
            have kIff : k.val < m + 1 ↔ k.val < m := ⟨fun h => by omega0, Nat.lt_succ_of_lt⟩
            by_cases hkm : k.val < m
            · rw [ite_eq_left (kIff.mpr hkm), ite_eq_left hkm]; ring1
            · rw [ite_eq_right (fun h => hkm (kIff.mp h)), ite_eq_right hkm]; ring1
          · have notBoth : ¬ (j.val < m ∧ m ≠ k.val) := fun h => hjm h.1
            rw [ite_eq_right hjm, ite_eq_right notBoth, ihM]
            have kIff : k.val < m + 1 ↔ k.val < m := ⟨fun h => by omega0, Nat.lt_succ_of_lt⟩
            by_cases hkm : k.val < m
            · rw [ite_eq_left (kIff.mpr hkm), ite_eq_left hkm]
            · rw [ite_eq_right (fun h => hkm (kIff.mp h)), ite_eq_right hkm]
  have auxFactor : ∀ m, m ≤ n →
      (discriminantAux n m).eval roots =
        (if j.val < m then roots j - roots k else 1) * (discriminantWithoutAux n j k m).eval roots := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [ite_eq_right (Nat.not_lt_zero _), one_mul]
        rfl
    | succ m ih =>
        intro hm
        have hmLt : m < n := Nat.lt_of_succ_le hm
        have u1 : discriminantAux n (m + 1) =
            Sparse.mul (pairDiffProduct n ⟨m, hmLt⟩ n) (discriminantAux n m) := by
          change (if h : m < n then Sparse.mul (pairDiffProduct n ⟨m, h⟩ n) (discriminantAux n m)
            else discriminantAux n m) = _
          rw [dite_eq_left hmLt]
        have u2 : discriminantWithoutAux n j k (m + 1) =
            Sparse.mul (if m = j.val then pairDiffWithout n ⟨m, hmLt⟩ k n else pairDiffProduct n ⟨m, hmLt⟩ n)
              (discriminantWithoutAux n j k m) := by
          change (if h : m < n then
            Sparse.mul (if m = j.val then pairDiffWithout n ⟨m, h⟩ k n else pairDiffProduct n ⟨m, h⟩ n)
              (discriminantWithoutAux n j k m)
            else discriminantWithoutAux n j k m) = _
          rw [dite_eq_left hmLt]
        rw [u1, u2, Sparse.eval_mul, Sparse.eval_mul, ih (Nat.le_of_succ_le hm)]
        by_cases eqJ : m = j.val
        · subst eqJ
          have jEq : (⟨j.val, hmLt⟩ : Fin n) = j := Fin.ext rfl
          rw [ite_eq_left rfl, jEq, pairFactor n (Nat.le_refl n),
            ite_eq_left k.isLt, ite_eq_left (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _), one_mul]
          ring1
        · rw [ite_eq_right eqJ]
          have jIff : j.val < m + 1 ↔ j.val < m := ⟨fun h => by omega0, Nat.lt_succ_of_lt⟩
          by_cases hjm : j.val < m
          · rw [ite_eq_left (jIff.mpr hjm), ite_eq_left hjm]; ring1
          · rw [ite_eq_right (fun h => hjm (jIff.mp h)), ite_eq_right hjm]; ring1
  have h := auxFactor n (Nat.le_refl n)
  rw [ite_eq_left j.isLt] at h
  exact h

end Purelib.Polynomial.Vieta
