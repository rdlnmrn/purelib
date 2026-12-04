module

public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
public import Purelib.Polynomial.Multivariate.Composition
public import Purelib.Polynomial.Vieta.Basic
public import Purelib.Polynomial.Geometry.NonrootRoute
public import Purelib.Polynomial.Multivariate.Gaussian.Avoidance
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Bounds
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Certified Vieta root-space loops avoiding arbitrary exceptional loci

Given any distinct Gaussian-rational root tuple `p`, any target permutation
`perm : Bijection n n`, and any multivariate polynomial `E(a)` nonvanishing at
`vietaCoeffs p`, the affine root line `L(w) = (1 - w) p + w (p ∘ perm)` pulls
back both the Vandermonde discriminant and `E(vieta(r))` to one univariate
Gaussian polynomial. Connecting `0` to `1` via `NonrootRoute.ClearRoute.connect`
produces a closed coefficient-space loop based at `vietaCoeffs p` with uniform
pairwise root separation, uniform exceptional clearance, and arbitrary-fineness
polygonal vertex subdivisions realizing `perm`.
-/

public section

namespace Purelib.Polynomial.Vieta.Loop

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Coefficient
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_mul normSq_neg)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct natCast_le_direct)
open Purelib.Data.Rat.Fraction.Field (div_eq_mul_inv_direct mul_inv_cancel)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine (line line_zero line_one normSq_line_sub)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseEvalNormMajorant denseEvalNormMajorant_pos
  normSq_eval_le_denseEvalNormMajorant)
open Purelib.Polynomial.Geometry.NonrootRoute (ClearEdge ClearRoute)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Gaussian.Avoidance (toDense eval_toDense)
open Purelib.Polynomial.Vieta

/-- Every adjacent pair in a finite list satisfies the supplied step relation `R`. -/
@[expose] def AdjacentSteps {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => R a b ∧ AdjacentSteps R (b :: rest)

/-- Monotonicity of `AdjacentSteps` under pointwise implication. -/
theorem AdjacentSteps.imp {α : Type} {R S : α → α → Prop} (h : ∀ a b, R a b → S a b) :
    {xs : List α} → AdjacentSteps R xs → AdjacentSteps S xs
  | [], _ => True.intro
  | [_], _ => True.intro
  | a :: b :: _rest, ⟨hab, hrest⟩ => ⟨h a b hab, AdjacentSteps.imp h hrest⟩

/-- Affine root coordinate `k` along the complex line from `p` to `p ∘ perm`. -/
@[expose] def rootAt {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (w : Coefficient) (k : Fin n) : Coefficient :=
  p k + w * (p (perm.forward k) - p k)

/-- At `w = 0`, `rootAt` returns the base root tuple `p`. -/
theorem rootAt_zero {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n) (k : Fin n) :
    rootAt p perm 0 k = p k := by
  unfold rootAt; ring1

/-- At `w = 1`, `rootAt` returns the permuted root tuple `p ∘ perm`. -/
theorem rootAt_one {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n) (k : Fin n) :
    rootAt p perm 1 k = p (perm.forward k) := by
  unfold rootAt; ring1

/-- Symbolic affine root line in `Sparse Coefficient 1`. -/
@[expose] def rootLine {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (k : Fin n) : Sparse Coefficient 1 :=
  Sparse.add (Sparse.constant (p k))
    (Sparse.mul (Sparse.atom 0) (Sparse.constant (p (perm.forward k) - p k)))

/-- Evaluating `rootLine` at `w` gives `rootAt p perm w`. -/
theorem eval_rootLine {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (w : Coefficient) (k : Fin n) :
    (rootLine p perm k).eval (fun _ => w) = rootAt p perm w k := by
  unfold rootLine rootAt
  rw [Sparse.eval_add, Sparse.eval_constant, Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_constant]

/-- Univariate pullback of the Vandermonde discriminant along `rootLine p perm`. -/
@[expose] def discPullback {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n) :
    CoefficientPolynomial :=
  toDense ((discriminantSparse n).compose (rootLine p perm))

/-- Univariate pullback of `E(vieta(r))` along `rootLine p perm`. -/
@[expose] def excPullback {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (E : Sparse Coefficient n) : CoefficientPolynomial :=
  toDense ((E.compose (vietaSparse n)).compose (rootLine p perm))

/-- Univariate pullback of `discriminantSparse n * E(vieta(r))` along `rootLine p perm`. -/
@[expose] def combinedPullback {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (E : Sparse Coefficient n) : CoefficientPolynomial :=
  toDense ((Sparse.mul (discriminantSparse n) (E.compose (vietaSparse n))).compose (rootLine p perm))

/-- Evaluating `discPullback` at `w` evaluates `discriminantSparse n` at `rootAt p perm w`. -/
theorem eval_discPullback {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n) (w : Coefficient) :
    (discPullback p perm).eval w = (discriminantSparse n).eval (rootAt p perm w) := by
  unfold discPullback
  rw [eval_toDense, Sparse.eval_compose]
  exact (discriminantSparse n).eval_congr _ _ (eval_rootLine p perm w)

/-- Evaluating `excPullback` at `w` evaluates `E` at `vietaCoeffs (rootAt p perm w)`. -/
theorem eval_excPullback {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (E : Sparse Coefficient n) (w : Coefficient) :
    (excPullback p perm E).eval w = E.eval (vietaCoeffs (rootAt p perm w)) := by
  unfold excPullback
  rw [eval_toDense, Sparse.eval_compose, Sparse.eval_compose]
  apply E.eval_congr
  intro k
  calc
    (vietaSparse n k).eval (fun i => (rootLine p perm i).eval (fun _ => w)) =
        (vietaSparse n k).eval (rootAt p perm w) :=
      (vietaSparse n k).eval_congr _ _ (eval_rootLine p perm w)
    _ = vietaCoeffs (rootAt p perm w) k := eval_vietaSparse (rootAt p perm w) k

/-- Evaluating `combinedPullback` factors into `discPullback` times `excPullback`. -/
theorem eval_combinedPullback {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (E : Sparse Coefficient n) (w : Coefficient) :
    (combinedPullback p perm E).eval w = (discPullback p perm).eval w * (excPullback p perm E).eval w := by
  unfold combinedPullback
  rw [eval_toDense, Sparse.eval_compose, Sparse.eval_mul, eval_discPullback, eval_excPullback]
  congr 1
  · exact (discriminantSparse n).eval_congr _ _ (eval_rootLine p perm w)
  · rw [Sparse.eval_compose]
    apply E.eval_congr
    intro k
    exact ((vietaSparse n k).eval_congr _ _ (eval_rootLine p perm w)).trans (eval_vietaSparse _ k)

/-- Combined pullback is nonzero at `w = 0` when `p` has distinct roots and `E(vieta p) ≠ 0`. -/
theorem combinedPullback_eval_zero_ne {n : Nat} {p : Fin n → Coefficient}
    (perm : Bijection n n) {E : Sparse Coefficient n}
    (distinct : (discriminantSparse n).eval p ≠ 0) (excNe : E.eval (vietaCoeffs p) ≠ 0) :
    (combinedPullback p perm E).eval 0 ≠ 0 := by
  rw [eval_combinedPullback, eval_discPullback, eval_excPullback]
  have dNe : (discriminantSparse n).eval (rootAt p perm 0) ≠ 0 := by
    rw [(discriminantSparse n).eval_congr (rootAt p perm 0) p (rootAt_zero p perm)]
    exact distinct
  have eNe : E.eval (vietaCoeffs (rootAt p perm 0)) ≠ 0 := by
    have eqV : ∀ k, vietaCoeffs (rootAt p perm 0) k = vietaCoeffs p k :=
      vietaCoeffsRing_congr (rootAt_zero p perm)
    rw [E.eval_congr _ _ eqV]
    exact excNe
  exact Purelib.Data.Gaussian.Field.mul_ne_zero_direct dNe eNe

/-- Combined pullback is nonzero at `w = 1` by Vieta symmetry and discriminant permutation invariance. -/
theorem combinedPullback_eval_one_ne {n : Nat} {p : Fin n → Coefficient}
    (perm : Bijection n n) {E : Sparse Coefficient n}
    (distinct : (discriminantSparse n).eval p ≠ 0) (excNe : E.eval (vietaCoeffs p) ≠ 0) :
    (combinedPullback p perm E).eval 1 ≠ 0 := by
  rw [eval_combinedPullback, eval_discPullback, eval_excPullback]
  have dNe : (discriminantSparse n).eval (rootAt p perm 1) ≠ 0 := by
    rw [(discriminantSparse n).eval_congr (rootAt p perm 1) (fun k => p (perm.forward k)) (rootAt_one p perm)]
    exact eval_discriminantSparse_perm_ne_zero distinct perm
  have eNe : E.eval (vietaCoeffs (rootAt p perm 1)) ≠ 0 := by
    have eqV : ∀ k, vietaCoeffs (rootAt p perm 1) k = vietaCoeffs p k := fun k =>
      (vietaCoeffsRing_congr (rootAt_one p perm) k).trans (vietaCoeffs_perm p perm k)
    rw [E.eval_congr _ _ eqV]
    exact excNe
  exact Purelib.Data.Gaussian.Field.mul_ne_zero_direct dNe eNe

/-- Pullback of the complementary Vandermonde cofactor for pair `(j, k)`. -/
@[expose] def cofactorPullback {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (j k : Fin n) : CoefficientPolynomial :=
  toDense ((discriminantWithoutAux n j k n).compose (rootLine p perm))

/-- Evaluating `cofactorPullback` matches `discriminantWithoutAux` at `rootAt p perm w`. -/
theorem eval_cofactorPullback {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (j k : Fin n) (w : Coefficient) :
    (cofactorPullback p perm j k).eval w = (discriminantWithoutAux n j k n).eval (rootAt p perm w) := by
  unfold cofactorPullback
  rw [eval_toDense, Sparse.eval_compose]
  exact (discriminantWithoutAux n j k n).eval_congr _ _ (eval_rootLine p perm w)

/-- Maximum cofactor box majorant over all pairs `j < k` on an ambient box. -/
private def maxPairCofactorAux {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (ambient : Box) (j : Fin n) : Nat → Rational
  | 0 => 1
  | m + 1 =>
      let prev := maxPairCofactorAux p perm ambient j m
      if h : m < n then
        if j.val < m then max prev (denseEvalNormMajorant (cofactorPullback p perm j ⟨m, h⟩) ambient)
        else prev
      else prev

private theorem maxPairCofactorAux_pos {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (ambient : Box) (j : Fin n) : (m : Nat) → 0 < maxPairCofactorAux p perm ambient j m
  | 0 => by unfold maxPairCofactorAux; decide
  | m + 1 => by
      change 0 < if h : m < n then
        if j.val < m then max (maxPairCofactorAux p perm ambient j m)
          (denseEvalNormMajorant (cofactorPullback p perm j ⟨m, h⟩) ambient)
        else maxPairCofactorAux p perm ambient j m else maxPairCofactorAux p perm ambient j m
      by_cases h : m < n
      · rw [dite_eq_left h]
        by_cases hjm : j.val < m
        · rw [ite_eq_left hjm]
          exact lt_of_lt_of_le (maxPairCofactorAux_pos p perm ambient j m) (Basic.le_max_left _ _)
        · rw [ite_eq_right hjm]
          exact maxPairCofactorAux_pos p perm ambient j m
      · rw [dite_eq_right h]
        exact maxPairCofactorAux_pos p perm ambient j m

private theorem maxPairCofactorAux_ge {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (ambient : Box) (j : Fin n) :
    (m : Nat) → ∀ k : Fin n, j.val < k.val → k.val < m →
      denseEvalNormMajorant (cofactorPullback p perm j k) ambient ≤ maxPairCofactorAux p perm ambient j m
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | m + 1, k, hjk, hkm => by
      change _ ≤ if h : m < n then
        if j.val < m then max (maxPairCofactorAux p perm ambient j m)
          (denseEvalNormMajorant (cofactorPullback p perm j ⟨m, h⟩) ambient)
        else maxPairCofactorAux p perm ambient j m else maxPairCofactorAux p perm ambient j m
      by_cases hmLt : m < n
      · rw [dite_eq_left hmLt]
        by_cases eqM : k.val = m
        · have hkEq : k = ⟨m, hmLt⟩ := Fin.ext eqM
          subst hkEq
          rw [ite_eq_left hjk]
          exact Basic.le_max_right _ _
        · have hkm' : k.val < m := by omega0
          by_cases hjm : j.val < m
          · rw [ite_eq_left hjm]
            exact (maxPairCofactorAux_ge p perm ambient j m k hjk hkm').trans (Basic.le_max_left _ _)
          · rw [ite_eq_right hjm]
            exact maxPairCofactorAux_ge p perm ambient j m k hjk hkm'
      · rw [dite_eq_right hmLt]
        have hkm' : k.val < m := by omega0
        exact maxPairCofactorAux_ge p perm ambient j m k hjk hkm'

/-- Maximum Vandermonde cofactor majorant over all pairs `0 ≤ j < k < n` on `ambient`. -/
def maxCofactorMajorant {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (ambient : Box) : Nat → Rational
  | 0 => 1
  | j + 1 =>
      if h : j < n then
        max (maxCofactorMajorant p perm ambient j) (maxPairCofactorAux p perm ambient ⟨j, h⟩ n)
      else maxCofactorMajorant p perm ambient j

/-- `maxCofactorMajorant` is strictly positive. -/
theorem maxCofactorMajorant_pos {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (ambient : Box) : (m : Nat) → 0 < maxCofactorMajorant p perm ambient m
  | 0 => by unfold maxCofactorMajorant; decide
  | j + 1 => by
      change 0 < if h : j < n then
        max (maxCofactorMajorant p perm ambient j) (maxPairCofactorAux p perm ambient ⟨j, h⟩ n)
        else maxCofactorMajorant p perm ambient j
      by_cases h : j < n
      · rw [dite_eq_left h]
        exact lt_of_lt_of_le (maxCofactorMajorant_pos p perm ambient j) (Basic.le_max_left _ _)
      · rw [dite_eq_right h]
        exact maxCofactorMajorant_pos p perm ambient j

/-- `maxCofactorMajorant` upper-bounds every pair cofactor majorant for `j < k`. -/
theorem maxCofactorMajorant_ge {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (ambient : Box) :
    (m : Nat) → ∀ j k : Fin n, j.val < m → j.val < k.val →
      denseEvalNormMajorant (cofactorPullback p perm j k) ambient ≤ maxCofactorMajorant p perm ambient m
  | 0, _, _, hj, _ => False.elim (Nat.not_lt_zero _ hj)
  | m + 1, j, k, hjm, hjk => by
      change _ ≤ if h : m < n then
        max (maxCofactorMajorant p perm ambient m) (maxPairCofactorAux p perm ambient ⟨m, h⟩ n)
        else maxCofactorMajorant p perm ambient m
      by_cases hmLt : m < n
      · rw [dite_eq_left hmLt]
        by_cases eqM : j.val = m
        · have hjEq : j = ⟨m, hmLt⟩ := Fin.ext eqM
          subst hjEq
          exact (maxPairCofactorAux_ge p perm ambient ⟨m, hmLt⟩ n k hjk k.isLt).trans (Basic.le_max_right _ _)
        · exact (maxCofactorMajorant_ge p perm ambient m j k (by omega0) hjk).trans (Basic.le_max_left _ _)
      · rw [dite_eq_right hmLt]
        exact maxCofactorMajorant_ge p perm ambient m j k (by omega0) hjk

/-- Pairwise root separation bound along one discriminant-clear edge. -/
theorem edge_root_separation {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {u v : Coefficient} (edge : ClearEdge (discPullback p perm) u v)
    (t : Rational) (h0 : 0 ≤ t) (h1 : t ≤ 1) (j k : Fin n) (neq : j ≠ k) :
    edge.bound / maxCofactorMajorant p perm edge.ambient n ≤
      normSq (rootAt p perm (line u (v - u) t) j - rootAt p perm (line u (v - u) t) k) := by
  have majPos := maxCofactorMajorant_pos p perm edge.ambient n
  have discBound := edge.lower t h0 h1
  rw [eval_discPullback] at discBound
  by_cases hjk : j.val < k.val
  · rw [eval_discriminantSparse_factor j k hjk, normSq_mul] at discBound
    have cofBound : normSq ((discriminantWithoutAux n j k n).eval (rootAt p perm (line u (v - u) t))) ≤
        maxCofactorMajorant p perm edge.ambient n := by
      rw [← eval_cofactorPullback]
      exact (normSq_eval_le_denseEvalNormMajorant (cofactorPullback p perm j k) (edge.inside t h0 h1)).trans
        (maxCofactorMajorant_ge p perm edge.ambient n j k j.isLt hjk)
    apply (Field.div_le_iff_pos majPos).mpr
    exact discBound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct cofBound (normSq_nonneg _))
  · have hkj : k.val < j.val := by
      have hne : j.val ≠ k.val := fun eq => neq (Fin.ext eq)
      omega0
    rw [eval_discriminantSparse_factor k j hkj, normSq_mul] at discBound
    have cofBound : normSq ((discriminantWithoutAux n k j n).eval (rootAt p perm (line u (v - u) t))) ≤
        maxCofactorMajorant p perm edge.ambient n := by
      rw [← eval_cofactorPullback]
      exact (normSq_eval_le_denseEvalNormMajorant (cofactorPullback p perm k j) (edge.inside t h0 h1)).trans
        (maxCofactorMajorant_ge p perm edge.ambient n k j k.isLt hkj)
    have negNorm : normSq (rootAt p perm (line u (v - u) t) k - rootAt p perm (line u (v - u) t) j) =
        normSq (rootAt p perm (line u (v - u) t) j - rootAt p perm (line u (v - u) t) k) := by
      have eqNeg : rootAt p perm (line u (v - u) t) k - rootAt p perm (line u (v - u) t) j =
          -(rootAt p perm (line u (v - u) t) j - rootAt p perm (line u (v - u) t) k) := by ring1
      rw [eqNeg]
      exact normSq_neg _
    rw [negNorm] at discBound
    apply (Field.div_le_iff_pos majPos).mpr
    exact discBound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct cofBound (normSq_nonneg _))

/-- Maximum squared displacement `normSq (p (perm k) - p k)` across all `n` roots. -/
@[expose] def maxRootDisplacementSq {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n) :
    Nat → Rational
  | 0 => 0
  | m + 1 =>
      if h : m < n then
        max (maxRootDisplacementSq p perm m) (normSq (p (perm.forward ⟨m, h⟩) - p ⟨m, h⟩))
      else maxRootDisplacementSq p perm m

/-- `maxRootDisplacementSq` upper-bounds every coordinate's squared displacement. -/
theorem maxRootDisplacementSq_ge {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n) :
    (m : Nat) → ∀ k : Fin n, k.val < m →
      normSq (p (perm.forward k) - p k) ≤ maxRootDisplacementSq p perm m
  | 0, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | m + 1, k, hk => by
      change _ ≤ if h : m < n then
        max (maxRootDisplacementSq p perm m) (normSq (p (perm.forward ⟨m, h⟩) - p ⟨m, h⟩))
        else maxRootDisplacementSq p perm m
      by_cases hmLt : m < n
      · rw [dite_eq_left hmLt]
        by_cases eqM : k.val = m
        · have hkEq : k = ⟨m, hmLt⟩ := Fin.ext eqM
          subst hkEq
          exact Basic.le_max_right _ _
        · exact (maxRootDisplacementSq_ge p perm m k (by omega0)).trans (Basic.le_max_left _ _)
      · rw [dite_eq_right hmLt]
        exact maxRootDisplacementSq_ge p perm m k (by omega0)

/-- `maxRootDisplacementSq` is nonnegative. -/
theorem maxRootDisplacementSq_nonneg {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n) :
    (m : Nat) → 0 ≤ maxRootDisplacementSq p perm m
  | 0 => Basic.le_refl 0
  | m + 1 => by
      change 0 ≤ if h : m < n then
        max (maxRootDisplacementSq p perm m) (normSq (p (perm.forward ⟨m, h⟩) - p ⟨m, h⟩))
        else maxRootDisplacementSq p perm m
      by_cases h : m < n
      · rw [dite_eq_left h]
        exact (maxRootDisplacementSq_nonneg p perm m).trans (Basic.le_max_left _ _)
      · rw [dite_eq_right h]
        exact maxRootDisplacementSq_nonneg p perm m

set_option genInjectivity false in
/-- A certified Vieta root-space loop realizing `perm` at basepoint `p` while avoiding `E(vieta(r)) = 0`. -/
structure VietaLoop {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (E : Sparse Coefficient n) where
  /-- The certified polygonal route in the `w`-plane from `0` to `1`. -/
  route : ClearRoute (combinedPullback p perm E) 0 1

constructive_injectivity VietaLoop

/-- Factored route for the Vandermonde discriminant along a `VietaLoop`. -/
@[expose] def VietaLoop.discRoute {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} (loop : VietaLoop p perm E) : ClearRoute (discPullback p perm) 0 1 :=
  loop.route.factorLeft (eval_combinedPullback p perm E)

/-- Factored route for the exceptional polynomial along a `VietaLoop`. -/
@[expose] def VietaLoop.excRoute {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} (loop : VietaLoop p perm E) : ClearRoute (excPullback p perm E) 0 1 :=
  loop.route.factorRight (eval_combinedPullback p perm E)

/-- Construct a certified `VietaLoop` for any distinct root tuple `p`, permutation `perm`,
and exceptional polynomial `E` nonvanishing at `vietaCoeffs p`. -/
def buildVietaLoop {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (E : Sparse Coefficient n)
    (distinct : (discriminantSparse n).eval p ≠ 0)
    (excNe : E.eval (vietaCoeffs p) ≠ 0) : VietaLoop p perm E :=
  ⟨ClearRoute.connect (combinedPullback p perm E) 0 1
    (combinedPullback_eval_zero_ne perm distinct excNe)
    (combinedPullback_eval_one_ne perm distinct excNe)⟩

set_option genInjectivity false in
/-- A certified finite chain of root-space steps from `0` to `1` with uniform step,
root-separation, and exceptional-clearance bounds. -/
structure SubdividedTrace {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (E : Sparse Coefficient n) (sepBound excBound stepBound : Rational) where
  /-- Ordered `w`-plane vertices starting at `0` and ending at `1`. -/
  vertices : List Coefficient
  /-- The vertex list is nonempty and starts at `0`. -/
  starts_zero : vertices.head? = some 0
  /-- The vertex list ends at `1`. -/
  ends_one : vertices.getLast? = some 1
  /-- Every vertex has uniform pairwise root separation `≥ sepBound`. -/
  separated : ∀ w ∈ vertices, ∀ j k : Fin n, j ≠ k →
    sepBound ≤ normSq (rootAt p perm w j - rootAt p perm w k)
  /-- Every vertex has uniform exceptional clearance `≥ excBound`. -/
  exc_clear : ∀ w ∈ vertices, excBound ≤ normSq (E.eval (vietaCoeffs (rootAt p perm w)))
  /-- Consecutive vertices move by at most `stepBound` in both `w` and every root coordinate. -/
  small_steps : AdjacentSteps (fun w₁ w₂ =>
    normSq (w₂ - w₁) ≤ stepBound ∧
    ∀ k : Fin n, normSq (rootAt p perm w₂ k - rootAt p perm w₁ k) ≤ stepBound) vertices

constructive_injectivity SubdividedTrace

/-- Compute a positive natural subdivision count `steps ≥ 1` so `(1/steps)^2 * edgeLenSq * max 1 dispSq ≤ stepBound`. -/
def edgeSubdivisionCount (edgeLenSq dispSq stepBound : Rational) : Nat :=
  let scale := max 1 dispSq
  let ratio := (edgeLenSq * scale) / stepBound
  let boundNat := if 0 < ratio then (ratio.num.toNat + 1) else 1
  boundNat + 1

/-- Every subdivided edge count is at least `1`. -/
theorem edgeSubdivisionCount_pos (edgeLenSq dispSq stepBound : Rational) :
    0 < edgeSubdivisionCount edgeLenSq dispSq stepBound :=
  Nat.succ_pos _

/-- Sample vertices along `[u, v]` for `j = total - rem .. total` (inclusive). -/
private def subdivideEdgeAux (u v : Coefficient) (total : Nat) : Nat → List Coefficient
  | 0 => [v]
  | rem + 1 =>
      let j := total - (rem + 1)
      let t : Rational := ((j : Nat) : Rational) / ((total : Nat) : Rational)
      line u (v - u) t :: subdivideEdgeAux u v total rem

/-- Norm squared of `rootAt w₂ k - rootAt w₁ k` equals `normSq (w₂ - w₁) * normSq (p (perm k) - p k)`. -/
theorem normSq_rootAt_sub {n : Nat} (p : Fin n → Coefficient) (perm : Bijection n n)
    (w₁ w₂ : Coefficient) (k : Fin n) :
    normSq (rootAt p perm w₂ k - rootAt p perm w₁ k) =
      normSq (w₂ - w₁) * normSq (p (perm.forward k) - p k) := by
  have eqDiff : rootAt p perm w₂ k - rootAt p perm w₁ k =
      (w₂ - w₁) * (p (perm.forward k) - p k) := by
    unfold rootAt; ring1
  rw [eqDiff, normSq_mul]

/-- For `N = edgeSubdivisionCount edgeLenSq dispSq stepBound`, `edgeLenSq * (1/N)^2 * max 1 dispSq ≤ stepBound`. -/
private theorem subdivision_step_bound (edgeLenSq dispSq stepBound : Rational)
    (stepPos : 0 < stepBound) :
    let N := edgeSubdivisionCount edgeLenSq dispSq stepBound
    edgeLenSq * (1 / ((N : Nat) : Rational)) ^ 2 * max 1 dispSq ≤ stepBound := by
  intro N
  have nPosNat : 0 < N := edgeSubdivisionCount_pos edgeLenSq dispSq stepBound
  have nPos : (0 : Rational) < ((N : Nat) : Rational) := natCast_pos_direct nPosNat
  have nNe : ((N : Nat) : Rational) ≠ 0 := fun z => by rw [z] at nPos; exact lt_irrefl _ nPos
  have nGeOne : (1 : Rational) ≤ ((N : Nat) : Rational) := natCast_le_direct nPosNat
  have nSqPos : (0 : Rational) < ((N : Nat) : Rational) * ((N : Nat) : Rational) :=
    Arithmetic.mul_pos_direct nPos nPos
  have ratioLeN : (edgeLenSq * max 1 dispSq) / stepBound ≤ ((N : Nat) : Rational) := by
    set ratio := (edgeLenSq * max 1 dispSq) / stepBound
    by_cases hr : 0 < ratio
    · have ltNum := Bounds.positiveRational_lt_numerator_succ ratio hr
      have eqN : N = (ratio.num.toNat + 1) + 1 := by
        change (if 0 < ratio then ratio.num.toNat + 1 else 1) + 1 = _
        rw [ite_eq_left hr]
      rw [eqN]
      have natStep : (((ratio.num.toNat + 1 : Nat) : Rational)) ≤ (((ratio.num.toNat + 1 + 1 : Nat) : Rational)) :=
        natCast_le_direct (Nat.le_succ _)
      exact ltNum.le.trans natStep
    · have ratioNonpos : ratio ≤ 0 := by
        cases Basic.le_total ratio 0 with
        | inl h => exact h
        | inr h =>
            by_cases eq0 : ratio = 0
            · rw [eq0]
            · exact False.elim (hr (lt_of_le_of_ne h (Ne.symm eq0)))
      exact ratioNonpos.trans nPos.le
  have ratioLeNSq : (edgeLenSq * max 1 dispSq) / stepBound ≤ ((N : Nat) : Rational) * ((N : Nat) : Rational) := by
    calc
      (edgeLenSq * max 1 dispSq) / stepBound ≤ ((N : Nat) : Rational) := ratioLeN
      _ = ((N : Nat) : Rational) * 1 := (mul_one _).symm
      _ ≤ ((N : Nat) : Rational) * ((N : Nat) : Rational) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct nGeOne nPos.le
  have mulLe : edgeLenSq * max 1 dispSq ≤ ((N : Nat) : Rational) * ((N : Nat) : Rational) * stepBound :=
    (Field.div_le_iff_pos stepPos).mp ratioLeNSq
  have invCancel : (((N : Nat) : Rational) * ((N : Nat) : Rational)) *
      (edgeLenSq * (1 / ((N : Nat) : Rational)) ^ 2 * max 1 dispSq) = edgeLenSq * max 1 dispSq := by
    rw [div_eq_mul_inv_direct, one_mul]
    have h1 : ((N : Nat) : Rational) * (((N : Nat) : Rational))⁻¹ = 1 := mul_inv_cancel _ nNe
    calc
      (((N : Nat) : Rational) * ((N : Nat) : Rational)) *
          (edgeLenSq * (((N : Nat) : Rational))⁻¹ ^ 2 * max 1 dispSq) =
        edgeLenSq * max 1 dispSq *
          ((((N : Nat) : Rational) * (((N : Nat) : Rational))⁻¹) *
           (((N : Nat) : Rational) * (((N : Nat) : Rational))⁻¹)) := by ring1
      _ = edgeLenSq * max 1 dispSq * (1 * 1) := by rw [h1]
      _ = edgeLenSq * max 1 dispSq := by ring1
  have scaledLe : (((N : Nat) : Rational) * ((N : Nat) : Rational)) *
      (edgeLenSq * (1 / ((N : Nat) : Rational)) ^ 2 * max 1 dispSq) ≤
      (((N : Nat) : Rational) * ((N : Nat) : Rational)) * stepBound := by
    rw [invCancel]
    exact mulLe
  have invPos : (0 : Rational) < (((N : Nat) : Rational) * ((N : Nat) : Rational))⁻¹ :=
    Field.inv_pos_direct nSqPos
  have done := Arithmetic.mul_le_mul_of_nonneg_left_direct scaledLe invPos.le
  have nSqNe : ((N : Nat) : Rational) * ((N : Nat) : Rational) ≠ 0 :=
    fun z => by rw [z] at nSqPos; exact lt_irrefl _ nSqPos
  have cancelL : ∀ x : Rational,
      (((N : Nat) : Rational) * ((N : Nat) : Rational))⁻¹ *
        ((((N : Nat) : Rational) * ((N : Nat) : Rational)) * x) = x := by
    intro x
    calc
      _ = ((((N : Nat) : Rational) * ((N : Nat) : Rational)) *
            (((N : Nat) : Rational) * ((N : Nat) : Rational))⁻¹) * x := by ring1
      _ = 1 * x := by rw [mul_inv_cancel _ nSqNe]
      _ = x := one_mul x
  rw [cancelL, cancelL] at done
  exact done

/-- Subdivide one certified edge `(u, v)` into vertices starting at `u` and ending at `v`. -/
private def subdivideEdgeVertices (u v : Coefficient) (steps : Nat) : List Coefficient :=
  subdivideEdgeAux u v steps steps

private theorem subdivideEdgeAux_head (u v : Coefficient) (total rem : Nat) :
    (subdivideEdgeAux u v total rem).head? =
      some (if rem = 0 then v else line u (v - u) (((total - rem : Nat) : Rational) / ((total : Nat) : Rational))) := by
  cases rem with
  | zero => rfl
  | succ r => rfl

private theorem subdivideEdgeAux_last (u v : Coefficient) (total : Nat) :
    (rem : Nat) → (subdivideEdgeAux u v total rem).getLast? = some v
  | 0 => rfl
  | r + 1 => by
      have ih := subdivideEdgeAux_last u v total r
      cases r with
      | zero => rfl
      | succ r' => exact ih

private theorem subdivideEdgeAux_mem (u v : Coefficient) (total : Nat) (hTot : 0 < total) :
    (rem : Nat) → rem ≤ total → ∀ w ∈ subdivideEdgeAux u v total rem,
      ∃ t : Rational, 0 ≤ t ∧ t ≤ 1 ∧ w = line u (v - u) t
  | 0, _, w, mem => by
      cases mem with
      | head => exact ⟨1, by decide, Basic.le_refl 1, (line_one u v).symm⟩
      | tail _ hm => exact nomatch hm
  | r + 1, hr, w, mem => by
      cases mem with
      | head =>
          have tPos : (0 : Rational) < ((total : Nat) : Rational) := natCast_pos_direct hTot
          have tNonneg : (0 : Rational) ≤ (((total - (r + 1) : Nat) : Rational) / ((total : Nat) : Rational)) :=
            Field.div_nonneg_direct (natCast_le_direct (Nat.zero_le _)) tPos.le
          have tLeOne : (((total - (r + 1) : Nat) : Rational) / ((total : Nat) : Rational)) ≤ 1 := by
            apply (Field.div_le_iff_pos tPos).mpr
            rw [one_mul]
            exact natCast_le_direct (Nat.sub_le total (r + 1))
          exact ⟨_, tNonneg, tLeOne, rfl⟩
      | tail _ hm =>
          exact subdivideEdgeAux_mem u v total hTot r (Nat.le_of_succ_le hr) w hm

private theorem subdivideEdgeAux_steps (u v : Coefficient) (total : Nat) (hTot : 0 < total) :
    (rem : Nat) → rem ≤ total →
    AdjacentSteps (fun w₁ w₂ =>
      normSq (w₂ - w₁) = normSq (v - u) * (1 / ((total : Nat) : Rational)) ^ 2)
      (subdivideEdgeAux u v total rem)
  | 0, _ => True.intro
  | r + 1, hr => by
      have totPos : (0 : Rational) < ((total : Nat) : Rational) := natCast_pos_direct hTot
      have totNe : ((total : Nat) : Rational) ≠ 0 := fun z => by rw [z] at totPos; exact lt_irrefl _ totPos
      have tailSteps := subdivideEdgeAux_steps u v total hTot r (Nat.le_of_succ_le hr)
      cases r with
      | zero =>
          refine ⟨?_, True.intro⟩
          dsimp only
          have hStep : normSq (v - line u (v - u) (((total - 1 : Nat) : Rational) / ((total : Nat) : Rational))) =
              normSq (line u (v - u) 1 -
                line u (v - u) (((total - 1 : Nat) : Rational) / ((total : Nat) : Rational))) := by
            rw [line_one]
          rw [hStep, normSq_line_sub]
          have diffEq : (1 : Rational) - ((total - 1 : Nat) : Rational) / ((total : Nat) : Rational) =
              1 / ((total : Nat) : Rational) := by
            have natAdd : (total - 1) + 1 = total := Nat.sub_add_cancel hTot
            have castAdd : ((total - 1 : Nat) : Rational) + 1 = ((total : Nat) : Rational) := by
              have h := Purelib.Algebra.NatCast.add (R := Rational) (total - 1) 1
              rw [natAdd, Nat.cast_one] at h
              exact h.symm
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct]
            have h1 : (1 : Rational) = ((total : Nat) : Rational) * (((total : Nat) : Rational))⁻¹ :=
              (mul_inv_cancel _ totNe).symm
            calc
              1 - ((total - 1 : Nat) : Rational) * (((total : Nat) : Rational))⁻¹ =
                  (((total : Nat) : Rational) - ((total - 1 : Nat) : Rational)) *
                    (((total : Nat) : Rational))⁻¹ := by
                conv_lhs => rw [h1]
                ring1
              _ = 1 * (((total : Nat) : Rational))⁻¹ := by
                have subEq : ((total : Nat) : Rational) - ((total - 1 : Nat) : Rational) = 1 := by
                  rw [← castAdd]; ring1
                rw [subEq]
          rw [diffEq]
      | succ r' =>
          refine ⟨?_, tailSteps⟩
          dsimp only
          rw [normSq_line_sub]
          have natAdd : (total - (r' + 2)) + 1 = total - (r' + 1) := by omega0
          have castAdd : ((total - (r' + 2) : Nat) : Rational) + 1 = ((total - (r' + 1) : Nat) : Rational) := by
            have h := Purelib.Algebra.NatCast.add (R := Rational) (total - (r' + 2)) 1
            rw [natAdd, Nat.cast_one] at h
            exact h.symm
          have diffEq : ((total - (r' + 1) : Nat) : Rational) / ((total : Nat) : Rational) -
              ((total - (r' + 2) : Nat) : Rational) / ((total : Nat) : Rational) =
              1 / ((total : Nat) : Rational) := by
            rw [div_eq_mul_inv_direct, div_eq_mul_inv_direct, div_eq_mul_inv_direct, ← castAdd]
            ring1
          rw [diffEq]

/-- Uniformly positive pairwise root-separation lower bound across every edge of a route. -/
@[expose] def routeSepBound {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n} :
    {u v : Coefficient} → ClearRoute (discPullback p perm) u v → Rational
  | _, _, .nil _ => 1
  | _, _, .cons edge rest =>
      min (edge.bound / maxCofactorMajorant p perm edge.ambient n) (routeSepBound rest)

/-- `routeSepBound` is strictly positive. -/
theorem routeSepBound_pos {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n} :
    {u v : Coefficient} → (r : ClearRoute (discPullback p perm) u v) → 0 < routeSepBound r
  | _, _, .nil _ => by unfold routeSepBound; decide
  | _, _, .cons edge rest => by
      unfold routeSepBound
      exact Basic.lt_min (Field.div_pos_direct edge.bound_pos (maxCofactorMajorant_pos p perm edge.ambient n))
        (routeSepBound_pos rest)

/-- Helper concatenating two nonempty chains that share their junction vertex without duplicating it. -/
private def joinAtJunction {α : Type} : List α → List α → List α
  | [], ys => ys
  | [_], ys => ys
  | x :: xs, ys => x :: joinAtJunction xs ys

private theorem joinAtJunction_head {α : Type} {x : α} :
    (xs ys : List α) → xs.head? = some x → ys.head? = some (xs.getLast?.getD x) →
    (joinAtJunction xs ys).head? = some x
  | [], _, hx, _ => nomatch hx
  | [a], ys, hx, hy => by
      have ha : a = x := Option.some.inj hx
      subst ha
      exact hy
  | _ :: _ :: _, _, hx, _ => hx

private theorem joinAtJunction_last {α : Type} {y : α} :
    (xs ys : List α) → ys.getLast? = some y → (joinAtJunction xs ys).getLast? = some y
  | [], _, hy => hy
  | [_], _, hy => hy
  | a :: b :: rest, ys, hy => by
      have ih := joinAtJunction_last (b :: rest) ys hy
      cases hTail : joinAtJunction (b :: rest) ys with
      | nil =>
          rw [hTail] at ih
          exact nomatch ih
      | cons z zs =>
          change (a :: joinAtJunction (b :: rest) ys).getLast? = some y
          rw [hTail] at ih ⊢
          exact ih

private theorem joinAtJunction_mem {α : Type} :
    (xs ys : List α) → ∀ z ∈ joinAtJunction xs ys, z ∈ xs ∨ z ∈ ys
  | [], _, _, hz => Or.inr hz
  | [_], _, _, hz => Or.inr hz
  | a :: b :: rest, ys, z, hz => by
      cases hz with
      | head => exact Or.inl (.head _)
      | tail _ h =>
          cases joinAtJunction_mem (b :: rest) ys z h with
          | inl hl => exact Or.inl (.tail _ hl)
          | inr hr => exact Or.inr hr

private theorem joinAtJunction_steps {α : Type} {R : α → α → Prop} :
    (xs ys : List α) → AdjacentSteps R xs → AdjacentSteps R ys →
    (∀ a, xs.getLast? = some a → ys.head? = some a) →
    AdjacentSteps R (joinAtJunction xs ys)
  | [], _, _, hy, _ => hy
  | [_], _, _, hy, _ => hy
  | a :: b :: rest, ys, hx, hy, matchEnd => by
      cases rest with
      | nil =>
          cases ys with
          | nil => exact False.elim (nomatch (matchEnd b rfl))
          | cons y0 yrest =>
              have eqB : y0 = b := Option.some.inj (matchEnd b rfl)
              subst eqB
              exact ⟨hx.1, hy⟩
      | cons c rest' =>
          have tailMatch : ∀ x, (b :: c :: rest').getLast? = some x → ys.head? = some x := by
            intro x hxLast
            exact matchEnd x hxLast
          have recSteps := joinAtJunction_steps (b :: c :: rest') ys hx.2 hy tailMatch
          exact ⟨hx.1, recSteps⟩

/-- Nonnegativity of the square of any nonnegative rational. -/
private theorem sq_nonneg_of_nonneg (q : Rational) (hq : 0 ≤ q) : (0 : Rational) ≤ q ^ 2 := by
  rw [pow_two]
  exact Arithmetic.mul_nonneg_direct hq hq

/-- Head of `subdivideEdgeVertices u v steps` is `u` whenever `0 < steps`. -/
private theorem subdivideEdgeVertices_head (u v : Coefficient) (steps : Nat) (stepsPos : 0 < steps) :
    (subdivideEdgeVertices u v steps).head? = some u := by
  have h := subdivideEdgeAux_head u v steps steps
  have ne0 : steps ≠ 0 := Nat.ne_of_gt stepsPos
  rw [ite_eq_right ne0, Nat.sub_self] at h
  have zeroDiv : ((0 : Nat) : Rational) / ((steps : Nat) : Rational) = 0 := by
    rw [div_eq_mul_inv_direct]
    change (0 : Rational) * _ = 0
    exact zero_mul _
  rw [zeroDiv, line_zero] at h
  exact h

/-- Subdivide one certified combined edge `(u, v)` given an explicit step count and step bound proof. -/
private def subdivideOneEdgeWithSteps {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} {u v : Coefficient}
    (edge : ClearEdge (combinedPullback p perm E) u v)
    (stepBound : Rational) (steps : Nat) (stepsPos : 0 < steps)
    (stepBoundEq : normSq (v - u) * (1 / ((steps : Nat) : Rational)) ^ 2 *
      max 1 (maxRootDisplacementSq p perm n) ≤ stepBound) :
    let dEdge := edge.factorLeft (eval_combinedPullback p perm E)
    let eEdge := edge.factorRight (eval_combinedPullback p perm E)
    { verts : List Coefficient //
        verts.head? = some u ∧
        verts.getLast? = some v ∧
        (∀ w ∈ verts, ∀ j k : Fin n, j ≠ k →
          dEdge.bound / maxCofactorMajorant p perm dEdge.ambient n ≤
            normSq (rootAt p perm w j - rootAt p perm w k)) ∧
        (∀ w ∈ verts, eEdge.bound ≤ normSq (E.eval (vietaCoeffs (rootAt p perm w)))) ∧
        AdjacentSteps (fun w₁ w₂ =>
          normSq (w₂ - w₁) ≤ stepBound ∧
          ∀ k : Fin n, normSq (rootAt p perm w₂ k - rootAt p perm w₁ k) ≤ stepBound) verts } := by
  let dEdge := edge.factorLeft (eval_combinedPullback p perm E)
  let eEdge := edge.factorRight (eval_combinedPullback p perm E)
  let dispSq := maxRootDisplacementSq p perm n
  let verts := subdivideEdgeVertices u v steps
  have headEq : verts.head? = some u := subdivideEdgeVertices_head u v steps stepsPos
  have lastEq : verts.getLast? = some v := subdivideEdgeAux_last u v steps steps
  have sepAll : ∀ w ∈ verts, ∀ j k : Fin n, j ≠ k →
      dEdge.bound / maxCofactorMajorant p perm dEdge.ambient n ≤
        normSq (rootAt p perm w j - rootAt p perm w k) := by
    intro w mem j k neq
    obtain ⟨t, h0, h1, rfl⟩ := subdivideEdgeAux_mem u v steps stepsPos steps (Nat.le_refl steps) w mem
    exact edge_root_separation dEdge t h0 h1 j k neq
  have excAll : ∀ w ∈ verts, eEdge.bound ≤ normSq (E.eval (vietaCoeffs (rootAt p perm w))) := by
    intro w mem
    obtain ⟨t, h0, h1, rfl⟩ := subdivideEdgeAux_mem u v steps stepsPos steps (Nat.le_refl steps) w mem
    have h := eEdge.lower t h0 h1
    rwa [eval_excPullback] at h
  have rawSteps := subdivideEdgeAux_steps u v steps stepsPos steps (Nat.le_refl steps)
  have invNonneg : (0 : Rational) ≤ (1 / ((steps : Nat) : Rational)) ^ 2 :=
    sq_nonneg_of_nonneg _ (Field.div_nonneg_direct (by decide) (natCast_pos_direct stepsPos).le)
  have coeffNonneg : (0 : Rational) ≤ normSq (v - u) * (1 / ((steps : Nat) : Rational)) ^ 2 :=
    Arithmetic.mul_nonneg_direct (normSq_nonneg _) invNonneg
  have smallSteps : AdjacentSteps (fun w₁ w₂ =>
      normSq (w₂ - w₁) ≤ stepBound ∧
      ∀ k : Fin n, normSq (rootAt p perm w₂ k - rootAt p perm w₁ k) ≤ stepBound) verts := by
    refine AdjacentSteps.imp ?_ rawSteps
    intro w₁ w₂ hEq
    have scaleGeOne : (1 : Rational) ≤ max 1 dispSq := Basic.le_max_left 1 dispSq
    have wStepLe : normSq (w₂ - w₁) ≤ stepBound := by
      rw [hEq]
      calc
        normSq (v - u) * (1 / ((steps : Nat) : Rational)) ^ 2 =
            normSq (v - u) * (1 / ((steps : Nat) : Rational)) ^ 2 * 1 := (mul_one _).symm
        _ ≤ normSq (v - u) * (1 / ((steps : Nat) : Rational)) ^ 2 * max 1 dispSq :=
          Arithmetic.mul_le_mul_of_nonneg_left_direct scaleGeOne coeffNonneg
        _ ≤ stepBound := stepBoundEq
    refine ⟨wStepLe, fun k => ?_⟩
    rw [normSq_rootAt_sub, hEq]
    have dispLe : normSq (p (perm.forward k) - p k) ≤ max 1 dispSq :=
      (maxRootDisplacementSq_ge p perm n k k.isLt).trans (Basic.le_max_right 1 dispSq)
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct dispLe coeffNonneg).trans stepBoundEq
  exact ⟨verts, headEq, lastEq, sepAll, excAll, smallSteps⟩

/-- Subdivide one certified combined edge `(u, v)` into a finite vertex list satisfying all bounds. -/
private def subdivideOneEdge {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} {u v : Coefficient}
    (edge : ClearEdge (combinedPullback p perm E) u v)
    (stepBound : Rational) (stepPos : 0 < stepBound) :=
  subdivideOneEdgeWithSteps edge stepBound
    (edgeSubdivisionCount (normSq (v - u)) (maxRootDisplacementSq p perm n) stepBound)
    (edgeSubdivisionCount_pos (normSq (v - u)) (maxRootDisplacementSq p perm n) stepBound)
    (subdivision_step_bound (normSq (v - u)) (maxRootDisplacementSq p perm n) stepBound stepPos)

/-- Recursively subdivide a nonempty clear route (`u` to `v` with at least one edge). -/
private def subdivideNonemptyRoute {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} (stepBound : Rational) (stepPos : 0 < stepBound) :
    {u v : Coefficient} → (r : ClearRoute (combinedPullback p perm E) u v) → r.edgeCount ≠ 0 →
    { verts : List Coefficient //
        verts.head? = some u ∧
        verts.getLast? = some v ∧
        (∀ w ∈ verts, ∀ j k : Fin n, j ≠ k →
          routeSepBound (r.factorLeft (eval_combinedPullback p perm E)) ≤
            normSq (rootAt p perm w j - rootAt p perm w k)) ∧
        (∀ w ∈ verts, (r.factorRight (eval_combinedPullback p perm E)).minBound ≤
          normSq (E.eval (vietaCoeffs (rootAt p perm w)))) ∧
        AdjacentSteps (fun w₁ w₂ =>
          normSq (w₂ - w₁) ≤ stepBound ∧
          ∀ k : Fin n, normSq (rootAt p perm w₂ k - rootAt p perm w₁ k) ≤ stepBound) verts }
  | _, _, .nil _, h => False.elim (h rfl)
  | _, _, .cons edge (.nil _), _ => by
      obtain ⟨verts, hHead, hLast, hSep, hExc, hSteps⟩ := subdivideOneEdge edge stepBound stepPos
      refine ⟨verts, hHead, hLast, ?_, ?_, hSteps⟩
      · intro w mem j k neq
        exact (Basic.min_le_left _ _).trans (hSep w mem j k neq)
      · intro w mem
        exact (Basic.min_le_left _ _).trans (hExc w mem)
  | _, _, .cons edge (.cons next rest), _ => by
      obtain ⟨hVerts, hHead, hLast, hSep, hExc, hSteps⟩ := subdivideOneEdge edge stepBound stepPos
      obtain ⟨tVerts, tHead, tLast, tSep, tExc, tSteps⟩ :=
        subdivideNonemptyRoute stepBound stepPos (.cons next rest) (Nat.succ_ne_zero _)
      refine ⟨joinAtJunction hVerts tVerts, ?_, ?_, ?_, ?_, ?_⟩
      · exact joinAtJunction_head hVerts tVerts hHead (by rw [hLast]; exact tHead)
      · exact joinAtJunction_last hVerts tVerts tLast
      · intro w mem j k neq
        cases joinAtJunction_mem hVerts tVerts w mem with
        | inl hMem =>
            exact (Basic.min_le_left _ _).trans (hSep w hMem j k neq)
        | inr tMem =>
            exact (Basic.min_le_right _ _).trans (tSep w tMem j k neq)
      · intro w mem
        cases joinAtJunction_mem hVerts tVerts w mem with
        | inl hMem =>
            exact (Basic.min_le_left _ _).trans (hExc w hMem)
        | inr tMem =>
            exact (Basic.min_le_right _ _).trans (tExc w tMem)
      · exact joinAtJunction_steps hVerts tVerts hSteps tSteps
          (fun a ha => by
            have eqMid : a = _ := Option.some.inj (ha.symm.trans hLast)
            rw [eqMid]; exact tHead)

/-- Uniform squared-norm upper bound on all `w`-plane points along a `ClearRoute`. -/
@[expose] def routeMaxNormSq {P : CoefficientPolynomial} : {u v : Coefficient} → ClearRoute P u v → Rational
  | u, _, .nil _ => normSq u
  | u, _, .cons (middle := mid) _ rest =>
      max (2 * (normSq u + normSq (mid - u))) (routeMaxNormSq rest)

private theorem normSq_line_le (u v : Coefficient) {t : Rational} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    normSq (line u (v - u) t) ≤ 2 * (normSq u + normSq (v - u)) := by
  have hDiff : line u (v - u) t - u = line u (v - u) t - line u (v - u) 0 := by rw [line_zero]
  have hNormDiff : normSq (line u (v - u) t - u) = t ^ 2 * normSq (v - u) := by
    rw [hDiff, normSq_line_sub]; ring1
  have hSplit : line u (v - u) t = u + (line u (v - u) t - u) := by ring1
  have hAdd : ∀ x y : Coefficient, normSq (x + y) ≤ 2 * (normSq x + normSq y) := fun x y => by
    apply Arithmetic.le_of_sub_nonneg_direct
    have hId : 2 * (normSq x + normSq y) - normSq (x + y) =
        (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := by
      change 2 * ((x.re ^ 2 + x.im ^ 2) + (y.re ^ 2 + y.im ^ 2)) -
        ((x.re + y.re) ^ 2 + (x.im + y.im) ^ 2) = _
      ring1
    rw [hId]
    have hSq : ∀ q : Rational, 0 ≤ q ^ 2 := fun q => by
      rw [pow_two]
      cases Basic.le_total 0 q with
      | inl h => exact Arithmetic.mul_nonneg_direct h h
      | inr h =>
          have hn : 0 ≤ -q := by
            have := Arithmetic.sub_nonneg_direct h
            have hEq : 0 - q = -q := by ring1
            rwa [hEq] at this
          have hEq : q * q = (-q) * (-q) := by ring1
          rw [hEq]; exact Arithmetic.mul_nonneg_direct hn hn
    calc (0 : Rational) = 0 + 0 := by ring1
    _ ≤ (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 := Arithmetic.add_le_add_direct (hSq _) (hSq _)
  have htSqLe : t ^ 2 ≤ 1 := by
    rw [pow_two]
    calc t * t ≤ 1 * 1 := Arithmetic.mul_le_mul_direct h1 h1 h0 (by decide)
    _ = 1 := by ring1
  have hTermLe : t ^ 2 * normSq (v - u) ≤ normSq (v - u) := by
    calc t ^ 2 * normSq (v - u) ≤ 1 * normSq (v - u) :=
          Arithmetic.mul_le_mul_of_nonneg_right_direct htSqLe (normSq_nonneg _)
    _ = normSq (v - u) := by ring1
  calc
    normSq (line u (v - u) t) = normSq (u + (line u (v - u) t - u)) := by rw [← hSplit]
    _ ≤ 2 * (normSq u + normSq (line u (v - u) t - u)) := hAdd _ _
    _ = 2 * (normSq u + t ^ 2 * normSq (v - u)) := by rw [hNormDiff]
    _ ≤ 2 * (normSq u + normSq (v - u)) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct (Basic.le_refl _) hTermLe) (by decide)

private theorem subdivideOneEdge_normSq_le {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} {u v : Coefficient}
    (edge : ClearEdge (combinedPullback p perm E) u v)
    (stepBound : Rational) (stepPos : 0 < stepBound) :
    ∀ w ∈ (subdivideOneEdge edge stepBound stepPos).val,
      normSq w ≤ 2 * (normSq u + normSq (v - u)) := by
  intro w mem
  let steps := edgeSubdivisionCount (normSq (v - u)) (maxRootDisplacementSq p perm n) stepBound
  have hPos : 0 < steps := edgeSubdivisionCount_pos _ _ _
  obtain ⟨t, h0, h1, rfl⟩ := subdivideEdgeAux_mem u v steps hPos steps (Nat.le_refl steps) w mem
  exact normSq_line_le u v h0 h1

private theorem subdivideNonemptyRoute_normSq_le {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} (stepBound : Rational) (stepPos : 0 < stepBound) :
    {u v : Coefficient} → (r : ClearRoute (combinedPullback p perm E) u v) → (hne : r.edgeCount ≠ 0) →
    ∀ w ∈ (subdivideNonemptyRoute stepBound stepPos r hne).val, normSq w ≤ routeMaxNormSq r
  | _, _, .nil _, h, _, _ => False.elim (h rfl)
  | _, _, .cons edge (.nil _), _, w, mem =>
      (subdivideOneEdge_normSq_le edge stepBound stepPos w mem).trans (Basic.le_max_left _ _)
  | _, _, .cons edge (.cons next rest), _, w, mem => by
      cases joinAtJunction_mem _ _ w mem with
      | inl hMem =>
          exact (subdivideOneEdge_normSq_le edge stepBound stepPos w hMem).trans (Basic.le_max_left _ _)
      | inr tMem =>
          exact (subdivideNonemptyRoute_normSq_le stepBound stepPos (.cons next rest)
            (Nat.succ_ne_zero _) w tMem).trans (Basic.le_max_right _ _)

/-- Build a finite subdivided trace along a `VietaLoop` for any requested `stepBound > 0`. -/
def VietaLoop.subdivide {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} (loop : VietaLoop p perm E)
    (stepBound : Rational) (stepPos : 0 < stepBound) :
    SubdividedTrace p perm E (routeSepBound loop.discRoute) loop.excRoute.minBound stepBound := by
  have nonempty : loop.route.edgeCount ≠ 0 := by
    cases loop.route with
    | cons _ _ => exact Nat.succ_ne_zero _
  let sub := subdivideNonemptyRoute stepBound stepPos loop.route nonempty
  exact ⟨sub.val, sub.property.1, sub.property.2.1, sub.property.2.2.1, sub.property.2.2.2.1, sub.property.2.2.2.2⟩

/-- Every subdivided vertex of a `VietaLoop` has squared norm bounded by `routeMaxNormSq loop.route`. -/
theorem VietaLoop.subdivide_w_normSq_le {n : Nat} {p : Fin n → Coefficient} {perm : Bijection n n}
    {E : Sparse Coefficient n} (loop : VietaLoop p perm E)
    (stepBound : Rational) (stepPos : 0 < stepBound) :
    ∀ w ∈ (loop.subdivide stepBound stepPos).vertices, normSq w ≤ routeMaxNormSq loop.route := by
  have nonempty : loop.route.edgeCount ≠ 0 := by
    cases loop.route with
    | cons _ _ => exact Nat.succ_ne_zero _
  exact subdivideNonemptyRoute_normSq_le stepBound stepPos loop.route nonempty

end Purelib.Polynomial.Vieta.Loop
