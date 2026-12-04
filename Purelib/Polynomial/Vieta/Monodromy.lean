module

import Purelib.Data.Fin.Bijection.Generated.Decomposition
import Purelib.Data.Fin.Bijection.Perfect.Five
public import Purelib.Data.Fin.Bijection.Derived
public import Purelib.Data.Fin.Bijection.Generated
public import Purelib.Data.Fin.Bijection.Transposition
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
public import Purelib.Polynomial.Multivariate.Evaluation
public import Purelib.Polynomial.Multivariate.Gaussian.Bounds
public import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.Polynomial.Vieta.Basic
public import Purelib.Polynomial.Vieta.Loop
import Purelib.Tactic.QuotientFreeOmega

/-!
# Vieta continuity radii and certified symmetric-group loop families

Provides explicit root-ball containment radii for the Vieta coefficient map,
adjacent-transposition Vieta loops avoiding any exceptional polynomial `E`,
and the uniform `n ≥ 5` nonsolvability witness on the standard distinct tuple
`(0, 1, ..., n - 1)`.
-/

public section

namespace Purelib.Polynomial.Vieta.Monodromy

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Transposition (transposition)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate
open Purelib.Polynomial.Multivariate.Gaussian.Bounds
open Purelib.Polynomial.Vieta
open Purelib.Polynomial.Vieta.Loop

/-- Helper taking the minimum `evalBallRadius` across the first `k` Vieta coordinate polynomials. -/
@[expose] def vietaBallRadiusAux {n : Nat} (c : Fin n → Canonical) (eps : Rational) : Nat → Rational
  | 0 => 1
  | k + 1 =>
      let prev := vietaBallRadiusAux c eps k
      if hk : k < n then min prev (evalBallRadius (vietaSparse n ⟨k, hk⟩) c eps) else prev

/-- `vietaBallRadiusAux` is strictly positive whenever `0 < eps`. -/
theorem vietaBallRadiusAux_pos {n : Nat} (c : Fin n → Canonical) {eps : Rational} (hEps : 0 < eps) :
    (k : Nat) → 0 < vietaBallRadiusAux c eps k
  | 0 => by unfold vietaBallRadiusAux; decide
  | k + 1 => by
      unfold vietaBallRadiusAux
      split
      · exact Basic.lt_min (vietaBallRadiusAux_pos c hEps k) (evalBallRadius_pos _ c hEps)
      · exact vietaBallRadiusAux_pos c hEps k

/-- Every coordinate with index `< k` has `vietaBallRadiusAux ≤ evalBallRadius`. -/
theorem vietaBallRadiusAux_le {n : Nat} (c : Fin n → Canonical) (eps : Rational) :
    (k : Nat) → (j : Fin n) → j.val < k →
    vietaBallRadiusAux c eps k ≤ evalBallRadius (vietaSparse n j) c eps
  | 0, _, h => nomatch h
  | k + 1, j, hj => by
      unfold vietaBallRadiusAux
      by_cases eqK : j.val = k
      · have hk : k < n := eqK ▸ j.isLt
        rw [dite_eq_left hk]
        have eqFin : j = ⟨k, hk⟩ := Fin.ext eqK
        rw [eqFin]
        exact Basic.min_le_right _ _
      · have ltK : j.val < k := by omega0
        have prev := vietaBallRadiusAux_le c eps k j ltK
        split
        · exact (Basic.min_le_left _ _).trans prev
        · exact prev

/-- Explicit squared-norm radius around `c` forcing `vietaCoeffs p` strictly inside the `eps`-ball
around `vietaCoeffs c`. -/
@[expose] def vietaBallRadius {n : Nat} (c : Fin n → Canonical) (eps : Rational) : Rational :=
  vietaBallRadiusAux c eps n

/-- `vietaBallRadius` is strictly positive whenever `0 < eps`. -/
theorem vietaBallRadius_pos {n : Nat} (c : Fin n → Canonical) {eps : Rational} (hEps : 0 < eps) :
    0 < vietaBallRadius c eps :=
  vietaBallRadiusAux_pos c hEps n

/-- Quantitative continuity of the Vieta map: root tuples within `vietaBallRadius c eps` of `c`
have every Vieta coefficient strictly within `eps` of `vietaCoeffs c` in squared norm. -/
theorem vietaCoeffs_ball_containment {n : Nat} (c : Fin n → Canonical) {eps : Rational}
    (hEps : 0 < eps) (p : Fin n → Canonical)
    (hp : ∀ k : Fin n, normSq (p k - c k) ≤ vietaBallRadius c eps) :
    ∀ j : Fin n, normSq (vietaCoeffs p j - vietaCoeffs c j) < eps := by
  intro j
  rw [← eval_vietaSparse p j, ← eval_vietaSparse c j]
  refine normSq_eval_sub_lt_of_ballRadius (vietaSparse n j) c hEps p ?_
  intro k
  exact (hp k).trans (vietaBallRadiusAux_le c eps n j j.isLt)

/-- Standard distinct Gaussian-rational root tuple `k ↦ (k : Canonical)`. -/
@[expose] def standardRoots (n : Nat) : Fin n → Canonical :=
  fun k => ⟨(k.val : Rational), 0⟩

/-- Distinct indices map to distinct entries of `standardRoots`. -/
theorem standardRoots_distinct (n : Nat) :
    ∀ j k : Fin n, j ≠ k → standardRoots n j ≠ standardRoots n k := by
  intro j k neq eqVal
  have reEq : (j.val : Rational) = (k.val : Rational) := congrArg Canonical.re eqVal
  have leJK : j.val ≤ k.val :=
    (Purelib.Data.Rat.Fraction.Cast.Order.natCast_le_iff_direct).mp (by rw [reEq])
  have leKJ : k.val ≤ j.val :=
    (Purelib.Data.Rat.Fraction.Cast.Order.natCast_le_iff_direct).mp (by rw [reEq])
  exact neq (Fin.ext (Nat.le_antisymm leJK leKJ))

/-- Construct the certified Vieta loop realizing the `edge`-th adjacent transposition
while avoiding the exceptional polynomial `E`. -/
def adjacentVietaLoop {edges : Nat} (p : Fin (edges + 1) → Canonical)
    (pDistinct : ∀ j k : Fin (edges + 1), j ≠ k → p j ≠ p k)
    (E : Sparse Canonical (edges + 1)) (hE : E.eval (vietaCoeffs p) ≠ 0)
    (edge : Fin edges) :
    VietaLoop p (transposition edge.castSucc edge.succ) E :=
  buildVietaLoop p (transposition edge.castSucc edge.succ) E
    ((eval_discriminantSparse_ne_zero_iff p).mpr pDistinct) hE

/-- The constant-one sparse polynomial evaluates to `1 ≠ 0` at every coefficient point. -/
theorem one_sparse_eval_ne_zero {n : Nat} (a : Fin n → Canonical) :
    (Sparse.constant (arity := n) (1 : Canonical)).eval a ≠ 0 := by
  rw [Sparse.eval_constant]
  decide

/-- The `edges` certified adjacent-transposition Vieta loops on the standard distinct tuple
`(0, 1, ..., edges)` with trivial exceptional locus `E = 1`. -/
def standardAdjacentLoop (edges : Nat) (edge : Fin edges) :
    VietaLoop (standardRoots (edges + 1)) (transposition edge.castSucc edge.succ)
      (Sparse.constant (arity := edges + 1) (1 : Canonical)) :=
  adjacentVietaLoop (standardRoots (edges + 1)) (standardRoots_distinct (edges + 1))
    (Sparse.constant (arity := edges + 1) (1 : Canonical)) (one_sparse_eval_ne_zero _) edge

/-- The monodromy action generated by the `edges` adjacent Vieta loops contains every
permutation of `Fin (edges + 1)`. -/
theorem adjacent_monodromy_full (edges : Nat) :
    ∀ perm : Bijection (edges + 1) (edges + 1),
      (Action.generated (fun edge : Fin edges => transposition edge.castSucc edge.succ)).contains perm :=
  Action.Generated.contains_of_adjacent edges _ (fun edge => .generator edge)

/-- Uniformly for every degree `n = edges + 1 ≥ 5` and every finite derived depth `depth`,
the symmetric monodromy action generated by the adjacent Vieta loops is nontrivial. -/
theorem adjacent_monodromy_nonsolvable {edges : Nat} (five : 5 ≤ edges + 1) (depth : Nat) :
    ¬ Action.Trivial
      (Bijection.derivedAt
        (Action.generated (fun edge : Fin edges => transposition edge.castSucc edge.succ)) depth) := by
  intro trivial
  obtain ⟨perm, permMem, targetIdx, moved⟩ :=
    Perfect.Five.full_derived_moves five _ (adjacent_monodromy_full edges) depth
  exact moved (trivial permMem targetIdx)

end Purelib.Polynomial.Vieta.Monodromy
