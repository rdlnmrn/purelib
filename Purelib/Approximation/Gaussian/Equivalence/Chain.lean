module

public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Geometry.Projective.Chordal.Basic
import Purelib.Geometry.Projective.Chordal.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Data.Fin
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Nat.Order

/-! # Synchronizing adjacent paid Gaussian comparisons at the original shared vertices -/

namespace Purelib.Approximation.Gaussian.Equivalence.Comparison

open Purelib
open Sequence (ApproximationData)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Geometry.Projective
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)

/-- An ordered finite path of original Gaussian sample owners and their retained adjacent comparisons.
Each comparison retains its own tolerance and its two original requested starts. -/
public structure Chain {count : Nat} (vertices : Fin (count + 1) → ApproximationData)
    (budget : Fin count → Rational) (targetStart sourceStart : Fin count → Nat) where
  /-- Stored comparisons with their original endpoint identities, tolerances and independent starts. -/
  edges : Data.Vector.DependentVector (fun i => Comparison (vertices i.succ) (vertices i.castSucc)
    (targetStart i) (sourceStart i) (budget i))

constructive_injectivity Chain

namespace Chain

variable {count : Nat} {vertices : Fin (count + 1) → ApproximationData} {budget : Fin count → Rational}
  {targetStart sourceStart : Fin count → Nat}

/-- Pay exactly the maximum of the two incident sample floors, using zero on the absent side at each endpoint. -/
@[expose] public def stage (chain : Chain vertices budget targetStart sourceStart) (i : Fin (count + 1)) : Nat :=
  Nat.max (Data.Fin.cases 0 (fun j => (chain.edges.get j).leftIndex) i)
    (Data.Fin.lastCases 0 (fun j => (chain.edges.get j).rightIndex) i)

private theorem natCast_nonneg : ∀ n : Nat, (0 : Rational) ≤ (n : Rational)
  | 0 => le_rfl
  | n + 1 => by
    rw [Nat.cast_succ]
    exact add_nonneg (natCast_nonneg n) (by decide)

private theorem normSq_chain_bound :
    ∀ {n : Nat} (points : Fin (n + 1) → Canonical) (step : Fin n → Rational),
      (∀ i : Fin n, normSq (points i.succ - points i.castSucc) ≤ step i) →
      normSq (points (Fin.last n) - points 0) ≤ (n : Rational) * sumFin step
  | 0, points, step, _ => by
    change normSq (points 0 - points 0) ≤ (0 : Rational) * sumFin step
    rw [sub_self, normSq_zero, zero_mul]
  | n + 1, points, step, edges => by
    let u := points (Fin.last (n + 1)) - points (0 : Fin (n + 1)).succ
    let v := points (0 : Fin (n + 1)).succ - points 0
    have split : points (Fin.last (n + 1)) - points 0 = u + v := by
      dsimp only [u, v]
      ring1
    have hLast : normSq v ≤ step 0 := edges 0
    have hTail : normSq u ≤ (n : Rational) * sumFin (fun i : Fin n => step i.succ) :=
      normSq_chain_bound (fun i => points i.succ) (fun i => step i.succ) (fun i => edges i.succ)
    rw [split, sumFin_succ]
    cases n with
    | zero =>
      have hu : u = 0 := by
        dsimp only [u]
        exact sub_self _
      rw [hu, zero_add]
      change normSq v ≤ ((1 : Nat) : Rational) * (step 0 + 0)
      exact hLast.trans_eq (by ring1)
    | succ m =>
      let k : Rational := ((m + 1 : Nat) : Rational)
      have hkPos : (0 : Rational) < k := by
        dsimp only [k]
        rw [Nat.cast_succ]
        exact Arithmetic.add_pos_of_nonneg_of_pos_direct (natCast_nonneg m) (by decide)
      have hk1Nonneg : (0 : Rational) ≤ k + 1 :=
        add_nonneg hkPos.le (by decide)
      have identity :
          k * normSq (u + v) + ((u.re - k * v.re) ^ 2 + (u.im - k * v.im) ^ 2) =
            (k + 1) * (normSq u + k * normSq v) := by
        change k * ((u.re + v.re) ^ 2 + (u.im + v.im) ^ 2) +
            ((u.re - k * v.re) ^ 2 + (u.im - k * v.im) ^ 2) =
            (k + 1) * ((u.re ^ 2 + u.im ^ 2) + k * (v.re ^ 2 + v.im ^ 2))
        ring1
      have residualNonneg : 0 ≤ (u.re - k * v.re) ^ 2 + (u.im - k * v.im) ^ 2 :=
        add_nonneg (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _)
      have scaled :
          normSq (u + v) * k ≤
            ((k + 1) * (step 0 + sumFin (fun i : Fin (m + 1) => step i.succ))) * k := by
        have step1 : k * normSq (u + v) ≤ (k + 1) * (normSq u + k * normSq v) := by
          rw [← identity]
          exact le_add_of_nonneg_right residualNonneg
        have step2 :
            normSq u + k * normSq v ≤
              k * sumFin (fun i : Fin (m + 1) => step i.succ) + k * step 0 :=
          Arithmetic.add_le_add_direct hTail
            (Arithmetic.mul_le_mul_of_nonneg_left_direct hLast hkPos.le)
        exact (show normSq (u + v) * k = k * normSq (u + v) by ring1).trans_le
          (step1.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct step2 hk1Nonneg).trans_eq (by ring1)))
      have castEq : ((m + 1 + 1 : Nat) : Rational) = k + 1 := Nat.cast_succ (m + 1)
      rw [castEq]
      exact Arithmetic.le_of_mul_le_mul_right_direct scaled hkPos

/-- Euclidean endpoint displacement after sharing one compatible sample at each vertex.

Every edge is read at its own retained indices or later. The endpoints may advance independently,
and the squared Euclidean budget grows by the edge count times the sum of the original tolerances.
-/
public theorem normSq_bound (chain : Chain vertices budget targetStart sourceStart) (times : Fin (count + 1) → Nat)
    (paid : ∀ i, chain.stage i ≤ times i) :
    normSq ((vertices (Fin.last count)).sample (times (Fin.last count)) - (vertices 0).sample (times 0)) ≤
      (count : Rational) * sumFin budget := by
  apply normSq_chain_bound (fun i => (vertices i).sample (times i)) budget
  intro i
  have incoming : (chain.edges.get i).leftIndex ≤ chain.stage i.succ := Data.Nat.Order.le_max_left _ _
  have outgoing : (chain.edges.get i).rightIndex ≤ chain.stage i.castSucc := by
    unfold stage
    rw [Data.Fin.lastCases_castSucc]
    exact Data.Nat.Order.le_max_right _ _
  exact ((chain.edges.get i).close (incoming.trans (paid _)) (outgoing.trans (paid _))).le

/-- Endpoint chordal displacement after sharing one compatible sample at each vertex.

Immediate consequence of `normSq_bound` via `chordalSq_affine_le_normSq`.
-/
public theorem chordal_bound (chain : Chain vertices budget targetStart sourceStart) (times : Fin (count + 1) → Nat)
    (paid : ∀ i, chain.stage i ≤ times i) :
    Chordal.Basic.chordalSq (Line.Proj.affine ((vertices (Fin.last count)).sample (times (Fin.last count))))
        (Line.Proj.affine ((vertices 0).sample (times 0))) ≤ (count : Rational) * sumFin budget :=
  (Chordal.Affine.chordalSq_affine_le_normSq _ _).trans (chain.normSq_bound times paid)

end Chain
end Purelib.Approximation.Gaussian.Equivalence.Comparison
