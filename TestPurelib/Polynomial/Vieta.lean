module

import Purelib.Data.Fin.Bijection.Derived
import Purelib.Data.Fin.Bijection.Generated
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.NonrootRoute
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Gaussian.Avoidance
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Polynomial.Vieta.Basic
import Purelib.Polynomial.Vieta.Loop
import Purelib.Polynomial.Vieta.Monodromy

/-!
# Vieta monodromy, non-root connector, and box avoidance regressions
-/

namespace TestPurelib.Polynomial.Vieta

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection (Action)
open Purelib.Data.Fin.Bijection.Transposition (transposition)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.NonrootRoute (ClearRoute)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Multivariate.Gaussian.Avoidance (avoidBoxes terms_ne_nil_of_ne_zero)
open Purelib.Polynomial.Vieta (vietaCoeffs vietaCoeffs_perm)
open Purelib.Polynomial.Vieta.Loop (VietaLoop routeSepBound routeSepBound_pos routeMaxNormSq)
open Purelib.Polynomial.Vieta.Monodromy (standardRoots standardRoots_distinct adjacentVietaLoop
  standardAdjacentLoop adjacent_monodromy_full adjacent_monodromy_nonsolvable)

/-- Univariate clear connector handles nonzero degree-0 constant polynomials. -/
private def constRoute : ClearRoute (DensePolynomial.constant (1 : Canonical)) 0 2 :=
  ClearRoute.connect (DensePolynomial.constant (1 : Canonical)) 0 2
    (by decide) (by decide)

/-- The constant-polynomial connector carries a strictly positive uniform clearance bound. -/
example : 0 < constRoute.minBound :=
  constRoute.minBound_pos

/-- Univariate clear connector joins non-roots `0` and `2` of `z^2 - 1` with positive clearance. -/
private def quadPoly : CoefficientPolynomial :=
  ⟨[-1, 0, 1]⟩

private def quadRoute : ClearRoute quadPoly 0 2 :=
  ClearRoute.connect quadPoly 0 2 (by decide +kernel) (by decide +kernel)

/-- The positive-degree connector avoids roots of `z^2 - 1` with strictly positive clearance. -/
example : 0 < quadRoute.minBound :=
  quadRoute.minBound_pos

/-- Multivariate Gaussian box avoidance locates a non-root of `x_0 * x_1 - x_0` inside proper unit boxes. -/
private def samplePoly : Sparse Canonical 2 :=
  Sparse.add (Sparse.mul (Sparse.atom 0) (Sparse.atom 1)) (Sparse.neg (Sparse.atom 0))

private theorem samplePoly_ne_zero : samplePoly ≠ Sparse.zero := by
  intro hZero
  have hEval : samplePoly.eval (fun i => if i.val = 0 then (1 : Canonical) else 2) = 0 := by
    rw [hZero, Sparse.eval_zero]
  have hVal : samplePoly.eval (fun i => if i.val = 0 then (1 : Canonical) else 2) = 1 := by
    decide +kernel
  rw [hVal] at hEval
  exact (by decide : (1 : Canonical) ≠ 0) hEval

/-- Box avoidance finds a Gaussian-rational point strictly inside `[0, 1]^2` where `samplePoly ≠ 0`. -/
example : ∃ pt : Fin 2 → Canonical,
    (∀ i, Box.unit.StrictContains (pt i)) ∧ samplePoly.eval pt ≠ 0 :=
  let res := avoidBoxes samplePoly (terms_ne_nil_of_ne_zero samplePoly_ne_zero)
    (fun _ => Box.unit) (fun _ => ⟨by decide, by decide⟩)
  ⟨res.val, res.property.1, res.property.2⟩

/-- Vieta coefficients are invariant under every permutation of the roots (checked at `n = 5`). -/
example (p : Fin 5 → Canonical) (perm : Bijection 5 5) (k : Fin 5) :
    vietaCoeffs (fun i => p (perm.forward i)) k = vietaCoeffs p k :=
  vietaCoeffs_perm p perm k

/-- Certified degree-5 adjacent Vieta loops have strictly positive root-separation and clearance bounds. -/
example (edge : Fin 4) :
    0 < routeSepBound (standardAdjacentLoop 4 edge).discRoute ∧
    0 < (standardAdjacentLoop 4 edge).excRoute.minBound :=
  ⟨routeSepBound_pos _, (standardAdjacentLoop 4 edge).excRoute.minBound_pos⟩

/-- Certified degree-6 adjacent Vieta loops have strictly positive root-separation and clearance bounds. -/
example (edge : Fin 5) :
    0 < routeSepBound (standardAdjacentLoop 5 edge).discRoute ∧
    0 < (standardAdjacentLoop 5 edge).excRoute.minBound :=
  ⟨routeSepBound_pos _, (standardAdjacentLoop 5 edge).excRoute.minBound_pos⟩

/-- Certified degree-5 adjacent loop avoiding a nontrivial exceptional locus `E = a_0` at shifted roots. -/
private def shiftedFive : Fin 5 → Canonical :=
  fun k => ⟨((k.val + 1 : Nat) : Rational), 0⟩

private theorem shiftedFive_distinct : ∀ i j : Fin 5, i ≠ j → shiftedFive i ≠ shiftedFive j := by
  decide +kernel

private theorem shiftedFive_a0_ne_zero :
    (Sparse.atom (R := Canonical) (arity := 5) 0).eval (vietaCoeffs shiftedFive) ≠ 0 := by
  decide +kernel

/-- Adjacent Vieta loops avoid `a_0 = 0` at `shiftedFive` with positive exceptional clearance. -/
example (edge : Fin 4) :
    let loop := adjacentVietaLoop shiftedFive shiftedFive_distinct
      (Sparse.atom (R := Canonical) (arity := 5) 0) shiftedFive_a0_ne_zero edge
    0 < loop.excRoute.minBound :=
  (adjacentVietaLoop shiftedFive shiftedFive_distinct
    (Sparse.atom (R := Canonical) (arity := 5) 0) shiftedFive_a0_ne_zero edge).excRoute.minBound_pos

/-- Adjacent monodromy generates all of `S_5` and `S_6` and is nonsolvable at arbitrary derived depth. -/
example (depth : Nat) :
    ¬ Action.Trivial
      (Purelib.Data.Fin.Bijection.derivedAt
        (Action.generated (fun edge : Fin 4 => transposition edge.castSucc edge.succ)) depth) :=
  adjacent_monodromy_nonsolvable (Nat.le_refl 5) depth

example (depth : Nat) :
    ¬ Action.Trivial
      (Purelib.Data.Fin.Bijection.derivedAt
        (Action.generated (fun edge : Fin 5 => transposition edge.castSucc edge.succ)) depth) :=
  adjacent_monodromy_nonsolvable (by decide : 5 ≤ 6) depth

/-- Degree-6 adjacent swaps generate an arbitrary permutation of `Fin 6`. -/
example (perm : Bijection 6 6) :
    (Action.generated (fun edge : Fin 5 => transposition edge.castSucc edge.succ)).contains perm :=
  adjacent_monodromy_full 5 perm

end TestPurelib.Polynomial.Vieta
