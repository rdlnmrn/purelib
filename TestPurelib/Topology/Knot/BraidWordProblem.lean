module

import Purelib.Topology.Knot.Braid.Artin
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Topology.Knot.Braid.WordProblem

/-!
# Regression checks for the constructive braid word problem (Dehornoy handle reduction)

Kernel-checks (`decide +kernel`) constructive Artin-equivalence proofs produced by
`artin_of_handleReduce_empty` (Artin braid relation, mixed-sign Yang–Baxter relation, and
4-strand mixed identities), Dehornoy linear order signs `dehornoySign`, and certified
non-equivalence theorems from `checkBraidEqual` (including non-abelianity of `P_3`).
(General Garside half-twist conjugation and full-twist centrality `Δ_n² ∈ Z(B_n)` for all `n`
are proved in `Purelib.Topology.Knot.Braid.Garside` and checked in `GarsideCenter`.)
-/

namespace TestPurelib.Topology.Knot.BraidWordProblem

open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.WordProblem

private def s0 {n : Nat} (h : 0 < n - 1) (s : CrossingSign) : Generator n := ⟨⟨0, h⟩, s⟩
private def s1 {n : Nat} (h : 1 < n - 1) (s : CrossingSign) : Generator n := ⟨⟨1, h⟩, s⟩
private def s2 {n : Nat} (h : 2 < n - 1) (s : CrossingSign) : Generator n := ⟨⟨2, h⟩, s⟩

private def a0 : Generator 3 := s0 (by decide) .positive
private def a1 : Generator 3 := s1 (by decide) .positive
private def a0i : Generator 3 := s0 (by decide) .negative
private def a1i : Generator 3 := s1 (by decide) .negative

private def b0 : Generator 4 := s0 (by decide) .positive
private def b1 : Generator 4 := s1 (by decide) .positive
private def b2 : Generator 4 := s2 (by decide) .positive
private def b0i : Generator 4 := s0 (by decide) .negative
private def b1i : Generator 4 := s1 (by decide) .negative
private def b2i : Generator 4 := s2 (by decide) .negative

/-! ## Constructive Artin equivalences via Dehornoy handle reduction -/

private theorem artin_relation_b3 :
    Artin.Equivalent [a0, a1, a0] [a1, a0, a1] :=
  artin_of_handleReduce_empty (fuel := 20) (by decide +kernel)

private theorem mixed_sign_yang_baxter :
    Artin.Equivalent [a0, a1i, a0i] [a1i, a0i, a1] :=
  artin_of_handleReduce_empty (fuel := 20) (by decide +kernel)

private theorem four_strand_mixed_identity :
    Artin.Equivalent [b0, b1, b2, b1i, b0i] [b2i, b1i, b0, b1, b2] :=
  artin_of_handleReduce_empty (fuel := 40) (by decide +kernel)

/-! ## Dehornoy linear order signs -/

private theorem dehornoy_order_checks :
    dehornoySign 30 [a0, a1i, a0] = some 1 ∧
    dehornoySign 30 [a1, a0i, a1] = some (-1) ∧
    dehornoySign 30 ([a0, a1, a0] ++ Word.inverse [a1, a0, a1]) = some 0 ∧
    dehornoySign 30 [a1i, a0, a1] = some 1 ∧
    dehornoySign 30 (Word.inverse [a1i, a0, a1]) = some (-1) := by
  decide +kernel

/-! ## Certified non-equivalences via `checkBraidEqual` -/

private theorem extract_notEqual {n : Nat} {w₁ w₂ : Word n} (fuel : Nat)
    (hCert : (match checkBraidEqual fuel w₁ w₂ with | .notEqual _ _ => true | _ => false) = true) :
    ¬ Artin.Equivalent w₁ w₂ := by
  cases h : checkBraidEqual fuel w₁ w₂ with
  | equal _ => rw [h] at hCert; cases hCert
  | notEqual hNe _ => exact hNe
  | inconclusive _ _ => rw [h] at hCert; cases hCert

/-- Writhe obstruction: `σ_0 ≠ σ_0⁻¹` in `B_3`. -/
private theorem not_eq_writhe : ¬ Artin.Equivalent [a0] [a0i] :=
  extract_notEqual 10 (by decide +kernel)

/-- Permutation obstruction: `σ_0 ≠ σ_1` in `B_3` (same writhe `1`). -/
private theorem not_eq_perm : ¬ Artin.Equivalent [a0] [a1] :=
  extract_notEqual 10 (by decide +kernel)

/-- Reduced Burau obstruction: pure braid `σ_0² σ_1⁻² ≠ 1` in `P_3` (same writhe `0`,
same trivial permutation). -/
private theorem not_eq_pure_braid : ¬ Artin.Equivalent [a0, a0, a1i, a1i] [] :=
  extract_notEqual 10 (by decide +kernel)

/-- The pure braid group `P_3` is non-abelian: `σ_0² σ_1² ≠ σ_1² σ_0²` in `B_3`
(same writhe `4`, same trivial permutation, separated constructively by reduced Burau). -/
private theorem pure_braid_group_nonabelian :
    ¬ Artin.Equivalent [a0, a0, a1, a1] [a1, a1, a0, a0] :=
  extract_notEqual 10 (by decide +kernel)

end TestPurelib.Topology.Knot.BraidWordProblem
