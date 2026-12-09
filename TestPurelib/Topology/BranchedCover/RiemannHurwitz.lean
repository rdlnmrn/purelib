module

import Purelib.Curves.Superelliptic.Topology.RiemannHurwitz
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Complete
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.BranchedCover.RiemannHurwitz
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture
import TestPurelib.Curves.Superelliptic.Inputs

/-!
# Regressions for standalone Riemann–Hurwitz on sewn finite covers

Checks:
1. Three-sheet coprime quartic (`y³ = x⁴ - 1`): single infinity cycle of
   ramification index 3, total defect 10, `χ = -4`, genus 3, agreeing with
   `quarticCurve.cellComplex`.
2. Three-sheet squarefree cubic (`y³ = f₃(x)`): infinity permutation fixes all
   3 sheets (three length-1 cycles, defect 0 at infinity), total defect 6,
   `χ = 0`, genus 1, agreeing with `cubicInput.prepareCells.complex`.
3. Non-sphere base surface (torus `χ(base) = 0`, degree 2 cover branched at 2
   vertices): `χ(cover) = 2 · 0 - 2 = -2` (genus 2).
-/

namespace TestPurelib.Topology.BranchedCover.RiemannHurwitz

open Purelib.Curves.Superelliptic
open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Topology.BranchedCover
open TestPurelib.Curves.Superelliptic.Inputs (quarticCurve)
open TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic (cubicInput cubicDegree)

/-- Degree of the retained three-sheet quartic fixture. -/
private theorem quartic_degree : quarticCurve.polynomial.natDegree = 4 := by
  decide +kernel

/-- The three-sheet quartic cover has a single cycle of ramification index 3 above infinity,
total defect 10, Euler characteristic `-4`, genus 3, and exact cell-count agreement with `quarticCurve.cellComplex`. -/
private theorem quartic_riemannHurwitz :
    quarticCurve.sewnBranchedCover.cycleCount ⟨0, quarticCurve.basePositive⟩ = 1 ∧
      quarticCurve.sewnBranchedCover.ramificationDefect ⟨0, quarticCurve.basePositive⟩ = 2 ∧
      quarticCurve.sewnBranchedCover.totalRamificationDefect = 10 ∧
      quarticCurve.sewnBranchedCover.eulerCharacteristic = -4 ∧
      quarticCurve.cellGenus = 3 ∧
      quarticCurve.sewnBranchedCover.liftedVertices.length = quarticCurve.cellComplex.vertices.length ∧
      quarticCurve.sewnBranchedCover.liftedEdges.length = quarticCurve.cellComplex.edges.length ∧
      quarticCurve.sewnBranchedCover.liftedFaces.length = quarticCurve.cellComplex.faces.length := by
  have hInf := quarticCurve.sewnBranchedCover_cycleCount ⟨0, quarticCurve.basePositive⟩
  have hCounts := quarticCurve.sewnBranchedCover_cellCounts
  have hGenus : quarticCurve.cellGenus = 3 := by
    rw [quarticCurve.cellGenus_eq, quartic_degree]
  have hEuler : quarticCurve.sewnBranchedCover.eulerCharacteristic = -4 := by
    rw [quarticCurve.sewnBranchedCover_eulerCharacteristic, hGenus]
    decide
  have hDefect : quarticCurve.sewnBranchedCover.totalRamificationDefect = 10 := by
    have hRH := quarticCurve.sewnBranchedCover.eulerCharacteristic_spherePolygon
    rw [hEuler] at hRH
    omega0
  exact ⟨hInf.1, hInf.2, hDefect, hEuler, hGenus, hCounts.1, hCounts.2.1, hCounts.2.2⟩

/-- The three-sheet squarefree cubic fixes all three sheets above infinity, giving 3 length-1 cycles,
infinity defect 0, total defect 6, `χ = 0`, genus 1, and exact cell-count agreement with `cubicInput.prepareCells`. -/
private theorem cubic_riemannHurwitz :
    let prepared := cubicInput.prepareCells
    (∀ sheet, (cubicInput.sewnBranchedCover.localPermutation ⟨0, Nat.zero_lt_succ _⟩).forward sheet = sheet) ∧
      cubicInput.sewnBranchedCover.cycleCount ⟨0, Nat.zero_lt_succ _⟩ = 3 ∧
      cubicInput.sewnBranchedCover.ramificationDefect ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧
      cubicInput.sewnBranchedCover.totalRamificationDefect = 6 ∧
      cubicInput.sewnBranchedCover.eulerCharacteristic = 0 ∧
      cubicInput.genusCertificate.genus = 1 ∧
      cubicInput.sewnBranchedCover.liftedVertices.length = prepared.complex.vertices.length ∧
      cubicInput.sewnBranchedCover.liftedEdges.length = prepared.complex.edges.length ∧
      cubicInput.sewnBranchedCover.liftedFaces.length = prepared.complex.faces.length := by
  intro prepared
  have hMod : cubicInput.polynomial.natDegree % 3 = 0 := by
    rw [cubicDegree]
  have hFixed : ∀ sheet,
      (cubicInput.sewnBranchedCover.localPermutation ⟨0, Nat.zero_lt_succ _⟩).forward sheet = sheet :=
    fun sheet => cubicInput.sewnBranchedCover_infinity_all_fixed hMod sheet
  have hInf := cubicInput.sewnBranchedCover.cycleCount_of_all_fixed ⟨0, Nat.zero_lt_succ _⟩ hFixed
  have hCounts := cubicInput.sewnBranchedCover_cellCounts prepared.components prepared.positions prepared.lowers
  rw [← prepared.complex_eq] at hCounts
  have hDiv : cubicInput.ramificationDivisor = 3 := by
    have hEq := (cubicInput.sewnBranchedCover_infinity_cycleCount).1
    rw [hInf.1] at hEq
    exact hEq.symm
  have hDefect : cubicInput.sewnBranchedCover.totalRamificationDefect = 6 := by
    rw [cubicInput.sewnBranchedCover_totalDefect, cubicInput.branchProfile_totalDefect, cubicDegree, hDiv]
  have hEuler : cubicInput.sewnBranchedCover.eulerCharacteristic = 0 := by
    rw [cubicInput.sewnBranchedCover.eulerCharacteristic_spherePolygon, hDefect]
    decide
  have hGenus : cubicInput.genusCertificate.genus = 1 := by
    have hE := cubicInput.sewnBranchedCover_eulerCharacteristic
    rw [hEuler] at hE
    omega0
  exact ⟨hFixed, hInf.1, hInf.2, hDefect, hEuler, hGenus, hCounts.1, hCounts.2.1, hCounts.2.2⟩

/-- Non-sphere closed oriented base surface: torus cell decomposition `(V = 2, E = 4, F = 2)` with `χ(base) = 0`. -/
private def torusBase : BaseCellDecomposition :=
  { vertices := 2, edges := 4, faces := 2 }

/-- The transposition swapping sheets `0` and `1` on a degree-2 cover. -/
private def swapTwo : Bijection 2 2 where
  forward := fun s => ⟨1 - s.val, by omega0⟩
  backward := fun s => ⟨1 - s.val, by omega0⟩
  backward_forward := by
    intro s
    apply Fin.ext
    change 1 - (1 - s.val) = s.val
    omega0
  forward_backward := by
    intro s
    apply Fin.ext
    change 1 - (1 - s.val) = s.val
    omega0

/-- The sheet transposition on a 2-sheet cover is a single 2-cycle. -/
private theorem swapTwo_isSingleCycle : IsSingleCycle swapTwo where
  return_at_count := by
    intro s
    apply Fin.ext
    change 1 - (1 - s.val) = s.val
    omega0
  no_early_return := by
    intro s steps hPos hLt hEq
    have hOne : steps = 1 := by omega0
    subst hOne
    have hVal := congrArg Fin.val hEq
    change 1 - s.val = s.val at hVal
    omega0

/-- Degree-2 sewn branched cover of the torus branched at both base vertices (`χ = 2 · 0 - 2 = -2`, genus 2). -/
private def torusDoubleCover : SewnBranchedCover 2 torusBase where
  degreePositive := by decide
  localPermutation := fun _ => swapTwo
  decomposition := fun _ => CompleteDecomposition.ofBijection swapTwo

/-- Riemann–Hurwitz over the torus (`χ(base) = 0`): degree-2 cover with two simple branch points has `χ = -2`. -/
private theorem torus_double_riemannHurwitz :
    torusBase.eulerCharacteristic = 0 ∧
      torusDoubleCover.liftedVertices.length = 2 ∧
      torusDoubleCover.liftedEdges.length = 8 ∧
      torusDoubleCover.liftedFaces.length = 4 ∧
      torusDoubleCover.totalRamificationDefect = 2 ∧
      torusDoubleCover.eulerCharacteristic = -2 := by
  have hBase : torusBase.eulerCharacteristic = 0 := by decide
  have hV0 := torusDoubleCover.cycleCount_of_singleCycle ⟨0, by decide⟩ swapTwo_isSingleCycle
  have hV1 := torusDoubleCover.cycleCount_of_singleCycle ⟨1, by decide⟩ swapTwo_isSingleCycle
  have hVert : torusDoubleCover.liftedVertices.length = 2 := by
    rw [torusDoubleCover.liftedVertices_length]
    change torusDoubleCover.cycleCount ⟨0, by decide⟩ + (torusDoubleCover.cycleCount ⟨1, by decide⟩ + 0) = 2
    rw [hV0.1, hV1.1]
  have hEdge : torusDoubleCover.liftedEdges.length = 8 := torusDoubleCover.liftedEdges_length
  have hFace : torusDoubleCover.liftedFaces.length = 4 := torusDoubleCover.liftedFaces_length
  have hDef : torusDoubleCover.totalRamificationDefect = 2 := by
    change torusDoubleCover.ramificationDefect ⟨0, by decide⟩ +
      (torusDoubleCover.ramificationDefect ⟨1, by decide⟩ + 0) = 2
    rw [hV0.2, hV1.2]
  have hEuler : torusDoubleCover.eulerCharacteristic = -2 := by
    rw [torusDoubleCover.eulerCharacteristic_eq_riemannHurwitz, hBase, hDef]
    decide
  exact ⟨hBase, hVert, hEdge, hFace, hDef, hEuler⟩

/-- Zero-exponent powered-cycle decomposition works without a positivity hypothesis and yields `count` fixed cycles. -/
private theorem zero_exponent_power_cycles :
    (CompleteDecomposition.ofBijection (Bijection.identity 2)).components.length = 2 := by
  have h := components_length_power_of_same (matching := Bijection.identity 2) (single := swapTwo)
    swapTwo_isSingleCycle 0 (by decide) (fun _ => rfl) (CompleteDecomposition.ofBijection (Bijection.identity 2))
  exact h

/-- Ramification-index Riemann–Hurwitz formula `χ(cover) = d · χ(base) − Σ_{P ∈ cover} (e_P − 1)`
matches the torus double cover (`Σ (e_P - 1) = 2`) and the three-sheet quartic (`Σ (e_P - 1) = 10`). -/
private theorem ramificationIndex_form_matches :
    (torusDoubleCover.liftedVertices.map (fun p => torusDoubleCover.ramificationIndex p - 1)).sum = 2 ∧
      (quarticCurve.sewnBranchedCover.liftedVertices.map
        (fun p => quarticCurve.sewnBranchedCover.ramificationIndex p - 1)).sum = 10 := by
  have hTorus := torusDoubleCover.totalRamificationDefect_eq_sum_lifted.symm.trans torus_double_riemannHurwitz.2.2.2.2.1
  have hQuartic := quarticCurve.sewnBranchedCover.totalRamificationDefect_eq_sum_lifted.symm.trans
    quartic_riemannHurwitz.2.2.1
  exact ⟨hTorus, hQuartic⟩

end TestPurelib.Topology.BranchedCover.RiemannHurwitz
