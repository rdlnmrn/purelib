module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Topology.Knot.Manifold.Surgery

/-!
# Regression checks for Dehn surgery, Casson/Rokhlin invariants, and branched cyclic covers

Kernel-checks (`decide +kernel`):
1. Four independent constructions of the **Poincaré homology 3-sphere `Σ(2, 3, 5)`**:
   - `(-1)`-Dehn surgery `S³_{-1}(3_1)` (`|H₁| = 1`, Casson invariant `λ = -1`, Rokhlin `μ = 1`),
   - 5-fold branched cover `Σ_5(3_1)` (`|H₁| = 1`),
   - 3-fold branched cover `Σ_3(5_1)` (`|H₁| = 1`),
   - 2-fold branched cover `Σ_2(T(3, 5))` (`|H₁| = 1`).
2. Exact 2-fold branched cover determinant identity `|H₁(Σ_2(K); ℤ)| = knotDet K` across 11 knots.
3. Exact `k = 1..6` branched cyclic cover homology order tables via Fox's circulant resultant
   formula across `3_1` (including infinite `H₁(Σ_6(3_1))`), `4_1` (exact Lucas-squared sequence
   `[1, 5, 16, 45, 121, 320]`), `5_1`, `5_2`, and `T(3, 5) = 10_{124}`.
4. Full Markov-invariant Casson/Rokhlin surgery tables and constructive Markov separations.
-/

namespace TestPurelib.Topology.Knot.SurgeryAndCovers

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Manifold.Surgery

private def coverOrders1to6 (c : Closure) : List Nat :=
  let alex := alexanderSymmetric c
  [1, 2, 3, 4, 5, 6].map (fun k => branchedCoverOrderOfPoly k alex)

/-! ## Poincaré homology 3-sphere `Σ(2, 3, 5)` via Dehn surgery and Brieskorn covers -/

private theorem poincare_homology_sphere_constructions :
    isIntegerHomologySphere (-1) 1 = true ∧
    cassonSurgery (-1) rightTrefoil = -1 ∧
    rokhlinSurgery (-1) rightTrefoil = true ∧
    cassonSurgery 1 rightTrefoil = 1 ∧
    branchedCoverOrder 5 rightTrefoil = 1 ∧
    branchedCoverOrder 3 cinquefoil = 1 ∧
    branchedCoverOrder 2 torus35 = 1 ∧
    branchedCoverOrder 4 torus35 = 1 := by
  decide +kernel

/-! ## Double branched cover determinant identity `|H₁(Σ_2(K))| = knotDet K` -/

private theorem double_branched_cover_eq_knotDet :
    [unknot, rightTrefoil, leftTrefoil, figureEight, cinquefoil, knot5_2,
     knot6_2, knot6_3, knot7_1, torus34, torus35].all
      (fun c => decide (branchedCoverOrder 2 c = knotDet c)) = true := by
  decide +kernel

/-! ## Exact `k = 1..6` branched cyclic cover homology tables -/

private theorem branched_cover_tables :
    coverOrders1to6 rightTrefoil = [1, 3, 4, 3, 1, 0] ∧
    coverOrders1to6 figureEight = [1, 5, 16, 45, 121, 320] ∧
    coverOrders1to6 cinquefoil = [1, 5, 1, 5, 16, 5] ∧
    coverOrders1to6 knot5_2 = [1, 7, 25, 63, 121, 175] ∧
    coverOrders1to6 torus35 = [1, 1, 25, 1, 81, 25] := by
  decide +kernel

/-! ## Casson & Rokhlin surgery invariants and constructive Markov separations -/

private theorem casson_and_rokhlin_table :
    [unknot, rightTrefoil, figureEight, cinquefoil, knot5_2,
     knot6_2, knot6_3, knot7_1, torus34, torus35].map (cassonSurgery (-1)) =
      [0, -1, 1, -3, -2, 1, -1, -6, -5, -8] ∧
    [unknot, rightTrefoil, figureEight, cinquefoil, knot5_2,
     knot6_2, knot6_3, knot7_1, torus34, torus35].map (rokhlinSurgery (-1)) =
      [false, true, true, true, false, true, true, false, true, false] := by
  decide +kernel

/-- Constructive Markov separations via Casson's `(-1)`-surgery invariant (`cassonSurgery_markov`). -/
private theorem markov_separations_by_casson :
    ¬ Markov.Equivalent rightTrefoil unknot ∧
    ¬ Markov.Equivalent rightTrefoil figureEight ∧
    ¬ Markov.Equivalent rightTrefoil cinquefoil ∧
    ¬ Markov.Equivalent torus35 unknot := by
  have hList := casson_and_rokhlin_table.1
  have hUnknot : cassonSurgery (-1) unknot = 0 := congrArg (fun xs => xs.getD 0 0) hList
  have hTrefoil : cassonSurgery (-1) rightTrefoil = -1 := congrArg (fun xs => xs.getD 1 0) hList
  have hFig8 : cassonSurgery (-1) figureEight = 1 := congrArg (fun xs => xs.getD 2 0) hList
  have hCinq : cassonSurgery (-1) cinquefoil = -3 := congrArg (fun xs => xs.getD 3 0) hList
  have hT35 : cassonSurgery (-1) torus35 = -8 := congrArg (fun xs => xs.getD 9 0) hList
  exact ⟨not_markovEquivalent_of_casson_ne (-1) (by rw [hTrefoil, hUnknot]; decide),
         not_markovEquivalent_of_casson_ne (-1) (by rw [hTrefoil, hFig8]; decide),
         not_markovEquivalent_of_casson_ne (-1) (by rw [hTrefoil, hCinq]; decide),
         not_markovEquivalent_of_casson_ne (-1) (by rw [hT35, hUnknot]; decide)⟩

/-- Constructive Markov separation via general branched-cover order invariance
(`branchedCoverOrder_markov`): the Poincaré knot `T(3, 5)` has `|H₁(Σ_2)| = 1` (same as `0_1`)
but `|H₁(Σ_3(T(3, 5)))| = 25 ≠ 1 = |H₁(Σ_3(0_1))|`, projected from `branched_cover_tables`. -/
private theorem torus35_not_markov_unknot_via_branched_cover :
    ¬ Markov.Equivalent torus35 unknot := fun hEq => by
  have hCov := branchedCoverOrder_markov 3 hEq
  have h35 : branchedCoverOrder 3 torus35 = 25 :=
    congrArg (fun xs => xs.getD 2 0) branched_cover_tables.2.2.2.2
  have hUnk : branchedCoverOrder 3 unknot = 1 :=
    branchedCoverOrder_unknot 3 (by decide)
  rw [h35, hUnk] at hCov
  cases hCov

end TestPurelib.Topology.Knot.SurgeryAndCovers
