module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Group.Wirtinger
import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Topology.Knot.Invariants.Quandle

/-!
# Regression checks for knot groups, Wirtinger homomorphisms, and `A₅` representations

Kernel-checks (`decide +kernel`):
1. Exact `S₃`, `A₄`, and `S₄`-transposition knot-group representation counts across `0_1, 3_1,
   4_1, 5_1, 5_2, T(3,4), T(3,5)` — including separating `4_1` (`|Hom(-, A₄)| = 36`) from `5_1`
   (`|Hom(-, A₄)| = 12`) despite both having determinant `5`.
2. Explicit certified `KnotGroupHom` witnesses proving constructively that `π₁(S³ \ 3_1)`
   (into `S₃`) and `π₁(S³ \ 4_1)` (into `A₄`) are non-abelian.
3. The **Poincaré knot `T(3, 5) = 10_{124}`** theorem: despite having determinant `1` and zero
   nontrivial Fox `3`-, `5`-, or `7`-colorings, the 12-element icosahedral 5-cycle quandle
   `a5Class5Quandle` (`C₅ ⊂ A₅`) counts `132` meridian-preserving representations (vs. `12` for
   `0_1` and `4_1`, and `72` for `3_1` and `5_1`), constructively refuting `Markov.Equivalent`
   with zero axioms.
-/

namespace TestPurelib.Topology.Knot.KnotGroup

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Group.Wirtinger
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.Quandle

/-! ## `S₃`, `A₄`, and `S₄`-transposition representation counts -/

private theorem s3_hom_counts :
    [unknot, rightTrefoil, figureEight, cinquefoil, torus34, torus35].map
      (knotGroupHomCount s3Group) = [6, 12, 6, 6, 12, 6] := by
  decide +kernel

private theorem a4_hom_counts :
    knotGroupHomCount a4Group unknot = 12 ∧
    knotGroupHomCount a4Group rightTrefoil = 36 ∧
    knotGroupHomCount a4Group figureEight = 36 ∧
    knotGroupHomCount a4Group cinquefoil = 12 := by
  decide +kernel

private theorem s4_transposition_counts :
    [unknot, rightTrefoil, figureEight, cinquefoil, knot5_2].map
      (coloringCount s4TranspositionQuandle) = [6, 30, 6, 6, 6] := by
  decide +kernel

/-- Constructive Markov separation of the figure-eight knot `4_1` (`det = 5`) from the
cinquefoil knot `5_1` (`det = 5`) using `A₄` knot-group homomorphisms alone (`36 ≠ 12`). -/
private theorem figureEight_ne_cinquefoil_by_a4 :
    ¬ Markov.Equivalent figureEight cinquefoil :=
  not_markovEquivalent_of_homCount_ne a4Group (by
    rw [a4_hom_counts.2.2.1, a4_hom_counts.2.2.2]; decide)

/-! ## Explicit non-abelian Wirtinger homomorphism witnesses -/

/-- Explicit non-abelian homomorphism `π₁(S³ \ 3_1) → S₃`. -/
private def trefoilS3Hom : KnotGroupHom s3Group rightTrefoil where
  meridian
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
  respectsRelations := by decide +kernel

private theorem trefoil_group_nonabelian : trefoilS3Hom.isNonAbelian :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide +kernel⟩

/-- Explicit non-abelian homomorphism `π₁(S³ \ 4_1) → A₄`. -/
private def figureEightA4Hom : KnotGroupHom a4Group figureEight where
  meridian
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨5, by decide⟩
    | ⟨2, _⟩ => ⟨6, by decide⟩
  respectsRelations := by decide +kernel

private theorem figureEight_group_nonabelian : figureEightA4Hom.isNonAbelian :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide +kernel⟩

/-! ## Poincaré knot `T(3, 5) = 10_{124}`: determinant `1`, detected by `A₅` (`C₅`) -/

/-- `T(3, 5)` has determinant `1` and zero nontrivial Fox `3`-, `5`-, or `7`-colorings,
yet `132` representations into the 12-element 5-cycle conjugacy class `C₅ ⊂ A₅`. -/
private theorem poincare_torus35_a5_detection :
    knotDet torus35 = 1 ∧
    foxColoringCount 3 torus35 = 3 ∧
    foxColoringCount 5 torus35 = 5 ∧
    foxColoringCount 7 torus35 = 7 ∧
    coloringCount a5Class5Quandle unknot = 12 ∧
    coloringCount a5Class5Quandle rightTrefoil = 72 ∧
    coloringCount a5Class5Quandle figureEight = 12 ∧
    coloringCount a5Class5Quandle cinquefoil = 72 ∧
    coloringCount a5Class5Quandle torus35 = 132 := by
  decide +kernel

/-- Constructive Markov separation of the determinant-1 Poincaré knot `T(3, 5) = 10_{124}`
from `0_1`, `3_1`, `4_1`, and `5_1` via `A₅` (`C₅`) representations alone. -/
private theorem poincare_torus35_markov_separations :
    ¬ Markov.Equivalent torus35 unknot ∧
    ¬ Markov.Equivalent torus35 rightTrefoil ∧
    ¬ Markov.Equivalent torus35 figureEight ∧
    ¬ Markov.Equivalent torus35 cinquefoil :=
  ⟨not_markovEquivalent_of_coloringCount_ne a5Class5Quandle (by
      rw [poincare_torus35_a5_detection.2.2.2.2.2.2.2.2,
          poincare_torus35_a5_detection.2.2.2.2.1]; decide),
   not_markovEquivalent_of_coloringCount_ne a5Class5Quandle (by
      rw [poincare_torus35_a5_detection.2.2.2.2.2.2.2.2,
          poincare_torus35_a5_detection.2.2.2.2.2.1]; decide),
   not_markovEquivalent_of_coloringCount_ne a5Class5Quandle (by
      rw [poincare_torus35_a5_detection.2.2.2.2.2.2.2.2,
          poincare_torus35_a5_detection.2.2.2.2.2.2.1]; decide),
   not_markovEquivalent_of_coloringCount_ne a5Class5Quandle (by
      rw [poincare_torus35_a5_detection.2.2.2.2.2.2.2.2,
          poincare_torus35_a5_detection.2.2.2.2.2.2.2.1]; decide)⟩

end TestPurelib.Topology.Knot.KnotGroup
