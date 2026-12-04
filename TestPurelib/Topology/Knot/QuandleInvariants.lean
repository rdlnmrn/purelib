module

import Purelib.Topology.Knot.Braid.Artin
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Invariants.Cocycle
import Purelib.Topology.Knot.Invariants.Quandle
import Purelib.Topology.Knot.Torus.Basic

/-!
# Regression checks for quandle coloring and 2-cocycle knot invariants

Exercises Fox `m`-colorings, tetrahedral `Q_4`-colorings, and the non-coboundary
`ℤ / 2ℤ` 2-cocycle state-sum invariant to prove constructive Markov non-equivalence
among the unknot, trefoil `3_1`, figure-eight `4_1`, cinquefoil `5_1`, three-twist
knot `5_2`, and torus link `T(2, 6)`.
-/

namespace TestPurelib.Topology.Knot.QuandleInvariants

open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Invariants.Cocycle
open Purelib.Topology.Knot.Invariants.Quandle
open Purelib.Topology.Knot.Torus.Basic

private def unknotBraid : Closure := ⟨1, []⟩

private def trefoilBraid : Closure :=
  (⟨2, 3, by decide, by decide⟩ : PowerSingularity).closure

private def figureEightBraid : Closure :=
  ⟨3, [Generator.lower 0 .positive, Generator.upper 0 .negative,
       Generator.lower 0 .positive, Generator.upper 0 .negative]⟩

private def cinquefoilBraid : Closure :=
  (⟨2, 5, by decide, by decide⟩ : PowerSingularity).closure

private def threeTwistBraid : Closure :=
  ⟨3, [Generator.lower 0 .positive, Generator.lower 0 .positive, Generator.lower 0 .positive,
       Generator.upper 0 .positive, Generator.lower 0 .negative, Generator.upper 0 .positive]⟩

private def torus26Braid : Closure :=
  (⟨2, 6, by decide, by decide⟩ : PowerSingularity).closure

/-- Fox 3-coloring counts separate the trefoil (`9`) from the unknot, `4_1`, `5_1`, and `5_2` (`3`). -/
private theorem fox3_values :
    foxColoringCount 3 unknotBraid = 3 ∧
      foxColoringCount 3 trefoilBraid = 9 ∧
      foxColoringCount 3 figureEightBraid = 3 ∧
      foxColoringCount 3 cinquefoilBraid = 3 ∧
      foxColoringCount 3 threeTwistBraid = 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Fox 5-coloring counts identify `4_1` and `5_1` (`25`) against the unknot, `3_1`, and `5_2` (`5`). -/
private theorem fox5_values :
    foxColoringCount 5 unknotBraid = 5 ∧
      foxColoringCount 5 figureEightBraid = 25 ∧
      foxColoringCount 5 cinquefoilBraid = 25 ∧
      foxColoringCount 5 threeTwistBraid = 5 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Fox 7-coloring count distinguishes the three-twist knot `5_2` (`49`) from the unknot (`7`). -/
private theorem fox7_threeTwist :
    foxColoringCount 7 unknotBraid = 7 ∧
      foxColoringCount 7 threeTwistBraid = 49 :=
  ⟨by decide, by decide⟩

/-- Tetrahedral `Q_4`-colorings separate `4_1` (`16`) from `5_1` (`4`) despite identical Fox 5-counts. -/
private theorem tetrahedral_values :
    coloringCount FiniteQuandle.tetrahedral unknotBraid = 4 ∧
      coloringCount FiniteQuandle.tetrahedral trefoilBraid = 16 ∧
      coloringCount FiniteQuandle.tetrahedral figureEightBraid = 16 ∧
      coloringCount FiniteQuandle.tetrahedral cinquefoilBraid = 4 ∧
      coloringCount FiniteQuandle.tetrahedral torus26Braid = 16 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The `ℤ / 2ℤ` tetrahedral 2-cocycle state-sum detects nontrivial weight-1 colorings on `3_1` and `4_1`
while vanishing on the unknot and `T(2, 6)` (which shares 16 `Q_4`-colorings with `3_1`). -/
private theorem tetrahedralCocycle_spectra :
    cocycleSpectrum tetrahedralCocycle unknotBraid = [4, 0] ∧
      cocycleSpectrum tetrahedralCocycle trefoilBraid = [4, 12] ∧
      cocycleSpectrum tetrahedralCocycle figureEightBraid = [4, 12] ∧
      cocycleSpectrum tetrahedralCocycle torus26Braid = [16, 0] :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Constructive knottedness of the trefoil `3_1` via Fox 3-colorings. -/
private theorem trefoil_not_unknot : ¬ Markov.Equivalent trefoilBraid unknotBraid :=
  not_markovEquivalent_of_coloringCount_ne (FiniteQuandle.dihedral 3) (by decide)

/-- Constructive knottedness of the figure-eight knot `4_1` via Fox 5-colorings. -/
private theorem figureEight_not_unknot : ¬ Markov.Equivalent figureEightBraid unknotBraid :=
  not_markovEquivalent_of_coloringCount_ne (FiniteQuandle.dihedral 5) (by decide)

/-- Constructive separation of `3_1` and `4_1` via Fox 3-colorings. -/
private theorem trefoil_not_figureEight : ¬ Markov.Equivalent trefoilBraid figureEightBraid :=
  not_markovEquivalent_of_coloringCount_ne (FiniteQuandle.dihedral 3) (by decide)

/-- Constructive separation of `4_1` and `5_1` (both determinant 5) via the tetrahedral quandle `Q_4`. -/
private theorem figureEight_not_cinquefoil : ¬ Markov.Equivalent figureEightBraid cinquefoilBraid :=
  not_markovEquivalent_of_coloringCount_ne FiniteQuandle.tetrahedral (by decide)

/-- Constructive knottedness of the three-twist knot `5_2` via Fox 7-colorings. -/
private theorem threeTwist_not_unknot : ¬ Markov.Equivalent threeTwistBraid unknotBraid :=
  not_markovEquivalent_of_coloringCount_ne (FiniteQuandle.dihedral 7) (by decide)

/-- Constructive separation of `3_1` and `T(2, 6)` (both having 16 `Q_4`-colorings) via `tetrahedralCocycle`. -/
private theorem trefoil_not_torus26_by_cocycle : ¬ Markov.Equivalent trefoilBraid torus26Braid :=
  not_markovEquivalent_of_cocycleCount_ne tetrahedralCocycle ⟨1, by decide⟩ (by decide)

end TestPurelib.Topology.Knot.QuandleInvariants
