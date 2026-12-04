module

import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Examples.Topology.Knot.Catalog
import Purelib.NumberTheory.DedekindSum
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Manifold.Surgery

/-!
# Regressions for Dedekind sums, rational `p/q`-Dehn surgery, and lens spaces

Exercises exact rational Dedekind sums, Dedekind reciprocity, fast Euclidean evaluation,
lens space homotopy-vs-homeomorphism separation (`L(7, 1)` vs `L(7, 2)`), and rational
Casson–Walker surgery invariants on `0_1`, `3_1`, `4_1`, and `5_1`.
-/

namespace TestPurelib.Topology.Knot.RationalSurgery

open Purelib.Data.Rat.Fraction
open Purelib.Examples.Topology.Knot.Catalog
open Purelib.NumberTheory.DedekindSum
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Manifold.Surgery

private abbrev trefoil : Closure := rightTrefoil

/-! ## Exact Dedekind sum evaluations and fast Euclidean agreement -/

private theorem dedekind_exact_values :
    dedekindSum 1 1 = (0 : Rational) ∧
    dedekindSum 1 5 = (1 : Rational) / (5 : Rational) ∧
    dedekindSum 2 5 = (0 : Rational) ∧
    dedekindSum 1 7 = (5 : Rational) / (14 : Rational) ∧
    dedekindSum 2 7 = (1 : Rational) / (14 : Rational) ∧
    dedekindSum 3 7 = -((1 : Rational) / (14 : Rational)) ∧
    dedekindSum 5 11 = -((5 : Rational) / (22 : Rational)) := by
  decide +kernel

private theorem dedekind_fast_agreement :
    dedekindSumFast 3 7 = dedekindSum 3 7 ∧
    dedekindSumFast 5 13 = dedekindSum 5 13 ∧
    dedekindSumFast 17 29 = dedekindSum 17 29 ∧
    dedekindSumFast (-7) 19 = dedekindSum (-7) 19 := by
  decide +kernel

private theorem dedekind_reciprocity_checks :
    (12 : Rational) * 5 * 7 * (dedekindSum 7 5 + dedekindSum 5 7) =
      (5 : Rational) * 5 + 7 * 7 + 1 - 3 * 5 * 7 ∧
    (12 : Rational) * 11 * 13 * (dedekindSum 13 11 + dedekindSum 11 13) =
      (11 : Rational) * 11 + 13 * 13 + 1 - 3 * 11 * 13 := by
  decide +kernel

/-! ## Lens space classification and separation -/

private theorem lens_7_1_vs_7_2_cassonWalker :
    cassonWalkerSurgery 7 1 ⟨1, []⟩ = -((5 : Rational) / (28 : Rational)) ∧
    cassonWalkerSurgery 7 2 ⟨1, []⟩ = -((1 : Rational) / (28 : Rational)) ∧
    cassonWalkerSurgery 7 1 ⟨1, []⟩ ≠ cassonWalkerSurgery 7 2 ⟨1, []⟩ := by
  decide +kernel

private theorem lens_7_1_7_2_homotopy_not_homeomorphic :
    lensHomotopyEquivalent 7 1 7 2 ∧ ¬ lensHomeomorphic 7 1 7 2 :=
  ⟨lens_7_1_homotopy_7_2, lens_7_1_not_homeomorphic_7_2⟩

private theorem lens_7_2_homeomorphic_7_4 :
    lensHomeomorphic 7 2 7 4 ∧
    dedekindSum 2 7 = dedekindSum 4 7 :=
  ⟨⟨rfl, Or.inr (by decide)⟩, by decide +kernel⟩

/-! ## Rational Casson–Walker surgery invariants on knots -/

private theorem cassonWalker_unit_agreement :
    cassonWalkerSurgery 1 3 trefoil = (cassonSurgery 3 trefoil : Rational) ∧
    cassonWalkerSurgery 1 (-2) figureEight = (cassonSurgery (-2) figureEight : Rational) ∧
    cassonWalkerSurgery 1 5 cinquefoil = (cassonSurgery 5 cinquefoil : Rational) := by
  decide +kernel

private theorem cassonWalker_trefoil_and_figureEight :
    cassonWalkerSurgery 5 1 trefoil = (1 : Rational) / (10 : Rational) ∧
    cassonWalkerSurgery 5 2 trefoil = (2 : Rational) / (5 : Rational) ∧
    cassonWalkerSurgery 5 1 figureEight = -((3 : Rational) / (10 : Rational)) ∧
    cassonWalkerSurgery 7 2 trefoil = (1 : Rational) / (4 : Rational) ∧
    cassonWalkerSurgery 7 2 figureEight = -((9 : Rational) / (28 : Rational)) := by
  decide +kernel

private theorem cassonWalker_mirror_checks :
    cassonWalkerSurgery (-5) 2 (mirror trefoil) = -cassonWalkerSurgery 5 2 trefoil ∧
    cassonWalkerSurgery (-7) 3 (mirror figureEight) = -cassonWalkerSurgery 7 3 figureEight := by
  exact ⟨cassonWalkerSurgery_mirror 5 2 trefoil, cassonWalkerSurgery_mirror 7 3 figureEight⟩

end TestPurelib.Topology.Knot.RationalSurgery
