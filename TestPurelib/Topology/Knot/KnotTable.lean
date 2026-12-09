module

import Purelib.Examples.Topology.Knot.KnotTable
import Purelib.Topology.Knot.Braid.Markov

/-!
# Regression checks for the certified 20-entry knot and link table

Kernel-checks (`decide +kernel`) the unified `KnotProfile` invariant table across prime knots,
composite knots, a determinant-1 satellite knot, and classic multi-component links, and
verifies pairwise Markov separation across all `190` pairs via `canonicalTable_pairwise_markov_distinct`.
-/

namespace TestPurelib.Topology.Knot.KnotTable

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Examples.Topology.Knot.KnotTable
open Purelib.Topology.Knot.Braid

private def boolInt (b : Bool) : Int := if b then 1 else 0

private def scalarSummary (c : Closure) : List Int :=
  let p := computeProfile c
  [(p.bounds.components : Int), (p.bounds.braidIndexBound : Int), (p.numeric.det : Int),
   p.numeric.signature, boolInt p.numeric.arf, p.numeric.v2, p.numeric.v3,
   boolInt p.numeric.passesSlice]

/-- Verify key scalar invariants of `computeProfile` across prime, composite, and satellite knots. -/
private theorem knotTable_profiles_verified :
    scalarSummary unknot = [1, 1, 1, 0, 0, 0, 0, 1] ∧
    scalarSummary rightTrefoil = [1, 2, 3, -2, 1, 1, 1, 0] ∧
    scalarSummary leftTrefoil = [1, 2, 3, 2, 1, 1, -1, 0] ∧
    scalarSummary figureEight = [1, 3, 5, 0, 1, -1, 0, 0] ∧
    scalarSummary knot5_2 = [1, 3, 7, -2, 0, 2, 3, 0] ∧
    scalarSummary knot6_3 = [1, 3, 13, 0, 1, 1, 0, 0] ∧
    scalarSummary grannyKnot = [1, 3, 9, -4, 0, 2, 2, 0] ∧
    scalarSummary squareKnot = [1, 3, 9, 0, 0, 2, 0, 1] ∧
    (let p := computeProfile torus35;
      [p.bounds.components, p.numeric.det, p.bounds.sliceGenusBound]) = [1, 1, 4] ∧
    (let p := computeProfile borromean;
      [p.bounds.components, p.bounds.braidIndexBound, p.bounds.crossingBound]) =
      [3, 3, 6] := by
  decide +kernel

/-- All 190 distinct pairs in `canonicalTable` are constructively non-Markov-equivalent. -/
private theorem knotTable_all_190_pairs_distinct :
    ∀ i j : Fin 20, i ≠ j → ¬ Markov.Equivalent (canonicalTable i) (canonicalTable j) :=
  canonicalTable_pairwise_markov_distinct

end TestPurelib.Topology.Knot.KnotTable
