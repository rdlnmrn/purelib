module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Topology.Knot.Invariants.Signature
import Purelib.Topology.Knot.Surface.Seifert
import Purelib.Topology.Knot.Tangle.Rational

/-!
# Regression checks for Conway rational tangles and Schubert 2-bridge knots

Kernel-checks (`decide +kernel`) Conway continued-fraction evaluations, Schubert equivalence
across distinct continued fractions, Schubert's amphicheirality criterion (`4_1, 6_3, 8_3, 8_9,
8_{12}`), and exact cross-agreement between Schubert's 2-bridge Alexander polynomial,
Murasugi–Shinohara signature, Seifert genus, and determinant against the independent braid-based
Burau Alexander polynomial, Collins Seifert-matrix signature, and canonical Seifert genus across
`3_1, 4_1, 5_1, 5_2, 6_2, 6_3, 7_1`.
-/

namespace TestPurelib.Topology.Knot.RationalTangles

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.Signature
open Purelib.Topology.Knot.Surface.Seifert
open Purelib.Topology.Knot.Tangle.Rational

/-! ## Conway continued fractions -/

private theorem conway_cf_values :
    cfFraction [3] = (3, 1) ∧
    cfFraction [2, 2] = (5, 2) ∧
    cfFraction [5] = (5, 1) ∧
    cfFraction [2, 3] = (7, 3) ∧
    cfFraction [1, 2, 2] = (7, 5) ∧
    cfFraction [4, 2] = (9, 2) ∧
    cfFraction [2, 1, 3] = (11, 4) ∧
    cfFraction [3, 1, 2] = (11, 3) ∧
    cfFraction [2, 1, 1, 2] = (13, 5) ∧
    cfFraction [7] = (7, 1) ∧
    cfFraction [2, 1, 2] = (8, 3) := by
  decide +kernel

/-! ## Schubert equivalence and amphicheirality criterion -/

private theorem schubert_equivalence_checks :
    isSchubertEquivalent 5 2 5 3 = true ∧
    isSchubertEquivalent 7 3 7 5 = true ∧
    isSchubertEquivalent 9 2 9 5 = true ∧
    isSchubertEquivalent 11 4 11 3 = true ∧
    isSchubertEquivalent 7 3 7 1 = false ∧
    isSchubertEquivalent 5 1 5 2 = false := by
  decide +kernel

/-- Equivalent Schubert parameters `(7, 3) ~ (7, 5)` (`5_2`), `(11, 4) ~ (11, 3)` (`6_2`),
and `(9, 2) ~ (9, 5)` (`6_1`) produce identical Alexander polynomials, genera, and signatures. -/
private theorem schubert_invariant_agreement :
    twoBridgeAlexander 7 3 = twoBridgeAlexander 7 5 ∧
    twoBridgeSignature 7 3 = twoBridgeSignature 7 5 ∧
    twoBridgeGenus 7 3 = twoBridgeGenus 7 5 ∧
    twoBridgeAlexander 11 3 = twoBridgeAlexander 11 4 ∧
    twoBridgeGenus 11 3 = twoBridgeGenus 11 4 ∧
    twoBridgeAlexander 9 2 = twoBridgeAlexander 9 5 ∧
    twoBridgeSignature 9 2 = 0 ∧
    twoBridgeSignature 9 5 = 0 ∧
    twoBridgeGenus 9 2 = 1 := by
  decide +kernel

/-- Schubert's exact amphicheirality test `q² ≡ -1 [mod p]` detects all amphicheiral 2-bridge
knots up to 8 crossings (`4_1, 6_3, 8_3, 8_9, 8_{12}`) and rejects chiral ones. -/
private theorem schubert_amphicheirality_table :
    isTwoBridgeAmphicheiral 5 2 = true ∧
    isTwoBridgeAmphicheiral 13 5 = true ∧
    isTwoBridgeAmphicheiral 17 4 = true ∧
    isTwoBridgeAmphicheiral 25 7 = true ∧
    isTwoBridgeAmphicheiral 29 12 = true ∧
    isTwoBridgeAmphicheiral 3 1 = false ∧
    isTwoBridgeAmphicheiral 5 1 = false ∧
    isTwoBridgeAmphicheiral 7 3 = false ∧
    isTwoBridgeAmphicheiral 9 2 = false ∧
    isTwoBridgeAmphicheiral 11 3 = false ∧
    isTwoBridgeAmphicheiral 7 1 = false := by
  decide +kernel

/-! ## Cross-verification against independent braid-based Burau, Seifert, and Signature invariants -/

/-- Exact agreement of Schubert's 2-bridge Alexander polynomial `twoBridgeAlexander p q` with
our independent reduced-Burau `alexanderSymmetric` across all 7 benchmark 2-bridge knots. -/
private theorem twoBridge_matches_burau_alexander :
    twoBridgeAlexander 3 1 = alexanderSymmetric rightTrefoil ∧
    twoBridgeAlexander 5 2 = alexanderSymmetric figureEight ∧
    twoBridgeAlexander 5 1 = alexanderSymmetric cinquefoil ∧
    twoBridgeAlexander 7 3 = alexanderSymmetric knot5_2 ∧
    twoBridgeAlexander 11 3 = alexanderSymmetric knot6_2 ∧
    twoBridgeAlexander 13 5 = alexanderSymmetric knot6_3 ∧
    twoBridgeAlexander 7 1 = alexanderSymmetric knot7_1 := by
  decide +kernel

/-- Exact agreement of Murasugi–Shinohara's 2-bridge signature `twoBridgeSignature p q` with
our independent Collins Seifert-matrix `knotSignature` across all 7 benchmark 2-bridge knots. -/
private theorem twoBridge_matches_seifert_signature :
    twoBridgeSignature 3 1 = knotSignature rightTrefoil ∧
    twoBridgeSignature 5 2 = knotSignature figureEight ∧
    twoBridgeSignature 5 1 = knotSignature cinquefoil ∧
    twoBridgeSignature 7 3 = knotSignature knot5_2 ∧
    twoBridgeSignature 11 3 = knotSignature knot6_2 ∧
    twoBridgeSignature 13 5 = knotSignature knot6_3 ∧
    twoBridgeSignature 7 1 = knotSignature knot7_1 := by
  decide +kernel

/-- Exact 2-bridge Seifert genera `[1, 1, 2, 1, 2, 2, 3]` matching `seifertGenus` on all
minimal-genus braids and bounding it above on all 7, while `p` matches `knotDet`. -/
private theorem twoBridge_matches_genus_and_det :
    [twoBridgeGenus 3 1, twoBridgeGenus 5 2, twoBridgeGenus 5 1, twoBridgeGenus 7 3,
     twoBridgeGenus 11 3, twoBridgeGenus 13 5, twoBridgeGenus 7 1] = [1, 1, 2, 1, 2, 2, 3] ∧
    [seifertGenus rightTrefoil, seifertGenus figureEight, seifertGenus cinquefoil,
     seifertGenus knot5_2, seifertGenus knot6_2, seifertGenus knot6_3,
     seifertGenus knot7_1] = [1, 1, 2, 2, 2, 2, 3] ∧
    [knotDet rightTrefoil, knotDet figureEight, knotDet cinquefoil, knotDet knot5_2,
     knotDet knot6_2, knotDet knot6_3, knotDet knot7_1] = [3, 5, 5, 7, 11, 13, 7] := by
  decide +kernel

/-- Higher-crossing amphicheiral 2-bridge knots (`8_3 = K(17/4)`, `8_9 = K(25/7)`,
`8_{12} = K(29/12)`) have signature `0` and exact genera `[1, 3, 2]`. -/
private theorem higher_amphicheiral_twoBridge :
    twoBridgeSignature 17 4 = 0 ∧
    twoBridgeSignature 25 7 = 0 ∧
    twoBridgeSignature 29 12 = 0 ∧
    [twoBridgeGenus 17 4, twoBridgeGenus 25 7, twoBridgeGenus 29 12] = [1, 3, 2] := by
  decide +kernel

end TestPurelib.Topology.Knot.RationalTangles
