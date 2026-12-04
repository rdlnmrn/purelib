module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Polynomial.Laurent.BivariateInt
import Purelib.Polynomial.Laurent.Integer
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Braid.TemperleyLieb
import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Topology.Knot.Invariants.Homfly
import Purelib.Topology.Knot.Invariants.Homfly.Markov
import Purelib.Topology.Knot.Invariants.Jones
import Purelib.Topology.Knot.Invariants.Jones.BraidBridge

/-!
# Regression checks for braid-closure polynomial invariants

Kernel-checks (`decide +kernel`) the Temperley–Lieb Jones polynomial (`braidJones`),
Burau-based Alexander polynomial (`alexanderPoly`), knot determinant (`knotDet`),
Iwahori–Hecke HOMFLY-PT polynomial (`homflyPoly`), and Conway polynomial (`conwayPoly`)
across 14 benchmark knots and links (`0_1`, `2-unlink`, `Hopf+`, `3_1`, `3_1*`, `4_1`,
`5_1`, `5_2`, `6_2`, `6_3`, `7_1`, `T(3, 4) = 8_{19}`, `T(3, 5) = 10_{124}`, and the
Whitehead link `5_1^2`). Verifies agreement of `toJones (homflyPoly c) = braidJones c`,
HOMFLY mirror symmetry (`homflyPoly (mirror c) = invertNegV (homflyPoly c)`),
constructive Markov chirality theorems, and the universal diagram–braid Jones bridge.
-/

namespace TestPurelib.Topology.Knot.BraidPolynomials

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.BivariateInt
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Braid.TemperleyLieb
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.Homfly
open Purelib.Topology.Knot.Invariants.Homfly.Markov
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Invariants.Jones.BraidBridge

/-! ## Exact Alexander polynomials and knot determinants -/

private theorem alexander_rightTrefoil :
    alexanderPoly rightTrefoil = Integer.ofPairs [(0, 1), (1, -1), (2, 1)] := by
  decide +kernel

private theorem alexander_figureEight :
    alexanderPoly figureEight = Integer.ofPairs [(0, 1), (1, -3), (2, 1)] := by
  decide +kernel

private theorem alexander_knot5_2 :
    alexanderPoly knot5_2 = Integer.ofPairs [(0, 2), (1, -3), (2, 2)] := by
  decide +kernel

private theorem alexander_knot6_2 :
    alexanderPoly knot6_2 = Integer.ofPairs [(0, 1), (1, -3), (2, 3), (3, -3), (4, 1)] := by
  decide +kernel

private theorem alexander_knot6_3 :
    alexanderPoly knot6_3 = Integer.ofPairs [(0, 1), (1, -3), (2, 5), (3, -3), (4, 1)] := by
  decide +kernel

private theorem alexander_torus34 :
    alexanderPoly torus34 = Integer.ofPairs [(0, 1), (1, -1), (3, 1), (5, -1), (6, 1)] := by
  decide +kernel

private theorem alexander_torus35 :
    alexanderPoly torus35 = Integer.ofPairs [(0, 1), (1, -1), (3, 1), (4, -1), (5, 1), (7, -1), (8, 1)] := by
  decide +kernel

private theorem alexander_whitehead :
    alexanderPoly whitehead = Integer.ofPairs [(0, 1), (1, -3), (2, 3), (3, -1)] := by
  decide +kernel

private theorem knotDet_table :
    [unknot, unlink2, hopfPos, rightTrefoil, figureEight, cinquefoil, knot5_2,
     knot6_2, knot6_3, knot7_1, torus34, torus35, whitehead].map knotDet =
    [1, 0, 2, 3, 5, 5, 7, 11, 13, 7, 3, 1, 8] := by
  decide +kernel

/-! ## Exact HOMFLY-PT and Conway polynomials -/

private theorem homfly_unlink2 :
    homflyPoly unlink2 = BivariateInt.ofPairs [((-1, -1), 1), ((1, -1), -1)] := by
  decide +kernel

private theorem homfly_hopfPos :
    homflyPoly hopfPos = BivariateInt.ofPairs [((1, -1), 1), ((1, 1), 1), ((3, -1), -1)] := by
  decide +kernel

private theorem homfly_rightTrefoil :
    homflyPoly rightTrefoil = BivariateInt.ofPairs [((2, 0), 2), ((2, 2), 1), ((4, 0), -1)] := by
  decide +kernel

private theorem homfly_figureEight :
    homflyPoly figureEight = BivariateInt.ofPairs [((-2, 0), 1), ((0, 0), -1), ((0, 2), -1), ((2, 0), 1)] := by
  decide +kernel

private theorem homfly_knot6_3_amphichiral :
    invertV (homflyPoly knot6_3) = homflyPoly knot6_3 := by
  decide +kernel

private theorem homfly_mirror_law :
    [unlink2, rightTrefoil, figureEight, hopfPos, whitehead].all
      (fun c => decide (homflyPoly (Markov.mirror c) = invertNegV (homflyPoly c))) = true := by
  decide +kernel

private theorem conway_rightTrefoil :
    conwayPoly rightTrefoil = Integer.ofPairs [(0, 1), (2, 1)] := by
  decide +kernel

private theorem conway_figureEight :
    conwayPoly figureEight = Integer.ofPairs [(0, 1), (2, -1)] := by
  decide +kernel

private theorem conway_torus34 :
    conwayPoly torus34 = Integer.ofPairs [(0, 1), (2, 5), (4, 5), (6, 1)] := by
  decide +kernel

private theorem conway_torus35 :
    conwayPoly torus35 = Integer.ofPairs [(0, 1), (2, 8), (4, 14), (6, 7), (8, 1)] := by
  decide +kernel

private theorem conway_whitehead :
    conwayPoly whitehead = Integer.ofPairs [(3, 1)] := by
  decide +kernel

/-! ## Cross-consistency: HOMFLY-PT → Temperley–Lieb Jones -/

/-- `toJones (homflyPoly c) = braidJones c` across all 14 benchmark knots and links. -/
private theorem toJones_homfly_eq_braidJones_all :
    [unknot, unlink2, hopfPos, rightTrefoil, leftTrefoil, figureEight,
     cinquefoil, knot5_2, knot6_2, knot6_3, knot7_1, torus34, torus35, whitehead].all
      (fun c => decide (toJones (homflyPoly c) = braidJones c)) = true := by
  decide +kernel

/-! ## Constructive Markov chirality and pairwise non-equivalence -/

private theorem rightTrefoil_markov_chiral : ¬Markov.Equivalent rightTrefoil leftTrefoil :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by decide +kernel)

private theorem cinquefoil_markov_chiral : ¬Markov.Equivalent cinquefoil (Markov.mirror cinquefoil) :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by decide +kernel)

private theorem knot5_2_markov_chiral : ¬Markov.Equivalent knot5_2 (Markov.mirror knot5_2) :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by decide +kernel)

private theorem knot6_2_markov_chiral : ¬Markov.Equivalent knot6_2 (Markov.mirror knot6_2) :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by decide +kernel)

private theorem torus34_markov_chiral : ¬Markov.Equivalent torus34 (Markov.mirror torus34) :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by decide +kernel)

private theorem torus35_markov_chiral : ¬Markov.Equivalent torus35 (Markov.mirror torus35) :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by decide +kernel)

private theorem hopfPos_markov_chiral : ¬Markov.Equivalent hopfPos (Markov.mirror hopfPos) :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by decide +kernel)

private theorem whitehead_markov_chiral : ¬Markov.Equivalent whitehead (Markov.mirror whitehead) :=
  not_markov_amphichiral_of_braidJones_ne_invertVar (by decide +kernel)

/-- General diagram–braid Jones bridge (`braidDiagramJones_eq_braidJones`), exact cyclotomic
divisibility (`alexanderExact_eq_true`), and full Markov invariance of `homflyPoly`,
`conwayPoly`, `alexanderPoly`, and `knotDet`. -/
private theorem general_markov_invariance_checks (c : Closure) :
    alexanderExact c = true ∧
    braidDiagramJones c = braidJones c ∧
    (∀ c', Markov.Equivalent c c' →
      homflyPoly c = homflyPoly c' ∧
      conwayPoly c = conwayPoly c' ∧
      alexanderPoly c = alexanderPoly c' ∧
      knotDet c = knotDet c' ∧
      braidDiagramJones c = braidDiagramJones c') :=
  ⟨alexanderExact_eq_true c, braidDiagramJones_eq_braidJones c, fun _ hEq =>
    ⟨homflyPoly_markov hEq, conwayPoly_markov hEq,
     alexanderPoly_markov hEq, knotDet_markov hEq,
     braidDiagramJones_markov hEq⟩⟩

/-- Constructive Markov separation via `knotDet_markov`, projected from `knotDet_table`. -/
private theorem trefoil_not_markov_figureEight_via_det :
    ¬Markov.Equivalent rightTrefoil figureEight := fun hEq => by
  have hDet := knotDet_markov hEq
  have hT : knotDet rightTrefoil = 3 := congrArg (fun xs => xs.getD 3 0) knotDet_table
  have hF : knotDet figureEight = 5 := congrArg (fun xs => xs.getD 4 0) knotDet_table
  rw [hT, hF] at hDet
  cases hDet

end TestPurelib.Topology.Knot.BraidPolynomials
