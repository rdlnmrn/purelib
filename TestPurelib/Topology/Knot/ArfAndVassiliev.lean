module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Polynomial.Laurent.Integer
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Invariants.ArfAndVassiliev
import Purelib.Topology.Knot.Invariants.Homfly
import Purelib.Topology.Knot.Operations.ConnectedSum

/-!
# Regression checks for Arf invariants, Vassiliev finite-type invariants, and Jones span

Kernel-checks (`decide +kernel`):
1. Exact 4-way agreement of all four independent constructive Arf invariants (`seifertArf`,
   `conwayArf`, `detArf`, `vassilievArf`) and Brown–Arf quadratic-form counts `(zeros, ones)`
   across `0_1, 3_1, 3_1*, 4_1, 5_1, 5_2, 6_2, 6_3, 7_1, T(3,4), 3_1 # 3_1, 3_1 # 3_1*`.
2. Exact Vassiliev `v₂` (matching `c₂(∇_K)` identically) and chiral `v₃` tables, additivity
   under connected sum, mirror symmetry/antisymmetry, and constructive Markov separation of
   granny vs. square knots via `vassiliev3_markov`.
3. Tight Kauffman–Murasugi–Thistlethwaite crossing-number lower bounds (`crossingLowerBound`)
   on all reduced alternating knots and links (`0_1, Hopf, 3_1, 4_1, 5_1, 5_2, Whitehead, 6_2,
   6_3, Borromean, 7_1`) and strict sub-4c spans on non-alternating torus knots `8_{19}` and
   `10_{124}`.
-/

namespace TestPurelib.Topology.Knot.ArfAndVassiliev

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Invariants.ArfAndVassiliev
open Purelib.Topology.Knot.Invariants.Homfly
open Purelib.Topology.Knot.Operations.ConnectedSum

private abbrev bUnknot : Closure := unknot
private abbrev bHopfPos : Closure := hopfPos
private abbrev bTrefoil : Closure := rightTrefoil
private abbrev bLeftTrefoil : Closure := leftTrefoil
private abbrev bFigureEight : Closure := figureEight
private abbrev bCinquefoil : Closure := cinquefoil
private abbrev bKnot5_2 : Closure := knot5_2
private abbrev bWhitehead : Closure := whitehead
private abbrev bKnot6_2 : Closure := knot6_2
private abbrev bKnot6_3 : Closure := knot6_3
private abbrev bBorromean : Closure := borromean
private abbrev bKnot7_1 : Closure := knot7_1
private abbrev bTorus34 : Closure := torus34
private abbrev bTorus35 : Closure := torus35
private def bGranny : Closure := connectedSum bTrefoil bTrefoil
private def bSquare : Closure := connectedSum bTrefoil bLeftTrefoil

/-! ## Four-way Arf invariant agreement and Brown–Arf quadratic-form counts -/

private theorem arf_four_way_agreement :
    [bUnknot, bTrefoil, bLeftTrefoil, bFigureEight, bCinquefoil, bKnot5_2,
     bKnot6_2, bKnot6_3, bKnot7_1, bTorus34, bGranny, bSquare].all
      (fun c =>
        decide (seifertArf c = conwayArf c ∧
                conwayArf c = detArf c ∧
                detArf c = vassilievArf c)) = true := by
  decide +kernel

private theorem arf_exact_table :
    [bUnknot, bTrefoil, bLeftTrefoil, bFigureEight, bCinquefoil, bKnot5_2,
     bKnot6_2, bKnot6_3, bKnot7_1, bTorus34, bTorus35, bGranny, bSquare].map vassilievArf =
      [false, true, true, true, true, false, true, true, false, true, false, false, false] := by
  decide +kernel

/-- Exact Brown–Arf quadratic-form zero/one counts over `𝔽₂^{2g}` (`|zeros - ones| = 2^g`). -/
private theorem brown_arf_counts :
    seifertArfCounts bUnknot = (1, 0) ∧
    seifertArfCounts bTrefoil = (1, 3) ∧
    seifertArfCounts bFigureEight = (1, 3) ∧
    seifertArfCounts bCinquefoil = (6, 10) ∧
    seifertArfCounts bKnot5_2 = (10, 6) ∧
    seifertArfCounts bKnot6_2 = (6, 10) ∧
    seifertArfCounts bKnot6_3 = (6, 10) ∧
    seifertArfCounts bKnot7_1 = (36, 28) := by
  decide +kernel

/-! ## Primitive Vassiliev finite-type invariants `v₂` and `v₃` -/

/-- Exact agreement of Markov-invariant `vassiliev2` with `c₂(conwayPoly c)` across 11 knots. -/
private theorem vassiliev2_matches_conway_c2 :
    [bUnknot, bTrefoil, bLeftTrefoil, bFigureEight, bCinquefoil, bKnot5_2,
     bKnot6_2, bKnot6_3, bKnot7_1, bTorus34, bTorus35].map vassiliev2 =
      [0, 1, 1, -1, 3, 2, -1, 1, 6, 5, 8] ∧
    [bUnknot, bTrefoil, bLeftTrefoil, bFigureEight, bCinquefoil, bKnot5_2,
     bKnot6_2, bKnot6_3, bKnot7_1, bTorus34, bTorus35].map
      (fun c => Integer.coeff (conwayPoly c) 2) =
      [0, 1, 1, -1, 3, 2, -1, 1, 6, 5, 8] := by
  decide +kernel

/-- Exact chiral Vassiliev `v₃` values, mirror antisymmetry, and connected-sum additivity. -/
private theorem vassiliev3_table_and_additivity :
    vassiliev3 bUnknot = 0 ∧
    vassiliev3 bTrefoil = 1 ∧
    vassiliev3 bLeftTrefoil = -1 ∧
    vassiliev3 bFigureEight = 0 ∧
    vassiliev3 bCinquefoil = 5 ∧
    vassiliev3 bKnot5_2 = 3 ∧
    vassiliev3 bKnot6_3 = 0 ∧
    vassiliev2 bGranny = vassiliev2 bTrefoil + vassiliev2 bTrefoil ∧
    vassiliev3 bGranny = vassiliev3 bTrefoil + vassiliev3 bTrefoil ∧
    vassiliev2 bSquare = vassiliev2 bTrefoil + vassiliev2 bLeftTrefoil ∧
    vassiliev3 bSquare = vassiliev3 bTrefoil + vassiliev3 bLeftTrefoil ∧
    vassiliev3 bGranny = 2 ∧
    vassiliev3 bSquare = 0 := by
  decide +kernel

/-- Constructive Markov separation of the granny knot (`3_1 # 3_1`) and square knot
(`3_1 # 3_1*`) using the chiral degree-3 Vassiliev invariant `vassiliev3_markov`. -/
private theorem granny_ne_square_by_vassiliev3 :
    ¬ Markov.Equivalent bGranny bSquare := by
  intro hEq
  have hV := vassiliev3_markov hEq
  rw [vassiliev3_table_and_additivity.2.2.2.2.2.2.2.2.2.2.2.1,
      vassiliev3_table_and_additivity.2.2.2.2.2.2.2.2.2.2.2.2] at hV
  cases hV

/-! ## Kauffman–Murasugi–Thistlethwaite crossing-number lower bounds -/

/-- Exact crossing-number lower bounds from `jonesSpan` across reduced alternating knots/links
and strict sub-crossing bounds on the non-alternating torus knots `8_{19} = T(3,4)` and
`10_{124} = T(3,5)`. -/
private theorem crossing_lower_bounds :
    [bUnknot, bHopfPos, bTrefoil, bFigureEight, bCinquefoil, bKnot5_2,
     bWhitehead, bKnot6_2, bKnot6_3, bBorromean, bKnot7_1].map crossingLowerBound =
      [0, 2, 3, 4, 5, 5, 5, 6, 6, 6, 7] ∧
    crossingLowerBound bTorus34 = 5 ∧
    crossingLowerBound bTorus35 = 6 := by
  decide +kernel

end TestPurelib.Topology.Knot.ArfAndVassiliev
