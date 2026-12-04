module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Polynomial.Laurent.Integer
import Purelib.Topology.Knot.Braid.Markov
import Purelib.Topology.Knot.Braid.TemperleyLieb
import Purelib.Topology.Knot.Closure.Orbits
import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Topology.Knot.Invariants.MortonFranksWilliams
import Purelib.Topology.Knot.Operations.ConnectedSum
import Purelib.Topology.Knot.Operations.Satellite

/-!
# Regression checks for Morton–Franks–Williams braid index bounds and satellite cabling

Kernel-checks (`decide +kernel`):
1. Tight Morton–Franks–Williams braid index lower bounds `mfwLowerBound` across 17 knots and
   links (`0_1`: 1; `2-unlink, Hopf, 3_1, 3_1*, 5_1, 7_1`: 2; `4_1, 5_2, 6_2, 6_3, Whitehead,
   Borromean, T(3,4), T(3,5), 3_1 # 3_1, 3_1 # 3_1*`: 3).
2. **Schubert's Satellite Alexander Polynomial Theorem**
   `Δ_{C_{2, q}(K)}(t) = Δ_K(t²) · Δ_{T(2, q)}(t)` on explicit 4-strand and 6-strand `0`-framed
   cabled braids `C_{2, 1}(3_1)`, `C_{2, 3}(3_1)`, `C_{2, 5}(3_1)`, `C_{2, 7}(3_1)`, and
   `C_{2, 1}(4_1)`, together with exact component counts, determinants (`1, 3, 5, 7, 1`),
   and constructive Markov separation of the determinant-1 `(2, 1)`-cable of the trefoil from
   both `0_1` and `3_1`.
-/

namespace TestPurelib.Topology.Knot.SatelliteAndMFW

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Braid.TemperleyLieb
open Purelib.Topology.Knot.Closure.Orbits
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.MortonFranksWilliams
open Purelib.Topology.Knot.Operations.ConnectedSum
open Purelib.Topology.Knot.Operations.Satellite

private def bGranny : Closure := connectedSum rightTrefoil rightTrefoil
private def bSquare : Closure := connectedSum rightTrefoil leftTrefoil

/-! ## Morton–Franks–Williams braid index lower bounds -/

private theorem mfw_exact_braid_index_table :
    [unknot, unlink2, hopfPos, rightTrefoil, leftTrefoil, figureEight, cinquefoil,
     knot5_2, whitehead, knot6_2, knot6_3, borromean, knot7_1,
     torus34, torus35, bGranny, bSquare].map mfwLowerBound =
      [1, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3] := by
  decide +kernel

/-! ## Satellite knots: Schubert's `(2, q)`-cabling Alexander polynomial theorem -/

private def cable21Trefoil : Closure := cableZeroFramed 2 1 rightTrefoil
private def cable23Trefoil : Closure := cableZeroFramed 2 3 rightTrefoil
private def cable25Trefoil : Closure := cableZeroFramed 2 5 rightTrefoil
private def cable27Trefoil : Closure := cableZeroFramed 2 7 rightTrefoil
private def cable21FigureEight : Closure := cableZeroFramed 2 1 figureEight

/-- Every `(2, q)`-cable with odd `q` of a knot is a 1-component knot. -/
private theorem cables_are_knots :
    [cable21Trefoil, cable23Trefoil, cable25Trefoil, cable27Trefoil,
     cable21FigureEight].map componentCount = [1, 1, 1, 1, 1] := by
  decide +kernel

/-- **Schubert's Satellite Alexander Polynomial Theorem** verified constructively on explicit
4-strand and 6-strand cabled braids: `Δ_{C_{2, q}(K)}(t) = Δ_K(t²) · Δ_{T(2, q)}(t)`. -/
private theorem schubert_satellite_alexander :
    alexanderSymmetric cable21Trefoil = substPow 2 (alexanderSymmetric rightTrefoil) ∧
    alexanderSymmetric cable23Trefoil =
      Integer.mul (substPow 2 (alexanderSymmetric rightTrefoil)) (alexanderSymmetric rightTrefoil) ∧
    alexanderSymmetric cable25Trefoil =
      Integer.mul (substPow 2 (alexanderSymmetric rightTrefoil)) (alexanderSymmetric cinquefoil) ∧
    alexanderSymmetric cable27Trefoil =
      Integer.mul (substPow 2 (alexanderSymmetric rightTrefoil)) (alexanderSymmetric knot7_1) ∧
    alexanderSymmetric cable21FigureEight = substPow 2 (alexanderSymmetric figureEight) := by
  decide +kernel

/-- Determinants of `(2, q)`-cables: `det(C_{2, q}(K)) = |q|` regardless of the companion `K`. -/
private theorem satellite_determinants :
    [cable21Trefoil, cable23Trefoil, cable25Trefoil, cable27Trefoil,
     cable21FigureEight].map knotDet = [1, 3, 5, 7, 1] := by
  decide +kernel

/-- The `(2, 1)`-cable of the trefoil (`C_{2, 1}(3_1)`) has determinant `1`, yet is
constructively Markov-distinct from both `0_1` and `3_1` (certified via `braidJones_markov`). -/
private theorem cable21Trefoil_markov_distinct :
    ¬ Markov.Equivalent cable21Trefoil unknot ∧
    ¬ Markov.Equivalent cable21Trefoil rightTrefoil := by
  constructor
  · intro hEq
    have hJ := braidJones_markov hEq
    have hNe : braidJones cable21Trefoil ≠ braidJones unknot := by decide +kernel
    exact hNe hJ
  · intro hEq
    have hJ := braidJones_markov hEq
    have hNe : braidJones cable21Trefoil ≠ braidJones rightTrefoil := by decide +kernel
    exact hNe hJ

/-- General MFW braid-index theorem (`mfwLowerBound_le_strands_of_markov`), projected from
`mfw_exact_braid_index_table`: every positive-strand braid closure Markov-equivalent to `4_1`
or `T(3, 5)` requires at least `3` strands. -/
private theorem mfw_markov_braid_index_obstructions {c : Closure} (hn : 0 < c.strands) :
    (Markov.Equivalent figureEight c → 3 ≤ c.strands) ∧
    (Markov.Equivalent torus35 c → 3 ≤ c.strands) :=
  ⟨fun hEq => by
    have hB := mfwLowerBound_le_strands_of_markov hEq hn
    have h3 : mfwLowerBound figureEight = 3 :=
      congrArg (fun xs => xs.getD 5 0) mfw_exact_braid_index_table
    rw [h3] at hB; exact hB,
   fun hEq => by
    have hB := mfwLowerBound_le_strands_of_markov hEq hn
    have h3 : mfwLowerBound torus35 = 3 :=
      congrArg (fun xs => xs.getD 14 0) mfw_exact_braid_index_table
    rw [h3] at hB; exact hB⟩

end TestPurelib.Topology.Knot.SatelliteAndMFW
