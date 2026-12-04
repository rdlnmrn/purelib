module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Polynomial.Laurent.Integer
import Purelib.Topology.Knot.Invariants.Alexander
import Purelib.Topology.Knot.Invariants.SliceObstructions
import Purelib.Topology.Knot.Operations.ConnectedSum
import Purelib.Topology.Knot.Tangle.Rational

/-!
# Regression checks for slice-knot obstructions and Fox–Milnor factorizations

Kernel-checks (`decide +kernel`):
1. Explicit certified `FoxMilnorPolyWitness` factorizations for:
   - the Stevedore knot `6_1 = K(9/2)` (`Δ_{6_1}(t) = -(2 - t)(2 - t⁻¹)`),
   - the square knot `3_1 # 3_1*` (`Δ = (t - 1 + t⁻¹)²`),
   - the 2-bridge slice knot `8_9 = K(25/7)` (`Δ_{8_9}(t) = -(1 - 2t + t² - t³)(1 - 2t⁻¹ + t⁻² - t⁻³)`).
2. Complete independence of the three classical slice obstructions (`σ`, `Arf`, `det = □`):
   - `3_1, 5_1, 7_1, T(3,4), T(3,5)`: tight 4-ball genus lower bounds `[1, 2, 3, 3, 4]`
     matching the Milnor conjecture `(p - 1)(q - 1) / 2`!
   - `4_1, 6_3`: signature `0` passes, yet `Arf = 1` and `det ∈ {5, 13}` (non-squares) obstruct!
   - `3_1 # 3_1` (granny): Fox–Milnor (`det = 9 = 3²`) and `Arf = 0` pass, yet `σ = -4` (`g₄ ≥ 2`)
     obstructs!
   - `3_1 # 3_1*` (square), `0_1`: pass all three classical slice obstructions!
-/

namespace TestPurelib.Topology.Knot.SliceObstructions

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Polynomial.Laurent
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Invariants.Alexander
open Purelib.Topology.Knot.Invariants.SliceObstructions
open Purelib.Topology.Knot.Operations.ConnectedSum
open Purelib.Topology.Knot.Tangle.Rational

private abbrev bUnknot : Closure := unknot
private abbrev bTrefoil : Closure := rightTrefoil
private abbrev bLeftTrefoil : Closure := leftTrefoil
private abbrev bFigureEight : Closure := figureEight
private abbrev bCinquefoil : Closure := cinquefoil
private abbrev bKnot5_2 : Closure := knot5_2
private abbrev bKnot6_2 : Closure := knot6_2
private abbrev bKnot6_3 : Closure := knot6_3
private abbrev bKnot7_1 : Closure := knot7_1
private abbrev bTorus34 : Closure := torus34
private abbrev bTorus35 : Closure := torus35
private def bGranny : Closure := connectedSum bTrefoil bTrefoil
private def bSquare : Closure := connectedSum bTrefoil bLeftTrefoil

/-! ## Certified Fox–Milnor factorizations for slice knots `6_1`, `3_1 # 3_1*`, and `8_9` -/

/-- Fox–Milnor factorization of the Stevedore knot `6_1 = K(9/2)`:
`Δ_{6_1}(t) = -(2 - t)(2 - t⁻¹)`. -/
private def foxMilnor_stevedore6_1 : FoxMilnorPolyWitness (twoBridgeAlexander 9 2) where
  factor := Integer.ofPairs [(0, 2), (1, -1)]
  signPos := false
  identity := by decide +kernel

/-- Fox–Milnor factorization of the square knot `3_1 # 3_1*`:
`Δ_{3_1 # 3_1*}(t) = (t - 1 + t⁻¹)(t⁻¹ - 1 + t)`. -/
private def foxMilnor_squareKnot : FoxMilnorPolyWitness (alexanderSymmetric bSquare) where
  factor := Integer.ofPairs [(-1, 1), (0, -1), (1, 1)]
  signPos := true
  identity := by decide +kernel

/-- Fox–Milnor factorization of the 2-bridge slice knot `8_9 = K(25/7)`:
`Δ_{8_9}(t) = -(1 - 2t + t² - t³)(1 - 2t⁻¹ + t⁻² - t⁻³)`. -/
private def foxMilnor_knot8_9 : FoxMilnorPolyWitness (twoBridgeAlexander 25 7) where
  factor := Integer.ofPairs [(0, 1), (1, -2), (2, 1), (3, -1)]
  signPos := false
  identity := by decide +kernel

/-- Determinant-square theorem instantiated on all three slice knots (`9 = 3²`, `9 = 3²`, `25 = 5²`). -/
private theorem foxMilnor_determinant_squares :
    (Integer.evalNegOne (twoBridgeAlexander 9 2)).natAbs = 9 ∧
    (Integer.evalNegOne (alexanderSymmetric bSquare)).natAbs = 9 ∧
    (Integer.evalNegOne (twoBridgeAlexander 25 7)).natAbs = 25 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [foxMilnor_det_isSquare foxMilnor_stevedore6_1]; decide +kernel
  · rw [foxMilnor_det_isSquare foxMilnor_squareKnot]; decide +kernel
  · rw [foxMilnor_det_isSquare foxMilnor_knot8_9]; decide +kernel

/-! ## Tight 4-ball genus bounds (Milnor conjecture) and slice obstruction matrix -/

/-- Murasugi–Tristram 4-ball genus lower bounds `|σ(K)| / 2` match the exact slice genus
`(p - 1)(q - 1) / 2` across all torus knots `3_1, 5_1, 7_1, T(3,4), T(3,5)` and `3_1 # 3_1`. -/
private theorem torus_slice_genus_lower_bounds :
    [bUnknot, bTrefoil, bCinquefoil, bKnot7_1, bTorus34, bTorus35, bGranny, bSquare].map
      sliceGenusLowerBound = [0, 1, 2, 3, 3, 4, 2, 0] := by
  decide +kernel

/-- Combined slice obstruction screen across the benchmark knot table:
only `0_1` and the ribbon knot `3_1 # 3_1*` pass all three obstructions (`σ = 0`, `Arf = 0`,
`det = □`), while `3_1, 4_1, 5_1, 5_2, 6_2, 6_3, 7_1, T(3,4), T(3,5), 3_1 # 3_1` are all
certified non-slice. -/
private theorem slice_obstruction_matrix :
    [bUnknot, bTrefoil, bFigureEight, bCinquefoil, bKnot5_2, bKnot6_2, bKnot6_3,
     bKnot7_1, bTorus34, bTorus35, bGranny, bSquare].map passesSliceObstructions =
      [true, false, false, false, false, false, false, false, false, false, false, true] := by
  decide +kernel

end TestPurelib.Topology.Knot.SliceObstructions
