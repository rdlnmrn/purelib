module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Topology.Knot.Diagram.GaussCode
import Purelib.Topology.Knot.Invariants.Jones

/-!
# Regression checks for Gauss codes, Dowker–Thistlethwaite codes, and alternating diagrams

Kernel-checks (`decide +kernel`):
1. Exact classic Dowker–Thistlethwaite (DT) codes:
   - `3_1 → [4, 6, 2]`,
   - `4_1 → [4, 6, 8, 2]`,
   - `5_1 → [6, 8, 10, 2, 4]`,
   - `7_1 → [8, 10, 12, 14, 2, 4, 6]`.
2. Planar odd–even pairing (`hasValidOddEvenPairing`) across all benchmark knots.
3. Exact alternating diagram classification (`isAlternating`): `true` for `3_1, 4_1, 5_1, 7_1,
   Hopf+, Borromean`, and `false` for non-alternating torus braids `T(3, 4) = 8_{19}` and
   `T(3, 5) = 10_{124}`.
4. Full `gaussCode` → `ofGaussCode` round-trip reconstruction preserving `crossings`,
   `componentCount`, `writhe`, and the diagram-level Jones polynomial `jones` identically!
-/

namespace TestPurelib.Topology.Knot.GaussCodes

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Diagram.GaussCode
open Purelib.Topology.Knot.Invariants.Jones

private def dHopf : LinkDiagram := ofBraidClosure hopfPos
private def dTrefoil : LinkDiagram := ofBraidClosure rightTrefoil
private def dFigureEight : LinkDiagram := ofBraidClosure figureEight
private def dCinquefoil : LinkDiagram := ofBraidClosure cinquefoil
private def dBorromean : LinkDiagram := ofBraidClosure borromean
private def dKnot7_1 : LinkDiagram := ofBraidClosure knot7_1
private def dTorus34 : LinkDiagram := ofBraidClosure torus34
private def dTorus35 : LinkDiagram := ofBraidClosure torus35

/-! ## Classic Dowker–Thistlethwaite codes and odd–even pairing -/

private theorem classic_dowker_codes :
    dowkerCode dTrefoil = [4, 6, 2] ∧
    dowkerCode dFigureEight = [4, 6, 8, 2] ∧
    dowkerCode dCinquefoil = [6, 8, 10, 2, 4] ∧
    dowkerCode dKnot7_1 = [8, 10, 12, 14, 2, 4, 6] := by
  decide +kernel

private theorem odd_even_pairing_all :
    [dTrefoil, dFigureEight, dCinquefoil, dKnot7_1, dTorus34, dTorus35].all
      hasValidOddEvenPairing = true := by
  decide +kernel

/-! ## Alternating diagram classification -/

private theorem alternating_classification :
    isAlternating dHopf = true ∧
    isAlternating dTrefoil = true ∧
    isAlternating dFigureEight = true ∧
    isAlternating dCinquefoil = true ∧
    isAlternating dBorromean = true ∧
    isAlternating dKnot7_1 = true ∧
    isAlternating dTorus34 = false ∧
    isAlternating dTorus35 = false := by
  decide +kernel

/-! ## Gauss code round-trip diagram reconstruction preserving Jones polynomial -/

private def checkAllFin (n : Nat) (p : Fin n → Bool) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | k + 1 =>
        if h : k < n then p ⟨k, h⟩ && go k else go k
  go n

/-- Exact structural round-trip check: `ofGaussCode` reconstructs identical crossings,
crossing signs, and gluing bijection (`O(crossings)`). -/
private def roundTripExactDiagram (D : LinkDiagram) : Bool :=
  match ofGaussCode D.crossings D.trivialCircles (gaussCode D) with
  | none => false
  | some D' =>
      if h : D'.crossings = D.crossings then
        checkAllFin D.crossings (fun c =>
          decide (D'.signs ⟨c.val, h.symm ▸ c.isLt⟩ = D.signs c)) &&
        checkAllFin (2 * D.crossings) (fun p =>
          decide ((D'.glue.forward ⟨p.val, congrArg (2 * ·) h.symm ▸ p.isLt⟩).val =
            (D.glue.forward p).val)) &&
        decide (D'.componentCount = D.componentCount ∧ D'.writhe = D.writhe)
      else false

private def roundTripPreservesJones (D : LinkDiagram) : Bool :=
  match ofGaussCode D.crossings D.trivialCircles (gaussCode D) with
  | none => false
  | some D' => decide (jones D' = jones D)

private theorem gauss_roundtrip_exact_all :
    [dHopf, dTrefoil, dFigureEight, dCinquefoil, dBorromean, dKnot7_1, dTorus34, dTorus35].all
      roundTripExactDiagram = true := by
  decide +kernel

private theorem gauss_roundtrip_preserves_jones :
    [dHopf, dTrefoil, dFigureEight].all roundTripPreservesJones = true := by
  decide +kernel

end TestPurelib.Topology.Knot.GaussCodes
