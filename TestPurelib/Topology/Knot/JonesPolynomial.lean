module

import Purelib.Examples.Topology.Knot.Catalog
import Purelib.Polynomial.Laurent.Integer
import Purelib.Topology.Knot.Braid.TemperleyLieb
import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Topology.Knot.Diagram.Reidemeister
import Purelib.Topology.Knot.Invariants.Jones
import Purelib.Topology.Knot.Invariants.Jones.BraidBridge
import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic

/-!
# Regression checks for the Jones polynomial and constructive chirality

Verifies exact kernel-checked Jones polynomials for the unknot, right/left trefoil (`3_1`, `3_1*`),
figure-eight (`4_1`), cinquefoil (`5_1`), three-twist (`5_2`), and Hopf link (`2_1^2`), proves
amphichiral symmetry of `4_1`, proves constructive chirality of `3_1`, `5_1`, `5_2`, and the
Hopf link, and establishes pairwise Reidemeister non-equivalence across all benchmark knots.
-/

namespace TestPurelib.Topology.Knot.JonesPolynomial

open Purelib.Examples.Topology.Knot.Catalog
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.TemperleyLieb
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Diagram.Reidemeister
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Invariants.Jones.BraidBridge
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic

private def dRightTrefoil : LinkDiagram := ofBraidClosure rightTrefoil
private def dLeftTrefoil : LinkDiagram := dRightTrefoil.mirror
private def dHopfLink : LinkDiagram := ofBraidClosure hopfPos
private def dFigureEight : LinkDiagram := ofBraidClosure figureEight
private def dCinquefoil : LinkDiagram := ofBraidClosure cinquefoil
private def dThreeTwist : LinkDiagram := ofBraidClosure knot5_2

/-- Exact Jones polynomial of the unknot (`0_1`): `1`. -/
private theorem jones_unknot_val : jones LinkDiagram.unknot = one :=
  jones_unknot

/-- Exact Jones polynomial of the right-handed trefoil (`3_1`): `A⁻⁴ + A⁻¹² - A⁻¹⁶`. -/
private theorem jones_rightTrefoil :
    jones dRightTrefoil = ofPairs [(-16, -1), (-12, 1), (-4, 1)] := by
  decide +kernel

/-- Exact Jones polynomial of the left-handed trefoil (`3_1*`), via `jones_mirror`. -/
private theorem jones_leftTrefoil :
    jones dLeftTrefoil = ofPairs [(4, 1), (12, 1), (16, -1)] := by
  unfold dLeftTrefoil
  rw [jones_mirror, jones_rightTrefoil]
  decide

/-- Exact Jones polynomial of the figure-eight knot (`4_1`): `A⁻⁸ - A⁻⁴ + 1 - A⁴ + A⁸`. -/
private theorem jones_figureEight :
    jones dFigureEight = ofPairs [(-8, 1), (-4, -1), (0, 1), (4, -1), (8, 1)] := by
  decide +kernel

/-- Exact Jones polynomial of the cinquefoil (`5_1`), via `braidDiagramJones_eq_braidJones`. -/
private theorem jones_cinquefoil :
    jones dCinquefoil = ofPairs [(-28, -1), (-24, 1), (-20, -1), (-16, 1), (-8, 1)] := by
  change braidDiagramJones cinquefoil = _
  rw [braidDiagramJones_eq_braidJones]
  decide +kernel

/-- Exact Jones polynomial of the three-twist knot (`5_2`), via `braidDiagramJones_eq_braidJones`. -/
private theorem jones_threeTwist :
    jones dThreeTwist =
      ofPairs [(-24, -1), (-20, 1), (-16, -1), (-12, 2), (-8, -1), (-4, 1)] := by
  change braidDiagramJones knot5_2 = _
  rw [braidDiagramJones_eq_braidJones]
  decide +kernel

/-- Exact Jones polynomial of the positive Hopf link (`2_1^2`): `-A⁻² - A⁻¹⁰`. -/
private theorem jones_hopfLink :
    jones dHopfLink = ofPairs [(-10, -1), (-2, -1)] := by
  decide +kernel

/-- Exact Jones polynomial of the 2-component unlink: `-A² - A⁻²`. -/
private theorem jones_unlink2 :
    jones (LinkDiagram.unlink 2) = ofPairs [(-2, -1), (2, -1)] := by
  decide +kernel

/-- Normalization at `A = 1`: every benchmark knot evaluates to `1`, and the Hopf link to `-2`. -/
private theorem jones_evalOne_benchmarks :
    evalOne (jones dRightTrefoil) = 1 ∧
    evalOne (jones dLeftTrefoil) = 1 ∧
    evalOne (jones dFigureEight) = 1 ∧
    evalOne (jones dCinquefoil) = 1 ∧
    evalOne (jones dThreeTwist) = 1 ∧
    evalOne (jones dHopfLink) = -2 := by
  rw [jones_rightTrefoil, jones_leftTrefoil, jones_figureEight,
      jones_cinquefoil, jones_threeTwist, jones_hopfLink]
  decide

/-- Amphichiral symmetry: the figure-eight Jones polynomial is palindromic (`V(A⁻¹) = V(A)`). -/
private theorem figureEight_jones_palindromic :
    jones dFigureEight = invertVar (jones dFigureEight) := by
  rw [jones_figureEight]; decide

/-- Constructive chirality of the trefoil: `3_1` is NOT Reidemeister-equivalent to `3_1*`. -/
private theorem rightTrefoil_is_chiral :
    ¬ Equivalent dRightTrefoil dLeftTrefoil :=
  not_amphichiral_of_jones_ne_invertVar (by rw [jones_rightTrefoil]; decide)

/-- Constructive chirality of the cinquefoil (`5_1`). -/
private theorem cinquefoil_is_chiral :
    ¬ Equivalent dCinquefoil dCinquefoil.mirror :=
  not_amphichiral_of_jones_ne_invertVar (by rw [jones_cinquefoil]; decide)

/-- Constructive chirality of the three-twist knot (`5_2`). -/
private theorem threeTwist_is_chiral :
    ¬ Equivalent dThreeTwist dThreeTwist.mirror :=
  not_amphichiral_of_jones_ne_invertVar (by rw [jones_threeTwist]; decide)

/-- Constructive chirality of the positive Hopf link (`2_1^2`). -/
private theorem hopfLink_is_chiral :
    ¬ Equivalent dHopfLink dHopfLink.mirror :=
  not_amphichiral_of_jones_ne_invertVar (by rw [jones_hopfLink]; decide)

/-- The positive Hopf link is genuinely linked (not Reidemeister-equivalent to the 2-unlink). -/
private theorem hopfLink_not_unlink2 :
    ¬ Equivalent dHopfLink (LinkDiagram.unlink 2) :=
  not_equivalent_of_jones_ne (by rw [jones_hopfLink, jones_unlink2]; decide)

/-- Pairwise Reidemeister non-equivalence across `{0_1, 3_1, 3_1*, 4_1, 5_1, 5_2}`. -/
private theorem six_knots_pairwise_distinct :
    ¬ Equivalent LinkDiagram.unknot dRightTrefoil ∧
    ¬ Equivalent LinkDiagram.unknot dLeftTrefoil ∧
    ¬ Equivalent LinkDiagram.unknot dFigureEight ∧
    ¬ Equivalent LinkDiagram.unknot dCinquefoil ∧
    ¬ Equivalent LinkDiagram.unknot dThreeTwist ∧
    ¬ Equivalent dRightTrefoil dLeftTrefoil ∧
    ¬ Equivalent dRightTrefoil dFigureEight ∧
    ¬ Equivalent dRightTrefoil dCinquefoil ∧
    ¬ Equivalent dRightTrefoil dThreeTwist ∧
    ¬ Equivalent dLeftTrefoil dFigureEight ∧
    ¬ Equivalent dLeftTrefoil dCinquefoil ∧
    ¬ Equivalent dLeftTrefoil dThreeTwist ∧
    ¬ Equivalent dFigureEight dCinquefoil ∧
    ¬ Equivalent dFigureEight dThreeTwist ∧
    ¬ Equivalent dCinquefoil dThreeTwist :=
  ⟨not_equivalent_of_jones_ne (by rw [jones_unknot, jones_rightTrefoil]; decide),
   not_equivalent_of_jones_ne (by rw [jones_unknot, jones_leftTrefoil]; decide),
   not_equivalent_of_jones_ne (by rw [jones_unknot, jones_figureEight]; decide),
   not_equivalent_of_jones_ne (by rw [jones_unknot, jones_cinquefoil]; decide),
   not_equivalent_of_jones_ne (by rw [jones_unknot, jones_threeTwist]; decide),
   not_equivalent_of_jones_ne (by rw [jones_rightTrefoil, jones_leftTrefoil]; decide),
   not_equivalent_of_jones_ne (by rw [jones_rightTrefoil, jones_figureEight]; decide),
   not_equivalent_of_jones_ne (by rw [jones_rightTrefoil, jones_cinquefoil]; decide),
   not_equivalent_of_jones_ne (by rw [jones_rightTrefoil, jones_threeTwist]; decide),
   not_equivalent_of_jones_ne (by rw [jones_leftTrefoil, jones_figureEight]; decide),
   not_equivalent_of_jones_ne (by rw [jones_leftTrefoil, jones_cinquefoil]; decide),
   not_equivalent_of_jones_ne (by rw [jones_leftTrefoil, jones_threeTwist]; decide),
   not_equivalent_of_jones_ne (by rw [jones_figureEight, jones_cinquefoil]; decide),
   not_equivalent_of_jones_ne (by rw [jones_figureEight, jones_threeTwist]; decide),
   not_equivalent_of_jones_ne (by rw [jones_cinquefoil, jones_threeTwist]; decide)⟩

/-- Sharp Kauffman–Murasugi–Thistlethwaite `4c` span bound (`span_jones_le_four_crossings`)
and disjoint-union multiplicativity (`jones_disjointUnion`) on benchmark diagrams. -/
private theorem kmt_span_and_disjointUnion_checks :
    span (jones dRightTrefoil) ≤ 4 * dRightTrefoil.crossings ∧
    span (jones dFigureEight) ≤ 4 * dFigureEight.crossings ∧
    jones (LinkDiagram.disjointUnion dRightTrefoil dFigureEight) =
      mul kauffmanD (mul (jones dRightTrefoil) (jones dFigureEight)) :=
  ⟨span_jones_le_four_crossings dRightTrefoil (by decide +kernel) rfl,
   span_jones_le_four_crossings dFigureEight (by decide +kernel) rfl,
   jones_disjointUnion dRightTrefoil dFigureEight (Or.inl (by decide)) (Or.inl (by decide))⟩

end TestPurelib.Topology.Knot.JonesPolynomial
