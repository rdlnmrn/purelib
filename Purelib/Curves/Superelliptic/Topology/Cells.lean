module

public import Purelib.Curves.Superelliptic.Monodromy
public import Purelib.Curves.Superelliptic.Topology.Profile
public import Purelib.Curves.Superelliptic.Differentials.Basic
import Purelib.Data.Nat.GCD.Parity
import Purelib.Data.Nat.Multiplication
public import Purelib.Topology.BranchedCover.Ramified.Monodromy
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Cyclic polygon attachments of coprime superelliptic curves

Vertex zero labels infinity and the positive base vertices label the original
polynomial degree's finite branch range. The actual certified power-circuit
permutation supplies all lower edge bijections. Its single-cycle and Bézout
laws certify connected combinatorial vertex links, including infinity.

These are explicit cell incidences and link permutations. Their comparison
with the curve's geometric branch charts and integration paths is additional
work; those comparisons are not consequences of numerical cell counts.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Data.Fin
open Purelib.Data.Nat
open Purelib.Topology.BranchedCover
open Purelib.Topology.Chain

/-- The finite branch range together with its one coprime infinity vertex. -/
@[expose] def CoprimeCurve.baseCount {sheets : Nat} (curve : CoprimeCurve sheets) : Nat :=
  curve.polynomial.natDegree + 1

/-- The branch polygon is nonempty, including for a degree-one curve. -/
theorem CoprimeCurve.basePositive {sheets : Nat} (curve : CoprimeCurve sheets) : 0 < curve.baseCount :=
  Nat.zero_lt_succ _

/-- The retained first polygon vertex labels the coprime infinity fibre. -/
@[expose] def CoprimeCurve.infinityVertex {sheets : Nat} (curve : CoprimeCurve sheets) :
    Fin curve.baseCount := ⟨0, curve.basePositive⟩

/-- Embed an original finite branch index after the retained infinity vertex. -/
@[expose] def CoprimeCurve.finiteVertex {sheets : Nat} (curve : CoprimeCurve sheets)
    (branch : Fin curve.polynomial.natDegree) : Fin curve.baseCount := branch.succ

/-- A finite branch vertex is distinct from the retained infinity vertex. -/
theorem CoprimeCurve.finiteVertex_ne_infinity {sheets : Nat} (curve : CoprimeCurve sheets)
    (branch : Fin curve.polynomial.natDegree) : curve.finiteVertex branch ≠ curve.infinityVertex := by
  intro equal
  have values := congrArg Fin.val equal
  exact Nat.succ_ne_zero branch.val values

/-- Lower edge bijections retain powers of the curve's original power-circuit permutation. -/
@[expose] def CoprimeCurve.lowerBijection {sheets : Nat} (curve : CoprimeCurve sheets)
    (base : Fin curve.baseCount) : Bijection sheets sheets :=
  Ramified.Polygon.cyclicLower curve.toCurve.powerMonodromy base

/-- Construct every lifted polygon edge, face and its exact cyclic boundary.

The sheet labels come from the certified power circuit. The base range is
the original polynomial's degree plus its one retained infinity label. -/
@[expose] def CoprimeCurve.cellComplex {sheets : Nat} (curve : CoprimeCurve sheets) :
    Attachment.CellComplex sheets curve.baseCount (Fin curve.baseCount)
      Ramified.Polygon.edgeStart (Ramified.Polygon.edgeFinish curve.basePositive) :=
  Ramified.Polygon.cellComplex curve.basePositive curve.lowerBijection

/-- Every retained combinatorial branch link, including infinity, consists of one cycle. -/
theorem CoprimeCurve.vertexLink_isSingleCycle {sheets : Nat} (curve : CoprimeCurve sheets)
    (base : Fin curve.baseCount) :
    Bijection.IsSingleCycle (Ramified.Polygon.vertexLink curve.basePositive curve.lowerBijection base) :=
  Ramified.Polygon.cyclic_vertexLinks_isSingleCycle curve.basePositive
    curve.toCurve.powerMonodromy_isSingleCycle curve.coprime base

/-- The original closing vertex-link action at the coprime infinity point. -/
@[expose] def CoprimeCurve.infinityLink {sheets : Nat} (curve : CoprimeCurve sheets) : Bijection sheets sheets :=
  Ramified.Polygon.vertexLink curve.basePositive curve.lowerBijection curve.infinityVertex

/-- The original infinity vertex link is the reverse circuit action raised to the original polynomial degree. -/
theorem CoprimeCurve.infinityLink_forward {sheets : Nat} (curve : CoprimeCurve sheets) (sheet : Fin sheets) :
    curve.infinityLink.forward sheet =
      (Bijection.power curve.toCurve.powerMonodromy.reverse curve.polynomial.natDegree).forward sheet :=
  Ramified.Polygon.cyclic_vertexLink_zero curve.basePositive curve.toCurve.powerMonodromy sheet

/-- Coprimality connects the same original infinity vertex link in one full sheet cycle. -/
theorem CoprimeCurve.infinityLink_isSingleCycle {sheets : Nat} (curve : CoprimeCurve sheets) :
    Bijection.IsSingleCycle curve.infinityLink := curve.vertexLink_isSingleCycle curve.infinityVertex

/-- The coprime cell enumeration has one vertex for each finite branch label and infinity. -/
theorem CoprimeCurve.cellComplex_vertexCount {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.cellComplex.vertices.length = curve.polynomial.natDegree + 1 :=
  Ramified.Polygon.cellComplex_vertexCount curve.basePositive curve.lowerBijection

/-- Each original polygon edge has exactly the curve's retained number of sheets. -/
theorem CoprimeCurve.cellComplex_edgeCount {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.cellComplex.edges.length = (curve.polynomial.natDegree + 1) * sheets :=
  Ramified.Polygon.cellComplex_edgeCount curve.basePositive curve.lowerBijection

/-- The enumerated hemispheres have two faces for every original sheet label. -/
theorem CoprimeCurve.cellComplex_faceCount {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.cellComplex.faces.length = 2 * sheets :=
  Ramified.Polygon.cellComplex_faceCount curve.basePositive curve.lowerBijection

/-- The integral vertex boundary of each actual attaching word vanishes. -/
theorem CoprimeCurve.face_boundary_zero {sheets : Nat} (curve : CoprimeCurve sheets)
    (face : Attachment.Face sheets) (vertex : Fin curve.baseCount) :
    PathBoundary.wordBoundaryAt Ramified.Polygon.edgeStart
      (Ramified.Polygon.edgeFinish curve.basePositive)
      (curve.cellComplex.faceBoundary face).edges vertex = 0 :=
  PathBoundary.attachment_boundary_zero (curve.cellComplex.faceBoundary face) vertex

/-- The genus count obtained from the coprime polygon's actual finite cell enumerations. -/
@[expose] def CoprimeCurve.cellGenus {sheets : Nat} (curve : CoprimeCurve sheets) : Nat :=
  (curve.cellComplex.edges.length + 2 -
    (curve.cellComplex.vertices.length + curve.cellComplex.faces.length)) / 2

/-- The coprime polygon's genus count is half the original predecessor product. -/
theorem CoprimeCurve.cellGenus_eq_half {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.cellGenus = (sheets - 1) * (curve.polynomial.natDegree - 1) / 2 := by
  unfold cellGenus
  rewrite [curve.cellComplex_edgeCount, curve.cellComplex_vertexCount, curve.cellComplex_faceCount]
  have sheetsPositive : 0 < sheets := by have bound := curve.sheetsAtLeastTwo; omega0
  have productBalance := Multiplication.pred_product_add sheetsPositive curve.degreePositive
  have productCommutes := Nat.mul_comm sheets curve.polynomial.natDegree
  have numerator : (curve.polynomial.natDegree + 1) * sheets + 2 -
      (curve.polynomial.natDegree + 1 + 2 * sheets) =
        (sheets - 1) * (curve.polynomial.natDegree - 1) := by
    rewrite [Nat.succ_mul]
    omega0
  exact congrArg (· / 2) numerator

/-- Twice the actual coprime polygon genus count equals the predecessor product.

Coprimality gives an odd common divisor, so the count numerator is even
for every retained sheet count, including even sheet counts.
-/
theorem CoprimeCurve.two_mul_cellGenus {sheets : Nat} (curve : CoprimeCurve sheets) :
    2 * curve.cellGenus = (sheets - 1) * (curve.polynomial.natDegree - 1) := by
  have parity := GCD.Extended.pred_product_sub_gcd_pred_mod_two
    (show 0 < sheets by have bound := curve.sheetsAtLeastTwo; omega0) curve.degreePositive
  change ((sheets - 1) * (curve.polynomial.natDegree - 1) -
    (curve.toCurve.ramificationDivisor - 1)) % 2 = 0 at parity
  rewrite [curve.ramificationDivisor_eq_one] at parity
  change ((sheets - 1) * (curve.polynomial.natDegree - 1)) % 2 = 0 at parity
  have division := Division.mod_add_div ((sheets - 1) * (curve.polynomial.natDegree - 1)) 2
  rewrite [parity, Nat.zero_add] at division
  rewrite [curve.cellGenus_eq_half]
  exact division

/-- The actual coprime cell count equals the existing displayed branch-profile genus. -/
theorem CoprimeCurve.cellGenus_eq_profile {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.cellGenus = curve.toCurve.genusCertificate.genus := by
  have cells := curve.two_mul_cellGenus
  have profile := curve.twice_genus
  omega0

/-- The original coprime monomial index dimension equals the actual polygon cell-genus count.

Both sides use their original finite enumerations. This arithmetic
comparison does not identify either family with the curve's analytic
holomorphic forms or its geometric surface genus.
-/
theorem CoprimeCurve.differentialDimension_eq_cellGenus {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.toCurve.differentialDimension = curve.cellGenus :=
  curve.differentialDimension_eq_half.trans curve.cellGenus_eq_half.symm

/-- Three-sheet coprime polygon incidences have genus count equal to degree minus one. -/
theorem CoprimeCurve.cellGenus_eq (curve : CoprimeCurve 3) :
    curve.cellGenus = curve.polynomial.natDegree - 1 := by
  have doubled := curve.two_mul_cellGenus
  change 2 * curve.cellGenus = 2 * (curve.polynomial.natDegree - 1) at doubled
  omega0

/-- The actual coprime cell counts satisfy the genus Euler equation at every sheet count. -/
theorem CoprimeCurve.cellCounts_genus {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.cellComplex.vertices.length + curve.cellComplex.faces.length + 2 * curve.cellGenus =
      curve.cellComplex.edges.length + 2 := by
  rewrite [curve.cellComplex_vertexCount, curve.cellComplex_faceCount,
    curve.cellComplex_edgeCount, curve.two_mul_cellGenus,
    Nat.succ_mul curve.polynomial.natDegree sheets]
  have productBalance := Multiplication.pred_product_add
    (show 0 < sheets by have bound := curve.sheetsAtLeastTwo; omega0) curve.degreePositive
  have productCommutes := Nat.mul_comm sheets curve.polynomial.natDegree
  omega0

end Purelib.Curves.Superelliptic
