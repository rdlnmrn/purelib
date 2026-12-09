module

public import Purelib.Curves.Superelliptic.Topology.Cells
public import Purelib.Curves.Superelliptic.Topology.Cells.Components
public import Purelib.Topology.BranchedCover.RiemannHurwitz
import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Fin.Bijection.Power
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Riemann–Hurwitz agreement for superelliptic polygon cell complexes

Connects the standalone `SewnBranchedCover.eulerCharacteristic_eq_riemannHurwitz`
theorem to both the coprime cell complex (`CoprimeCurve.cellComplex`) and the
general multi-component infinity cell complex (`Curve.prepareCells`).
-/

namespace Purelib.Curves.Superelliptic

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.List
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.BranchedCover
open Charts.Infinity (Components)

/-- Helper splitting `finSum` on `n + 1` into vertex `0` plus a constant value on positive vertices. -/
private theorem finSum_zero_const {n : Nat} (f : Fin (n + 1) → Nat) (c : Nat)
    (hSucc : ∀ i : Fin n, f i.succ = c) :
    SewnBranchedCover.finSum f = f 0 + n * c := by
  have hSplit : SewnBranchedCover.finSum f = f 0 + SewnBranchedCover.finSum (fun i : Fin n => f i.succ) := by
    unfold SewnBranchedCover.finSum
    rw [OfFn.Basic.ofFn_succ, List.sum_cons]
  have hConst : ∀ m (g : Fin m → Nat), (∀ i, g i = c) → SewnBranchedCover.finSum g = m * c := by
    intro m g hg
    induction m with
    | zero => exact (Nat.zero_mul c).symm
    | succ m ih =>
        have step : SewnBranchedCover.finSum g = g 0 + SewnBranchedCover.finSum (fun i : Fin m => g i.succ) := by
          unfold SewnBranchedCover.finSum
          rw [OfFn.Basic.ofFn_succ, List.sum_cons]
        rw [step, hg 0, ih (fun i => g i.succ) (fun i => hg i.succ), Nat.succ_mul]
        omega0
  rw [hSplit, hConst n _ hSucc]

/-- Extract the checked sewn branched cover directly from a coprime curve's actual polygon attachments. -/
public def CoprimeCurve.sewnBranchedCover {sheets : Nat} (curve : CoprimeCurve sheets) :
    SewnBranchedCover sheets (BaseCellDecomposition.spherePolygon curve.baseCount) :=
  SewnBranchedCover.ofPolygon (by have h := curve.sheetsAtLeastTwo; omega0) curve.basePositive curve.lowerBijection

/-- Every vertex of a coprime superelliptic cover has a single cycle and ramification defect `sheets - 1`. -/
public theorem CoprimeCurve.sewnBranchedCover_cycleCount {sheets : Nat} (curve : CoprimeCurve sheets)
    (vertex : Fin curve.baseCount) :
    curve.sewnBranchedCover.cycleCount vertex = 1 ∧
      curve.sewnBranchedCover.ramificationDefect vertex = sheets - 1 :=
  curve.sewnBranchedCover.cycleCount_of_singleCycle vertex (curve.vertexLink_isSingleCycle vertex)

/-- The coprime sewn branched cover has the exact same vertex, edge, and face counts as `curve.cellComplex`. -/
public theorem CoprimeCurve.sewnBranchedCover_cellCounts {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.sewnBranchedCover.liftedVertices.length = curve.cellComplex.vertices.length ∧
      curve.sewnBranchedCover.liftedEdges.length = curve.cellComplex.edges.length ∧
      curve.sewnBranchedCover.liftedFaces.length = curve.cellComplex.faces.length := by
  have hVert : curve.sewnBranchedCover.liftedVertices.length = curve.polynomial.natDegree + 1 := by
    rw [curve.sewnBranchedCover.liftedVertices_length]
    unfold SewnBranchedCover.totalCycleCount
    have hAll : SewnBranchedCover.finSum (n := curve.polynomial.natDegree + 1) curve.sewnBranchedCover.cycleCount =
        curve.sewnBranchedCover.cycleCount ⟨0, curve.basePositive⟩ + curve.polynomial.natDegree * 1 :=
      finSum_zero_const (n := curve.polynomial.natDegree) curve.sewnBranchedCover.cycleCount 1
        (fun i => (curve.sewnBranchedCover_cycleCount i.succ).1)
    have hEq : SewnBranchedCover.finSum curve.sewnBranchedCover.cycleCount =
        curve.sewnBranchedCover.cycleCount ⟨0, curve.basePositive⟩ + curve.polynomial.natDegree * 1 := hAll
    have h0 : curve.sewnBranchedCover.cycleCount ⟨0, curve.basePositive⟩ = 1 :=
      (curve.sewnBranchedCover_cycleCount ⟨0, curve.basePositive⟩).1
    rw [hEq, h0, Nat.mul_one]
    omega0
  have hEdge : curve.sewnBranchedCover.liftedEdges.length = (curve.polynomial.natDegree + 1) * sheets :=
    curve.sewnBranchedCover.liftedEdges_length
  have hFace : curve.sewnBranchedCover.liftedFaces.length = 2 * sheets :=
    curve.sewnBranchedCover.liftedFaces_length
  rw [curve.cellComplex_vertexCount, curve.cellComplex_edgeCount, curve.cellComplex_faceCount]
  exact ⟨hVert, hEdge, hFace⟩

/-- Standalone Riemann–Hurwitz Euler characteristic of a coprime curve equals `2 - 2 · cellGenus`. -/
public theorem CoprimeCurve.sewnBranchedCover_eulerCharacteristic {sheets : Nat} (curve : CoprimeCurve sheets) :
    curve.sewnBranchedCover.eulerCharacteristic = 2 - 2 * (curve.cellGenus : Int) := by
  unfold SewnBranchedCover.eulerCharacteristic
  have hCounts := curve.sewnBranchedCover_cellCounts
  rw [hCounts.1, hCounts.2.1, hCounts.2.2]
  have hBal : (curve.cellComplex.vertices.length : Int) + (curve.cellComplex.faces.length : Int) +
      2 * (curve.cellGenus : Int) = (curve.cellComplex.edges.length : Int) + 2 := by
    have hNat := congrArg Int.ofNat curve.cellCounts_genus
    change (((curve.cellComplex.vertices.length + curve.cellComplex.faces.length +
      2 * curve.cellGenus : Nat) : Int)) = ((curve.cellComplex.edges.length + 2 : Nat) : Int) at hNat
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_add] at hNat
    exact hNat
  omega0

/-- Extract the checked sewn branched cover directly from any superelliptic curve's actual polygon attachments
(arbitrary sheet count `m ≥ 2` and arbitrary positive degree, including non-coprime infinity components). -/
public def Curve.sewnBranchedCover {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    SewnBranchedCover sheets (BaseCellDecomposition.spherePolygon (curve.polynomial.natDegree + 1)) :=
  SewnBranchedCover.ofPolygon
    (by have h := curve.sheetsAtLeastTwo; omega0)
    (Nat.zero_lt_succ _)
    (Ramified.Polygon.cyclicLower curve.powerMonodromy)

/-- Every finite branch vertex of `curve.sewnBranchedCover` has a single cycle and defect `sheets - 1`. -/
public theorem Curve.sewnBranchedCover_finite_cycleCount {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (branch : Fin curve.polynomial.natDegree) :
    curve.sewnBranchedCover.cycleCount branch.succ = 1 ∧
      curve.sewnBranchedCover.ramificationDefect branch.succ = sheets - 1 :=
  curve.sewnBranchedCover.cycleCount_of_singleCycle branch.succ
    (Ramified.Polygon.cyclic_vertexLink_succ_isSingleCycle (Nat.zero_lt_succ _)
      curve.powerMonodromy_isSingleCycle branch)

/-- Above infinity (`vertex = 0`), `curve.sewnBranchedCover` has `gcd(m, deg(f))` cycles (including fixed sheets). -/
public theorem Curve.sewnBranchedCover_infinity_cycleCount {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.sewnBranchedCover.cycleCount ⟨0, Nat.zero_lt_succ _⟩ = curve.ramificationDivisor ∧
      curve.sewnBranchedCover.ramificationDefect ⟨0, Nat.zero_lt_succ _⟩ = sheets - curve.ramificationDivisor := by
  have hCycles : curve.sewnBranchedCover.cycleCount ⟨0, Nat.zero_lt_succ _⟩ = curve.ramificationDivisor :=
    components_length_power_of_same
      (Cycle.IsSingleCycle.reverse curve.powerMonodromy_isSingleCycle)
      curve.polynomial.natDegree
      (by have h := curve.sheetsAtLeastTwo; omega0)
      (fun sheet => Ramified.Polygon.cyclic_vertexLink_zero (Nat.zero_lt_succ _) curve.powerMonodromy sheet)
      (curve.sewnBranchedCover.decomposition ⟨0, Nat.zero_lt_succ _⟩)
  refine ⟨hCycles, ?_⟩
  unfold SewnBranchedCover.ramificationDefect
  rw [hCycles]

/-- When `sheets` divides `deg(f)`, the infinity permutation of `curve.sewnBranchedCover` fixes every sheet. -/
public theorem Curve.sewnBranchedCover_infinity_all_fixed {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve]
    (hDiv : curve.polynomial.natDegree % sheets = 0) (sheet : Fin sheets) :
    (curve.sewnBranchedCover.localPermutation ⟨0, Nat.zero_lt_succ _⟩).forward sheet = sheet := by
  change (Ramified.Polygon.vertexLink (Nat.zero_lt_succ _)
    (Ramified.Polygon.cyclicLower curve.powerMonodromy) 0).forward sheet = sheet
  rw [Ramified.Polygon.cyclic_vertexLink_zero (Nat.zero_lt_succ _) curve.powerMonodromy sheet]
  have hRev : IsSingleCycle curve.powerMonodromy.reverse :=
    Cycle.IsSingleCycle.reverse curve.powerMonodromy_isSingleCycle
  have hMul : curve.polynomial.natDegree = sheets * (curve.polynomial.natDegree / sheets) := by
    have hDivMod := Purelib.Data.Nat.Division.mod_add_div curve.polynomial.natDegree sheets
    omega0
  have hPow : (Bijection.power curve.powerMonodromy.reverse curve.polynomial.natDegree).forward sheet =
      iterateForward curve.powerMonodromy.reverse curve.polynomial.natDegree sheet :=
    Bijection.power_forward curve.powerMonodromy.reverse curve.polynomial.natDegree sheet
  rw [hPow, hMul]
  exact hRev.return_at_multiple (curve.polynomial.natDegree / sheets) sheet

/-- Total ramification defect of `curve.sewnBranchedCover` equals `curve.branchProfile.totalDefect`. -/
public theorem Curve.sewnBranchedCover_totalDefect {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.sewnBranchedCover.totalRamificationDefect = curve.branchProfile.totalDefect := by
  unfold SewnBranchedCover.totalRamificationDefect
  have hSum : SewnBranchedCover.finSum curve.sewnBranchedCover.ramificationDefect =
      curve.sewnBranchedCover.ramificationDefect ⟨0, Nat.zero_lt_succ _⟩ +
        curve.polynomial.natDegree * (sheets - 1) :=
    finSum_zero_const (n := curve.polynomial.natDegree) curve.sewnBranchedCover.ramificationDefect (sheets - 1)
      (fun i => (curve.sewnBranchedCover_finite_cycleCount i).2)
  rw [hSum, (curve.sewnBranchedCover_infinity_cycleCount).2, curve.branchProfile_totalDefect]
  omega0

/-- The sewn branched cover has the exact same vertex, edge, and face counts as `prepared.cellComplex`
(the general multi-component cell construction `Curve.prepareCells`). -/
public theorem Curve.sewnBranchedCover_cellCounts {sheets : Nat} (curve : Curve sheets)
    (prepared : Components curve) (positions : prepared.decomposition.Positions)
    (lowers : prepared.LowerBijections) :
    curve.sewnBranchedCover.liftedVertices.length = (prepared.cellComplex positions lowers).vertices.length ∧
      curve.sewnBranchedCover.liftedEdges.length = (prepared.cellComplex positions lowers).edges.length ∧
      curve.sewnBranchedCover.liftedFaces.length = (prepared.cellComplex positions lowers).faces.length := by
  have hVert : curve.sewnBranchedCover.liftedVertices.length =
      curve.polynomial.natDegree + curve.ramificationDivisor := by
    rw [curve.sewnBranchedCover.liftedVertices_length]
    unfold SewnBranchedCover.totalCycleCount
    have hSum : SewnBranchedCover.finSum curve.sewnBranchedCover.cycleCount =
        curve.sewnBranchedCover.cycleCount ⟨0, Nat.zero_lt_succ _⟩ + curve.polynomial.natDegree * 1 :=
      finSum_zero_const (n := curve.polynomial.natDegree) curve.sewnBranchedCover.cycleCount 1
        (fun i => (curve.sewnBranchedCover_finite_cycleCount i).1)
    rw [hSum, (curve.sewnBranchedCover_infinity_cycleCount).1, Nat.mul_one]
    omega0
  rw [prepared.cellComplex_vertexCount positions lowers,
    prepared.cellComplex_edgeCount positions lowers,
    prepared.cellComplex_faceCount positions lowers]
  exact ⟨hVert, curve.sewnBranchedCover.liftedEdges_length, curve.sewnBranchedCover.liftedFaces_length⟩

/-- Standalone Riemann–Hurwitz Euler characteristic of any superelliptic curve equals `2 - 2 · genus`. -/
public theorem Curve.sewnBranchedCover_eulerCharacteristic {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    (curve : Curve sheets DegreeShape) [Curve.Bounds curve] :
    curve.sewnBranchedCover.eulerCharacteristic = 2 - 2 * (curve.genusCertificate.genus : Int) := by
  have hRH := curve.sewnBranchedCover.eulerCharacteristic_spherePolygon
  rw [curve.sewnBranchedCover_totalDefect] at hRH
  have hGen : 2 * curve.genusCertificate.genus + 2 * sheets = curve.branchProfile.totalDefect + 2 := by
    have hNum := curve.genusCertificate_numerator
    have hBal := curve.branchProfile_defect_balance
    have hTwice := curve.twice_genus_add_ramification
    have hDiv := curve.ramificationDivisor_pos
    omega0
  omega0

end Purelib.Curves.Superelliptic
