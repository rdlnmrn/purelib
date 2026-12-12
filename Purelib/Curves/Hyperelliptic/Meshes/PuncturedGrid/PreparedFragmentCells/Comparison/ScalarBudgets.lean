module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets

/-! # Physical split counts on retained comparison owners -/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank FaceDomains)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.ScalarBudgets.BranchCellBank
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
variable {bank : BranchCellBank curve branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parent : CenteredEdge curve differential} {target : Rational}

variable {cuts : List Rational}
variable {partition : Geometry.Rectangle.AxisPartition 0 1 cuts}
variable {interval : PreparedAxisPartitions.Interval}

namespace PrimitiveFragmentCell.RegularComparison

variable {domains : FaceDomainBank frames faces.regulars} {request : LocalRequest parent count target}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable {sample : ContinuedNeighborhood.Point request.neighborhood fragment.first}
variable (compared : PrimitiveFragmentCell.RegularComparison domains request fragment location sample)

/-- Select the original scalar budget on this comparison's actual face and sheet.

The two whole-cache transports use the comparison's retained face and domain
equalities; neither the budget nor the domain is reconstructed.
-/
@[expose] def scalarBudget {fragments : Nat} {scalarTarget : Rational}
    (budgets : Face.ScalarBudgets.BranchCellBank.FaceScalarBudgets differential fragments scalarTarget domains) :
    Face.ScalarBudgets.BranchCellBank.DomainScalarBudget compared.domain differential fragments scalarTarget :=
  ((((budgets.get location.index).castFace location.indexed).castDomains compared.shared_eq.symm).atSheet
    compared.acquired.entry.sheet).castDomain compared.domain_eq.symm

/-- Transporting both sheet budgets preserves their common selected stage. -/
private theorem castDomains_index {face : Curves.Hyperelliptic.Meshes.PuncturedGridFaces.RegularFace bank}
    {first last : FaceDomains frames face} (equal : first = last) {fragments : Nat} {scalarTarget : Rational}
    (budget : FaceScalarBudget first differential fragments scalarTarget) :
    (budget.castDomains equal).index = budget.index := by
  cases equal
  rfl

/-- Transporting a selected domain budget preserves its original grid stage. -/
private theorem castDomain_gridIndex {face : Curves.Hyperelliptic.Meshes.PuncturedGridFaces.RegularFace bank}
    {models : Face.InverseModels.BranchCellBank.FaceModels frames face} {sheet : Fin 2}
    {first last : Face.Periods.PeriodDomain models sheet} (equal : first = last)
    {fragments : Nat} {scalarTarget : Rational}
    (budget : DomainScalarBudget first differential fragments scalarTarget) :
    (budget.castDomain equal).certificate.grid.index = budget.certificate.grid.index := by
  cases equal
  rfl

/-- The original selected face and sheet grid stage is below the retained whole-bank maximum.

All transports are the comparison's actual face and domain equalities. No
new scalar budget or observation is constructed.
-/
theorem scalarBudget_grid_le {fragments : Nat} {scalarTarget : Rational}
    (budgets : FaceScalarBudgets differential fragments scalarTarget domains) :
    (compared.scalarBudget budgets).certificate.grid.index ≤ budgets.index := by
  let faceBudget := budgets.get location.index
  let moved := (faceBudget.castFace location.indexed).castDomains compared.shared_eq.symm
  have selected := moved.atSheet_le compared.acquired.entry.sheet
  have movedIndex : moved.index = faceBudget.index :=
    (castDomains_index compared.shared_eq.symm _).trans (faceBudget.castFace_index location.indexed)
  have domainIndex := castDomain_gridIndex compared.domain_eq.symm (moved.atSheet compared.acquired.entry.sheet)
  change ((moved.atSheet compared.acquired.entry.sheet).castDomain compared.domain_eq.symm).certificate.grid.index ≤ _
  rw [domainIndex]
  exact selected.trans (movedIndex.le.trans (budgets.get_le location.index))

/-- The selected physical face's analytic minimum is paid by the original whole-bank stage. -/
theorem scalarBudget_minimum_le {fragments : Nat} {scalarTarget : Rational}
    (budgets : FaceScalarBudgets differential fragments scalarTarget domains) :
    (compared.scalarBudget budgets).certificate.minimumIndex ≤ budgets.index :=
  (compared.scalarBudget budgets).certificate.grid_ge.trans (compared.scalarBudget_grid_le budgets)

/-- Transporting a face-domain bank entry preserves the selected domain step count. -/
private theorem castFace_steps {first last : Curves.Hyperelliptic.Meshes.PuncturedGridFaces.RegularFace bank}
    (equal : first = last) (cached : FaceDomains frames first) (sheet : Fin 2) :
    ((cached.castFace equal).domain sheet).steps = (cached.domain sheet).steps := by
  cases equal
  rfl

/-- The actual selected face domain has no more steps than the original domain bank maximum.

The selected sheet and face are read from this same comparison. The complete
face-cache equality transports the step count without acquiring another domain.
-/
theorem domain_steps_le : compared.domain.steps ≤
    Face.ScalarBudgets.BranchCellBank.FaceDomainBank.stepsBound domains := by
  rcases compared with ⟨_, acquired, _, _, ⟨rfl, _, rfl, _⟩⟩
  change ((domains.atLocation location).domain acquired.entry.sheet).steps ≤ _
  unfold FaceDomainBank.atLocation
  rw [castFace_steps]
  exact Face.ScalarBudgets.BranchCellBank.FaceDomainBank.get_steps_le domains _ _

/-- The actual physical split is bounded by the original whole-domain step ceiling.

This count concerns the retained physical segment only. Independent connector
parent splits retain their own counts and are not included in the bound.
-/
theorem split_count_le : compared.split.count ≤
    2 * Face.ScalarBudgets.BranchCellBank.FaceDomainBank.stepsBound domains + 5 := by
  have bounded := compared.split.count_le
  have steps := compared.domain_steps_le
  have twice := Nat.add_le_add steps steps
  exact bounded.trans ((Nat.add_le_add_right twice 5).trans_eq (by rw [Nat.two_mul]))

end PrimitiveFragmentCell.RegularComparison

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

end
