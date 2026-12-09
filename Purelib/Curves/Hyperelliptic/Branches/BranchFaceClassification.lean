module

public import Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding
public import Purelib.RootIsolation.Grid.Branch.Preparation
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Winding.Box.Basic

open Purelib
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation.Grid.Branch

public section

/-!
# Executable classification of every retained grid face

Specializes the shared anchor-scan classifier `RootIsolation.Grid.Branch.Preparation`
to a hyperelliptic `BranchCellBank`, retaining its `m = 2` winding readback
equations without duplicating the inductive classification structures.
-/

namespace Purelib.Curves.Hyperelliptic.Branches.BranchFaceClassification

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding
  (selected_winding_four unassigned_winding_zero)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches : Data curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- Package the hyperelliptic branch-cell bank as a shared branch-grid placement. -/
theorem placement (bank : BranchCellBank curve branches higher) :
    Classification.Placement bank.grid (BranchCellWinding.state bank) bank.cell :=
  ⟨branches.count_eq, bank.cell_mem, BranchCellWinding.state_strict_cell bank,
    bank.cells_separated, Box.refines_refl (Cuts.Ambient curve),
    fun index => (bank.cell index).box_refines⟩

/-- One actual branch index, or proof that none of the finite branch sites belongs to this face.

Aliases the shared `RootIsolation.Grid.Branch.Preparation.FaceKind` owner on `bank.cell`. -/
abbrev FaceKind (bank : BranchCellBank curve branches higher)
    (cell : Cell curve.polynomial (Cuts.Ambient curve)) :=
  Preparation.FaceKind bank.cell cell

namespace FaceKind

variable {bank : BranchCellBank curve branches higher}
  {cell : Cell curve.polynomial (Cuts.Ambient curve)}

/-- Read the retained original branch index when this face is ramified. -/
abbrev branchIndex? (kind : FaceKind bank cell) : Option (Data.Index branches) :=
  Preparation.FaceKind.branchIndex? kind

/-- The raw normalization is four for one branch and zero otherwise. -/
@[expose] def rawWinding : FaceKind bank cell → Int
  | .branch _ _ => 4
  | .clear _ => 0

/-- The retained branch-or-clear classification gives exactly the original face's raw polynomial winding. -/
theorem rawWinding_eq (member : cell ∈ bank.grid.cells) (kind : FaceKind bank cell) :
    kind.rawWinding = Winding.Box.Basic.quadrupledBoxWinding curve.polynomial cell.box := by
  cases kind with
  | branch index equal =>
      change 4 = Winding.Box.Basic.quadrupledBoxWinding curve.polynomial cell.box
      rw [equal]
      exact (selected_winding_four bank index).symm
  | clear unassigned => exact (unassigned_winding_zero bank cell member unassigned).symm

/-- Distinct branch labels cannot classify the same geometric cell. -/
theorem branch_unique {first second : Data.Index branches}
    (firstEq : cell = bank.cell first) (secondEq : cell = bank.cell second) : first = second := by
  by_cases equal : first = second
  · exact equal
  · exact (bank.cells_ne first second equal (firstEq.symm.trans secondEq)).elim

/-- A face equal to an original selected branch cell returns that exact branch index. -/
theorem branchIndex_eq_of_cell_eq (kind : FaceKind bank cell) (index : Data.Index branches)
    (equal : cell = bank.cell index) : kind.branchIndex? = some index :=
  Preparation.FaceKind.branchIndex_eq_of_cell_eq (placement bank) kind index equal

end FaceKind

/-- Classify an original grid cell from a complete retained branch-index list and its cached anchor scan. -/
@[expose] def classifyWith (bank : BranchCellBank curve branches higher)
    (indices : List (Data.Index branches)) (complete : ∀ index, index ∈ indices)
    (cell : Cell curve.polynomial (Cuts.Ambient curve)) (member : cell ∈ bank.grid.cells) :
    FaceKind bank cell :=
  Preparation.classifyWith (placement bank) indices complete cell member

/-- Total face classification using only cached branch boxes and rational coordinate comparisons. -/
@[expose] def classify (bank : BranchCellBank curve branches higher)
    (cell : Cell curve.polynomial (Cuts.Ambient curve))
    (member : cell ∈ bank.grid.cells) : FaceKind bank cell :=
  Preparation.classify (placement bank) cell member

/-- Classifying an original selected branch cell returns its exact branch occurrence. -/
theorem classify_selected (bank : BranchCellBank curve branches higher) (index : Data.Index branches) :
    (classify bank (bank.cell index) (bank.cell_mem index)).branchIndex? = some index :=
  Preparation.classify_selected (placement bank) index

/-- One materialized face together with its branch classification.

Aliases the shared `RootIsolation.Grid.Branch.Preparation.Face` owner on `bank.grid` and `bank.cell`. -/
abbrev ClassifiedFace (bank : BranchCellBank curve branches higher) :=
  Preparation.Face bank.grid bank.cell

/-- Read the original grid cell retained by a classified face. -/
abbrev ClassifiedFace.cell {bank : BranchCellBank curve branches higher} (face : ClassifiedFace bank) :
    Cell curve.polynomial (Cuts.Ambient curve) :=
  Preparation.Face.cell face

/-- Materialize branch-or-clear certificates in the original cell-list order using one complete branch-index list. -/
@[expose] def classifyCells (bank : BranchCellBank curve branches higher)
    (indices : List (Data.Index branches)) (complete : ∀ index, index ∈ indices)
    (cells : List (Cell curve.polynomial (Cuts.Ambient curve)))
    (included : ∀ cell ∈ cells, cell ∈ bank.grid.cells) : List (ClassifiedFace bank) :=
  Preparation.classifyCells (placement bank) indices complete cells included

/-- Materialize every face once, sharing one finite index list across the scans. -/
@[expose] def classifiedFaces (bank : BranchCellBank curve branches higher) : List (ClassifiedFace bank) :=
  Preparation.faces (placement bank)

/-- The retained complete classification preserves the exact original grid-cell list. -/
theorem classifiedFaces_cells (bank : BranchCellBank curve branches higher) :
    (classifiedFaces bank).map ClassifiedFace.cell = bank.grid.cells :=
  Preparation.faces_cells (placement bank)

end Purelib.Curves.Hyperelliptic.Branches.BranchFaceClassification
