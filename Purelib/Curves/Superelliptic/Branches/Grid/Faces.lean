module

public import Purelib.Curves.Superelliptic.Branches.Grid.Classification
public import Purelib.RootIsolation.Grid.Branch.Preparation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Analytic preparation of the retained affine branch grid

The shared finite anchor scan classifies every original cell. A selected
face retains its actual branch index and promoted winding-one state; an
ordinary face retains zero winding and positive clearance throughout its
closed box. All records remain indexed by the same original branch bank.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Grid.Branch

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

set_option genInjectivity false in
/-- Analytic data on an original branch-grid cell, indexed by its retained branch bank.

A ramified face retains the exact selected-cell identity and the winding-one
state on that cell. An ordinary face retains exclusion of every selected
branch, zero winding and positive clearance throughout the closed box.
-/
inductive FaceModel (bank : BranchGrid neighborhoods higher)
    (cell : Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient) where
  /-- The original branch occurrence and its promoted state on the exact selected cell. -/
  | ramified (index : Fin curve.polynomial.natDegree) (same : cell = bank.cell index)
      (state : State.WindingOne.Basic.WindingOneState curve.polynomial
        (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox curve.polynomial))
      (state_eq : state = bank.ramifiedState index)
  /-- The original unselected cell has zero winding and full closed-box polynomial clearance. -/
  | ordinary (unassigned : ∀ index, cell ≠ bank.cell index)
      (zero : Winding.Box.Basic.quadrupledBoxWinding curve.polynomial cell.box = 0)
      (clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box)

constructive_injectivity FaceModel

namespace FaceModel

variable {bank : BranchGrid neighborhoods higher}
  {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient}

/-- Read the retained original branch index, or none for an ordinary face. -/
@[expose] def branchIndex? : FaceModel bank cell → Option (Fin curve.polynomial.natDegree)
  | .ramified index _ _ _ => some index
  | .ordinary _ _ _ => none

/-- Every analytic face retains the original branch occurrence or exclusion certificate for its same cell. -/
@[expose] def kind : FaceModel bank cell → Preparation.FaceKind bank.cell cell
  | .ramified index same _ _ => .branch index same
  | .ordinary unassigned _ _ => .clear unassigned

/-- A retained selected-cell identity determines the original index of its analytic face. -/
theorem branchIndex_eq_of_cell_eq (model : FaceModel bank cell) (index : Fin curve.polynomial.natDegree)
    (same : cell = bank.cell index) : model.branchIndex? = some index := by
  have selected := Preparation.FaceKind.branchIndex_eq_of_cell_eq bank.placement model.kind index same
  cases model <;> exact selected

/-- The retained margin of an ordinary analytic face excludes polynomial zeros throughout its original closed box. -/
theorem eval_ne_zero_of_ordinary (model : FaceModel bank cell) (ordinary : model.branchIndex? = none)
    {point : Gaussian.Basic.Canonical} (inside : cell.box.Contains point) : curve.polynomial.eval point ≠ 0 := by
  cases model with
  | ramified index same state stateEq =>
      change some index = none at ordinary
      cases ordinary
  | ordinary unassigned zero clearance => exact clearance.eval_ne_zero inside

end FaceModel

set_option genInjectivity false in
/-- One original grid-cell occurrence with its membership and retained analytic model. -/
structure Face (bank : BranchGrid neighborhoods higher) where
  /-- The original complete cell of the retained affine grid. -/
  cell : Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient
  /-- This same cell belongs to the original grid. -/
  member : cell ∈ bank.grid.cells
  /-- Ramified or ordinary analytic data on this exact cell. -/
  model : FaceModel bank cell

constructive_injectivity Face

/-- Prepare analytic data from the shared face classifier while retaining its original cell and branch bank. -/
@[expose] def prepareFace (bank : BranchGrid neighborhoods higher)
    (face : Preparation.Face bank.grid bank.cell) : Face bank where
  cell := face.cell
  member := face.member
  model := match face.kind with
    | .branch index same => .ramified index same (bank.ramifiedState index) rfl
    | .clear unassigned => .ordinary unassigned
        (bank.unassigned_winding_zero face.cell face.member unassigned)
        (bank.ordinaryClearance face.cell face.member unassigned)

/-- Analytic preparation keeps the original classifier's retained branch index. -/
theorem prepareFace_branchIndex (bank : BranchGrid neighborhoods higher)
    (face : Preparation.Face bank.grid bank.cell) :
    (bank.prepareFace face).model.branchIndex? = face.kind.branchIndex? := by
  cases equal : face.kind <;> rw [prepareFace, equal] <;> rfl

/-- Classify and prepare one original grid cell with its exact membership witness. -/
def face (bank : BranchGrid neighborhoods higher)
    (cell : Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient)
    (member : cell ∈ bank.grid.cells) : Face bank :=
  bank.prepareFace ⟨cell, member, Preparation.classify bank.placement cell member⟩

/-- Preparing an original selected cell retains that same branch index. -/
theorem face_selected (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    (bank.face (bank.cell index) (bank.cell_mem index)).model.branchIndex? = some index :=
  (bank.prepareFace_branchIndex _).trans (Preparation.classify_selected bank.placement index)

/-- Reading cells from analytic preparation preserves the complete original classified spine. -/
private theorem prepareFaces_cells (bank : BranchGrid neighborhoods higher)
    (faces : List (Preparation.Face bank.grid bank.cell)) :
    (faces.map bank.prepareFace).map Face.cell = faces.map Preparation.Face.cell := by
  induction faces with
  | nil => rfl
  | cons face rest ih => exact congrArg (fun tail => face.cell :: tail) ih

/-- Materialize every original affine face once using the shared complete branch-index scan. -/
@[expose] def faces (bank : BranchGrid neighborhoods higher) : List (Face bank) :=
  (Preparation.faces bank.placement).map bank.prepareFace

/-- The prepared analytic bank preserves every complete original grid-cell occurrence in order. -/
theorem faces_cells (bank : BranchGrid neighborhoods higher) :
    bank.faces.map Face.cell = bank.grid.cells :=
  (prepareFaces_cells bank _).trans (Preparation.faces_cells bank.placement)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
