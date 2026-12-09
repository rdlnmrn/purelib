module

public import Purelib.RootIsolation.Grid.Branch.Classification
public import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Membership
import Purelib.Geometry.Rational.Box.Sample
public import Purelib.Polynomial.Geometry.Grid.CellSeparation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Certified finite face classification from retained branch anchors

A finite rational containment scan selects an original branch occurrence
or certifies exclusion of the complete supplied index list. Strict grid
interiority identifies the actual selected cell, including its retained
line payloads. Classification reads the original state bank and evaluates
no polynomial winding or root isolation.
-/

public section

namespace Purelib.RootIsolation.Grid.Branch.Preparation

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {count : Nat} {ambient : Box}

set_option genInjectivity false in
/-- A branch occurrence with its exact selected-cell identity, or exclusion of every original selected cell. -/
inductive FaceKind
    (cells : Fin count → Geometry.Grid.ClearGrid.Cell polynomial ambient)
    (cell : Geometry.Grid.ClearGrid.Cell polynomial ambient) where
  /-- The original branch index and identity of its retained cell with the queried face. -/
  | branch (index : Fin count) (same : cell = cells index)
  /-- The queried face differs from every original selected branch cell. -/
  | clear (unassigned : ∀ index, cell ≠ cells index)

constructive_injectivity FaceKind

namespace FaceKind

variable {cells : Fin count → Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}

/-- Read the original branch index retained by the face certificate, or none on a clear face. -/
@[expose] def branchIndex? : FaceKind cells cell → Option (Fin count)
  | .branch index _ => some index
  | .clear _ => none

end FaceKind

set_option genInjectivity false in
/-- A finite anchor scan retains an accepted original index or rejects every occurrence of its supplied list. -/
inductive Scan
    (states : Fin count → State.WindingOne.Basic.WindingOneState polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial))
    (cell : Geometry.Grid.ClearGrid.Cell polynomial ambient)
    (indices : List (Fin count)) where
  /-- Retain the actual listed branch whose cached anchor belongs to the query box. -/
  | found (index : Fin count) (member : index ∈ indices) (inside : cell.box.Contains (states index).box.anchor)
  /-- Retain exclusion of the original cached anchor at every listed branch occurrence. -/
  | absent (outside : ∀ index ∈ indices, ¬cell.box.Contains (states index).box.anchor)

constructive_injectivity Scan

/-- Scan the supplied branch-index spine in its original order using only the retained state anchors. -/
@[expose] def scan
    (states : Fin count → State.WindingOne.Basic.WindingOneState polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial))
    (cell : Geometry.Grid.ClearGrid.Cell polynomial ambient) :
    (indices : List (Fin count)) → Scan states cell indices
  | [] => .absent (fun _ member => (List.not_mem_nil member).elim)
  | index :: rest =>
      if inside : cell.box.Contains (states index).box.anchor then .found index List.mem_cons_self inside
      else
        match scan states cell rest with
        | .found next member inside => .found next (List.mem_cons_of_mem _ member) inside
        | .absent outside => .absent (fun other member => by
            rcases Membership.mem_cons.mp member with same | member
            · rw [same]
              exact inside
            · exact outside other member)

variable {grid : Geometry.Grid.ClearGrid polynomial ambient}
  {states : Fin count → State.WindingOne.Basic.WindingOneState polynomial
    (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial)}
  {cells : Fin count → Geometry.Grid.ClearGrid.Cell polynomial ambient}

/-- Each original state anchor lies strictly inside its own actual selected grid cell. -/
theorem anchor_strict (placement : Classification.Placement grid states cells) (index : Fin count) :
    (cells index).box.StrictContains (states index).box.anchor :=
  ⟨(placement.2.2.1 index).left.trans_le (states index).box.contains_anchor.1,
    (states index).box.contains_anchor.2.1.trans_lt (placement.2.2.1 index).right,
    (placement.2.2.1 index).bottom.trans_le (states index).box.contains_anchor.2.2.1,
    (states index).box.contains_anchor.2.2.2.trans_lt (placement.2.2.1 index).top⟩

/-- Classify one retained grid face using a complete original index spine and the supplied cached branch placement. -/
@[expose] def classifyWith (placement : Classification.Placement grid states cells)
    (indices : List (Fin count)) (complete : ∀ index, index ∈ indices)
    (cell : Geometry.Grid.ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) : FaceKind cells cell :=
  match scan states cell indices with
  | .found index _ inside =>
      .branch index (Geometry.Grid.CellSeparation.cells_eq_of_common_point grid (placement.2.1 index) member
        (anchor_strict placement index) inside).symm
  | .absent outside => .clear (fun index same => outside index (complete index) (by
      rw [same]
      exact (anchor_strict placement index).contains))

/-- Total face classification enumerates the original finite index type and retains the resulting certificate. -/
def classify (placement : Classification.Placement grid states cells)
    (cell : Geometry.Grid.ClearGrid.Cell polynomial ambient)
    (member : cell ∈ grid.cells) : FaceKind cells cell :=
  classifyWith placement (List.ofFn fun index : Fin count => index)
    (fun index => OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩) cell member

/-- A selected-cell identity determines its original branch index uniquely in every returned certificate. -/
theorem FaceKind.branchIndex_eq_of_cell_eq (placement : Classification.Placement grid states cells)
    {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
    (kind : FaceKind cells cell) (index : Fin count) (same : cell = cells index) : kind.branchIndex? = some index := by
  cases kind with
  | branch other otherSame =>
      by_cases equal : other = index
      · exact congrArg some equal
      · have separated := placement.2.2.2.1 other index equal
        have cellsSame := otherSame.symm.trans same
        rw [cellsSame] at separated
        exact (separated.points_ne (cells index).box.contains_anchor (cells index).box.contains_anchor rfl).elim
  | clear unassigned => exact (unassigned index same).elim

/-- Classifying an original selected cell returns its same retained branch index. -/
theorem classify_selected (placement : Classification.Placement grid states cells) (index : Fin count) :
    (classify placement (cells index) (placement.2.1 index)).branchIndex? = some index :=
  FaceKind.branchIndex_eq_of_cell_eq placement _ index rfl

set_option genInjectivity false in
/-- An original grid face retains its membership and a certificate indexed by the same selected-cell family. -/
structure Face (grid : Geometry.Grid.ClearGrid polynomial ambient)
    (cells : Fin count → Geometry.Grid.ClearGrid.Cell polynomial ambient) where
  /-- The original complete grid cell, including its line-clearance payloads. -/
  cell : Geometry.Grid.ClearGrid.Cell polynomial ambient
  /-- Membership of this original cell in the retained grid. -/
  member : cell ∈ grid.cells
  /-- The selected branch occurrence or exclusion certificate for this same cell. -/
  kind : FaceKind cells cell

constructive_injectivity Face

/-- Prepare the original cell spine in order, sharing one complete branch-index list across every scan. -/
@[expose] def classifyCells (placement : Classification.Placement grid states cells)
    (indices : List (Fin count)) (complete : ∀ index, index ∈ indices) :
    (faces : List (Geometry.Grid.ClearGrid.Cell polynomial ambient)) →
    (∀ cell ∈ faces, cell ∈ grid.cells) → List (Face grid cells)
  | [], _ => []
  | cell :: rest, included =>
      ⟨cell, included cell List.mem_cons_self,
        classifyWith placement indices complete cell (included cell List.mem_cons_self)⟩ ::
      classifyCells placement indices complete rest (fun cell member =>
        included cell (List.mem_cons_of_mem _ member))

/-- Reading back the complete cells from finite face preparation preserves the original spine exactly. -/
theorem classifyCells_cells (placement : Classification.Placement grid states cells)
    (indices : List (Fin count)) (complete : ∀ index, index ∈ indices)
    (faces : List (Geometry.Grid.ClearGrid.Cell polynomial ambient))
    (included : ∀ cell ∈ faces, cell ∈ grid.cells) :
    (classifyCells placement indices complete faces included).map Face.cell = faces := by
  induction faces with
  | nil => rfl
  | cons cell rest ih =>
      change cell :: (classifyCells placement indices complete rest _).map Face.cell = cell :: rest
      exact congrArg (fun tail => cell :: tail) (ih _)

/-- Materialize every original grid face with one retained enumeration of its complete branch-index family. -/
@[expose] def faces (placement : Classification.Placement grid states cells) : List (Face grid cells) :=
  classifyCells placement (List.ofFn fun index : Fin count => index)
    (fun index => OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩) grid.cells (fun _ member => member)

/-- The materialized face bank keeps every original grid-cell occurrence in its original order. -/
theorem faces_cells (placement : Classification.Placement grid states cells) :
    (faces placement).map Face.cell = grid.cells := classifyCells_cells _ _ _ _ _

end Purelib.RootIsolation.Grid.Branch.Preparation
