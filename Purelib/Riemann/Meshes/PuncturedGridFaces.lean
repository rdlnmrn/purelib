module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Polynomial.Geometry.Grid.FromStates

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding
import Purelib.Curves.Hyperelliptic.Branches.BranchFaceClassification
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Polynomial.Geometry.Grid.ClearGridCoverage
public import Purelib.Polynomial.Geometry.Grid.Punctures
public import Purelib.Riemann.Meshes.AnalyticGridFaces

open Purelib.Curves.Hyperelliptic

public section

/-!
# The actual common grid with its branch faces removed

Split the retained analytic face list into regular faces and branch holes.
The indexed spine preserves every original cell exactly once; regular faces
retain their full-box clearance and holes retain their actual winding-one
state.  No regularity of a branch face or flat sheet gauge is assumed.
-/

namespace Purelib.Riemann.Meshes.PuncturedGridFaces

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Polynomial.Geometry.Grid.FromStates (BranchState)
open Purelib.Polynomial.Geometry.Grid.ClearGrid (Cell)
open Purelib.Riemann.Meshes.AnalyticGridFaces (AnalyticFace AnalyticKind analyticFaces analyticFaces_cells)
open Purelib.Curves.Hyperelliptic.Branches.BranchFaceClassification (FaceKind)
open Purelib.Curves.Hyperelliptic.Branches.BranchFaceClassification.FaceKind (branch_unique)
open Purelib.Curves.Hyperelliptic.Branches.BranchCellWinding (selected_winding_four)
open _root_.Purelib.Polynomial.Geometry.Grid

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree}

open Purelib.Curves in
open Purelib.Polynomial in
set_option genInjectivity false in
/-- A retained grid face with zero winding and whole-box polynomial clearance.

The actual cell and membership proof belong to the original branch-cell bank's grid. -/
structure RegularFace (bank : BranchCellBank curve branches higher) where
  /-- The actual regular cell in the retained common grid. -/ cell : Cell curve.polynomial
    (Branches.Cuts.Ambient curve)
  /-- The regular cell belongs to the original grid's cell list. -/ member : cell ∈ bank.grid.cells
  /-- The defining polynomial has zero quadrupled boundary winding on this cell. -/ winding_zero :
    Winding.Box.Basic.quadrupledBoxWinding curve.polynomial cell.box = 0
  /-- The defining polynomial is certified clear throughout this actual cell box. -/ clearance :
    Clearance.Box.Region.RegionClearance curve.polynomial cell.box

constructive_injectivity RegularFace

open Purelib.Curves in
open Purelib.Polynomial in
set_option genInjectivity false in
/-- A retained branch cell with its original label and certified winding-one state.

The cell belongs to the common grid, equals the bank's selected cell for that label, and has the same box as the
retained state. -/
structure BranchHole (bank : BranchCellBank curve branches higher) where
  /-- The retained finite branch label. -/ index : Branches.BranchIsolation.Data.Index branches
  /-- The actual branch-hole cell of the common grid. -/ cell : Cell curve.polynomial
    (Branches.Cuts.Ambient curve)
  /-- The hole cell belongs to the original grid's cell list. -/ member : cell ∈ bank.grid.cells
  /-- The actual hole cell equals the bank's selected cell for its retained label. -/ cell_eq : cell = bank.cell index
  /-- The retained winding-one root state in the original ambient box. -/ state : BranchState
    curve.polynomial (Branches.Cuts.Ambient curve)
  /-- The retained root state and hole cell have the same actual box. -/ box_eq : state.box = cell.box

constructive_injectivity BranchHole

namespace RegularFace

open Purelib.Curves in
/-- A zero-winding regular face is distinct from every selected branch cell. -/
theorem unassigned {bank : BranchCellBank curve branches higher} (face : RegularFace bank)
    (index : Branches.BranchIsolation.Data.Index branches) : face.cell ≠ bank.cell index := by
  intro equal
  have zero := face.winding_zero
  rw [equal, selected_winding_four bank index] at zero
  exact (by decide : (4 : Int) ≠ 0) zero

end RegularFace

open Purelib.Curves in
/-- The shared ordered partition of the original bank's ordinary faces and branch holes.

Its payloads retain their original curve and branch owners. The common
indexed spine keeps the exact original cell list and both ordered caches.
-/
abbrev FaceSplit (bank : BranchCellBank curve branches higher) :=
  Punctures.Split
    (RegularFace.cell (bank := bank)) (BranchHole.cell (bank := bank))

namespace FaceSplit

open Purelib.Data.List

variable {bank : BranchCellBank curve branches higher}

/-- Convert retained analytic face models to an ordered regular-or-hole classification.

The conversion preserves each actual cell, grid membership and the existing clearance or ramified-state evidence. -/
@[expose] def ofAnalytic : (faces : List (AnalyticFace bank)) → FaceSplit bank (faces.map AnalyticFace.cell)
  | [] => .nil
  | face :: faces =>
      match face.model with
      | .regular zero clearance =>
          .regular (⟨face.cell, face.member, zero, clearance⟩ : RegularFace bank) (ofAnalytic faces)
      | .ramified index equal state boxEq =>
          .hole (⟨index, face.cell, face.member, equal, state, boxEq⟩ : BranchHole bank) (ofAnalytic faces)

section
open Purelib.Curves
open Purelib.Polynomial
/-- Read the regular faces from the shared classification spine in their original order. -/
abbrev regulars {cells : List (Cell curve.polynomial
    (Branches.Cuts.Ambient curve))} (split : FaceSplit bank cells) : List (RegularFace bank) :=
  Punctures.Split.regulars split

/-- Read the branch holes from the shared classification spine in their original order. -/
abbrev holes {cells : List (Cell curve.polynomial
    (Branches.Cuts.Ambient curve))} (split : FaceSplit bank cells) : List (BranchHole bank) :=
  Punctures.Split.holes split

/-- The two classified list lengths sum to the original cell-list length. -/
theorem length_eq {cells : List (Cell curve.polynomial
    (Branches.Cuts.Ambient curve))} (split : FaceSplit bank cells) :
    split.regulars.length + split.holes.length = cells.length :=
  Punctures.Split.length_eq split

/-- Every classified regular face retains a cell from the exact original indexed list. -/
theorem regular_member {cells : List (Cell curve.polynomial
    (Branches.Cuts.Ambient curve))} (split : FaceSplit bank cells)
    {face : RegularFace bank} (member : face ∈ split.regulars) : face.cell ∈ cells :=
  Punctures.Split.regular_member split member

/-- Every classified branch hole retains a cell from the exact original indexed list. -/
theorem hole_member {cells : List (Cell curve.polynomial
    (Branches.Cuts.Ambient curve))} (split : FaceSplit bank cells)
    {face : BranchHole bank} (member : face ∈ split.holes) : face.cell ∈ cells :=
  Punctures.Split.hole_member split member

/-- Every original cell retains an ordinary-face or branch-hole occurrence in the shared partition. -/
theorem covers {cells : List (Cell curve.polynomial
    (Branches.Cuts.Ambient curve))} (split : FaceSplit bank cells)
    {cell : Cell curve.polynomial (Branches.Cuts.Ambient curve)}
    (member : cell ∈ cells) :
    (∃ face ∈ split.regulars, face.cell = cell) ∨ (∃ hole ∈ split.holes, hole.cell = cell) :=
  Punctures.Split.covers split member

/-- A proper grid cell's interior is not separated from itself. -/
private theorem not_self_separated (cell : Cell curve.polynomial
  (Branches.Cuts.Ambient curve)) : ¬cell.box.InteriorSeparated cell.box := by
  intro separated
  rcases separated with before | after | below | above
  · exact (not_lt_of_ge before) cell.box_proper.1
  · exact (not_lt_of_ge after) cell.box_proper.1
  · exact (not_lt_of_ge below) cell.box_proper.2
  · exact (not_lt_of_ge above) cell.box_proper.2

/-- Pairwise separated original cells give pairwise distinct retained branch-hole labels. -/
theorem holes_pairwise : ∀ {cells : List (Cell curve.polynomial
  (Branches.Cuts.Ambient curve))} (split : FaceSplit bank cells),
    cells.Pairwise (fun first second => first.box.InteriorSeparated second.box) →
      split.holes.Pairwise (fun first second => first.index ≠ second.index)
  | _, .nil, _ => .nil
  | _, .regular _ tail, separated => holes_pairwise tail (List.pairwise_cons.mp separated).2
  | _, .hole head tail, separated => by
      refine .cons ?_ (holes_pairwise tail (List.pairwise_cons.mp separated).2)
      intro other member equal
      have apart := (List.pairwise_cons.mp separated).1 other.cell (tail.hole_member member)
      have cellsEq : head.cell = other.cell := head.cell_eq.trans ((congrArg bank.cell equal).trans other.cell_eq.symm)
      rw [cellsEq] at apart
      exact not_self_separated other.cell apart

end

end FaceSplit

open Purelib.Curves in
set_option genInjectivity false in
/-- The exact grid classification with materialized regular-face and branch-hole lists.

Readback equations bind both caches to the same classification spine over the retained grid's complete cell list. -/
structure PuncturedFaces (bank : BranchCellBank curve branches higher) where
  /-- The classification spine indexed by the exact retained grid cell list. -/ split : FaceSplit bank bank.grid.cells
  /-- The materialized ordered regular-face cache. -/ regulars : List (RegularFace bank)
  /-- The regular-face cache equals the spine's regular readback. -/ regulars_eq : regulars = split.regulars
  /-- The materialized ordered branch-hole cache. -/ holes : List (BranchHole bank)
  /-- The branch-hole cache equals the spine's hole readback. -/ holes_eq : holes = split.holes

constructive_injectivity PuncturedFaces

namespace PuncturedFaces

variable {bank : BranchCellBank curve branches higher}

section
open Purelib.Curves
/-- Materialize punctured faces from analytic models covering the exact original grid cells. -/
@[expose] def ofAnalytic (bank : BranchCellBank curve branches higher) (faces : List
  (AnalyticFace bank))
    (cellsEq : faces.map AnalyticFace.cell = bank.grid.cells) : PuncturedFaces bank :=
  let split := cellsEq ▸ FaceSplit.ofAnalytic faces
  ⟨split, split.regulars, rfl, split.holes, rfl⟩

/-- Build and cache the regular faces and holes of the retained branch-cell bank. -/
@[expose] def build (bank : BranchCellBank curve branches higher) : PuncturedFaces bank :=
  ofAnalytic bank (analyticFaces bank) (analyticFaces_cells bank)

end

/-- The cached regular and hole counts sum to the retained grid cell count. -/
theorem length_eq (faces : PuncturedFaces bank) : faces.regulars.length + faces.holes.length = bank.grid.cells.length :=
  by
  rw [faces.regulars_eq, faces.holes_eq]
  exact faces.split.length_eq

open Purelib.Curves in
/-- Every original branch label occurs in the retained hole cache. -/
theorem hole_complete (faces : PuncturedFaces bank) (index : Branches.BranchIsolation.Data.Index branches)
  :
    ∃ hole ∈ faces.holes, hole.index = index := by
  rcases faces.split.covers (bank.cell_mem index) with ⟨regular, _, equal⟩ | ⟨hole, member, equal⟩
  · exact (regular.unassigned index equal).elim
  · refine ⟨hole, ?_, branch_unique hole.cell_eq equal⟩
    rw [faces.holes_eq]
    exact member

open Purelib.Polynomial in
/-- Distinct entries in the retained hole cache have distinct branch labels. -/
theorem holes_pairwise (faces : PuncturedFaces bank) :
    faces.holes.Pairwise (fun first second => first.index ≠ second.index) := by
  rw [faces.holes_eq]
  exact FaceSplit.holes_pairwise faces.split (Polynomial.Geometry.Grid.ClearGridCoverage.cells_pairwise bank.grid)

end PuncturedFaces

end Purelib.Riemann.Meshes.PuncturedGridFaces
