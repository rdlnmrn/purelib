module

public import Purelib.Curves.Superelliptic.Branches.Grid.Faces
public import Purelib.Polynomial.Geometry.Grid.Punctures
import Init.Data.List.Lemmas
import Purelib.Polynomial.Geometry.Grid.ClearGridCoverage
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained ordinary faces and original branch holes

Analytic preparation supplies the ordered split of the original affine
grid. Ordinary faces keep their full closed-box margins, and each branch
hole retains the same original branch index and promoted winding state.
The shared partition preserves every cell occurrence and its order.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

set_option genInjectivity false in
/-- One original ordinary grid face with its branch exclusion and full closed-box polynomial clearance. -/
structure RegularFace (bank : BranchGrid neighborhoods higher) where
  /-- The complete original cell, including its original line-clearance payloads. -/
  cell : Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient
  /-- The same original cell belongs to the retained grid. -/
  member : cell ∈ bank.grid.cells
  /-- The cell differs from every original selected branch cell. -/
  unassigned : ∀ index, cell ≠ bank.cell index
  /-- The same cell has exactly zero polynomial boundary winding. -/
  winding_zero : Winding.Box.Basic.quadrupledBoxWinding curve.polynomial cell.box = 0
  /-- The retained positive margin applies throughout the complete original closed cell. -/
  clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box

constructive_injectivity RegularFace

set_option genInjectivity false in
/-- One original selected branch cell with its same branch occurrence and promoted winding-one state. -/
structure BranchHole (bank : BranchGrid neighborhoods higher) where
  /-- The retained original finite branch occurrence. -/
  index : Fin curve.polynomial.natDegree
  /-- The complete original grid cell removed around that branch. -/
  cell : Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient
  /-- The same cell belongs to the retained grid. -/
  member : cell ∈ bank.grid.cells
  /-- The removed cell is the actual cell selected for its retained original branch occurrence. -/
  cell_eq : cell = bank.cell index
  /-- The retained winding-one state on the same selected cell. -/
  state : State.WindingOne.Basic.WindingOneState curve.polynomial
    (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox curve.polynomial)
  /-- This is the original bank's same promoted state, including its line-clearance payloads. -/
  state_eq : state = bank.ramifiedState index

constructive_injectivity BranchHole

namespace BranchHole

variable {bank : BranchGrid neighborhoods higher}

/-- The retained original ramified state has precisely the removed cell's box. -/
theorem box_eq (hole : BranchHole bank) : hole.state.box = hole.cell.box := by
  rw [hole.state_eq, hole.cell_eq]
  rfl

/-- The original promoted state's boundary clearance on the exact same retained hole cell. -/
@[expose] def clearance (hole : BranchHole bank) :
    Clearance.Box.Boundary.Basic.BoundaryClearance curve.polynomial hole.cell.box :=
  hole.state.clearance.castBox hole.box_eq

/-- The hole-cell boundary certificate retains its original promoted state's exact cached bound. -/
theorem clearance_bound (hole : BranchHole bank) : hole.clearance.bound = hole.state.clearance.bound :=
  hole.state.clearance.castBox_bound hole.box_eq

/-- The retained removed cell still refines the same original branch inverse source. -/
theorem refines_source (hole : BranchHole bank) :
    hole.cell.box.Refines (neighborhoods.source higher hole.index).box := by
  rw [hole.cell_eq]
  exact bank.cell_refines_source hole.index

end BranchHole

/-- The common ordered partition with the same original bank's ordinary-face and branch-hole payloads. -/
abbrev FaceSplit (bank : BranchGrid neighborhoods higher) :=
  Geometry.Grid.Punctures.Split (RegularFace.cell (bank := bank)) (BranchHole.cell (bank := bank))

namespace FaceSplit

variable {bank : BranchGrid neighborhoods higher}

/-- Split the actual prepared face spine while preserving its same analytic margins and original branch states. -/
@[expose] def ofFaces : (faces : List (Face bank)) → FaceSplit bank (faces.map Face.cell)
  | [] => .nil
  | face :: faces =>
      match face.model with
      | .ordinary unassigned zero clearance =>
          .regular (⟨face.cell, face.member, unassigned, zero, clearance⟩ : RegularFace bank) (ofFaces faces)
      | .ramified index same state stateEq =>
          .hole (⟨index, face.cell, face.member, same, state, stateEq⟩ : BranchHole bank) (ofFaces faces)

end FaceSplit

set_option genInjectivity false in
/-- The exact original cell partition with materialized ordinary-face and branch-hole caches.

Both ordered lists are bound to the same indexed spine over the complete
original grid-cell list. Their existing analytic data are retained directly;
downstream constructions need no new root isolation or clearance calculation.
-/
structure PuncturedFaces (bank : BranchGrid neighborhoods higher) where
  /-- The shared indexed partition over the complete original grid-cell list. -/
  split : FaceSplit bank bank.grid.cells
  /-- The materialized ordinary-face cache in its original cell order. -/
  regulars : List (RegularFace bank)
  /-- The ordinary-face cache is the exact readback of the retained partition. -/
  regulars_eq : regulars = split.regulars
  /-- The materialized branch-hole cache in its original cell order. -/
  holes : List (BranchHole bank)
  /-- The branch-hole cache is the exact readback of the retained partition. -/
  holes_eq : holes = split.holes

constructive_injectivity PuncturedFaces

namespace PuncturedFaces

variable {bank : BranchGrid neighborhoods higher}

/-- Cache a complete prepared face partition without rebuilding any of its retained analytic data. -/
@[expose] def ofFaces (bank : BranchGrid neighborhoods higher) (faces : List (Face bank))
    (same : faces.map Face.cell = bank.grid.cells) : PuncturedFaces bank :=
  let split := same ▸ FaceSplit.ofFaces faces
  ⟨split, split.regulars, rfl, split.holes, rfl⟩

/-- Prepare and split every original grid cell, retaining both actual analytic caches once. -/
def ofBank (bank : BranchGrid neighborhoods higher) : PuncturedFaces bank :=
  ofFaces bank bank.faces bank.faces_cells

/-- The retained ordinary and removed face counts account for every original grid-cell occurrence. -/
theorem length_eq (faces : PuncturedFaces bank) :
    faces.regulars.length + faces.holes.length = bank.grid.cells.length := by
  rw [faces.regulars_eq, faces.holes_eq]
  exact faces.split.length_eq

/-- Every original branch occurrence is retained by a branch hole in the materialized cache. -/
theorem hole_complete (faces : PuncturedFaces bank) (index : Fin curve.polynomial.natDegree) :
    ∃ hole ∈ faces.holes, hole.index = index := by
  rcases faces.split.covers (bank.cell_mem index) with ⟨ordinary, _, same⟩ | ⟨hole, member, same⟩
  · exact (ordinary.unassigned index same).elim
  · have selected := RootIsolation.Grid.Branch.Preparation.FaceKind.branchIndex_eq_of_cell_eq bank.placement
      (.branch hole.index hole.cell_eq) index same
    have equal : hole.index = index := Option.some.inj selected
    refine ⟨hole, ?_, equal⟩
    rw [faces.holes_eq]
    exact member

/-- The original complete hole cache is nonempty when the displayed polynomial degree exceeds one. -/
theorem holes_positive (faces : PuncturedFaces bank) : 0 < faces.holes.length := by
  have positive : 0 < curve.polynomial.natDegree := Nat.lt_trans (by decide : 0 < 1) higher
  obtain ⟨hole, member, _⟩ := faces.hole_complete ⟨0, positive⟩
  exact List.length_pos_of_mem member

/-- Original ordinary-face occurrences retain pairwise disjoint interiors in the materialized cache. -/
theorem regulars_pairwise (faces : PuncturedFaces bank) :
    faces.regulars.Pairwise (fun first second => first.cell.box.InteriorSeparated second.cell.box) := by
  rw [faces.regulars_eq]
  exact faces.split.regulars_related _ (Geometry.Grid.ClearGridCoverage.cells_pairwise bank.grid)

/-- Every retained ordinary face and branch hole have interior-separated original cell boxes. -/
theorem regular_hole_separated (faces : PuncturedFaces bank) (regular : RegularFace bank)
    (regularMember : regular ∈ faces.regulars) (hole : BranchHole bank) (holeMember : hole ∈ faces.holes) :
    regular.cell.box.InteriorSeparated hole.cell.box :=
  faces.split.regular_hole_related (fun first last => first.box.InteriorSeparated last.box)
    (fun _ _ separated => Box.interiorSeparated_symm separated)
    (Geometry.Grid.ClearGridCoverage.cells_pairwise bank.grid)
    regular (faces.regulars_eq ▸ regularMember) hole (faces.holes_eq ▸ holeMember)

/-- Original removed-face occurrences retain pairwise disjoint interiors in the materialized cache. -/
theorem holes_separated (faces : PuncturedFaces bank) :
    faces.holes.Pairwise (fun first second => first.cell.box.InteriorSeparated second.cell.box) := by
  rw [faces.holes_eq]
  exact faces.split.holes_related _ (Geometry.Grid.ClearGridCoverage.cells_pairwise bank.grid)

/-- Distinct original removed-face occurrences retain distinct original branch labels. -/
theorem holes_pairwise (faces : PuncturedFaces bank) :
    faces.holes.Pairwise (fun first second => first.index ≠ second.index) := by
  refine List.Pairwise.imp ?_ faces.holes_separated
  intro first second separated same
  have equal := first.cell_eq.trans ((congrArg bank.cell same).trans second.cell_eq.symm)
  rw [equal] at separated
  rcases separated with before | after | below | above
  · exact (not_lt_of_ge before) second.cell.box_proper.1
  · exact (not_lt_of_ge after) second.cell.box_proper.1
  · exact (not_lt_of_ge below) second.cell.box_proper.2
  · exact (not_lt_of_ge above) second.cell.box_proper.2

end PuncturedFaces

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
