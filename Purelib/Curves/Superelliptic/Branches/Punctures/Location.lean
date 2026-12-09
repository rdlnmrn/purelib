module

public import Purelib.Curves.Superelliptic.Branches.Punctures
public import Purelib.Polynomial.Geometry.Grid.Punctures.Location
public import Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell
public import Purelib.Data.List.GetD
import Purelib.Data.List.Pairwise
meta import Purelib.Elab.ConstructiveInjectivity

/-! Lookup reads the original materialized regular and branch-hole caches.
The common partition scan retains the same complete grid cell and returns
its actual bounded occurrence without rebuilding analytic preparation.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

set_option genInjectivity false in
/-- The original bounded regular-face or branch-hole occurrence of a retained grid cell.

Both alternatives retain exact indexed cell readback in the same original
materialized cache. The complete punctured-face preparation remains the
nominal parent of the returned occurrence.
-/
inductive Location (faces : PuncturedFaces bank)
    (cell : ClearGrid.Cell curve.polynomial bank.ambient) where
  /-- The original bounded regular-face occurrence and exact retained cell. -/
  | regular (position : Fin faces.regulars.length)
      (equal : (faces.regulars[position.val]'position.isLt).cell = cell)
  /-- The original bounded branch-hole occurrence and exact retained cell. -/
  | hole (position : Fin faces.holes.length)
      (equal : (faces.holes[position.val]'position.isLt).cell = cell)

constructive_injectivity Location

/-- Locate an original grid cell in its same materialized analytic partition without reconstructing either cache. -/
@[expose] def locate (faces : PuncturedFaces bank)
    (cell : ClearGrid.Cell curve.polynomial bank.ambient)
    (member : cell ∈ bank.grid.cells) : faces.Location cell :=
  match Punctures.Split.locate cell faces.split member
    (fun other included => ClearGrid.Cell.decideEq other cell included member) with
  | .regular position equal =>
      .regular (Fin.cast (congrArg List.length faces.regulars_eq.symm) position)
        ((congrArg RegularFace.cell (Data.List.at_cast faces.regulars_eq.symm position)).trans equal)
  | .hole position equal =>
      .hole (Fin.cast (congrArg List.length faces.holes_eq.symm) position)
        ((congrArg BranchHole.cell (Data.List.at_cast faces.holes_eq.symm position)).trans equal)

/-- Equal original regular cells recover the same bounded occurrence in the retained pairwise-separated list. -/
theorem position_eq_of_cell (faces : PuncturedFaces bank) (first last : Fin faces.regulars.length)
    (same : (faces.regulars[first.val]'first.isLt).cell = (faces.regulars[last.val]'last.isLt).cell) :
    first = last := by
  have different (face : RegularFace bank) : ¬ face.cell.box.InteriorSeparated face.cell.box := by
    intro separated
    rcases separated with before | after | below | above
    · exact (not_lt_of_ge before) face.cell.box_proper.1
    · exact (not_lt_of_ge after) face.cell.box_proper.1
    · exact (not_lt_of_ge below) face.cell.box_proper.2
    · exact (not_lt_of_ge above) face.cell.box_proper.2
  rcases Nat.lt_trichotomy first.val last.val with before | equal | after
  · have separated := List.Pairwise.pairwise_getElem faces.regulars_pairwise _ _ first.isLt last.isLt before
    rewrite [same] at separated
    exact (different _ separated).elim
  · exact Fin.ext equal
  · have separated := List.Pairwise.pairwise_getElem faces.regulars_pairwise _ _ last.isLt first.isLt after
    rewrite [same] at separated
    exact (different _ separated).elim

namespace Location

/-- A retained location is the displayed original regular-face position, including its same source-cell readback. -/
@[expose] def AtRegular {faces : PuncturedFaces bank}
    {cell : ClearGrid.Cell curve.polynomial bank.ambient}
    (location : faces.Location cell) (position : Fin faces.regulars.length) : Prop :=
  match location with
  | .regular found _ => found = position
  | .hole _ _ => False

/-- A location of an original regular cell retains its exact regular-list position and cannot be a branch hole. -/
theorem regular_position {faces : PuncturedFaces bank} (position : Fin faces.regulars.length)
    (location : faces.Location (faces.regulars[position.val]'position.isLt).cell) :
    location.AtRegular position := by
  cases location with
  | regular found equal => exact faces.position_eq_of_cell found position equal
  | hole found equal =>
      exact (faces.regulars[position.val]'position.isLt).unassigned (faces.holes[found.val]'found.isLt).index
        (equal.symm.trans (faces.holes[found.val]'found.isLt).cell_eq)

end Location

/-- Looking up an original regular cell returns the same bounded regular-face occurrence. -/
theorem locate_regular (faces : PuncturedFaces bank) (position : Fin faces.regulars.length) :
    (faces.locate (faces.regulars[position.val]'position.isLt).cell
      (faces.regulars[position.val]'position.isLt).member).AtRegular position := Location.regular_position position _

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces
