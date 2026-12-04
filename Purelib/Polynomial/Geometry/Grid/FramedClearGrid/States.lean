module

public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid
public import Purelib.Polynomial.Geometry.Grid.FromStates

/-! # Additional retained state axes of a framed extension -/

public section

namespace Purelib.Polynomial.Geometry.Grid.FramedClearGrid.FramedExtension

open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Geometry.Grid

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}
  {original : ClearGrid polynomial ambient} {states : List (FromStates.BranchState polynomial ambient)}

/-- Include additional original state axes in the same framed extension.

The existing frame, original coordinates and retained state coordinates
are transported by clear-grid inclusion. An empty list returns the given
extension directly.
-/
@[expose] def addStateAxes (extension : FramedExtension original states) :
    List (FromStates.BranchState polynomial ambient) → FramedExtension original states
  | [] => extension
  | first :: later =>
    let additional := first :: later
    let vertical := additional.flatMap FromStates.verticalSides
    let horizontal := additional.flatMap FromStates.horizontalSides
    let grid := Extension.extend extension.grid vertical horizontal
    let included := Extension.extend_inclusion extension.grid vertical horizontal
    ⟨grid, extension.originalIncluded.trans included, extension.statesIncluded.trans included,
      ⟨included.vertical _ extension.frame.xLower, included.vertical _ extension.frame.xUpper,
        included.horizontal _ extension.frame.yLower, included.horizontal _ extension.frame.yUpper⟩⟩

/-- The exact additional states supply their side coordinates to the actual enlarged grid. -/
theorem addedStateAxes_included (extension : FramedExtension original states)
    (additional : List (FromStates.BranchState polynomial ambient)) :
    Extension.CoordinateInclusion (FromStates.ofStates additional) (extension.addStateAxes additional).grid := by
  cases additional with
  | nil =>
    constructor
    · intro coordinate member
      have empty := (ClearGrid.build_vertical_coordinates _ _ coordinate).mp member
      exact (List.not_mem_nil empty).elim
    · intro coordinate member
      have empty := (ClearGrid.build_horizontal_coordinates _ _ coordinate).mp member
      exact (List.not_mem_nil empty).elim
  | cons first later =>
    constructor
    · intro coordinate member
      exact Extension.extend_vertical _ _ _ ((ClearGrid.build_vertical_coordinates _ _ coordinate).mp member)
    · intro coordinate member
      exact Extension.extend_horizontal _ _ _ ((ClearGrid.build_horizontal_coordinates _ _ coordinate).mp member)

end Purelib.Polynomial.Geometry.Grid.FramedClearGrid.FramedExtension

end
