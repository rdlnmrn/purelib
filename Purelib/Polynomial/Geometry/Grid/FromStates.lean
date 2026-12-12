module
public import Purelib.Polynomial.Geometry.Grid.Vertices
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.State.WindingOne.Basic

public import Purelib.Curves.Hyperelliptic.Branches.BranchCutLifts
import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Polynomial.Geometry.Grid.ClearGridCoverage
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample

/-!
# The common clear-line grid of the actual branch tours

The grid retains all four ambient line certificates of every selected branch
box.  Thus every original connector and branch-boundary corner lies on one
shared finite coordinate grid, and every branch box is covered. The original
state owners and ambient line certificates are retained in that common grid.
-/

namespace Purelib.Polynomial.Geometry.Grid.FromStates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Data.List

open Purelib.Polynomial.Geometry.Grid.ClearGrid (VerticalLine HorizontalLine)

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}

/-- The original winding-one root-isolation state, indexed by its polynomial and
ambient box. -/
public abbrev BranchState (polynomial : ClearPath.GaussianPolynomial) (ambient : Box) :=
  Roots.State.WindingOne.Basic.WindingOneState polynomial ambient

/-- Retain the left and right ambient line-clearance payloads of a branch state's
box.

Both retained vertical side certificates come from the original state. The
ambient endpoint bounds keep those same clearance payloads on the original
polynomial and box. -/
@[expose] public def verticalSides (state : BranchState polynomial ambient) : List
  (VerticalLine polynomial ambient) :=
  [⟨state.box.xLower, ⟨state.refinesAmbient.1, state.box.x_valid.trans state.refinesAmbient.2.1⟩,
      state.ambientLeftClearance⟩,
    ⟨state.box.xUpper, ⟨state.refinesAmbient.1.trans state.box.x_valid, state.refinesAmbient.2.1⟩,
      state.ambientRightClearance⟩]

/-- Retain the bottom and top ambient line-clearance payloads of a branch state's
box.

Both retained horizontal side certificates come from the original state. The
ambient endpoint bounds keep those same clearance payloads on the original
polynomial and box. -/
@[expose] public def horizontalSides (state : BranchState polynomial ambient) : List
  (HorizontalLine polynomial ambient) :=
  [⟨state.box.yLower, ⟨state.refinesAmbient.2.2.1, state.box.y_valid.trans state.refinesAmbient.2.2.2⟩,
      state.ambientBottomClearance⟩,
    ⟨state.box.yUpper, ⟨state.refinesAmbient.2.2.1.trans state.box.y_valid, state.refinesAmbient.2.2.2⟩,
      state.ambientTopClearance⟩]

section Grid

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}

/-- All box-side lines are sorted together; no fresh polynomial-clearance search is
needed to create grid edges or face boundaries.

The displayed states supply the original four side-line payloads. Sorting those
retained payloads once gives the shared coordinate grid. -/
@[expose] public def ofStates (states : List (BranchState polynomial ambient)) :
  ClearGrid polynomial ambient :=
  ClearGrid.build (states.flatMap verticalSides) (states.flatMap
    horizontalSides)

/-- Both horizontal endpoint coordinates of every retained state box occur in the
common vertical-line bank.

Both retained side occurrences come from the selected state in the original
list. The grid build preserves their two endpoint coordinates. -/
public theorem ofStates_x_bounds (states : List (BranchState polynomial ambient))
    {state : BranchState polynomial ambient} (member : state ∈ states) :
    state.box.xLower ∈ (ofStates states).vertical.map
      VerticalLine.coordinate ∧
      state.box.xUpper ∈ (ofStates states).vertical.map VerticalLine.coordinate := by
  constructor
  · apply (ClearGrid.build_vertical_coordinates _ _ _).2
    exact Map.mem_map.mpr ⟨(verticalSides state)[0]'(by change 0 < 2; decide),
      Flatten.mem_flatMap.mpr ⟨state, member, List.mem_cons_self⟩, rfl⟩
  · apply (ClearGrid.build_vertical_coordinates _ _ _).2
    exact Map.mem_map.mpr ⟨(verticalSides state)[1]'(by change 1 < 2; decide),
      Flatten.mem_flatMap.mpr ⟨state, member, List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl⟩

/-- Both vertical endpoint coordinates of every retained state box occur in the
common horizontal-line bank.

Both retained side occurrences come from the selected state in the original
list. The grid build preserves their two endpoint coordinates. -/
public theorem ofStates_y_bounds (states : List (BranchState polynomial ambient))
    {state : BranchState polynomial ambient} (member : state ∈ states) :
    state.box.yLower ∈ (ofStates states).horizontal.map
      HorizontalLine.coordinate ∧
      state.box.yUpper ∈ (ofStates states).horizontal.map HorizontalLine.coordinate := by
  constructor
  · apply (ClearGrid.build_horizontal_coordinates _ _ _).2
    exact Map.mem_map.mpr ⟨(horizontalSides state)[0]'(by change 0 < 2; decide),
      Flatten.mem_flatMap.mpr ⟨state, member, List.mem_cons_self⟩, rfl⟩
  · apply (ClearGrid.build_horizontal_coordinates _ _ _).2
    exact Map.mem_map.mpr ⟨(horizontalSides state)[1]'(by change 1 < 2; decide),
      Flatten.mem_flatMap.mpr ⟨state, member, List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl⟩

/-- Locate a rational point of any retained branch box in the common grid. This
scans the axes only; it does not allocate the entire grid-cell list.

The original state has a proper box containing the supplied point. Its retained
endpoint occurrences give the two spans used by the existing axis locator. -/
@[expose] public def locateInState (states : List (BranchState polynomial ambient))
    (state : BranchState polynomial ambient) (member : state ∈ states) (point :
      Gaussian.Basic.Canonical)
    (inside : state.box.Contains point) : ClearGridCoverage.Located
      (ofStates states) point :=
  let horizontal := ofStates_x_bounds states member
  let vertical := ofStates_y_bounds states member
  ClearGridCoverage.locate (ofStates states) point
    (ClearGridCoverage.spanned_of_keys _ _ horizontal.1 horizontal.2 state.proper.1 ⟨inside.1, inside.2.1⟩)
    (ClearGridCoverage.spanned_of_keys _ _ vertical.1 vertical.2 state.proper.2 inside.2.2)

/-- The anchor of each retained branch state is a vertex of the common grid.

The anchor uses the original state box lower coordinates. Their two retained
side occurrences certify that same grid vertex. -/
public theorem ofStates_anchor (states : List (BranchState polynomial ambient))
    {state : BranchState polynomial ambient} (member : state ∈ states) :
    ContainsVertex (ofStates states) state.box.anchor :=
  ⟨(ofStates_x_bounds states member).1, (ofStates_y_bounds
    states member).1⟩

/-- Every actual branch-boundary corner belongs to the common grid, even though its
original clearance certificates use the smaller owner box.

The four original branch-box corners use its retained lower and upper endpoint
occurrences. Their common-grid memberships keep the original boundary path
owner. -/
public theorem ofStates_boundary (states : List (BranchState polynomial ambient))
    {state : BranchState polynomial ambient} (member : state ∈ states) :
    ContainsPathVertices (ofStates states)
      (Curves.Hyperelliptic.Branches.BranchCutLifts.ownerBoundaryPath state) :=
  let horizontal := ofStates_x_bounds states member
  let vertical := ofStates_y_bounds states member
  ⟨⟨horizontal.1, vertical.1⟩, ⟨horizontal.2, vertical.1⟩,
    ⟨horizontal.2, vertical.2⟩, ⟨horizontal.1, vertical.2⟩, horizontal.1, vertical.1⟩

end Grid

end Purelib.Polynomial.Geometry.Grid.FromStates
