module
public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.Frame
import Purelib.Polynomial.Clearance.Box.Dominance.Leading
import Purelib.Polynomial.Clearance.Box.Line.Restriction
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Data.List.Map
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Geometry.ClearPath
public import Purelib.Polynomial.Geometry.Grid.FromStates

import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Polynomial.Geometry.Grid.Extension
public import Purelib.Polynomial.Geometry.Grid.Axis.Full
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Clearance.Box.Line.Basic

open Purelib.Polynomial.Dense.Gaussian.Path.Box

open Purelib.Polynomial.Clearance.Box.Boundary.Basic (BoundaryClearance)
open Purelib.Polynomial.Geometry.Grid.CellBoundary (EdgeValues)
open Purelib.Polynomial.Geometry.Grid.ClearGrid (HorizontalLine VerticalLine)
open Purelib.Polynomial.Geometry.Grid.Extension (CoordinateInclusion)

/-!
# A certified ambient frame around an extended clear grid

Reuse one boundary-clearance calculation for the four exterior lines.  Add
those lines and the sides of retained smaller branch states to the old grid.
The resulting cache preserves every old coordinate and supplies an actual
subdivided exterior walk, not four replacement chords.
-/

namespace Purelib.Polynomial.Geometry.Grid.FramedClearGrid

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib

public section

open Purelib.Data.Gaussian.Components.Basic (point)

open Purelib.Polynomial.Geometry.Grid.FromStates
  (BranchState verticalSides horizontalSides)

open _root_.Purelib.Polynomial.Geometry.Grid.ClearGrid
  (build_vertical_coordinates build_horizontal_coordinates)

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}

/-- Extend the grid by its ambient boundary and the retained state coordinates.

The new clear lines reuse the given frame clearances and existing state certificates. -/
@[expose] def withFrame (grid : ClearGrid polynomial ambient) (clearance :
  BoundaryClearance polynomial ambient)
    (states : List (BranchState polynomial ambient)) : ClearGrid polynomial
      ambient :=
  Extension.extend grid (frameVertical clearance ++ states.flatMap
    verticalSides)
    (frameHorizontal clearance ++ states.flatMap horizontalSides)

/-- Every coordinate of the original grid occurs in its framed extension. -/
theorem withFrame_inclusion (grid : ClearGrid polynomial ambient) (clearance :
  BoundaryClearance polynomial ambient)
    (states : List (BranchState polynomial ambient)) :
      CoordinateInclusion grid (withFrame grid clearance
      states) :=
  Extension.extend_inclusion grid _ _

/-- The framed extension contains every retained state coordinate. -/
theorem withFrame_states (grid : ClearGrid polynomial ambient) (clearance :
  BoundaryClearance polynomial ambient)
    (states : List (BranchState polynomial ambient)) :
      CoordinateInclusion (FromStates.ofStates states)
      (withFrame grid clearance states) where
  vertical := by
    intro coordinate member
    apply Extension.extend_vertical grid
    rw [List.Map.map_append]
    exact List.mem_append_right _ ((build_vertical_coordinates _ _ _).1 member)
  horizontal := by
    intro coordinate member
    apply Extension.extend_horizontal grid
    rw [List.Map.map_append]
    exact List.mem_append_right _ ((build_horizontal_coordinates _ _ _).1 member)

/-- The framed extension contains all four ambient boundary coordinates. -/
theorem withFrame_frame (grid : ClearGrid polynomial ambient) (clearance :
  BoundaryClearance polynomial ambient)
    (states : List (BranchState polynomial ambient)) :
      AmbientFrame (withFrame grid clearance
      states) where
  xLower := by
    apply Extension.extend_vertical grid
    rw [List.Map.map_append]
    exact List.mem_append_left _ List.mem_cons_self
  xUpper := by
    apply Extension.extend_vertical grid
    rw [List.Map.map_append]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  yLower := by
    apply Extension.extend_horizontal grid
    rw [List.Map.map_append]
    exact List.mem_append_left _ List.mem_cons_self
  yUpper := by
    apply Extension.extend_horizontal grid
    rw [List.Map.map_append]
    exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Retain one enlarged grid and its exact semantic coverage.  Generated
axes may use different ordering witnesses or clearance margins. -/
structure FramedExtension (original : ClearGrid polynomial ambient) {stateAmbient : Box} (states : List
  (BranchState polynomial stateAmbient)) where
  /-- The extended clear grid on the original ambient box. -/ grid : ClearGrid polynomial ambient
  /-- Every original grid coordinate remains in the extension. -/ originalIncluded :
    CoordinateInclusion original grid
  /-- Every retained state coordinate belongs to the extended grid. -/ statesIncluded :
    CoordinateInclusion (FromStates.ofStates states) grid
  /-- The extended grid contains all ambient boundary coordinates. -/ frame :
    AmbientFrame grid

constructive_injectivity FramedExtension

namespace FramedExtension

/-- Build a framed extension together with its coordinate inclusions.

All certificates refer to the same computed grid, including the original grid, retained states and ambient boundary. -/
@[expose] def build (original : ClearGrid polynomial ambient)
    (clearance : BoundaryClearance polynomial ambient) (states : List
      (BranchState polynomial ambient)) :
    FramedExtension original states :=
  ⟨withFrame original clearance states, withFrame_inclusion original clearance
    states,
    withFrame_states original clearance states,
      withFrame_frame original clearance states⟩

section RootSquare

open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Polynomial.Clearance.Box.Dominance

/-- Retain one original vertical state-side payload with its genuine target-ambient clearance. -/
private def rootVertical
    {polynomial : ClearPath.GaussianPolynomial} (degreePositive : 0 < polynomial.natDegree)
    (ambient : Box) (included : (RootRadius.Box.largeSquareBox polynomial).Refines ambient)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (bound_eq : bound = Leading.exteriorClearanceBound polynomial ambient)
    (line : VerticalLine polynomial (RootRadius.Box.largeSquareBox polynomial)) :
    VerticalLine polynomial ambient where
  coordinate := line.coordinate
  inside := ⟨included.1.trans line.inside.1, line.inside.2.trans included.2.1⟩
  clearance := line.clearance.enclose degreePositive ambient (Box.refines_refl _) included line.inside
    bound positive bound_eq

/-- Retain one original horizontal state-side payload with its genuine target-ambient clearance. -/
private def rootHorizontal
    {polynomial : ClearPath.GaussianPolynomial} (degreePositive : 0 < polynomial.natDegree)
    (ambient : Box) (included : (RootRadius.Box.largeSquareBox polynomial).Refines ambient)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (bound_eq : bound = Leading.exteriorClearanceBound polynomial ambient)
    (line : HorizontalLine polynomial (RootRadius.Box.largeSquareBox polynomial)) :
    HorizontalLine polynomial ambient where
  coordinate := line.coordinate
  inside := ⟨included.2.2.1.trans line.inside.1, line.inside.2.trans included.2.2.2⟩
  clearance := line.clearance.enclose degreePositive ambient (Box.refines_refl _) included line.inside
    bound positive bound_eq

/-- Add the genuine old-root state sides and actual ambient frame to the SAME supplied grid.

One exterior allowance precedes both state-side maps. Their actual extended
line payloads and the four supplied boundary lines are concatenated with
the original grid before one original ordered build. The state owners keep
their isolation ambient; no temporary aggregate state grid is built.
-/
def ofRootStates (polynomial : ClearPath.GaussianPolynomial)
    (degreePositive : 0 < polynomial.natDegree) (ambient : Box)
    (original : ClearGrid polynomial ambient)
    (included : (RootRadius.Box.largeSquareBox polynomial).Refines ambient)
    (clearance : BoundaryClearance polynomial ambient)
    (states : List (BranchState polynomial (RootRadius.Box.largeSquareBox polynomial))) :
    FramedExtension original states := by
  let bound := Leading.exteriorClearanceBound polynomial ambient
  have positive := Leading.exteriorClearanceBound_positive degreePositive ambient
  let vertical := (states.flatMap verticalSides).map (rootVertical degreePositive ambient included bound positive rfl)
  let horizontal := (states.flatMap horizontalSides).map
    (rootHorizontal degreePositive ambient included bound positive rfl)
  let addedVertical := frameVertical clearance ++ vertical
  let addedHorizontal := frameHorizontal clearance ++ horizontal
  let grid := Extension.extend original addedVertical addedHorizontal
  refine ⟨grid, Extension.extend_inclusion original addedVertical addedHorizontal, ?_, ?_⟩
  · constructor
    · intro coordinate member
      have oldMember := (build_vertical_coordinates _ _ coordinate).1 member
      rcases List.Map.mem_map.mp oldMember with ⟨line, member, reading⟩
      apply Extension.extend_vertical original
      rw [List.Map.map_append]
      apply List.mem_append_right
      exact List.Map.mem_map.mpr
        ⟨rootVertical degreePositive ambient included bound positive rfl line,
          List.Map.mem_map.mpr ⟨line, member, rfl⟩, reading⟩
    · intro coordinate member
      have oldMember := (build_horizontal_coordinates _ _ coordinate).1 member
      rcases List.Map.mem_map.mp oldMember with ⟨line, member, reading⟩
      apply Extension.extend_horizontal original
      rw [List.Map.map_append]
      apply List.mem_append_right
      exact List.Map.mem_map.mpr
        ⟨rootHorizontal degreePositive ambient included bound positive rfl line,
          List.Map.mem_map.mpr ⟨line, member, rfl⟩, reading⟩
  · constructor
    · apply Extension.extend_vertical original
      rw [List.Map.map_append]
      exact List.mem_append_left _ List.mem_cons_self
    · apply Extension.extend_vertical original
      rw [List.Map.map_append]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · apply Extension.extend_horizontal original
      rw [List.Map.map_append]
      exact List.mem_append_left _ List.mem_cons_self
    · apply Extension.extend_horizontal original
      rw [List.Map.map_append]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

end RootSquare

end FramedExtension


end

end Purelib.Polynomial.Geometry.Grid.FramedClearGrid
