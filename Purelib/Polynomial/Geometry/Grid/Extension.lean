module
import Purelib.Polynomial.Clearance.Box.Dominance.Leading
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Clearance.Box.Line.Restriction
import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.Vertices
public import Purelib.Polynomial.Geometry.Grid.Extension.NonrootConnector

import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Polynomial.Geometry.Grid.Walks
public import Purelib.Polynomial.Geometry.ClearPath.Winding
import Purelib.Polynomial.Geometry.Grid.Winding


/-!
# Coordinate-preserving extensions of a retained clear grid

Adding certified lines may subdivide old edges, but preserves every old
vertex and path.  The inclusion is semantic: an enlarged generated grid need
not equal the output of one particular sort or frame constructor.
-/

namespace Purelib.Polynomial.Geometry.Grid.Extension

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial

public section

open _root_.Purelib.Polynomial.Geometry.Grid renaming ClearGrid -> Grid
open _root_.Purelib.Polynomial.Geometry.Grid.ClearGrid (VerticalLine HorizontalLine)
open _root_.Purelib.Polynomial.Geometry.Grid.ClearGrid
  (build build_vertical_coordinates build_horizontal_coordinates)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}

/-- Coordinate inclusion between two original clear grids for the same polynomial.

Every coordinate of the first grid occurs in the second. The ambient boxes,
line certificates and sorted representations may differ; the inclusion
identifies the same actual coordinates without replacing either grid.
-/
structure CoordinateInclusion {firstAmbient secondAmbient : Box}
    (first : ClearGrid polynomial firstAmbient) (second : ClearGrid polynomial secondAmbient) : Prop where
  /-- Every original vertical-line coordinate occurs in the second grid. -/ vertical : ∀ coordinate, coordinate ∈
    first.vertical.map Geometry.Grid.ClearGrid.VerticalLine.coordinate →
    coordinate ∈ second.vertical.map Geometry.Grid.ClearGrid.VerticalLine.coordinate
  /-- Every original horizontal-line coordinate occurs in the second grid. -/ horizontal : ∀ coordinate, coordinate ∈
    first.horizontal.map Geometry.Grid.ClearGrid.HorizontalLine.coordinate →
    coordinate ∈ second.horizontal.map Geometry.Grid.ClearGrid.HorizontalLine.coordinate

namespace CoordinateInclusion

variable {firstAmbient middleAmbient lastAmbient : Box}
  {first : ClearGrid polynomial firstAmbient} {second : ClearGrid polynomial middleAmbient}
  {third : ClearGrid polynomial lastAmbient}

/-- A grid includes all of its own coordinates. -/
theorem refl (grid : ClearGrid polynomial ambient) : CoordinateInclusion grid
  grid :=
  ⟨fun _ member => member, fun _ member => member⟩

/-- Compose coordinate inclusions through an intermediate grid. -/
theorem trans (left : CoordinateInclusion first second) (right :
  CoordinateInclusion second third) :
    CoordinateInclusion first third :=
  ⟨fun coordinate member => right.vertical coordinate (left.vertical coordinate member),
    fun coordinate member => right.horizontal coordinate (left.horizontal coordinate member)⟩

/-- Coordinate inclusion preserves membership of a displayed grid vertex. -/
theorem vertex (included : CoordinateInclusion first second) {point : Gaussian.Basic.Canonical}
    (member : FromStates.ContainsVertex first point) : FromStates.ContainsVertex
      second point :=
  ⟨included.vertical _ member.1, included.horizontal _ member.2⟩

section
open Purelib.Polynomial.Geometry.Grid.Extension.CoordinateInclusion
/-- Coordinate inclusion preserves every vertex of a retained clear path. -/
theorem path (included : CoordinateInclusion first second) {pathAmbient : Box} :
    ∀ {start finish : Gaussian.Basic.Canonical} (path : ClearPath polynomial pathAmbient start
      finish),
      FromStates.ContainsPathVertices first path → FromStates.ContainsPathVertices
        second path
  | _, _, .nil _, member => included.vertex member
  | _, _, .cons _ tail, member => ⟨included.vertex member.1, included.path tail member.2⟩

end

/-- Re-split the actual old walk at the new lines.  Its original endpoints
and exact winding are preserved; equality of period integrals is separate. -/
@[expose] def resplit (included : CoordinateInclusion first second) {start finish :
  Gaussian.Basic.Canonical}
    (walk : Geometry.Grid.Walks.Walk first start finish) (finishMember : FromStates.ContainsVertex
      first finish) : Geometry.Grid.Walks.Walk second start finish :=
  Geometry.Grid.Walks.splitPath second walk.path (included.path walk.path (walk.vertices finishMember))

/-- Resplitting a retained walk in the larger grid preserves its exact raw winding. -/
theorem resplit_winding (included : CoordinateInclusion first second) {start finish :
  Gaussian.Basic.Canonical}
    (walk : Geometry.Grid.Walks.Walk first start finish) (finishMember : FromStates.ContainsVertex
      first finish) :
    Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearPath.rawWinding (included.resplit walk finishMember).path =
      Curves.Hyperelliptic.Paths.PreparedPathWinding.ClearPath.rawWinding walk.path :=
  Geometry.Grid.Winding.splitPath_winding second walk.path _

end CoordinateInclusion

/-- Extend a clear grid with two displayed lists of certified lines.

Rebuild the ordered grid from the old and new lines while retaining the same polynomial and ambient box. -/
@[expose] def extend (grid : ClearGrid polynomial ambient) (vertical : List
  (Geometry.Grid.ClearGrid.VerticalLine polynomial ambient))
    (horizontal : List (Geometry.Grid.ClearGrid.HorizontalLine polynomial ambient)) : ClearGrid
      polynomial ambient :=
  ClearGrid.build (grid.vertical ++ vertical) (grid.horizontal ++ horizontal)

/-- Extending a grid preserves every original coordinate. -/
theorem extend_inclusion (grid : ClearGrid polynomial ambient) (vertical : List
  (Geometry.Grid.ClearGrid.VerticalLine polynomial ambient))
    (horizontal : List (Geometry.Grid.ClearGrid.HorizontalLine polynomial ambient)) :
      CoordinateInclusion grid (extend grid vertical horizontal) where
  vertical := by
    intro coordinate member
    apply (ClearGrid.build_vertical_coordinates _ _ _).2
    rw [List.Map.map_append]
    exact List.mem_append_left _ member
  horizontal := by
    intro coordinate member
    apply (ClearGrid.build_horizontal_coordinates _ _ _).2
    rw [List.Map.map_append]
    exact List.mem_append_left _ member

/-- Every supplied additional vertical coordinate occurs in the extended grid. -/
theorem extend_vertical (grid : ClearGrid polynomial ambient) (vertical : List
  (Geometry.Grid.ClearGrid.VerticalLine polynomial ambient))
    (horizontal : List (Geometry.Grid.ClearGrid.HorizontalLine polynomial ambient)) {coordinate : Fraction.Rational}
    (member : coordinate ∈ vertical.map Geometry.Grid.ClearGrid.VerticalLine.coordinate) :
    coordinate ∈ (extend grid vertical horizontal).vertical.map VerticalLine.coordinate := by
  apply (ClearGrid.build_vertical_coordinates _ _ _).2
  rw [List.Map.map_append]
  exact List.mem_append_right _ member

/-- Every supplied additional horizontal coordinate occurs in the extended grid. -/
theorem extend_horizontal (grid : ClearGrid polynomial ambient) (vertical : List
  (Geometry.Grid.ClearGrid.VerticalLine polynomial ambient))
    (horizontal : List (Geometry.Grid.ClearGrid.HorizontalLine polynomial ambient)) {coordinate : Fraction.Rational}
    (member : coordinate ∈ horizontal.map Geometry.Grid.ClearGrid.HorizontalLine.coordinate) :
    coordinate ∈ (extend grid vertical horizontal).horizontal.map HorizontalLine.coordinate :=
      by
  apply (ClearGrid.build_horizontal_coordinates _ _ _).2
  rw [List.Map.map_append]
  exact List.mem_append_right _ member

section Enclosure

open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Polynomial.Clearance.Box.Dominance

/-- Extend one original vertical grid line using the same supplied exterior allowance. -/
private def encloseVertical
    {polynomial : ClearPath.GaussianPolynomial} (degreePositive : 0 < polynomial.natDegree)
    (ambient : Box) (included : (RootRadius.Box.largeSquareBox polynomial).Refines ambient)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (bound_eq : bound = Leading.exteriorClearanceBound polynomial ambient)
    (line : VerticalLine polynomial (RootRadius.Box.largeSquareBox polynomial)) :
    VerticalLine polynomial ambient where
  coordinate := line.coordinate
  inside := ⟨included.1.trans line.inside.1, line.inside.2.trans included.2.1⟩
  clearance := line.clearance.enclose degreePositive ambient
    (Box.refines_refl (RootRadius.Box.largeSquareBox polynomial)) included line.inside bound positive bound_eq

/-- Extend one original horizontal grid line using the same supplied exterior allowance. -/
private def encloseHorizontal
    {polynomial : ClearPath.GaussianPolynomial} (degreePositive : 0 < polynomial.natDegree)
    (ambient : Box) (included : (RootRadius.Box.largeSquareBox polynomial).Refines ambient)
    (bound : Fraction.Rational) (positive : 0 < bound)
    (bound_eq : bound = Leading.exteriorClearanceBound polynomial ambient)
    (line : HorizontalLine polynomial (RootRadius.Box.largeSquareBox polynomial)) :
    HorizontalLine polynomial ambient where
  coordinate := line.coordinate
  inside := ⟨included.2.2.1.trans line.inside.1, line.inside.2.trans included.2.2.2⟩
  clearance := line.clearance.enclose degreePositive ambient
    (Box.refines_refl (RootRadius.Box.largeSquareBox polynomial)) included line.inside bound positive bound_eq

/-- Enclose the same original root-square clear grid in a supplied larger actual ambient.

One exterior quadrance allowance is computed before mapping either retained
line list. Each original coordinate is preserved and each original bound
is weakened by its minimum with that same allowance. The original grid
constructor sorts these supplied line payloads once.
-/
public def enclose (polynomial : ClearPath.GaussianPolynomial)
    (degreePositive : 0 < polynomial.natDegree)
    (grid : ClearGrid polynomial (RootRadius.Box.largeSquareBox polynomial))
    (ambient : Box) (included : (RootRadius.Box.largeSquareBox polynomial).Refines ambient) :
    { larger : ClearGrid polynomial ambient // CoordinateInclusion grid larger } := by
  let bound := Leading.exteriorClearanceBound polynomial ambient
  let positive := Leading.exteriorClearanceBound_positive degreePositive ambient
  let vertical := grid.vertical.map (encloseVertical degreePositive ambient included bound positive rfl)
  let horizontal := grid.horizontal.map (encloseHorizontal degreePositive ambient included bound positive rfl)
  let larger := ClearGrid.build vertical horizontal
  refine ⟨larger, ?_⟩
  constructor
  · intro coordinate member
    rcases Data.List.Map.mem_map.mp member with ⟨line, member, reading⟩
    apply (ClearGrid.build_vertical_coordinates vertical horizontal coordinate).2
    exact Data.List.Map.mem_map.mpr
      ⟨encloseVertical degreePositive ambient included bound positive rfl line,
        Data.List.Map.mem_map.mpr ⟨line, member, rfl⟩, reading⟩
  · intro coordinate member
    rcases Data.List.Map.mem_map.mp member with ⟨line, member, reading⟩
    apply (ClearGrid.build_horizontal_coordinates vertical horizontal coordinate).2
    exact Data.List.Map.mem_map.mpr
      ⟨encloseHorizontal degreePositive ambient included bound positive rfl line,
        Data.List.Map.mem_map.mpr ⟨line, member, rfl⟩, reading⟩

end Enclosure

end

end Purelib.Polynomial.Geometry.Grid.Extension

namespace Purelib.Polynomial.Geometry.Grid.Extension.CoordinateInclusion

open Purelib
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.Walks (Walk)

variable {polynomial : Purelib.Polynomial.Geometry.ClearPath.GaussianPolynomial} {ambient :
  Purelib.Geometry.Rational.Box}
  {first second : ClearGrid polynomial ambient} (included :
    CoordinateInclusion first second)

/-- Enlarging the grid and resplitting the actual concatenated walk preserves its exact two original path factors. -/
public theorem resplit_append {start middle finish : Data.Gaussian.Basic.Canonical}
    (left : Walks.Walk first start middle) (right : Walks.Walk first middle finish)
    (middleMember : FromStates.ContainsVertex first middle) (finishMember : FromStates.ContainsVertex first finish) :
    included.resplit (left.append right) finishMember =
      (included.resplit left middleMember).append (included.resplit right finishMember) := by
  induction left with
  | nil => rfl
  | cons edge tail ih =>
      change (Walks.splitSegment second edge.segment (included.vertex edge.vertices.1) (included.vertex
        edge.vertices.2)).append
        (included.resplit (tail.append right) finishMember) =
          ((Walks.splitSegment second edge.segment (included.vertex edge.vertices.1) (included.vertex
            edge.vertices.2)).append
            (included.resplit tail middleMember)).append (included.resplit right finishMember)
      rw [ih, Walk.append_assoc]

/-- Resplitting commutes with erased transport of the actual original walk endpoints. -/
public theorem resplit_castEndpoints {start finish nextStart nextFinish : Data.Gaussian.Basic.Canonical}
    (walk : Walks.Walk first start finish) (startEq : start = nextStart) (finishEq : finish = nextFinish)
    (member : FromStates.ContainsVertex first finish) :
    included.resplit (walk.castEndpoints startEq finishEq) (finishEq ▸ member) =
      (included.resplit walk member).castEndpoints startEq finishEq := by
  cases startEq
  cases finishEq
  rfl

end Purelib.Polynomial.Geometry.Grid.Extension.CoordinateInclusion
