module

public import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Polynomial.Geometry.ClearPath.Reverse
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-! Vertex membership for actual grid cells and finite clear paths. -/

namespace Purelib.Polynomial.Geometry.Grid.FromStates

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid.ClearGrid (VerticalLine HorizontalLine)

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}

/-- Membership in the actual stored coordinate bank, not a fresh grid computed
independently for each path.

Both coordinate occurrences belong to the same original grid. The predicate
retains the stored vertical and horizontal coordinate banks. -/
@[expose] public def ContainsVertex (grid : ClearGrid polynomial ambient) (point :
  Gaussian.Basic.Canonical) : Prop :=
  point.re ∈ grid.vertical.map VerticalLine.coordinate ∧ point.im ∈ grid.horizontal.map
    HorizontalLine.coordinate

namespace ContainsVertex

/-- Every actual retained vertex lies in the SAME grid ambient box. -/
public theorem inside {grid : ClearGrid polynomial ambient} {point : Gaussian.Basic.Canonical}
    (member : ContainsVertex grid point) : ambient.Contains point := by
  obtain ⟨vertical, _, xEq⟩ := Map.mem_map.mp member.1
  obtain ⟨horizontal, _, yEq⟩ := Map.mem_map.mp member.2
  exact ⟨Eq.mp (congrArg (fun x => ambient.xLower ≤ x) xEq) vertical.inside.1,
    Eq.mp (congrArg (fun x => x ≤ ambient.xUpper) xEq) vertical.inside.2,
    Eq.mp (congrArg (fun y => ambient.yLower ≤ y) yEq) horizontal.inside.1,
    Eq.mp (congrArg (fun y => y ≤ ambient.yUpper) yEq) horizontal.inside.2⟩

end ContainsVertex

/-- Every vertex of the displayed clear path belongs to the retained grid
coordinate banks.

The recursive predicate includes both the start and the final endpoint and
keeps the path's original clearance owner. -/
@[expose] public def ContainsPathVertices (grid : ClearGrid polynomial ambient) {pathAmbient :
  Box} :
    {start finish : Gaussian.Basic.Canonical} → ClearPath polynomial pathAmbient start finish → Prop
  | _, _, .nil point => ContainsVertex grid point
  | start, _, .cons _ tail => ContainsVertex grid start ∧
    ContainsPathVertices grid tail

namespace ContainsPathVertices

/-- The start vertex belongs to the grid whenever all vertices of the retained
clear path do.

The original predicate includes the initial endpoint in either path
constructor. Reading that retained certificate keeps the same grid and point. -/
public theorem start (grid : ClearGrid polynomial ambient) {pathAmbient :
  Box} :
    ∀ {start finish : Gaussian.Basic.Canonical} (path : ClearPath polynomial pathAmbient start
      finish),
      ContainsPathVertices grid path → ContainsVertex grid
        start
  | _, _, .nil _, member => member
  | _, _, .cons _ _, member => member.1

end ContainsPathVertices

namespace ContainsPathVertices

/-- Concatenating two paths whose vertices belong to the retained grid preserves
that membership.

Both input predicates use the same retained coordinate banks. Structural path
recursion keeps the original first-path vertices followed by the second path. -/
public theorem append (grid : ClearGrid polynomial ambient) {pathAmbient :
  Box} :
    ∀ {start middle finish : Gaussian.Basic.Canonical} (first : ClearPath polynomial pathAmbient
      start middle)
      (second : ClearPath polynomial pathAmbient middle finish),
      ContainsPathVertices grid first → ContainsPathVertices
        grid second → ContainsPathVertices grid (first.append second)
  | _, _, _, .nil _, _, _, second => second
  | _, _, _, .cons _ tail, second, firstOn, secondOn =>
      ⟨firstOn.1, append grid tail second
        firstOn.2 secondOn⟩

end ContainsPathVertices

namespace ContainsPathVertices

/-- Reversing a retained clear path preserves membership of all its vertices in the
same grid.

The reversed path uses the same original segment endpoints. The retained start
and tail certificates supply membership in the unchanged grid banks. -/
public theorem reverse (grid : ClearGrid polynomial ambient) {pathAmbient :
  Box} :
    ∀ {start finish : Gaussian.Basic.Canonical} (path : ClearPath polynomial pathAmbient start
      finish),
      ContainsPathVertices grid path → ContainsPathVertices
        grid (Curves.Hyperelliptic.Branches.BranchCutLifts.ClearPath.reverse path)
  | _, _, .nil _, member => member
  | _, _, .cons head tail, member =>
      append grid
        (Curves.Hyperelliptic.Branches.BranchCutLifts.ClearPath.reverse tail)
        (.cons (Curves.Hyperelliptic.Branches.BranchCutLifts.ClearSegment.reverse head) (.nil _))
        (reverse grid tail member.2)
        ⟨start grid tail member.2, member.1⟩

end ContainsPathVertices

end Purelib.Polynomial.Geometry.Grid.FromStates

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell

open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box} {original : Grid.ClearGrid polynomial ambient}

/-- Every local four-corner vertex is an occurrence of the SAME original grid.

Actual cell-list membership supplies both original adjacent intervals.
The local coordinate readbacks select their retained endpoint payloads;
no arbitrary geometric point is promoted to an original grid vertex.
-/
public theorem grid_vertex (cell : Cell polynomial ambient) (listed : cell ∈ original.cells)
    {point : Gaussian.Basic.Canonical} (member : FromStates.ContainsVertex cell.grid point) :
    FromStates.ContainsVertex original point := by
  obtain ⟨horizontal, horizontalMember, row⟩ := List.Flatten.mem_flatMap.mp listed
  obtain ⟨vertical, verticalMember, same⟩ := List.Map.mem_map.mp row
  cases same
  have xEnds := Interval.endpoints_mem original.vertical original.vertical_ordered horizontalMember
  have yEnds := Interval.endpoints_mem original.horizontal original.horizontal_ordered verticalMember
  have x := Eq.mp (congrArg (fun values : List Rat.Fraction.Rational => point.re ∈ values)
    (grid_vertical_coordinates (⟨horizontal, vertical⟩ : Cell polynomial ambient))) member.1
  have y := Eq.mp (congrArg (fun values : List Rat.Fraction.Rational => point.im ∈ values)
    (grid_horizontal_coordinates (⟨horizontal, vertical⟩ : Cell polynomial ambient))) member.2
  constructor
  · rcases List.Membership.mem_cons.mp x with lower | upper
    · exact List.Map.mem_map.mpr ⟨horizontal.lower, xEnds.1, lower.symm⟩
    · exact List.Map.mem_map.mpr ⟨horizontal.upper, xEnds.2, (List.Membership.mem_singleton.mp upper).symm⟩
  · rcases List.Membership.mem_cons.mp y with lower | upper
    · exact List.Map.mem_map.mpr ⟨vertical.lower, yEnds.1, lower.symm⟩
    · exact List.Map.mem_map.mpr ⟨vertical.upper, yEnds.2, (List.Membership.mem_singleton.mp upper).symm⟩

/-- A whole retained local-grid factory transports the SAME original corner incidence without rebuilding the grid. -/
public theorem grid_vertex_of_eq (cell : Cell polynomial ambient) (listed : cell ∈ original.cells)
    {smallGrid : Grid.ClearGrid polynomial cell.box} (factory : smallGrid = cell.grid)
    {point : Gaussian.Basic.Canonical} (member : FromStates.ContainsVertex smallGrid point) :
    FromStates.ContainsVertex original point :=
  cell.grid_vertex listed (Eq.mp (congrArg (fun value : Grid.ClearGrid polynomial cell.box =>
    FromStates.ContainsVertex value point) factory) member)

end Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell
