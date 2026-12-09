module

import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Separation
public import Purelib.Polynomial.Clearance.Box.Grid.Central.Cell
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Refinement
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Clearance.Box.Grid.Central.Cell

open Purelib.Geometry.Rational

open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-!
# Choice-free eight-cell complement of a central band

A strictly interior rectangle induces a `3 × 3` grid.  The middle cell is
the selected Newton band; the other eight cells inherit quantitative
clearance from the parent boundary and the four globally clear band sides.
-/

namespace Purelib.Polynomial.Winding.Box.Grid.Central.Basic

@[expose] public section

set_option genInjectivity false in
/-- The eight clear complement cells surrounding a strictly interior central box. -/
structure ComplementCells
    (p : CoefficientPolynomial) (outer center : Box) where
  /-- The southwest complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
  southwest : ClearCell p outer center
  /-- The west complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
  west : ClearCell p outer center
  /-- The northwest complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
  northwest : ClearCell p outer center
  /-- The south complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
  south : ClearCell p outer center
  /-- The north complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
  north : ClearCell p outer center
  /-- The southeast complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
  southeast : ClearCell p outer center
  /-- The east complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
  east : ClearCell p outer center
  /-- The northeast complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
  northeast : ClearCell p outer center

constructive_injectivity ComplementCells

set_option genInjectivity false in
/-- Central geometry, winding additivity, pairwise separation, and covering laws for an `Arrangement`. -/
structure ArrangementLaws
    (p : CoefficientPolynomial) (outer center : Box)
    (cells : ComplementCells p outer center) : Prop where
  /-- Both coordinate intervals of the central box have positive width. -/
  centerProper : center.Proper
  /-- The central box lies strictly inside the outer box. -/
  centerInterior : center.StrictInterior outer
  /-- The outer raw winding equals the central raw winding plus the eight complement contributions. -/
  additive : Basic.quadrupledBoxWinding p outer =
    Basic.quadrupledBoxWinding p center +
      Basic.quadrupledBoxWinding p cells.southwest.box +
      Basic.quadrupledBoxWinding p cells.west.box +
      Basic.quadrupledBoxWinding p cells.northwest.box +
      Basic.quadrupledBoxWinding p cells.south.box +
      Basic.quadrupledBoxWinding p cells.north.box +
      Basic.quadrupledBoxWinding p cells.southeast.box +
      Basic.quadrupledBoxWinding p cells.east.box +
      Basic.quadrupledBoxWinding p cells.northeast.box
  /-- Distinct displayed complement cells have separated interiors. -/
  complementsPairwise :
    [cells.southwest, cells.west, cells.northwest, cells.south, cells.north, cells.southeast, cells.east,
      cells.northeast].Pairwise
        (fun left right => left.box.InteriorSeparated right.box)
  /-- Every point of the outer box belongs to the center or one of the eight displayed complement cells. -/
  covers : ∀ {z}, outer.Contains z →
    center.Contains z ∨
      ∃ cell ∈ [cells.southwest, cells.west, cells.northwest, cells.south, cells.north, cells.southeast, cells.east,
        cells.northeast], cell.box.Contains z

set_option genInjectivity false in
/-- The eight clear complement cells and exact raw additivity. -/
structure Arrangement
    (p : CoefficientPolynomial) (outer center : Box) where
  /-- The eight clear complement cells surrounding the central box. -/
  cells : ComplementCells p outer center
  /-- Central geometry, winding additivity, pairwise separation, and covering laws. -/
  laws : ArrangementLaws p outer center cells

constructive_injectivity Arrangement

end

public section

namespace Arrangement

/-- The southwest complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
abbrev southwest {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : ClearCell p outer center :=
  grid.cells.southwest

/-- The west complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
abbrev west {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : ClearCell p outer center :=
  grid.cells.west

/-- The northwest complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
abbrev northwest {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : ClearCell p outer center :=
  grid.cells.northwest

/-- The south complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
abbrev south {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : ClearCell p outer center :=
  grid.cells.south

/-- The north complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
abbrev north {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : ClearCell p outer center :=
  grid.cells.north

/-- The southeast complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
abbrev southeast {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : ClearCell p outer center :=
  grid.cells.southeast

/-- The east complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
abbrev east {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : ClearCell p outer center :=
  grid.cells.east

/-- The northeast complement cell, retaining its boundary clearance and relation to the outer and central boxes. -/
abbrev northeast {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : ClearCell p outer center :=
  grid.cells.northeast

/-- Both coordinate intervals of the central box have positive width. -/
theorem centerProper {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : center.Proper :=
  grid.laws.centerProper

/-- The central box lies strictly inside the outer box. -/
theorem centerInterior {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : center.StrictInterior outer :=
  grid.laws.centerInterior

/-- The outer raw winding equals the central raw winding plus the eight complement contributions. -/
theorem additive {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) :
    Basic.quadrupledBoxWinding p outer =
      Basic.quadrupledBoxWinding p center +
        Basic.quadrupledBoxWinding p grid.southwest.box +
        Basic.quadrupledBoxWinding p grid.west.box +
        Basic.quadrupledBoxWinding p grid.northwest.box +
        Basic.quadrupledBoxWinding p grid.south.box +
        Basic.quadrupledBoxWinding p grid.north.box +
        Basic.quadrupledBoxWinding p grid.southeast.box +
        Basic.quadrupledBoxWinding p grid.east.box +
        Basic.quadrupledBoxWinding p grid.northeast.box :=
  grid.laws.additive

/-- Distinct displayed complement cells have separated interiors. -/
theorem complementsPairwise {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) :
    [grid.southwest, grid.west, grid.northwest, grid.south, grid.north, grid.southeast, grid.east,
      grid.northeast].Pairwise
        (fun left right => left.box.InteriorSeparated right.box) :=
  grid.laws.complementsPairwise

/-- Every point of the outer box belongs to the center or one of the eight displayed complement cells. -/
theorem covers {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) {z} (inside : outer.Contains z) :
    center.Contains z ∨
      ∃ cell ∈ [grid.southwest, grid.west, grid.northwest, grid.south, grid.north, grid.southeast, grid.east,
        grid.northeast], cell.box.Contains z :=
  grid.laws.covers inside

/-- The fixed finite complement order used by isolation and deterministic
negative-cell selection. -/
@[expose] def complements
    {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) : List (ClearCell p
      outer center) :=
  [grid.southwest, grid.west, grid.northwest, grid.south, grid.north,
    grid.southeast, grid.east, grid.northeast]

/-- The ordered complement list inherits the grid certificate's pairwise interior separation. -/
theorem complements_pairwise
    {p : CoefficientPolynomial} {outer center : Box}
    (grid : Arrangement p outer center) :
    grid.complements.Pairwise
      (fun left right => left.box.InteriorSeparated right.box) :=
  grid.complementsPairwise

end Arrangement

end

end Purelib.Polynomial.Winding.Box.Grid.Central.Basic
