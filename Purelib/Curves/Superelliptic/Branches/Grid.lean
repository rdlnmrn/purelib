module

import Purelib.Geometry.Rational.Box.Square.Symmetric.Norm
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
public import Purelib.Curves.Superelliptic.Charts.Branch
public import Purelib.RootIsolation.Grid.Branch.Location
public import Purelib.Polynomial.Geometry.Grid.Extension
public import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Gaussian

/-!
# Affine grid cells of the original branch inverse sources

Every higher-degree branch contributes its retained inverse-source state
and four original line clearances to one common planar grid. A shared
positive location budget refines those same original tracks once and
materializes their selected cells. The cells refine their original inverse
sources and remain separated according to the original complete root bank.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.RootIsolation.Grid.Branch

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}

/-- The original complete root bank's shrinking track at one retained higher-degree branch occurrence. -/
@[expose] def track (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) :
    RootIsolation.Track.Basic.WindingOneTrack curve.polynomial
      (largeSquareBox curve.polynomial) := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ degree =>
          have impossible : ¬1 < curve.polynomial.natDegree := by rw [degree]; omega0
          exact (impossible higher).elim
      | higher roots _ => exact roots.trackAt index

/-- The same retained small inverse-source state of an original higher-degree branch occurrence. -/
@[expose] def source (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) :
    State.WindingOne.Basic.WindingOneState curve.polynomial
      (largeSquareBox curve.polynomial) := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ degree =>
          have impossible : ¬1 < curve.polynomial.natDegree := by rw [degree]; omega0
          exact (impossible higher).elim
      | higher _ _ => exact (realization.get index).state

/-- The same original inverse source bounds affine displacement by polynomial-value displacement.

Both displayed points stay in the retained source of one original branch
occurrence. Its cached Taylor budget and derivative-separation certificate
supply the inverse estimate at every paid polynomial target.
-/
theorem source_inverse_bound (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) {first second : Gaussian.Basic.Canonical}
    (firstInside : (neighborhoods.source higher index).box.Contains first)
    (secondInside : (neighborhoods.source higher index).box.Contains second)
    (residual : Gaussian.Norm.Basic.normSq (curve.polynomial.eval second) ≤
      (neighborhoods.separation higher).threshold) :
    Gaussian.Norm.Basic.normSq (first - second) ≤
      4 * Gaussian.Norm.Basic.normSq (curve.polynomial.eval first - curve.polynomial.eval second) /
        (neighborhoods.separation higher).margin := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ degree => exact (Nat.ne_of_gt higher degree).elim
      | higher _ _ => exact (realization.get index).inverse_bound firstInside secondInside residual

/-- The retained inverse source refines its same original complete-bank track occurrence. -/
theorem source_refines_initial (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) :
    (neighborhoods.source higher index).box.Refines (neighborhoods.track higher index).initial.box := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ degree =>
          have impossible : ¬1 < curve.polynomial.natDegree := by rw [degree]; omega0
          exact (impossible higher).elim
      | higher _ _ => exact (realization.get index).refinesInitial

/-- Distinct retained inverse sources inherit separation from their same original complete branch bank. -/
theorem sources_separated (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (first second : Fin curve.polynomial.natDegree) (different : first ≠ second) :
    (neighborhoods.source higher first).box.Separated (neighborhoods.source higher second).box := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ degree =>
          have impossible : ¬1 < curve.polynomial.natDegree := by rw [degree]; omega0
          exact (impossible higher).elim
      | higher roots _ =>
          exact (roots.trackAt_pairwiseSeparated first second different).of_refines
            (realization.get first).refinesInitial (realization.get second).refinesInitial

/-- The finite source-state list enumerates the original inverse-source bank in its retained branch order. -/
@[expose] def sources (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :
    List (State.WindingOne.Basic.WindingOneState curve.polynomial
      (largeSquareBox curve.polynomial)) :=
  List.ofFn (neighborhoods.source higher)

/-- Every original branch inverse-source state occurs in the same finite retained source list. -/
theorem source_mem (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    (index : Fin curve.polynomial.natDegree) : neighborhoods.source higher index ∈ neighborhoods.sources higher :=
  Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩

/-- The common planar clear-line grid constructed from the same original branch inverse sources. -/
@[expose] def sourceGrid (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :
    Geometry.Grid.ClearGrid curve.polynomial (largeSquareBox curve.polynomial) :=
  Geometry.Grid.FromStates.ofStates (neighborhoods.sources higher)

set_option genInjectivity false in
/-- One materialized grid-cell location for each original higher-degree branch inverse source.

The original curve, complete branch neighborhoods and degree bound remain
indices. Coordinate inclusion admits certified grid extensions. The shared
budget and dependent location vector retain each original source and its
actual selected cell without root re-isolation or per-query location work.
-/
structure BranchGrid (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) : Type 1 where
  /-- The actual retained source-grid radius. -/
  radius : Rat.Fraction.Rational
  /-- The retained radius encloses the original coefficient-computed isolation square. -/
  radius_ge : Bounds.RootRadius.denseLargeSquareRadius curve.polynomial ≤ radius
  /-- The actual source-grid ambient retained before grid and location callbacks. -/
  ambient : Box
  /-- The retained ambient is the symmetric square at the same saved radius. -/
  ambient_eq : ambient = Box.symmetric radius
    ((Bounds.RootRadius.denseLargeSquareRadius_pos curve.polynomial).trans_le radius_ge).le
  /-- The retained common planar grid for the original curve polynomial on its actual source ambient. -/
  grid : Geometry.Grid.ClearGrid curve.polynomial ambient
  /-- All original inverse-source boundary coordinates occur in the retained common grid. -/
  baseIncluded : Geometry.Grid.Extension.CoordinateInclusion (neighborhoods.sourceGrid higher) grid
  /-- One common positive location budget, computed outside branch production. -/
  budget : Location.BranchBudget grid
  /-- The actual materialized location of each original retained inverse-source state. -/
  locations : Data.Vector.DependentVector fun index => Location.BranchLocation grid (neighborhoods.source higher index)

constructive_injectivity BranchGrid

namespace BranchGrid

variable {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}

/-- Locate one original inverse source in the same grid using the retained track and common budget. -/
def acquire (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree)
    {ambient : Box} (grid : Geometry.Grid.ClearGrid curve.polynomial ambient)
    (included : Geometry.Grid.Extension.CoordinateInclusion (neighborhoods.sourceGrid higher) grid)
    (budget : Location.BranchBudget grid) (index : Fin curve.polynomial.natDegree) :
    Location.BranchLocation grid (neighborhoods.source higher index) :=
  let member := neighborhoods.source_mem higher index
  let horizontal := Geometry.Grid.FromStates.ofStates_x_bounds (neighborhoods.sources higher) member
  let vertical := Geometry.Grid.FromStates.ofStates_y_bounds (neighborhoods.sources higher) member
  Location.BranchLocation.acquire budget (Nat.lt_trans (by decide : 0 < 1) higher)
    (neighborhoods.track higher index) (neighborhoods.source higher index)
    (included.vertical _ horizontal.1) (included.vertical _ horizontal.2)
    (included.horizontal _ vertical.1) (included.horizontal _ vertical.2)

/-- Build the common grid and cache every branch's actual location from the original neighborhood family.

The original inverse-source states supply the finite grid once. Its common
numeric budget is retained before the dependent vector materializes every
location. Later cell queries read those stored entries directly.
-/
def ofNeighborhoods (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :
    BranchGrid neighborhoods higher :=
  let ambient := largeSquareBox curve.polynomial
  let radius := ambient.xUpper
  let grid := neighborhoods.sourceGrid higher
  let budget := Location.BranchBudget.ofGrid (ambient := ambient) grid
  let locations := Data.Vector.DependentVector.ofFn
    (acquire neighborhoods higher grid (Geometry.Grid.Extension.CoordinateInclusion.refl grid) budget)
  ⟨radius, Rat.Fraction.Order.Basic.le_refl _, ambient, rfl,
    grid, Geometry.Grid.Extension.CoordinateInclusion.refl grid, budget, locations⟩

/-- The default branch grid retains its original coefficient-computed ambient square. -/
theorem ofNeighborhoods_ambient (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :
    (ofNeighborhoods neighborhoods higher).ambient = largeSquareBox curve.polynomial := by
  rfl

/-- The actual source-grid radius is positive by its retained original coefficient lower bound. -/
theorem radius_positive (bank : BranchGrid neighborhoods higher) : 0 < bank.radius :=
  (Bounds.RootRadius.denseLargeSquareRadius_pos curve.polynomial).trans_le bank.radius_ge

/-- The same original coefficient isolation square refines the retained source-grid ambient. -/
theorem root_refines_ambient (bank : BranchGrid neighborhoods higher) :
    (largeSquareBox curve.polynomial).Refines bank.ambient := by
  have reflected := Rat.Fraction.Order.Arithmetic.neg_le_neg_direct bank.radius_ge
  have included : (largeSquareBox curve.polynomial).Refines
      (Box.symmetric bank.radius bank.radius_positive.le) :=
    ⟨reflected, bank.radius_ge, reflected, bank.radius_ge⟩
  exact Eq.mpr (congrArg (fun box => (largeSquareBox curve.polynomial).Refines box) bank.ambient_eq) included

/-- The actual source-grid ambient is a proper positive symmetric square. -/
theorem ambient_proper (bank : BranchGrid neighborhoods higher) : bank.ambient.Proper := by
  have negative := Rat.Fraction.Order.Arithmetic.neg_lt_neg_direct bank.radius_positive
  have negativeZero : -(0 : Rat.Fraction.Rational) = 0 := by ring1
  rewrite [negativeZero] at negative
  have proper : (Box.symmetric bank.radius bank.radius_positive.le).Proper :=
    ⟨negative.trans bank.radius_positive, negative.trans bank.radius_positive⟩
  exact Eq.mpr (congrArg Box.Proper bank.ambient_eq) proper

/-- Every point on the actual retained symmetric frame pays the square of its same saved radius. -/
theorem boundary_norm_lower (bank : BranchGrid neighborhoods higher) {point : Gaussian.Basic.Canonical}
    (boundary : Box.Boundary.OnBoxBoundary bank.ambient point) :
    bank.radius ^ 2 ≤ Gaussian.Norm.Basic.normSq point := by
  have actual := Eq.mp (congrArg (fun box => Box.Boundary.OnBoxBoundary box point) bank.ambient_eq) boundary
  exact (Box.Square.Symmetric.Norm.symmetric_boundary_norm_bounds bank.radius_positive.le actual).1

/-- Build the source-grid bank at one supplied radius enclosing its SAME original root-isolation square.

The original source grid is prepared once, its saved line certificates are
extended to one actual symmetric ambient, and one budget precedes the
materialized locations. Every location refines the original track and state;
no isolation or source-state ambient is replaced.
-/
def ofRadius (curve : Curve sheets DegreeShape) (neighborhoods : Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (radius : Rat.Fraction.Rational)
    (radius_ge : Bounds.RootRadius.denseLargeSquareRadius curve.polynomial ≤ radius) :
    BranchGrid neighborhoods higher := by
  let polynomial := curve.polynomial
  have positive := (Bounds.RootRadius.denseLargeSquareRadius_pos polynomial).trans_le radius_ge
  let ambient := Box.symmetric radius positive.le
  have reflected := Rat.Fraction.Order.Arithmetic.neg_le_neg_direct radius_ge
  have included : (largeSquareBox polynomial).Refines ambient :=
    ⟨reflected, radius_ge, reflected, radius_ge⟩
  let source := neighborhoods.sourceGrid higher
  let enclosed := Geometry.Grid.Extension.enclose polynomial
    (Nat.lt_trans (by decide : 0 < 1) higher) source ambient included
  let grid := enclosed.val
  let budget := Location.BranchBudget.ofGrid (polynomial := polynomial) (ambient := ambient) grid
  let locations := Data.Vector.DependentVector.ofFn
    (acquire neighborhoods higher grid enclosed.property budget)
  exact ⟨radius, radius_ge, ambient, rfl, grid, enclosed.property, budget, locations⟩

/-- The requested-radius constructor retains that same supplied numerical radius. -/
theorem ofRadius_radius (curve : Curve sheets DegreeShape) (neighborhoods : Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) (radius : Rat.Fraction.Rational)
    (radius_ge : Bounds.RootRadius.denseLargeSquareRadius curve.polynomial ≤ radius) :
    (ofRadius curve neighborhoods higher radius radius_ge).radius = radius := by
  rfl

/-- Read the actual stored grid location of an original branch occurrence. -/
@[expose] def location (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    Location.BranchLocation bank.grid (neighborhoods.source higher index) := bank.locations.get index

/-- The selected original branch cell read from its materialized location. -/
@[expose] def cell (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    Geometry.Grid.ClearGrid.Cell curve.polynomial bank.ambient := (bank.location index).cell

/-- Each actual selected branch cell belongs to the same retained grid. -/
theorem cell_mem (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    bank.cell index ∈ bank.grid.cells := (bank.location index).member

/-- Each selected cell refines the same original branch inverse source. -/
theorem cell_refines_source (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    (bank.cell index).box.Refines (neighborhoods.source higher index).box := (bank.location index).cell_refines

/-- The selected cell retains its same original complete-bank root occurrence. -/
theorem cell_refines_initial (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    (bank.cell index).box.Refines (neighborhoods.track higher index).initial.box :=
  (bank.cell_refines_source index).trans (neighborhoods.source_refines_initial higher index)

/-- The actual refined winding-one state lies strictly inside its same selected branch cell. -/
theorem state_strict_cell (bank : BranchGrid neighborhoods higher) (index : Fin curve.polynomial.natDegree) :
    (bank.location index).state.box.StrictInterior (bank.cell index).box := (bank.location index).strict

/-- Distinct original branch indices select positively separated cells in the same retained grid. -/
theorem cells_separated (bank : BranchGrid neighborhoods higher) (first second : Fin curve.polynomial.natDegree)
    (different : first ≠ second) : (bank.cell first).box.Separated (bank.cell second).box :=
  (neighborhoods.sources_separated higher first second different).of_refines
    (bank.cell_refines_source first) (bank.cell_refines_source second)

end BranchGrid

end Purelib.Curves.Superelliptic.Branches.Neighborhoods
