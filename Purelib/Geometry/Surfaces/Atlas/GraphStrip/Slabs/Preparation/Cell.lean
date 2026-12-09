module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation

/-! # Restrict original graph-strip preparation to its generated slab cells -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order

namespace Boundary

/-- The checked geometry yields all physical directed sides at its original slab index. -/
public def ofSlab {strip : GraphStrip} {cuts : List Rational} {depth : Nat}
    (prepared : Slabs.Prepared strip cuts depth) (cell : prepared.slabs.Cell) :
    Bank (prepared.slabs.stripAt cell) :=
  ofStrip (prepared.slabs.stripAt cell)

end Boundary

namespace Preparation

variable {strip : GraphStrip}

/-- Recover one uniform squared floor from the actual saved inspection. -/
public def Attempt.uniformBounds {depth : Nat} (attempt : Attempt strip depth)
    (paid : ∀ index flag, (attempt.rows.get index).Paid flag) : UniformBounds attempt.tables := by
  let low := attempt.squaredFloor .lowerDomain (fun index => paid index .lowerDomain)
  let high := attempt.squaredFloor .upperDomain (fun index => paid index .upperDomain)
  let gap := attempt.squaredFloor .order (fun index => paid index .order)
  let floor := min low.val (min high.val gap.val)
  refine ⟨floor, Basic.lt_min low.property.1 (Basic.lt_min high.property.1 gap.property.1), ?_, ?_⟩
  · intro flag x inside
    cases flag
    · exact (Basic.min_le_left _ _).trans (low.property.2 x inside)
    · exact ((Basic.min_le_right _ _).trans (Basic.min_le_left _ _)).trans (high.property.2 x inside)
    · exact ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _)).trans (gap.property.2 x inside)
  · let regular := attempt.regular paid
    let x := strip.horizontal.lower
    have inside : strip.horizontal.Contains x := ⟨le_rfl, strip.horizontal.valid⟩
    have lower := (attempt.tables.lowerDen_eval x).trans_ne (regular.lowerDefined x inside)
    have upper := (attempt.tables.upperDen_eval x).trans_ne (regular.upperDefined x inside)
    exact (attempt.tables.height_pos_iff x lower upper).mpr (regular.ordered x inside)

/-- The original restricted ordinate tables serve the same curves on a smaller horizontal domain. -/
private def Tables.restrict {child : GraphStrip} (tables : Tables strip)
    (sameLower : child.lower = strip.lower) (sameUpper : child.upper = strip.upper) : Tables child :=
  ⟨⟨tables.lowerNum, tables.lowerDen, sameLower.symm ▸ tables.lowerNum_eq, sameLower.symm ▸ tables.lowerDen_eq⟩,
    ⟨tables.upperNum, tables.upperDen, sameUpper.symm ▸ tables.upperNum_eq, sameUpper.symm ▸ tables.upperDen_eq⟩,
    tables.height, tables.height_eq⟩

/-- A horizontal restriction retains exactly the original designated polynomial. -/
private theorem Tables.restrict_polynomial {child : GraphStrip} (tables : Tables strip)
    (sameLower : child.lower = strip.lower) (sameUpper : child.upper = strip.upper) (flag : Obligation) :
    (tables.restrict sameLower sameUpper).polynomial flag = tables.polynomial flag := by
  cases flag <;> rfl

/-- Reuse the entire original bound on the original ordinate tables for an included interval. -/
private def UniformBounds.restrict {child : GraphStrip} {tables : Tables strip}
    (bounds : UniformBounds tables) (sameLower : child.lower = strip.lower) (sameUpper : child.upper = strip.upper)
    (included : ∀ x, child.horizontal.Contains x → strip.horizontal.Contains x)
    (regular : child.Regular) : UniformBounds (tables.restrict sameLower sameUpper) := by
  let shared := tables.restrict sameLower sameUpper
  refine ⟨bounds.floor, bounds.positive, ?_, ?_⟩
  · intro flag x located
    rw [tables.restrict_polynomial sameLower sameUpper]
    exact bounds.bounded flag x (included x located)
  · let x := child.horizontal.lower
    have located : child.horizontal.Contains x := ⟨le_rfl, child.horizontal.valid⟩
    have lower := (shared.lowerDen_eval x).trans_ne (regular.lowerDefined x located)
    have upper := (shared.upperDen_eval x).trans_ne (regular.upperDefined x located)
    exact (shared.height_pos_iff x lower upper).mpr (regular.ordered x located)

/-- Prepare an original generated cell with the same ordinate tables and uniform certified floor. -/
public def UniformBounds.prepareCell {tables : Tables strip} (bounds : UniformBounds tables)
    (slabs : Slabs strip cuts) (cell : slabs.Cell) (regular : strip.Regular) :
    (depth : Nat) × Slabs.Prepared (slabs.stripAt cell) [] depth := by
  let child := slabs.stripAt cell
  let interval := slabs.intervals[cell.val]'cell.isLt
  have member : interval ∈ slabs.intervals := List.getElem_mem cell.isLt
  let source := slabs.interval_inside interval member
  have proper : child.horizontal.lower < child.horizontal.upper := slabs.interval_proper interval member
  have inside (x : Rational) (located : child.horizontal.Contains x) : strip.horizontal.Contains x :=
    ⟨source.1.1.trans located.1, located.2.trans source.2.2⟩
  let restricted := bounds.restrict (child := child) rfl rfl inside (slabs.regularAt regular cell)
  exact Slabs.prepareOfBounds restricted proper []

end Preparation

end Purelib.Geometry.Surfaces.Atlas.GraphStrip
