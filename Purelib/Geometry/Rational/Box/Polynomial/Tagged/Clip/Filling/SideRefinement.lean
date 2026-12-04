module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Side
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
import Purelib.Data.List.OfFn.Basic

/-! # Break the original kept sides at all retained collinear endpoints -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide

open Purelib.Data.List.OfFn.Basic (ofFn_getElem map_ofFn mem_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Surfaces.Atlas (GraphStrip)
open Purelib.Integration.Partition renaming Interval → ClockCell

variable {box : Box}

/-- A face keeps its original box even after its interval is restricted. -/
public abbrev Occurrence := Σ box : Box, FillingSide box

/-- The exact physical line supporting the retained interval. -/
@[expose] public def line (side : FillingSide box) : Fin 2 × Rational := (axisIndex side.axis, side.clock)

/-- The original collinear endpoint values, with the actual occurrence order retained before sorting. -/
public def cuts (sides : List Occurrence) (side : FillingSide box) : List Rational :=
  sides.flatMap fun other =>
    if side.line = other.2.line then [other.2.span.lower, other.2.span.upper] else []

/-- View the original increasing support as the horizontal interval of a unit-height strip. -/
private def supportStrip (span : Bounds) : GraphStrip :=
  GraphStrip.ofBox ⟨span.lower, span.upper, 0, 1, span.valid, by decide +kernel⟩

/-- The original positive span uses the graph slab owner's ordered cut normalization. -/
private def supportSlabs (side : FillingSide box) (request : List Rational)
    (positive : side.span.lower < side.span.upper) : GraphStrip.Slabs (supportStrip side.span) request :=
  GraphStrip.Slabs.ofCuts (supportStrip side.span) request positive

/-- Restrict only the original side interval at one actual source slab index. -/
private def slabSide (side : FillingSide box) {request : List Rational}
    (slabs : GraphStrip.Slabs (supportStrip side.span) request) (index : slabs.Cell) : FillingSide box :=
  let bounds := (slabs.stripAt index).horizontal
  let endpoints := slabs.interval_inside (slabs.intervals.get index) (List.getElem_mem index.isLt)
  side.restrict bounds ⟨endpoints.1.1, endpoints.2.2⟩

/-- Break each original positive side at the endpoints of every collinear original occurrence.

The resulting fragments retain their original face and interval order.
Stationary original occurrences are kept as zero-width entries.
-/
public def refined (side : FillingSide box) (sides : List Occurrence) : List (FillingSide box) :=
  if positive : side.span.lower < side.span.upper then
    let request := cuts sides side
    let slabs := supportSlabs side request positive
    List.ofFn (fun index : slabs.Cell => slabSide side slabs index)
  else [side]

/-- Any requested cut within the original span stays outside each refined fragment's strict interior. -/
public theorem refined_no_cut_inside (side : FillingSide box) (sides : List Occurrence)
    {fragment : FillingSide box} (member : fragment ∈ side.refined sides)
    {cut : Rational} (requested : cut ∈ cuts sides side) :
    ¬ (fragment.span.lower < cut ∧ cut < fragment.span.upper) := by
  intro across
  unfold refined at member
  split at member
  case isTrue positive =>
    let request := cuts sides side
    let slabs := supportSlabs side request positive
    obtain ⟨index, equal⟩ := mem_ofFn.mp member
    rw [← equal] at across
    let insideSlabs := slabs.interval_inside (slabs.intervals.get index) (List.getElem_mem index.isLt)
    have strict : side.span.lower < cut ∧ cut < side.span.upper :=
      ⟨insideSlabs.1.1.trans_lt across.1, across.2.trans_le insideSlabs.2.2⟩
    exact slabs.no_cut_inside index ((slabs.mem_cuts cut).mpr ⟨requested, strict⟩) across
  case isFalse notPositive =>
    cases member
    case head => exact notPositive (across.1.trans across.2)
    case tail impossible => nomatch impossible

/-- The exact refined fragments cover the whole original increasing side in its original order. -/
public theorem refined_chain (side : FillingSide box) (sides : List Occurrence) :
    ClockCell.Chain side.span.lower side.span.upper
      ((side.refined sides).map fun fragment => ⟨fragment.span.lower, fragment.span.upper⟩) := by
  unfold refined
  split
  case isTrue positive =>
    let slabs := supportSlabs side (cuts sides side) positive
    rw [map_ofFn]
    change ClockCell.Chain side.span.lower side.span.upper
      (List.ofFn fun index : slabs.Cell => slabs.intervals[index.val]'index.isLt)
    rw [ofFn_getElem]
    exact slabs.chain
  case isFalse =>
    exact .cons (.nil _)

/-- A retained refined fragment keeps the original direction, normal face and containing interval. -/
public theorem refined_support (side : FillingSide box) (sides : List Occurrence)
    {fragment : FillingSide box} (member : fragment ∈ side.refined sides) :
    fragment.axis = side.axis ∧ fragment.upper = side.upper ∧ fragment.span.Refines side.span := by
  unfold refined at member
  split at member
  case isTrue positive =>
    let slabs := supportSlabs side (cuts sides side) positive
    obtain ⟨index, equal⟩ := mem_ofFn.mp member
    rw [← equal]
    let endpoints := slabs.interval_inside (slabs.intervals.get index) (List.getElem_mem index.isLt)
    exact ⟨rfl, rfl, endpoints.1.1, endpoints.2.2⟩
  case isFalse =>
    cases member
    case head => exact ⟨rfl, rfl, le_rfl, le_rfl⟩
    case tail impossible => nomatch impossible

/-- Expand every original occurrence into the same ordered collinear refinement. -/
@[expose] public def refineAll (sides : List Occurrence) : List Occurrence :=
  sides.flatMap fun side => (side.2.refined sides).map fun fragment => ⟨side.1, fragment⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide
