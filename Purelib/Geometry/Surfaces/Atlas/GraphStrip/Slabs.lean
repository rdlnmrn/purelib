module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip
public import Purelib.Integration.Partition.Interval.Coverage
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
public import Purelib.Data.List.Sort.Key

/-! # Certified horizontal subdivision of an original rational graph strip -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Integration.Partition (Interval)

/-- Insert the requested interior cuts in increasing order, consolidating equal cuts. -/
@[expose] def sortedCuts (strip : GraphStrip) : List Rational → List Rational
  | [] => []
  | value :: remaining =>
    let tail := sortedCuts strip remaining
    if strip.horizontal.lower < value ∧ value < strip.horizontal.upper then Sort.Key.insertRational value tail
    else tail

/-- The original interior cut selection is strictly increasing. -/
theorem sortedCuts_ordered (strip : GraphStrip) :
    ∀ cuts, (sortedCuts strip cuts).Pairwise (· < ·)
  | [] => .nil
  | value :: remaining => by
    unfold sortedCuts
    split
    · exact Sort.Key.insertRational_sorted value (sortedCuts_ordered strip remaining)
    · exact sortedCuts_ordered strip remaining

/-- The selected cuts are exactly the original requests strictly inside the parent interval. -/
theorem sortedCuts_member (strip : GraphStrip) (point : Rational) :
    ∀ cuts, point ∈ sortedCuts strip cuts ↔
      point ∈ cuts ∧ strip.horizontal.lower < point ∧ point < strip.horizontal.upper
  | [] => by
    constructor
    · intro impossible
      nomatch impossible
    · rintro ⟨impossible, _⟩
      nomatch impossible
  | value :: remaining => by
    unfold sortedCuts
    by_cases inside : strip.horizontal.lower < value ∧ value < strip.horizontal.upper
    · rewrite [ite_eq_left inside]
      constructor
      · intro selected
        rcases (Sort.Key.mem_insertRational value point _).mp selected with equal | later
        · cases equal
          exact ⟨.head _, inside⟩
        · obtain ⟨member, interior⟩ := (sortedCuts_member strip point remaining).mp later
          exact ⟨.tail _ member, interior⟩
      · rintro ⟨member, interior⟩
        apply (Sort.Key.mem_insertRational value point _).mpr
        cases member with
        | head => exact .inl rfl
        | tail _ member => exact .inr ((sortedCuts_member strip point remaining).mpr ⟨member, interior⟩)
    · rewrite [ite_eq_right inside]
      constructor
      · intro selected
        obtain ⟨member, interior⟩ := (sortedCuts_member strip point remaining).mp selected
        exact ⟨.tail _ member, interior⟩
      · rintro ⟨member, interior⟩
        cases member with
        | head => exact False.elim (inside interior)
        | tail _ member => exact (sortedCuts_member strip point remaining).mpr ⟨member, interior⟩

/-- Strictly ordered interior cuts yield positive adjacent interval lengths. -/
theorem intervals_proper {finish : Rational} :
    ∀ (cuts : List Rational) (start : Rational), start < finish → cuts.Pairwise (· < ·) →
      (∀ cut ∈ cuts, start < cut ∧ cut < finish) →
      ∀ interval ∈ Interval.intervalsBetween start finish cuts, interval.start < interval.finish
  | [], start, proper, _, _, interval, member => by
    cases member with
    | head => exact proper
    | tail _ impossible => nomatch impossible
  | next :: remaining, start, proper, ordered, within, interval, member => by
    have nextInside := within next (.head _)
    cases member with
    | head => exact nextInside.1
    | tail _ rest =>
      exact intervals_proper remaining next nextInside.2 (List.pairwise_cons.mp ordered).2
        (fun cut found => ⟨(List.pairwise_cons.mp ordered).1 cut found, (within cut (.tail next found)).2⟩)
        interval rest

set_option genInjectivity false in
/-- The original graph strip's adjacent horizontal cells from a finite cut request.

The sorted exact cut values and adjacent intervals are retained as executable
data. Every interval is positive and stays in the same original graph domain.
-/
structure Slabs (strip : GraphStrip) (request : List Rational) where
  /-- The normalized original cut request. -/
  cuts : List Rational
  /-- The retained normalized cuts come from that same request. -/
  cuts_eq : cuts = sortedCuts strip request
  /-- The adjacent original horizontal intervals in their natural order. -/
  intervals : List Interval
  /-- The retained intervals are exactly the original adjacent chain. -/
  intervals_eq : intervals = Interval.intervalsBetween strip.horizontal.lower strip.horizontal.upper cuts
  /-- Every retained interval is positive. -/
  interval_proper : ∀ interval ∈ intervals, interval.start < interval.finish
  /-- Every retained interval has both endpoints in the original horizontal domain. -/
  interval_inside : ∀ interval ∈ intervals,
    strip.horizontal.Contains interval.start ∧ strip.horizontal.Contains interval.finish

namespace Slabs

variable {strip : GraphStrip} {request : List Rational}

/-- Sort interior cuts once and build their actual adjacent intervals over the same two graphs. -/
@[expose] def ofCuts (strip : GraphStrip) (request : List Rational)
    (proper : strip.horizontal.lower < strip.horizontal.upper) :
    Slabs strip request :=
  let cuts := sortedCuts strip request
  let intervals := Interval.intervalsBetween strip.horizontal.lower strip.horizontal.upper cuts
  let inside := fun cut accepted => ((sortedCuts_member strip cut request).mp accepted).2
  ⟨cuts, rfl, intervals, rfl,
    intervals_proper cuts strip.horizontal.lower proper (sortedCuts_ordered strip request) inside,
    Interval.intervalsBetween_endpoints strip.horizontal.Contains strip.horizontal.upper
      cuts strip.horizontal.lower ⟨Basic.le_refl _, proper.le⟩ ⟨proper.le, Basic.le_refl _⟩
      (fun cut accepted => ⟨(inside cut accepted).1.le, (inside cut accepted).2.le⟩)⟩

/-- With no cuts the original horizontal endpoints give one retained interval. -/
theorem ofCuts_nil_intervals (strip : GraphStrip) (proper : strip.horizontal.lower < strip.horizontal.upper) :
    (ofCuts strip [] proper).intervals = [⟨strip.horizontal.lower, strip.horizontal.upper⟩] := by
  unfold ofCuts
  rfl

/-- One strictly interior requested cut creates exactly the left and right original intervals. -/
theorem ofCuts_single_intervals (strip : GraphStrip) (cut : Rational)
    (proper : strip.horizontal.lower < strip.horizontal.upper)
    (inside : strip.horizontal.lower < cut ∧ cut < strip.horizontal.upper) :
    (ofCuts strip [cut] proper).intervals = [⟨strip.horizontal.lower, cut⟩, ⟨cut, strip.horizontal.upper⟩] := by
  have selected : sortedCuts strip [cut] = [cut] := by
    unfold sortedCuts
    rw [ite_eq_left inside]
    rfl
  rw [(ofCuts strip [cut] proper).intervals_eq, (ofCuts strip [cut] proper).cuts_eq, selected]
  rfl

/-- The retained sorted cuts contain precisely the original admissible cut requests. -/
theorem mem_cuts (slabs : Slabs strip request) (cut : Rational) :
    cut ∈ slabs.cuts ↔ cut ∈ request ∧ strip.horizontal.lower < cut ∧ cut < strip.horizontal.upper := by
  rewrite [slabs.cuts_eq]
  exact sortedCuts_member strip cut request

/-- The retained horizontal intervals join from the original lower end to the original upper end. -/
theorem chain (slabs : Slabs strip request) :
    Interval.Chain strip.horizontal.lower strip.horizontal.upper slabs.intervals := by
  rewrite [slabs.intervals_eq]
  exact Interval.intervalsBetween_chain _ _ _

/-- The horizontal cells carry their original interval occurrence indices. -/
abbrev Cell (slabs : Slabs strip request) := Fin slabs.intervals.length

/-- The attached child has the original two rational ordinates on the retained interval. -/
@[expose] def stripAt (slabs : Slabs strip request) (cell : slabs.Cell) : GraphStrip :=
  let interval := slabs.intervals[cell.val]'cell.isLt
  { horizontal := ⟨interval.start, interval.finish,
      (slabs.interval_proper interval (List.getElem_mem cell.isLt)).le⟩
    lower := strip.lower
    upper := strip.upper }

/-- A retained horizontal cut lies outside the strict interior of each original adjacent cell. -/
theorem no_cut_inside (slabs : Slabs strip request) (cell : slabs.Cell) {cut : Rational}
    (requested : cut ∈ slabs.cuts) :
    ¬ ((slabs.stripAt cell).horizontal.lower < cut ∧ cut < (slabs.stripAt cell).horizontal.upper) := by
  let interval := slabs.intervals[cell.val]'cell.isLt
  have ordered : slabs.cuts.Pairwise (· < ·) := slabs.cuts_eq.symm ▸ sortedCuts_ordered strip request
  have inChain : interval ∈ Interval.intervalsBetween strip.horizontal.lower strip.horizontal.upper slabs.cuts :=
    slabs.intervals_eq ▸ (show interval ∈ slabs.intervals from List.getElem_mem cell.isLt)
  exact Interval.intervalsBetween_no_cut strip.horizontal.lower strip.horizontal.upper ordered requested inChain

/-- Child membership implies membership of the same point in the original graph strip. -/
theorem contains_parent (slabs : Slabs strip request) (cell : slabs.Cell) {point : Point Rational}
    (inside : (slabs.stripAt cell).Contains point) : strip.Contains point := by
  let endpoints := slabs.interval_inside (slabs.intervals[cell.val]'cell.isLt) (List.getElem_mem cell.isLt)
  exact ⟨⟨endpoints.1.1.trans inside.1.1, inside.1.2.trans endpoints.2.2⟩, inside.2⟩

/-- The original graph denominator and width laws specialize to the exact child domain. -/
theorem regularAt (slabs : Slabs strip request) (regular : strip.Regular) (cell : slabs.Cell) :
    (slabs.stripAt cell).Regular := by
  let endpoints := slabs.interval_inside (slabs.intervals[cell.val]'cell.isLt) (List.getElem_mem cell.isLt)
  have inside (x : Rational) (bounds : (slabs.stripAt cell).horizontal.Contains x) :
      strip.horizontal.Contains x := ⟨endpoints.1.1.trans bounds.1, bounds.2.trans endpoints.2.2⟩
  exact ⟨fun x bounds => regular.lowerDefined x (inside x bounds),
    fun x bounds => regular.upperDefined x (inside x bounds),
    fun x bounds => regular.ordered x (inside x bounds)⟩

/-- The original slab chain is also its identity-projected chain for the generic scanner. -/
private theorem mapped_chain (slabs : Slabs strip request) :
    Interval.Chain strip.horizontal.lower strip.horizontal.upper (slabs.intervals.map id) :=
  (Map.map_id slabs.intervals).symm ▸ slabs.chain

/-- Select the earliest original cell whose closed horizontal interval contains the supplied coordinate. -/
def locateHorizontal (slabs : Slabs strip request) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (x : Rational) (inside : strip.horizontal.Contains x) :
    {cell : slabs.Cell // (slabs.stripAt cell).horizontal.Contains x} :=
  let location := Interval.Chain.locate id x slabs.intervals _ _
    slabs.mapped_chain (slabs.chain.nonempty proper.ne) inside.1 inside.2
  ⟨location.index, location.lower, location.upper⟩

/-- Select the earliest original horizontal cell containing an admitted point. -/
def locate (slabs : Slabs strip request) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (point : Point Rational) (inside : strip.Contains point) :
    {cell : slabs.Cell // (slabs.stripAt cell).Contains point} :=
  let location := slabs.locateHorizontal proper point.x inside.1
  ⟨location.val, location.property, inside.2⟩

/-- Every cell earlier than the selected one ends strictly before the original point. -/
theorem locate_earliest (slabs : Slabs strip request) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (point : Point Rational) (inside : strip.Contains point)
    (previous : slabs.Cell) (earlier : previous.val < (slabs.locate proper point inside).val.val) :
    ¬point.x ≤ (slabs.stripAt previous).horizontal.upper := by
  exact Interval.Chain.locate_earliest id point.x slabs.intervals _ _
    slabs.mapped_chain (slabs.chain.nonempty proper.ne)
    inside.1.1 inside.1.2 previous.val previous.isLt earlier

/-- Enumerate every original slab occurrence in its retained order. -/
@[expose] def word (slabs : Slabs strip request) : List slabs.Cell := List.ofFn id

/-- The generated strips form executable atlas coverage of the independently given parent strip. -/
def coverage (slabs : Slabs strip request) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (regular : strip.Regular) :
    CellCoverage (fun (_ : Fin 1) point => point) (fun _ => strip.Contains) (fun _ => 0)
      (fun cell => (slabs.stripAt cell).box) (fun cell => (slabs.stripAt cell).forward) slabs.word := by
  intro face point inside
  let selected := slabs.locate proper point inside
  let cell := slabs.stripAt selected.val
  let original := slabs.regularAt regular selected.val
  let preimage := cell.inverse.eval point
  have admitted := (chart original).coordinates_mem point selected.property
  exact ⟨selected.val,
    ⟨preimage, OfFn.Basic.mem_ofFn.mpr ⟨selected.val, rfl⟩,
      (by decide +kernel : ∀ face : Fin 1, 0 = face) face, admitted,
      forward_defined original preimage ⟨admitted.1, admitted.2.1⟩,
      (chart original).position_coordinates point selected.property⟩⟩

/-- The generated coverage retains the exact cell picked by the original horizontal chain scan. -/
theorem coverage_cell (slabs : Slabs strip request) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (regular : strip.Regular) (face : Fin 1) (point : Point Rational) (inside : strip.Contains point) :
    (slabs.coverage proper regular face point inside).1 = (slabs.locate proper point inside).val := by
  unfold coverage
  rfl

/-- The generated bounded parameter evaluates the inverse of the original parent graph strip.

The selected child keeps its exact bounded horizontal interval. Both
rational ordinate expressions and the resulting vertical coordinate
are those of the original input strip.
-/
theorem coverage_parameter (slabs : Slabs strip request) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (regular : strip.Regular) (face : Fin 1) (point : Point Rational) (inside : strip.Contains point) :
    (slabs.coverage proper regular face point inside).2.val = strip.inverse.eval point := by
  let selected := slabs.locate proper point inside
  change (slabs.stripAt selected.val).inverse.eval point = strip.inverse.eval point
  rw [inverse_eval (slabs.regularAt regular selected.val) _ selected.property.1,
    inverse_eval regular _ inside.1]
  rfl

/-- Each generated cell has its whole image inside the original declared strip. -/
theorem images (slabs : Slabs strip request) (regular : strip.Regular) :
    CellImages (fun (_ : Fin 1) point => point) (fun _ => strip.Contains) (fun _ => 0)
      (fun cell => (slabs.stripAt cell).box) (fun cell => (slabs.stripAt cell).forward) slabs.word := by
  intro cell member point inside
  let original := slabs.regularAt regular cell
  exact ⟨forward_defined original point ⟨inside.1, inside.2.1⟩,
    slabs.contains_parent cell ((chart original).image_mem point inside)⟩

end Slabs

end Purelib.Geometry.Surfaces.Atlas.GraphStrip
