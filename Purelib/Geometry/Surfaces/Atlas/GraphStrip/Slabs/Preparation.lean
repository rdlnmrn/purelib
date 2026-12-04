module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Checked slab generation for the original graph-strip input -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Preparation

set_option genInjectivity false in
/-- A checked original strip and the slabs of its original seam request.

The same successful finite inspection supplies all graph domains and
order evidence. The original horizontal width is strict, and the slab
bank retains its exact original cut constructor.
-/
public structure Prepared (strip : GraphStrip) (cuts : List Rational) (depth : Nat) where
  /-- The successful inspection retains all original bounded checks. -/
  inspection : Attempt strip depth
  /-- Each actual original obligation paid its test. -/
  paid : ∀ index flag, (inspection.rows.get index).Paid flag
  /-- The original horizontal extents have positive separation. -/
  proper : strip.horizontal.lower < strip.horizontal.upper
  /-- The original seam-split bank. -/
  slabs : Slabs strip cuts
  /-- The actual supplied seam list determines the same retained slab bank. -/
  slabs_eq : slabs = Slabs.ofCuts strip cuts proper

namespace Prepared

variable {strip : GraphStrip} {cuts : List Rational} {depth : Nat}

/-- Use the successful inspection unchanged when generating the original seam slabs. -/
public def ofInspection (inspection : Attempt strip depth)
    (paid : ∀ index flag, (inspection.rows.get index).Paid flag)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (cuts : List Rational) :
    Prepared strip cuts depth :=
  ⟨inspection, paid, proper, Slabs.ofCuts strip cuts proper, rfl⟩

/-- The same original strip has admitted domains and positive vertical height. -/
public theorem regular (prepared : Prepared strip cuts depth) : strip.Regular :=
  prepared.inspection.regular prepared.paid

/-- The original child retains the actual admitted graph domains and order. -/
public theorem regularAt (prepared : Prepared strip cuts depth) (cell : prepared.slabs.Cell) :
    (prepared.slabs.stripAt cell).Regular :=
  prepared.slabs.regularAt prepared.regular cell

/-- Locate a physical point with the original seam occurrence order and bounded inverse. -/
public def coverage (prepared : Prepared strip cuts depth) :=
  prepared.slabs.coverage prepared.proper prepared.regular

/-- The checked reader evaluates the bounded inverse of the exact original parent strip. -/
public theorem coverage_parameter (prepared : Prepared strip cuts depth)
    (face : Fin 1) (point : Point Rational) (inside : strip.Contains point) :
    (prepared.coverage face point inside).2.val = strip.inverse.eval point :=
  prepared.slabs.coverage_parameter prepared.proper prepared.regular face point inside

/-- Reuse the successful original strip inspection when addressing its four unsplit exterior sides. -/
public def uncut (checked : Prepared strip cuts depth) : Prepared strip [] depth :=
  Prepared.ofInspection checked.inspection checked.paid checked.proper []

/-- The original horizontal extent is exactly the only interval of the uncut bank. -/
private theorem uncut_intervals (checked : Prepared strip cuts depth) :
    checked.uncut.slabs.intervals = [⟨strip.horizontal.lower, strip.horizontal.upper⟩] := by
  rw [checked.uncut.slabs_eq]
  exact ofCuts_nil_intervals _ _

/-- The original four sides belong to the single bounded uncut region. -/
public def uncutCell (checked : Prepared strip cuts depth) : checked.uncut.slabs.Cell :=
  ⟨0, by rw [checked.uncut_intervals]; exact Nat.zero_lt_succ 0⟩

/-- Read the original strip back from its own four unsplit exterior sides. -/
public theorem uncut_strip (checked : Prepared strip cuts depth) :
    checked.uncut.slabs.stripAt checked.uncutCell = strip := by
  let selected := checked.uncutCell
  have interval : (checked.uncut.slabs.intervals[selected.val]'selected.isLt) =
      ⟨strip.horizontal.lower, strip.horizontal.upper⟩ :=
    List.getElem_of_eq (i := 0) checked.uncut_intervals selected.isLt
  have lower := congrArg Purelib.Integration.Partition.Interval.start interval
  have upper := congrArg Purelib.Integration.Partition.Interval.finish interval
  have horizontal : (checked.uncut.slabs.stripAt selected).horizontal = strip.horizontal := by
    have bounds {left right : Purelib.Data.Rat.Interval.Bounds}
        (lower_eq : left.lower = right.lower) (upper_eq : left.upper = right.upper) : left = right := by
      cases left
      cases right
      cases lower_eq
      cases upper_eq
      rfl
    exact bounds lower upper
  have readings {left right : GraphStrip} (bounds : left.horizontal = right.horizontal)
      (lower_eq : left.lower = right.lower) (upper_eq : left.upper = right.upper) : left = right := by
    cases left
    cases right
    cases bounds
    cases lower_eq
    cases upper_eq
    rfl
  exact readings horizontal rfl rfl

/-- The only uncut chart has exactly the independently declared original region. -/
public theorem uncut_contains (checked : Prepared strip cuts depth) (point : Point Rational)
    (inside : (checked.uncut.slabs.stripAt checked.uncutCell).Contains point) :
    strip.Contains point := checked.uncut_strip ▸ inside

end Prepared

set_option genInjectivity false in
/-- A proposed graph strip either produces admitted slabs or retains a typed failed condition. -/
public inductive Check (strip : GraphStrip) (cuts : List Rational) (depth : Nat)
  /-- The original horizontal interval has equal endpoints. -/
  | zeroWidth (horizontal : Bounds) (same : horizontal = strip.horizontal)
      (equal : horizontal.lower = horizontal.upper)
  /-- The original graph strip and its original seam slab bank are admitted. -/
  | ready (actual : Prepared strip cuts depth)
  /-- One original sampled endpoint witnesses a denominator or vertical-order violation. -/
  | invalid (attempt : Attempt strip depth) (index : Fin attempt.intervals.length) (witness : Violation strip)
      (original : attempt.violation? index = some witness)
  /-- The original proposed depth ends with an exhaustive unpaid-margin report. -/
  | inconclusive (attempt : Attempt strip depth) (report : DepthExhausted attempt)

/-- Check the original horizontal extent before attempting and generating the seam slabs.

A zero-width domain retains the exact original bounds and the equality
of their displayed endpoints. Positive width admits the same bounded
axis inspection, whose success is the admission used by the slab reader.
-/
public def prepare (strip : GraphStrip) (cuts : List Rational) (depth : Nat) : Check strip cuts depth :=
  if proper : strip.horizontal.lower < strip.horizontal.upper then
    match GraphStrip.Preparation.check strip depth with
    | ⟨attempt, .certified paid⟩ => .ready (Prepared.ofInspection attempt paid proper cuts)
    | ⟨attempt, .invalid index witness original⟩ => .invalid attempt index witness original
    | ⟨attempt, .inconclusive report⟩ => .inconclusive attempt report
  else .zeroWidth strip.horizontal rfl (Basic.le_antisymm _ _ strip.horizontal.valid
    (Arithmetic.le_of_not_gt_direct proper))

/-- Carried actual margins and strict horizontal separation directly prepare the original seam slabs. -/
public def prepareOfBounds {strip : GraphStrip} {tables : Tables strip} (bounds : UniformBounds tables)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (cuts : List Rational) :
    (depth : Nat) × Prepared strip cuts depth :=
  let selected := bounds.prepare
  ⟨selected.1, Prepared.ofInspection selected.2.1 selected.2.2.down proper cuts⟩

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
