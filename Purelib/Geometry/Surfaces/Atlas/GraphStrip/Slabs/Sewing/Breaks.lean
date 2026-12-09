module

import Purelib.Data.List.Membership

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Preparation
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Interval.Partition
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Common horizontal breaks for adjoining rational graph strips -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval
open Purelib.Data.Rat.Interval.Bisection (midpoint lower_lt_midpoint midpoint_lt_upper)
open Purelib.Integration.Partition (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)

variable {bankCount : Nat}

/-- Collect the original domains' endpoints and seam requests in original bank order. -/
@[expose] public def commonRequests (strips : Fin bankCount → GraphStrip)
    (seams : Fin bankCount → List Rational) : List Rational :=
  (List.ofFn fun bank : Fin bankCount => bank).flatMap fun bank =>
    (strips bank).horizontal.lower :: (strips bank).horizontal.upper :: seams bank

/-- Each common request reads an actual endpoint or user-proposed cut from an original bank. -/
public theorem mem_commonRequests (strips : Fin bankCount → GraphStrip)
    (seams : Fin bankCount → List Rational) (value : Rational) :
    value ∈ commonRequests strips seams ↔
      ∃ bank, value ∈ (strips bank).horizontal.lower :: (strips bank).horizontal.upper :: seams bank := by
  unfold commonRequests
  constructor
  · intro present
    obtain ⟨bank, _, original⟩ := Flatten.mem_flatMap.mp present
    exact ⟨bank, original⟩
  · rintro ⟨bank, present⟩
    exact Flatten.mem_flatMap.mpr ⟨bank, OfFn.Basic.mem_ofFn.mpr ⟨bank, rfl⟩, present⟩

/-- Prepare a bank on the same horizontal break inventory as every adjacent bank.

The existing slab checker retains each original bank's admitted graph
domain or its typed failure. Each successful bank uses the original
partition rule, discarding requests outside its own horizontal interval.
-/
public def prepareCommon (strips : Fin bankCount → GraphStrip)
    (seams : Fin bankCount → List Rational) (depth : Nat) (bank : Fin bankCount) :
    Check (strips bank) (commonRequests strips seams) depth :=
  prepare (strips bank) (commonRequests strips seams) depth

/-- Every common request in the interior of a successful bank becomes an original slab cut. -/
public theorem retains_common_breaks {strips : Fin bankCount → GraphStrip}
    {seams : Fin bankCount → List Rational} {depth : Nat} {bank : Fin bankCount}
    (saved : Prepared (strips bank) (commonRequests strips seams) depth)
    (value : Rational) (requested : value ∈ commonRequests strips seams)
    (lower : (strips bank).horizontal.lower < value) (upper : value < (strips bank).horizontal.upper) :
    value ∈ saved.slabs.cuts :=
  (saved.slabs.mem_cuts value).mpr ⟨requested, lower, upper⟩

/-- An interior break on a shared graph side appears in both original successful banks.

The two independently checked banks keep their own coverage and graph
descriptions. Their horizontal break belongs to the same original request
inventory, so the same rational endpoint cuts both sides when interior to
both. The later geometric sewing check supplies the actual shared curve.
-/
public theorem shared_break {strips : Fin bankCount → GraphStrip} {seams : Fin bankCount → List Rational}
    {first last : Fin bankCount} {firstDepth lastDepth : Nat}
    (left : Prepared (strips first) (commonRequests strips seams) firstDepth)
    (right : Prepared (strips last) (commonRequests strips seams) lastDepth)
    {value : Rational} (inLeft : value ∈ left.slabs.cuts)
    (lower : (strips last).horizontal.lower < value) (upper : value < (strips last).horizontal.upper) :
    value ∈ right.slabs.cuts :=
  retains_common_breaks right value ((left.slabs.mem_cuts value).mp inLeft).1 lower upper

/-- Each start of an adjacent interval is the initial endpoint or one of its original cuts. -/
private theorem interval_start (finish : Rational) : ∀ (cuts : List Rational) (start : Rational)
    (interval : Interval), interval ∈ Interval.intervalsBetween start finish cuts →
      interval.start = start ∨ interval.start ∈ cuts
  | [], start, interval, present => by
    rcases Membership.mem_cons.mp present with same | impossible
    · exact .inl (congrArg Interval.start same)
    · cases impossible
  | next :: remaining, start, interval, present => by
    rcases Membership.mem_cons.mp present with same | later
    · exact .inl (congrArg Interval.start same)
    · rcases interval_start finish remaining next interval later with first | retained
      · exact .inr (first ▸ List.Mem.head remaining)
      · exact .inr (List.Mem.tail next retained)

/-- Both endpoints of the original adjacent cell occur in the common request list. -/
private theorem common_endpoints {strips : Fin bankCount → GraphStrip} {seams : Fin bankCount → List Rational}
    {depth : Nat} {bank : Fin bankCount} (saved : Prepared (strips bank) (commonRequests strips seams) depth)
    (cell : saved.slabs.Cell) :
    (saved.slabs.stripAt cell).horizontal.lower ∈ commonRequests strips seams ∧
      (saved.slabs.stripAt cell).horizontal.upper ∈ commonRequests strips seams := by
  let part := saved.slabs.intervals[cell.val]'cell.isLt
  let lower := (strips bank).horizontal.lower
  let upper := (strips bank).horizontal.upper
  have held : part ∈ Interval.intervalsBetween lower upper saved.slabs.cuts :=
    saved.slabs.intervals_eq ▸ (show part ∈ saved.slabs.intervals from List.getElem_mem cell.isLt)
  have request (value : Rational) (retained : value ∈ saved.slabs.cuts) :
      value ∈ commonRequests strips seams := ((saved.slabs.mem_cuts value).mp retained).1
  change part.start ∈ commonRequests strips seams ∧ part.finish ∈ commonRequests strips seams
  constructor
  · rcases interval_start upper saved.slabs.cuts lower part held with first | cut
    · exact (mem_commonRequests strips seams _).mpr ⟨bank, first ▸ List.Mem.head _⟩
    · exact request _ cut
  · rcases Interval.intervalsBetween_finish lower upper saved.slabs.cuts part held with last | cut
    · exact (mem_commonRequests strips seams _).mpr ⟨bank, last ▸ List.Mem.tail lower (List.Mem.head _)⟩
    · exact request _ cut

/-- No common request lies strictly inside a generated adjacent cell. -/
private theorem no_common_between {strips : Fin bankCount → GraphStrip} {seams : Fin bankCount → List Rational}
    {depth : Nat} {bank : Fin bankCount} (saved : Prepared (strips bank) (commonRequests strips seams) depth)
    (cell : saved.slabs.Cell) {value : Rational} (requested : value ∈ commonRequests strips seams)
    (lower : (saved.slabs.stripAt cell).horizontal.lower < value)
    (upper : value < (saved.slabs.stripAt cell).horizontal.upper) : False := by
  let part := saved.slabs.intervals[cell.val]'cell.isLt
  have held := saved.slabs.interval_inside part (List.getElem_mem cell.isLt)
  have selected := retains_common_breaks saved value requested
    (held.1.1.trans_lt lower) (upper.trans_le held.2.2)
  exact saved.slabs.no_cut_inside cell selected ⟨lower, upper⟩

/-- Equal retained endpoints determine the same nominal closed rational bounds. -/
private theorem bounds_eq {first last : Bounds} (lower : first.lower = last.lower)
    (upper : first.upper = last.upper) : first = last := by
  cases first
  cases last
  exact (Bounds.mk.injEq _ _ _ _ _ _).mpr ⟨lower, upper⟩

/-- Locate the exact matching horizontal cell of another bank using the original source midpoint.

The source cell lies in the horizontal overlap. The midpoint selects an
actual bounded cell of the second bank through its existing locator.
Both cell endpoints come from the shared break schedule, which prevents
any of them from lying in the strict interior of the other cell.
-/
public def sharedCell {strips : Fin bankCount → GraphStrip} {seams : Fin bankCount → List Rational}
    {first last : Fin bankCount} {firstDepth lastDepth : Nat}
    (left : Prepared (strips first) (commonRequests strips seams) firstDepth)
    (right : Prepared (strips last) (commonRequests strips seams) lastDepth) (origin : left.slabs.Cell)
    (inside : ((left.slabs.stripAt origin).horizontal).Refines (strips last).horizontal) :
    { cell : right.slabs.Cell //
      (right.slabs.stripAt cell).horizontal = (left.slabs.stripAt origin).horizontal } := by
  let source := (left.slabs.stripAt origin).horizontal
  let time := midpoint source
  have proper : source.lower < source.upper :=
    left.slabs.interval_proper (left.slabs.intervals[origin.val]'origin.isLt) (List.getElem_mem origin.isLt)
  have firstBound : source.lower < time := lower_lt_midpoint source proper
  have lastBound : time < source.upper := midpoint_lt_upper source proper
  have parentTime : (strips last).horizontal.Contains time :=
    ⟨inside.1.trans firstBound.le, lastBound.le.trans inside.2⟩
  let point : Point Rational := ⟨time, (strips last).lowerAt time⟩
  have region : (strips last).Contains point :=
    ⟨parentTime, le_refl _, (right.regular.ordered time parentTime).le⟩
  let selected := right.slabs.locate right.proper point region
  let target := (right.slabs.stripAt selected.val).horizontal
  have targetTime : target.Contains time := selected.property.1
  have sourceBreaks := common_endpoints left origin
  have targetBreaks := common_endpoints right selected.val
  have start_before : target.lower ≤ source.lower := by
    apply le_of_not_gt
    intro later
    exact no_common_between left origin targetBreaks.1 later (targetTime.1.trans_lt lastBound)
  have start_after : source.lower ≤ target.lower := by
    apply le_of_not_gt
    intro earlier
    exact no_common_between right selected.val sourceBreaks.1 earlier (firstBound.trans_le targetTime.2)
  have finish_before : target.upper ≤ source.upper := by
    apply le_of_not_gt
    intro later
    exact no_common_between right selected.val sourceBreaks.2 (targetTime.1.trans_lt lastBound) later
  have finish_after : source.upper ≤ target.upper := by
    apply le_of_not_gt
    intro earlier
    exact no_common_between left origin targetBreaks.2 (firstBound.trans_le targetTime.2) earlier
  have matched : target = source :=
    bounds_eq (le_antisymm start_before start_after) (le_antisymm finish_before finish_after)
  exact ⟨selected.val, matched⟩

/-- The actual bottom clock starts at the left and keeps the original lower ordinate parameter. -/
private theorem bottomClock (strip : GraphStrip) (time : Rational) :
    Boundary.parameter strip 0 time =
      ⟨strip.horizontal.lower + time * (strip.horizontal.upper - strip.horizontal.lower), 0⟩ := by
  have same := Boundary.parameter_eq strip 0 time
  have x := congrArg Canonical.re same
  have y := congrArg Canonical.im same
  apply Point.ext
  · change _ = _ at x ⊢
    exact x.trans (by
      change strip.horizontal.lower + (time * (strip.horizontal.upper - strip.horizontal.lower) -
        0 * (0 - 0)) = _
      ring1)
  · change _ = _ at y ⊢
    exact y.trans (by
      change 0 + (time * (0 - 0) + 0 * (strip.horizontal.upper - strip.horizontal.lower)) = _
      ring1)

/-- The actual top clock starts at the right and keeps the original upper ordinate parameter. -/
private theorem topClock (strip : GraphStrip) (time : Rational) :
    Boundary.parameter strip 2 time =
      ⟨strip.horizontal.upper + time * (strip.horizontal.lower - strip.horizontal.upper), 1⟩ := by
  have same := Boundary.parameter_eq strip 2 time
  have x := congrArg Canonical.re same
  have y := congrArg Canonical.im same
  apply Point.ext
  · change _ = _ at x ⊢
    exact x.trans (by
      change strip.horizontal.upper + (time * (strip.horizontal.lower - strip.horizontal.upper) -
        0 * (1 - 1)) = _
      ring1)
  · change _ = _ at y ⊢
    exact y.trans (by
      change 1 + (time * (1 - 1) + 0 * (strip.horizontal.lower - strip.horizontal.upper)) = _
      ring1)

/-- Matching horizontal subintervals and the checked graph identity give exact opposite seam clocks.

The two original charts remain independent. The upper side of the lower
strip and lower side of the upper strip read the same rational point at
opposite unit times. The original denominator domains justify evaluating
the finite coefficient identity along their whole seam.
-/
public theorem horizontalSeam_reverse {below above : GraphStrip} (belowRegular : below.Regular)
    (aboveRegular : above.Regular) (horizontal : below.horizontal = above.horizontal)
    (graphs : below.upper.Identity above.lower) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Boundary.image below 2).eval ⟨time, 0⟩ = (Boundary.image above 0).eval ⟨1 - time, 0⟩ := by
  let x := below.horizontal.upper + time * (below.horizontal.lower - below.horizontal.upper)
  have readLeft := congrArg (fun interval => interval.lower) horizontal
  have readRight := congrArg (fun interval => interval.upper) horizontal
  have timeLower : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have timeUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_direct (le_refl _) lower).trans_eq (by ring1)
  have x_eq : above.horizontal.lower + (1 - time) * (above.horizontal.upper - above.horizontal.lower) = x := by
    rw [← readLeft, ← readRight]
    dsimp only [x]
    ring1
  have inside : below.horizontal.Contains x :=
    Box.coordinate_between ⟨below.horizontal.valid, le_refl _⟩ ⟨le_refl _, below.horizontal.valid⟩ ⟨lower, upper⟩
  have upperInside : above.horizontal.Contains x := horizontal ▸ inside
  rw [Boundary.Side.image_eval belowRegular time lower upper,
    Boundary.Side.image_eval aboveRegular (1 - time) timeLower timeUpper,
    topClock, bottomClock, x_eq, GraphStrip.forward_eval belowRegular _ inside,
    GraphStrip.forward_eval aboveRegular _ upperInside]
  apply Point.ext
  · rfl
  · have equal : below.upperAt x = above.lowerAt x :=
      graphs.eval _ (belowRegular.upperDefined x inside) (aboveRegular.lowerDefined x upperInside)
    change below.lowerAt x + 1 * (below.upperAt x - below.lowerAt x) =
      above.lowerAt x + 0 * (above.upperAt x - above.lowerAt x)
    rw [← equal]
    ring1

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
