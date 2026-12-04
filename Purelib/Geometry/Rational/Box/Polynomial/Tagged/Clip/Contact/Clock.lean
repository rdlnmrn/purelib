module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
-- The port clock reads the original sweep or turn selection.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Forward interior clocks of the original admitted contact arcs -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (saved : ContactPiece cell depth)

/-- A positive boundary tangent follows the signed transverse coordinate of its original entry pivot. -/
@[expose] public def forwardClock : Bool :=
  let entry := saved.port false
  match entry.axis with
  | .x => entry.rising
  | .y => !entry.rising

/-- The entry face gives the exact first clock. -/
@[expose] public def entryClock : Rational := orientedValue saved.forwardClock (saved.port false).clock

/-- The final clock is exact on a sweep and enclosed by the actual adjacent-side root bracket on a turn. -/
@[expose] public def exitClock : Bounds :=
  let entry := saved.port false
  let exit := saved.port true
  let measured := if axisIndex entry.axis = axisIndex exit.axis then
    Interval.Arithmetic.constant exit.clock
  else exit.bracket.interval
  orientedRange saved.forwardClock measured

/-- The full original transverse span in the orientation of the admitted contour. -/
@[expose] public def clockExtent : Bounds :=
  orientedRange saved.forwardClock (axisSpan (saved.port false).axis.other cell.sample.box)

/-- A checked inner clock span, with the original terminal bracket still indexed by its contact piece. -/
public structure Clock where
  /-- The exact entry lies at or before the lower endpoint of the retained exit enclosure. -/
  ordered : saved.entryClock ≤ saved.exitClock.lower
  /-- Both the certain span and uncertain tail remain on the original leaf clock. -/
  within : saved.clockExtent.lower ≤ saved.entryClock ∧ saved.exitClock.upper ≤ saved.clockExtent.upper

/-- The finite clock request retains its exact admitted window or its failed clock comparisons. -/
public inductive ClockCheck
  | admitted (clock : saved.Clock)
  | orderUnresolved (failed : ¬ saved.entryClock ≤ saved.exitClock.lower)
  | extentUnresolved (failed : ¬ (saved.clockExtent.lower ≤ saved.entryClock ∧
      saved.exitClock.upper ≤ saved.clockExtent.upper))

/-- Read the certain original span and keep the entire uncertain exit bracket separately. -/
public def checkClock : saved.ClockCheck :=
  if ordered : saved.entryClock ≤ saved.exitClock.lower then
    if within : saved.clockExtent.lower ≤ saved.entryClock ∧ saved.exitClock.upper ≤ saved.clockExtent.upper then
      .admitted ⟨ordered, within⟩
    else .extentUnresolved within
  else .orderUnresolved ordered

namespace Clock

/-- The certain forward clock runs from the actual entry to the inside edge of the exit enclosure. -/
@[expose] public def span (observed : saved.Clock) : Bounds :=
  ⟨saved.entryClock, saved.exitClock.lower, observed.ordered⟩

/-- The full requested clock, including uncertainty at the original terminal meet. -/
@[expose] public def fullSpan (observed : saved.Clock) : Bounds :=
  ⟨saved.entryClock, saved.exitClock.upper, observed.ordered.trans saved.exitClock.valid⟩

/-- The original coordinate before orienting the clock. -/
@[expose] public def coordinate (time : Rational) : Rational := orientedValue saved.forwardClock time

/-- Any tag on the full original signed clock has its unoriented coordinate in the original leaf. -/
public theorem coordinate_inside (observed : saved.Clock) {time : Rational}
    (inside : (observed.fullSpan saved).Contains time) :
    (axisSpan (saved.port false).axis.other cell.sample.box).Contains (coordinate saved time) := by
  have clock : saved.clockExtent.Contains time :=
    ⟨observed.within.1.trans inside.1, inside.2.trans observed.within.2⟩
  let original := axisSpan (saved.port false).axis.other cell.sample.box
  change (orientedRange saved.forwardClock original).Contains time at clock
  change original.Contains (orientedValue saved.forwardClock time)
  cases direction : saved.forwardClock
  · rw [direction] at clock
    have first := Arithmetic.neg_le_neg_direct clock.2
    have last := Arithmetic.neg_le_neg_direct clock.1
    change -(-original.lower) ≤ -time at first
    change -time ≤ -(-original.upper) at last
    rw [neg_neg] at first last
    exact ⟨first, last⟩
  · rw [direction] at clock
    exact clock

/-- The original rectangular pivot interval is constant along the chosen transverse clock. -/
@[expose] public def pivotSpan : Bounds := axisSpan (saved.port false).axis cell.sample.box

/-- A rational tag at a displayed fiber of the original arc clock. -/
@[expose] public def point (time pivot : Rational) : Canonical :=
  fiberPoint (saved.port false).axis (coordinate saved time) pivot

/-- Original clock and pivot membership place every retained tag in its original leaf. -/
public theorem point_inside (observed : saved.Clock) {time pivot : Rational}
    (clockInside : (observed.fullSpan saved).Contains time) (pivotInside : (pivotSpan saved).Contains pivot) :
    cell.sample.box.Contains (point saved time pivot) :=
  fiberPoint_mem (coordinate_inside saved observed clockInside) pivotInside

/-- A retained fiber interval is a parameter box with its exact fixed original transverse coordinate. -/
@[expose] public def fiberBox (time : Rational) (pivot : Bounds) : Box :=
  let transverse := coordinate saved time
  match (saved.port false).axis with
  | .x => ⟨pivot.lower, pivot.upper, transverse, transverse, pivot.valid, le_rfl⟩
  | .y => ⟨transverse, transverse, pivot.lower, pivot.upper, le_rfl, pivot.valid⟩

/-- The retained pivot interval encloses its original fiber-point observation. -/
public theorem fiberBox_contains {time parameter : Rational} {pivot : Bounds} (inside : pivot.Contains parameter) :
    (fiberBox saved time pivot).Contains (point saved time parameter) := by
  simp only [fiberBox, point, fiberPoint]
  cases (saved.port false).axis
  · exact ⟨inside.1, inside.2, le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl, inside.1, inside.2⟩

/-- The retained fiber parameter box stays inside its original contact leaf. -/
public theorem fiberBox_inside (observed : saved.Clock) {time : Rational} {pivot : Bounds}
    (clockInside : (observed.fullSpan saved).Contains time) (within : pivot.Refines (pivotSpan saved))
    {tag : Canonical} (inside : (fiberBox saved time pivot).Contains tag) : cell.sample.box.Contains tag := by
  have across := coordinate_inside saved observed clockInside
  simp only [fiberBox, pivotSpan] at within inside
  cases selected : (saved.port false).axis <;> rw [selected] at across within inside
  · exact ⟨within.1.trans inside.1, inside.2.1.trans within.2,
      across.1.trans inside.2.2.1, inside.2.2.2.trans across.2⟩
  · exact ⟨across.1.trans inside.1, inside.2.1.trans across.2,
      within.1.trans inside.2.2.1, inside.2.2.2.trans within.2⟩

/-- The actual original clipping evaluator on this fiber. -/
@[expose] public def value (time pivot : Rational) : Rational :=
  fiberValue model (saved.port false).axis (saved.port false).rising (coordinate saved time) pivot

/-- The original oriented clip value strictly increases along a contained pivot fiber. -/
public theorem strict_mono (observed : saved.Clock) {time first last : Rational}
    (clockInside : (observed.fullSpan saved).Contains time)
    (firstInside : (pivotSpan saved).Contains first) (lastInside : (pivotSpan saved).Contains last)
    (before : first < last) : value saved time first < value saved time last := by
  have across := coordinate_inside saved observed clockInside
  cases saved with
  | sweep axis arc => exact arc.sweep.strict_mono across firstInside lastInside before
  | turn cut =>
    simp only [value, pivotSpan, ContactPiece.port] at across firstInside lastInside ⊢
    generalize cut.turn.entryAxis = axis at across firstInside lastInside ⊢
    cases axis
    · exact cut.turn.horizontal.ranges.oriented_lt _ cut.turn.horizontal.regular across firstInside lastInside before
    · exact cut.turn.vertical.ranges.oriented_lt _ cut.turn.vertical.regular across firstInside lastInside before

set_option genInjectivity false in
/-- A retained original interior root bracket or the exact two observations that failed to straddle zero. -/
public inductive FiberCheck (time : Rational) (rootDepth : Nat)
  | bracketed (bracket : Bracket (value saved time) 0)
      (within : bracket.interval.Refines (pivotSpan saved))
  | unresolved (lower upper : Rational)
      (lower_eq : lower = value saved time (pivotSpan saved).lower)
      (upper_eq : upper = value saved time (pivotSpan saved).upper)
      (failed : ¬ (lower ≤ 0 ∧ 0 ≤ upper))

/-- Bracket one genuine transverse fiber from its two original pivot face values. -/
@[expose] public def checkFiber (time : Rational) (rootDepth : Nat) : FiberCheck saved time rootDepth :=
  let pivot := pivotSpan saved
  let lower := value saved time pivot.lower
  let upper := value saved time pivot.upper
  if signs : lower ≤ 0 ∧ 0 ≤ upper then
    let original := Bracket.ofValues pivot lower upper rfl rfl signs.1 signs.2
    .bracketed (Bracket.latest (original.refine rootDepth)) (original.refine_latest_refines rootDepth)
  else .unresolved lower upper rfl rfl signs

/-- Any actual original root on the fiber belongs to the retained root enclosure. -/
public theorem root_inside (observed : saved.Clock) {time pivot : Rational}
    (clockInside : (observed.fullSpan saved).Contains time) (pivotInside : (pivotSpan saved).Contains pivot)
    (zero : value saved time pivot = 0) (bracket : Bracket (value saved time) 0)
    (within : bracket.interval.Refines (pivotSpan saved)) : bracket.interval.Contains pivot := by
  have first : (pivotSpan saved).Contains bracket.interval.lower :=
    ⟨within.1, bracket.interval.valid.trans within.2⟩
  have last : (pivotSpan saved).Contains bracket.interval.upper :=
    ⟨within.1.trans bracket.interval.valid, within.2⟩
  constructor
  · apply Arithmetic.le_of_not_gt_direct
    intro early
    have ordered := strict_mono saved observed clockInside pivotInside first early
    rw [zero, ← bracket.lower_eq] at ordered
    exact ordered.2 bracket.below
  · apply Arithmetic.le_of_not_gt_direct
    intro late
    have ordered := strict_mono saved observed clockInside last pivotInside late
    rw [zero, ← bracket.upper_eq] at ordered
    exact ordered.2 bracket.above

end Clock

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece
