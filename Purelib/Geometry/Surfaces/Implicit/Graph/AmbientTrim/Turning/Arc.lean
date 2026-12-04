module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Range
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Interval.Width

/-! # Interior readings and terminal allowances of the original implicit arcs -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (add_contains mul mul_contains scale)
open Interval.Bisection (Bracket midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}
variable (piece : ContactPiece cell depth)

/-- One original quadrature cell and its actual pivot fiber check at the retained tag. -/
public abbrev ContactFiberRow (rootDepth : Nat) :=
  Σ interval : ClockCell, ContactPiece.Clock.FiberCheck piece interval.start rootDepth

/-- Read the original interior clock partition and keep every fiber attempt in order. -/
public def contactFiberRows (clock : piece.Clock) (clockDepth rootDepth : Nat) :
    List (ContactFiberRow piece rootDepth) :=
  (ClockCell.dyadic (clock.span piece) clockDepth).map fun interval =>
    ⟨interval, ContactPiece.Clock.checkFiber piece interval.start rootDepth⟩

/-- Read the actual signed geodesic contribution of an original interior fiber observation. -/
public def contactFiberRowTurning (height : Sparse Rational 2) (grid : Quadrature) {rootDepth : Nat}
    (row : ContactFiberRow piece rootDepth) : Option Rational :=
  match row.2 with
  | .bracketed bracket _ =>
    some (row.1.signedLength * contactClockTurning height piece grid
      (ContactPiece.Clock.point piece row.1.start (midpoint bracket.interval)))
  | .unresolved .. => none

/-- Sum the retained original tagged contributions when every original fiber was bracketed. -/
public def contactFiberReading (height : Sparse Rational 2) (grid : Quadrature) {rootDepth : Nat}
    (rows : List (ContactFiberRow piece rootDepth)) : Option Rational :=
  rows.foldr (fun row remaining => do
    let observed ← contactFiberRowTurning piece height grid row
    let rest ← remaining
    pure (observed + rest)) (some 0)

/-- Enclose the actual geodesic rate across one original finite pivot bracket. -/
public def contactFiberTurningRange (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    {time : Rational} (clockInside : (clock.fullSpan piece).Contains time)
    (bracket : Bracket (ContactPiece.Clock.value piece time) 0)
    (within : bracket.interval.Refines (ContactPiece.Clock.pivotSpan piece)) :
    {range : Bounds // ∀ pivot, bracket.interval.Contains pivot →
      range.Contains (contactClockTurning height piece grid (ContactPiece.Clock.point piece time pivot))} :=
  let enclosed := contactTurningRange height piece grid (ContactPiece.Clock.fiberBox piece time bracket.interval)
    (fun _ member => ContactPiece.Clock.fiberBox_inside piece clock clockInside within member)
  ⟨enclosed.val, fun _ member => enclosed.property _ (ContactPiece.Clock.fiberBox_contains piece member)⟩

/-- An exact original root reading differs from the retained sampled rate by at most its rational rate width.

The enclosure covers every parameter of the same bracket. This theorem
also identifies the appropriate enclosure whenever an original fiber root
can be read exactly. No rational root is required to construct the bound.
-/
public theorem contactFiberTurning_defect (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    {time pivot : Rational} (clockInside : (clock.fullSpan piece).Contains time)
    (pivotInside : (ContactPiece.Clock.pivotSpan piece).Contains pivot)
    (zero : ContactPiece.Clock.value piece time pivot = 0)
    (bracket : Bracket (ContactPiece.Clock.value piece time) 0)
    (within : bracket.interval.Refines (ContactPiece.Clock.pivotSpan piece)) :
    let enclosed := contactFiberTurningRange piece height grid clock clockInside bracket within
    let sampled := ContactPiece.Clock.point piece time (midpoint bracket.interval)
    let actual := ContactPiece.Clock.point piece time pivot
    Fraction.abs (contactClockTurning height piece grid sampled - contactClockTurning height piece grid actual) ≤
      enclosed.val.width := by
  dsimp only
  let enclosed := contactFiberTurningRange piece height grid clock clockInside bracket within
  exact Bounds.abs_sub_le_width
    (enclosed.property _ ⟨lower_le_midpoint _, midpoint_le_upper _⟩)
    (enclosed.property _ (ContactPiece.Clock.root_inside piece clock clockInside pivotInside zero bracket within))

/-- Extend original admitted tags to a total proof-only function on the clock. -/
private def fiberTag (rootDepth : Nat) (time : Rational) : Canonical :=
  let parameter := match ContactPiece.Clock.checkFiber piece time rootDepth with
    | .bracketed bracket _ => midpoint bracket.interval
    | .unresolved .. => (ContactPiece.Clock.pivotSpan piece).lower
  ContactPiece.Clock.point piece time parameter

/-- Each actual selected root tag remains in the original leaf. -/
private theorem fiberTag_inside (clock : piece.Clock) (rootDepth : Nat) {time : Rational}
    (inside : (clock.span piece).Contains time) : cell.sample.box.Contains (fiberTag piece rootDepth time) := by
  have clockInside : (clock.fullSpan piece).Contains time := ⟨inside.1, inside.2.trans piece.exitClock.valid⟩
  apply ContactPiece.Clock.point_inside piece clock clockInside
  split
  · next bracket within _ => exact ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
  · exact ⟨le_rfl, (ContactPiece.Clock.pivotSpan piece).valid⟩

/-- A successful original row fold is its ordinary signed tagged reading on those exact rows. -/
private theorem retainedFiberReading_eq (height : Sparse Rational 2) (grid : Quadrature) (rootDepth : Nat) :
    ∀ (parts : List ClockCell) (total : Rational),
      contactFiberReading piece height grid (parts.map fun interval =>
        ⟨interval, ContactPiece.Clock.checkFiber piece interval.start rootDepth⟩) = some total →
      total = ClockCell.taggedReading parts
        (fun time => contactClockTurning height piece grid (fiberTag piece rootDepth time))
  | [], total, actual => (Option.some.inj actual).symm
  | interval :: tail, total, actual => by
    let remaining := contactFiberReading piece height grid (tail.map fun current =>
      ⟨current, ContactPiece.Clock.checkFiber piece current.start rootDepth⟩)
    change (do
      let value ← contactFiberRowTurning piece height grid
        ⟨interval, ContactPiece.Clock.checkFiber piece interval.start rootDepth⟩
      let rest ← remaining
      pure (value + rest)) = some total at actual
    unfold contactFiberRowTurning at actual
    dsimp only at actual
    cases checked : ContactPiece.Clock.checkFiber piece interval.start rootDepth with
    | unresolved lower upper lower_eq upper_eq failed =>
      rw [checked] at actual
      cases actual
    | bracketed bracket within =>
      rw [checked] at actual
      cases paid : remaining with
      | none =>
        rw [paid] at actual
        cases actual
      | some rest =>
        rw [paid] at actual
        have tailValue := retainedFiberReading_eq height grid rootDepth tail rest paid
        apply (Option.some.inj actual).symm.trans
        change interval.signedLength * contactClockTurning height piece grid
            (ContactPiece.Clock.point piece interval.start (midpoint bracket.interval)) + rest =
          interval.signedLength * contactClockTurning height piece grid (fiberTag piece rootDepth interval.start) +
            ClockCell.taggedReading tail
              (fun time => contactClockTurning height piece grid (fiberTag piece rootDepth time))
        rw [tailValue, fiberTag, checked]

/-- The signed reading of any accepted original contact tags lies in its span-weighted pointwise bounds. -/
public theorem contactClockReading_bounds (height : Sparse Rational 2) (grid : Quadrature) (span : Bounds)
    (clockDepth : Nat) (tag : Rational → Canonical)
    (inside : ∀ time, span.Contains time → cell.sample.box.Contains (tag time)) :
    let range := (contactTurningRange height piece grid cell.sample.box (fun _ member => member)).val
    let reading := ClockCell.taggedReading (ClockCell.dyadic span clockDepth)
      (fun time => contactClockTurning height piece grid (tag time))
    span.width * range.lower ≤ reading ∧ reading ≤ span.width * range.upper := by
  dsimp only
  apply (ClockCell.dyadic_chain span clockDepth).taggedReading_bounds (ClockCell.dyadic_ordered span clockDepth)
  intro interval member
  exact (contactTurningRange height piece grid cell.sample.box (fun _ place => place)).property _
    (inside _ (ClockCell.dyadic_contained span clockDepth member).1)

/-- The uncertain final subarc pays no more than the enclosed time width times the signed rate range.

The main term uses the exact width from the original entry to the
inside marker. The added tail has any width between zero and the
original terminal bracket width. The same signed coefficient range
controls both terms.
-/
@[expose] public def contactArcTurningEnclosure (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) : Bounds :=
  let range := (contactTurningRange height piece grid cell.sample.box (fun _ member => member)).val
  let tail := piece.exitClock
  Interval.Arithmetic.add (scale (clock.span piece).width range)
    (mul ⟨0, tail.width, tail.width_nonneg⟩ range)

/-- The original bounded central and terminal readings belong to the same rational enclosure.

The terminal schedule may start and end anywhere inside the retained
original exit bracket. In particular, it may continue from the inside
marker to any enclosed terminal coordinate. The bound tolerates both
positive and negative curvature without assuming a sign.
-/
public theorem contactArcTurningEnclosure_contains (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) (mainDepth tailDepth : Nat) (mainTag tailTag : Rational → Canonical)
    (central : ∀ time, (clock.span piece).Contains time → cell.sample.box.Contains (mainTag time))
    (tail : Bounds) (retained : tail.Refines piece.exitClock)
    (terminal : ∀ time, tail.Contains time → cell.sample.box.Contains (tailTag time)) :
    (contactArcTurningEnclosure piece height grid clock).Contains
      (ClockCell.taggedReading (ClockCell.dyadic (clock.span piece) mainDepth)
          (fun time => contactClockTurning height piece grid (mainTag time)) +
        ClockCell.taggedReading (ClockCell.dyadic tail tailDepth)
          (fun time => contactClockTurning height piece grid (tailTag time))) := by
  let span := clock.span piece
  let range := (contactTurningRange height piece grid cell.sample.box (fun _ member => member)).val
  have first := contactClockReading_bounds piece height grid span mainDepth mainTag central
  have last := contactClockReading_bounds piece height grid tail tailDepth tailTag terminal
  have mainRange : (scale span.width range).Contains
      (ClockCell.taggedReading (ClockCell.dyadic span mainDepth)
        (fun time => contactClockTurning height piece grid (mainTag time))) :=
    ⟨(Basic.min_le_left _ _).trans first.1, first.2.trans (Basic.le_max_right _ _)⟩
  let widthRange : Bounds := ⟨0, piece.exitClock.width, piece.exitClock.width_nonneg⟩
  have width : tail.width ≤ piece.exitClock.width := Arithmetic.sub_le_sub_direct retained.2 retained.1
  have widthContains : widthRange.Contains tail.width := ⟨tail.width_nonneg, width⟩
  have lower := mul_contains widthRange range widthContains (show range.Contains range.lower from ⟨le_rfl, range.valid⟩)
  have upper := mul_contains widthRange range widthContains (show range.Contains range.upper from ⟨range.valid, le_rfl⟩)
  have tailRange : (mul widthRange range).Contains
      (ClockCell.taggedReading (ClockCell.dyadic tail tailDepth)
        (fun time => contactClockTurning height piece grid (tailTag time))) :=
    ⟨lower.1.trans last.1, last.2.trans upper.2⟩
  exact add_contains _ _ mainRange tailRange

/-- A successful original numerical arc reading and any remaining original terminal term satisfy the enclosure.

The success premise is the actual stored fiber fold. The terminal
span can have width zero when only the observed central sum is needed.
-/
public theorem contactFiberReading_paid (height : Sparse Rational 2) (grid : Quadrature) (clock : piece.Clock)
    (clockDepth rootDepth tailDepth : Nat) (total : Rational)
    (observed : contactFiberReading piece height grid (contactFiberRows piece clock clockDepth rootDepth) = some total)
    (tail : Bounds) (retained : tail.Refines piece.exitClock) (tailTag : Rational → Canonical)
    (terminal : ∀ time, tail.Contains time → cell.sample.box.Contains (tailTag time)) :
    (contactArcTurningEnclosure piece height grid clock).Contains
      (total + ClockCell.taggedReading (ClockCell.dyadic tail tailDepth)
        (fun time => contactClockTurning height piece grid (tailTag time))) := by
  have reading := retainedFiberReading_eq piece height grid rootDepth
    (ClockCell.dyadic (clock.span piece) clockDepth) total observed
  rw [reading]
  exact contactArcTurningEnclosure_contains piece height grid clock clockDepth tailDepth
    (fiberTag piece rootDepth) tailTag (fun _ member => fiberTag_inside piece clock rootDepth member)
    tail retained terminal

end Purelib.Geometry.Surfaces.Implicit.Graph
