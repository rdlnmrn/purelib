module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindowAreaCartesian
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockSplit
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockSupport
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.AreaBounds
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement
import Purelib.Data.List.Rat.Linear
import Purelib.Integration.Partition.Interval.Reading.Split
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Independent original Gaussian area across the central rectangle and actual terminal bracket -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.List.Rat.Linear (sum_congr sum_zero)
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_of_nonnegative abs_neg_direct abs_mul_direct)
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (afterExit exitAreaMesh pivotSpan point tubeBox)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}

/-- The three independent meshes of the exact original contact leaf add its original physical Gaussian mask. -/
public theorem periodContactLeafArea_eq_windows (piece : ContactPiece cell contactDepth) (clock : piece.Clock)
    (height : Sparse Rational 2) (grid : Quadrature) (centralDepth ribbonDepth tailDepth : Nat) :
    (exitAreaMesh piece clock centralDepth ribbonDepth tailDepth).reading
        (fun tag => if clipValue model tag ≤ 0 then graphGaussianPeriodSource height grid tag else 0) =
      (periodWindowCartesianMaskArea piece (clock.span piece) height grid centralDepth +
        periodWindowCartesianMaskArea piece piece.exitClock height grid ribbonDepth) +
      periodWindowCartesianMaskArea piece (afterExit piece clock) height grid tailDepth :=
  ContactPiece.Clock.exitAreaMesh_reading piece clock centralDepth ribbonDepth tailDepth _

/-- Read the genuine full chart or zero beyond the original turn, at its exact physical Cartesian tags. -/
@[expose] public def periodTurnFarArea (turn : ContactTurn.AtDepth cell contactDepth)
    (clock : (ContactPiece.turn turn).Clock)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) : Rational :=
  let piece := ContactPiece.turn turn
  if turn.turn.keptCorner then 0
  else (Mesh.uniform (tubeBox piece (afterExit piece clock) (pivotSpan piece)) depth).reading
    (graphGaussianPeriodSource height grid)

/-- Only one original transverse starting column can charge an endpoint value of the true tail mask. -/
public def periodTurnFarAllowance (turn : ContactTurn.AtDepth cell contactDepth)
    (clock : (ContactPiece.turn turn).Clock) (height : Sparse Rational 2) (depth : Nat) : Rational :=
  let piece := ContactPiece.turn turn
  if piece.forwardClock then
    ((afterExit piece clock).width * (1 / 2 : Rational) ^ depth) *
      ((pivotSpan piece).width * graphGaussianCeiling height cell.sample.box)
  else 0

/-- Subtraction retains the exact signed tag function and weights of each original interval. -/
private theorem reading_sub (cells : List Cell) (first last : Rational → Rational) :
    Cell.taggedReading cells first - Cell.taggedReading cells last =
      Cell.taggedReading cells (fun t => first t - last t) := by
  calc
    _ = Cell.taggedReading cells (fun t => (-1 : Rational) * last t + first t) := by
      rw [Cell.taggedReading_linear]
      ring1
    _ = _ := Cell.taggedReading_congr cells (fun cell _ => by ring1)

/-- Inverting either physical orientation recovers the actual native signed clock. -/
private theorem physicalClock (forward : Bool) {span : Bounds} {time : Rational}
    (inside : (orientedRange forward span).Contains time) :
    span.Contains (orientedValue forward time) := by
  cases forward
  · have first := Arithmetic.neg_le_neg_direct inside.2
    have last := Arithmetic.neg_le_neg_direct inside.1
    change -(-span.lower) ≤ -time at first
    change -time ≤ -(-span.upper) at last
    rw [neg_neg] at first last
    exact ⟨first, last⟩
  · exact inside

/-- Twice orienting the original physical time returns the same tag. -/
private theorem physicalClock_twice (forward : Bool) (time : Rational) :
    orientedValue forward (orientedValue forward time) = time := by
  cases forward
  · exact neg_neg _
  · rfl

/-- Two exact restrictions of the same value differ by at most that value's magnitude. -/
private theorem maskDifference_le (value : Rational) (active : Prop) [Decidable active]
    (empty : Bool) {ceiling : Rational} (paid : Fraction.abs value ≤ ceiling) :
    Fraction.abs ((if active then value else 0) - (if empty then 0 else value)) ≤ ceiling := by
  have zero : Fraction.abs (0 : Rational) ≤ ceiling :=
    (show Fraction.abs (0 : Rational) = 0 by decide +kernel).trans_le
      ((Arithmetic.abs_nonneg_direct value).trans paid)
  by_cases selected : active
  · rw [ite_eq_left selected]
    cases empty
    · change Fraction.abs (value - value) ≤ ceiling
      exact (show value - value = 0 by ring1) ▸ zero
    · change Fraction.abs (value - 0) ≤ ceiling
      rw [show value - 0 = value by ring1]
      exact paid
  · rw [ite_eq_right selected]
    cases empty
    · change Fraction.abs (0 - value) ≤ ceiling
      rw [show 0 - value = -value by ring1, abs_neg_direct]
      exact paid
    · change Fraction.abs ((0 : Rational) - 0) ≤ ceiling
      exact zero

/-- Read the actual whole or empty Cartesian rectangle on the original graph tags. -/
@[expose] public def periodWindowWholeArea (piece : ContactPiece cell contactDepth) (window : Bounds)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) (empty : Bool) : Rational :=
  (Mesh.uniform (tubeBox piece window (pivotSpan piece)) depth).reading
    (fun tag => if empty then 0 else graphGaussianPeriodSource height grid tag)

/-- The true terminal mask can differ from a whole or empty ribbon only by its actual content times a source bound. -/
public theorem periodWindowMask_sub_whole_le (piece : ContactPiece cell contactDepth) (window : Bounds)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) (empty : Bool) :
    let box := tubeBox piece window (pivotSpan piece)
    Fraction.abs (periodWindowCartesianMaskArea piece window height grid depth -
        periodWindowWholeArea piece window height grid depth empty) ≤
      boxContent box * graphGaussianCeiling height box :=
  (Mesh.uniform (tubeBox piece window (pivotSpan piece)) depth).reading_sub_le _ _ (fun tag inside =>
    maskDifference_le _ (clipValue model tag ≤ 0) empty (graphGaussianPeriodSource_abs_le height grid _ inside))

/-- A represented empty ribbon has exactly zero signed reading. -/
public theorem periodWindowWholeArea_empty_eq (piece : ContactPiece cell contactDepth) (window : Bounds)
    (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    periodWindowWholeArea piece window height grid depth true = 0 := by
  let mesh := Mesh.uniform (tubeBox piece window (pivotSpan piece)) depth
  change mesh.reading (fun _ => 0) = 0
  have bound := mesh.reading_between (fun _ => 0) 0 0 (fun _ _ => ⟨le_rfl, le_rfl⟩)
  rw [Fraction.Field.zero_mul_direct] at bound
  exact Basic.le_antisymm _ _ bound.2 bound.1

/-- The weak original mask on the far tail differs from the retained whole or empty rectangle only at its first column.

The area bound is weighted by the actual shrinking cell width. When
the physical tags run back towards the exit, a tag at that last
endpoint has zero weight in the original Cartesian rule.
-/
public theorem periodTurnFarMask_sub_area_le (turn : ContactTurn.AtDepth cell contactDepth)
    (clock : (ContactPiece.turn turn).Clock) (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    let piece := ContactPiece.turn turn
    Fraction.abs (periodWindowCartesianMaskArea piece (afterExit piece clock) height grid depth -
        periodTurnFarArea turn clock height grid depth) ≤ periodTurnFarAllowance turn clock height depth := by
  let piece := ContactPiece.turn turn
  let tail := afterExit piece clock
  let pivot := pivotSpan piece
  let across := orientedRange piece.forwardClock tail
  let density := graphGaussianPeriodSource height grid
  let full (tag : Canonical) := if turn.turn.keptCorner then 0 else density tag
  let mask (tag : Canonical) := if clipValue model tag ≤ 0 then density tag else 0
  let atTag (time parameter : Rational) := fiberPoint (piece.port false).axis time parameter
  let cells := Cell.dyadic pivot depth
  let row (source : Canonical → Rational) (time : Rational) :=
    Cell.taggedReading cells (fun t => source (atTag time t))
  let difference (time : Rational) := Cell.taggedReading cells (fun t =>
    mask (atTag time t) - full (atTag time t))
  have full_eq : periodTurnFarArea turn clock height grid depth = Cell.taggedReading (Cell.dyadic across depth)
      (row full) := by
    let tree := Mesh.uniform (tubeBox piece tail pivot) depth
    have reference : periodTurnFarArea turn clock height grid depth = tree.reading full := by
      unfold periodTurnFarArea
      dsimp only [piece, tail, pivot, density, full, tree]
      cases turn.turn.keptCorner with
      | false => rfl
      | true =>
        change 0 = tree.reading (fun _ => 0)
        have bounds := tree.reading_between (fun _ => 0) 0 0 (fun _ _ => ⟨le_rfl, le_rfl⟩)
        rw [Fraction.Field.zero_mul_direct] at bounds
        exact Basic.le_antisymm _ _ bounds.1 bounds.2
    exact reference.trans (window_reading_eq_rows piece tail depth full)
  have mask_eq : periodWindowCartesianMaskArea piece tail height grid depth =
      Cell.taggedReading (Cell.dyadic across depth) (row mask) :=
    window_reading_eq_rows piece tail depth mask
  have diff_eq : periodWindowCartesianMaskArea piece tail height grid depth -
        periodTurnFarArea turn clock height grid depth = Cell.taggedReading (Cell.dyadic across depth) difference := by
    rw [mask_eq, full_eq, reading_sub]
    apply Cell.taggedReading_congr
    intro column _
    exact reading_sub cells _ _
  have nativeTime {time : Rational} (inside : across.Contains time) :
      piece.clockExtent.Contains (orientedValue piece.forwardClock time) := by
    have signed := physicalClock piece.forwardClock inside
    exact ⟨clock.within.1.trans (clock.ordered.trans (piece.exitClock.valid.trans signed.1)), signed.2⟩
  have sourceTag (time parameter : Rational) :
      point piece (orientedValue piece.forwardClock time) parameter = atTag time parameter := by
    unfold point atTag
    change fiberPoint _ (orientedValue piece.forwardClock (orientedValue piece.forwardClock time)) parameter = _
    rw [physicalClock_twice]
  have belongs {time parameter : Rational} (inside : across.Contains time) (pivotInside : pivot.Contains parameter) :
      cell.sample.box.Contains (atTag time parameter) := by
    have inTube := ContactPiece.Clock.tubeBox_contains piece (nativeTime inside) pivotInside
    rw [ContactPiece.Clock.tubeBox_clockExtent_eq piece, sourceTag] at inTube
    exact inTube
  have disappears (time : Rational) (inside : across.Contains time)
      (past : tail.lower < orientedValue piece.forwardClock time) : difference time = 0 := by
    have same (parameter : Rational) (pivotInside : pivot.Contains parameter) :
        mask (atTag time parameter) - full (atTag time parameter) = 0 := by
      have active := ContactPiece.turnAfterExit_kept_iff turn (nativeTime inside) past pivotInside
      rw [sourceTag] at active
      unfold mask full
      cases mode : turn.turn.keptCorner
      · rw [ite_eq_left (active.mpr mode)]
        change density (atTag time parameter) - density (atTag time parameter) = 0
        ring1
      · rw [ite_eq_right (fun included => Bool.noConfusion ((active.mp included).symm.trans mode))]
        change (0 : Rational) - 0 = 0
        decide +kernel
    unfold difference Cell.taggedReading
    exact (sum_congr _ (fun _ => 0) cells (fun row member => by
      change row.signedLength * (mask (atTag time row.start) - full (atTag time row.start)) = 0
      rw [same row.start (Cell.dyadic_contained pivot depth member).1]
      ring1)).trans (sum_zero _)
  let ceiling := graphGaussianCeiling height cell.sample.box
  have bounded (time : Rational) (inside : across.Contains time) :
      Fraction.abs (difference time) ≤ pivot.width * ceiling := by
    have bound := (Cell.dyadic_chain pivot depth).taggedReading_bounds (Cell.dyadic_ordered pivot depth)
      (fun t => mask (atTag time t) - full (atTag time t)) (lower := -ceiling) (upper := ceiling) (fun cell member => by
        have physical := belongs inside (Cell.dyadic_contained pivot depth member).1
        have paid := graphGaussianPeriodSource_abs_le height grid _ physical
        have outside := maskDifference_le (density (atTag time cell.start))
          (clipValue model (atTag time cell.start) ≤ 0) turn.turn.keptCorner paid
        exact ⟨(Arithmetic.neg_le_neg_direct ((Basic.le_max_right _ _).trans outside)).trans_eq (neg_neg _),
          (Basic.le_max_left _ _).trans outside⟩)
    change pivot.width * -ceiling ≤ difference time ∧ difference time ≤ pivot.width * ceiling at bound
    have neg := Arithmetic.neg_le_neg_direct bound.1
    have scale : -(pivot.width * -ceiling) = pivot.width * ceiling := by ring1
    exact Basic.max_le bound.2 (neg.trans_eq scale)
  change Fraction.abs (_ - _) ≤ _
  rw [diff_eq]
  unfold periodTurnFarAllowance
  dsimp only
  change Fraction.abs (Cell.taggedReading (Cell.dyadic across depth) difference) ≤
    (if piece.forwardClock then tail.width * (1 / 2 : Rational) ^ depth * (pivot.width * ceiling) else 0)
  cases forward : piece.forwardClock with
  | true =>
    have same : across = tail := by unfold across; rw [forward]; rfl
    have exactRead := Cell.taggedReading_eq_lower across depth difference (fun time inside past => by
      apply disappears time inside
      rw [forward]
      exact (congrArg Bounds.lower same).symm ▸ past)
    rw [exactRead, congrArg Bounds.width same, abs_mul_direct, abs_of_nonnegative (Arithmetic.mul_nonneg_direct
      tail.width_nonneg (Arithmetic.pow_nonneg_direct (by decide +kernel) _))]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (bounded across.lower ⟨le_rfl, across.valid⟩)
      (Arithmetic.mul_nonneg_direct tail.width_nonneg (Arithmetic.pow_nonneg_direct (by decide +kernel) _))
  | false =>
    have high : across.upper = -tail.lower := by unfold across; rw [forward]; rfl
    have exactRead := Cell.taggedReading_eq_zero_at_upper across depth difference (fun time inside past => by
      have before := past.trans_eq high
      have signed := Arithmetic.neg_lt_neg_direct before
      apply disappears time inside
      rw [forward]
      exact (neg_neg tail.lower) ▸ signed)
    rw [exactRead]
    change Fraction.abs (0 : Rational) ≤ 0
    decide +kernel

end Purelib.Geometry.Surfaces.Implicit.Graph
