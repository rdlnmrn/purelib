module
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillConnector

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminal
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.Side
-- The short edge views use the original exit-clock, kept-pivot and physical side bodies.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillCut
import Purelib.Data.List.Map
import Purelib.Data.List.Fold
import Purelib.Tactic.Ring

/-! # Project terminal and short chart edges onto their original Cartesian support -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth rootDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

/-- The original pivot cut retains its actual bracket midpoint and the corresponding kept pivot face. -/
private def placedSpan (root : Bounds) (within : root.Refines (pivotSpan piece)) :
    {span : Bounds // span.Refines (pivotSpan piece)} := by
  let marker := Interval.Bisection.midpoint root
  have inside : (pivotSpan piece).Contains marker :=
    ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
  refine ⟨keptPivotSpan piece marker inside, ?_⟩
  unfold keptPivotSpan
  split
  · exact ⟨le_rfl, inside.2⟩
  · exact ⟨inside.1, le_rfl⟩

/-- Reading a point on a signed original Cartesian coordinate restores the physical coordinate. -/
private theorem orient_twice (forward : Bool) (value : Rational) :
    orientedValue forward (orientedValue forward value) = value := by
  cases forward
  · change -(-value) = value
    ring1
  · rfl

/-- The exact sweep stop is its original outgoing face in the advancing clock. -/
private theorem sweepExit_signed (same : (piece.port true).axis = (piece.port false).axis) :
    piece.exitClock.lower = orientedValue piece.forwardClock (piece.port true).clock := by
  unfold ContactPiece.exitClock
  dsimp only
  have axes : axisIndex (piece.port false).axis = axisIndex (piece.port true).axis :=
    congrArg axisIndex same.symm
  rw [ite_eq_left axes]
  cases piece.forwardClock <;> rfl

/-- The cursor of a sweep's terminal chart reads its actual original physical face. -/
public theorem sweepExit_coordinate (same : (piece.port true).axis = (piece.port false).axis) :
    coordinate piece piece.exitClock.lower = (piece.port true).clock := by
  rw [sweepExit_signed piece same]
  exact orient_twice _ _

/-- A positive first window starts on the entering, rather than outgoing, Cartesian face. -/
private theorem entryFace_upper (clock : piece.Clock) {window : Bounds} (positive : 0 < window.width)
    (inside : window.Refines (clock.fullSpan piece)) (first : window.lower = piece.entryClock) :
    (piece.port false).upper = !piece.forwardClock := by
  let domain := axisSpan (piece.port false).axis.other cell.sample.box
  have advance : piece.entryClock < window.upper :=
    first ▸ Arithmetic.lt_of_sub_pos_direct positive
  have room : window.upper ≤ piece.clockExtent.upper := inside.2.trans clock.within.2
  change orientedValue piece.forwardClock
    (if (piece.port false).upper then domain.upper else domain.lower) < window.upper at advance
  change window.upper ≤ (orientedRange piece.forwardClock domain).upper at room
  cases forward : piece.forwardClock <;> cases face : (piece.port false).upper
  · rw [forward, face] at advance
    rw [forward] at room
    exact False.elim ((advance.trans_le room).false)
  · rfl
  · rfl
  · rw [forward, face] at advance
    rw [forward] at room
    exact False.elim ((advance.trans_le room).false)

/-- A positive exact sweep ends on its outgoing Cartesian face. -/
private theorem sweepFace_upper (clock : piece.Clock) (positive : 0 < (clock.span piece).width)
    (same : (piece.port true).axis = (piece.port false).axis) :
    (piece.port true).upper = piece.forwardClock := by
  let domain := axisSpan (piece.port false).axis.other cell.sample.box
  have advance : piece.entryClock < piece.exitClock.lower := Arithmetic.lt_of_sub_pos_direct positive
  have before := clock.within.1.trans_lt advance
  have faceClock : (piece.port true).clock =
      if (piece.port true).upper then domain.upper else domain.lower := by
    unfold ContactPort.clock faceCoordinate domain
    rw [same]
  rw [sweepExit_signed piece same, faceClock] at before
  change (orientedRange piece.forwardClock domain).lower < _ at before
  cases forward : piece.forwardClock <;> cases face : (piece.port true).upper
  · rfl
  · rw [forward, face] at before
    exact False.elim before.false
  · rw [forward, face] at before
    exact False.elim before.false
  · rfl

namespace FilledWindow

variable {window : Bounds} (saved : FilledWindow piece window rootDepth)

/-- The original entry bracket induces the short kept portion of its unchanged Cartesian face. -/
public def entrySide : FillingSide cell.sample.box :=
  let port := piece.port false
  let cut := placedSpan piece saved.tube.anchor.interval saved.tube.within
  ⟨port.axis, port.upper, cut.val, cut.property⟩

/-- When this is the first window, the short physical side reads exactly its original chart angles' pivot points. -/
public theorem entrySide_point (first : window.lower = piece.entryClock) (pivot : Rational) :
    (saved.entrySide piece).point pivot = Clock.point piece window.lower pivot := by
  unfold entrySide FillingSide.point FillingSide.clock Clock.point
  dsimp only
  rw [first]
  unfold coordinate ContactPiece.entryClock
  rw [orient_twice]
  rfl

/-- The positive first chart's kept cut has the original incoming side orientation. -/
public theorem entrySide_increasing (clock : piece.Clock) (inside : window.Refines (clock.fullSpan piece))
    (first : window.lower = piece.entryClock) :
    (saved.entrySide piece).increasing = (piece.port false).rising := by
  change (match (piece.port false).axis with
    | .x => !(piece.port false).upper
    | .y => (piece.port false).upper) = _
  rw [entryFace_upper piece clock saved.positive inside first]
  unfold ContactPiece.forwardClock
  dsimp only
  generalize (piece.port false).axis = axis
  generalize (piece.port false).rising = rising
  cases axis <;> cases rising <;> rfl

/-- Cartesian projection keeps the exact incoming sign, coefficient and original short-cut quadrature. -/
public theorem entrySide_flux (clock : piece.Clock) (inside : window.Refines (clock.fullSpan piece))
    (first : window.lower = piece.entryClock) (sideDepth : Nat) (coefficient : Axis → Canonical → Rational) :
    (saved.entrySide piece).flux sideDepth coefficient =
      saved.entryCut piece sideDepth (coefficient (piece.port false).axis) := by
  let side := saved.entrySide piece
  let read := ClockCell.taggedReading (ClockCell.dyadic side.span sideDepth)
    (fun pivot => coefficient (piece.port false).axis (point piece window.lower pivot))
  have same : ClockCell.taggedReading (ClockCell.dyadic side.span sideDepth)
      (fun pivot => coefficient side.axis (side.point pivot)) = read :=
    ClockCell.taggedReading_congr _ (fun cell _ =>
      congrArg (coefficient (piece.port false).axis) (saved.entrySide_point piece first cell.start))
  change orientedValue side.increasing _ = -orientedValue (!(piece.port false).rising) read
  rw [same, saved.entrySide_increasing piece clock inside first]
  cases (piece.port false).rising <;>
    simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

end FilledWindow

namespace TerminalCut

variable (cut : TerminalCut piece rootDepth)

/-- The last central pivot cut of a sweep is a kept portion of its original Cartesian exit face. -/
public def sweepSide (same : (piece.port true).axis = (piece.port false).axis) : FillingSide cell.sample.box :=
  let port := piece.port true
  let original := placedSpan piece cut.anchor.interval cut.within
  ⟨port.axis, port.upper, original.val, same.symm ▸ original.property⟩

/-- That short sweep side reads exactly the original last central chart points. -/
public theorem sweepSide_point (same : (piece.port true).axis = (piece.port false).axis) (pivot : Rational) :
    (cut.sweepSide piece same).point pivot = Clock.point piece piece.exitClock.lower pivot := by
  unfold sweepSide FillingSide.point FillingSide.clock Clock.point
  dsimp only
  rw [sweepExit_coordinate piece same]
  change fiberPoint (piece.port true).axis (piece.port true).clock pivot =
    fiberPoint (piece.port false).axis (piece.port true).clock pivot
  exact congrArg (fun axis => fiberPoint axis (piece.port true).clock pivot) same

/-- The final positive sweep's original short edge has its outgoing chart orientation. -/
public theorem sweepSide_increasing (clock : piece.Clock) (positive : 0 < (clock.span piece).width)
    (same : (piece.port true).axis = (piece.port false).axis) :
    (cut.sweepSide piece same).increasing = !(piece.port false).rising := by
  change (match (piece.port true).axis with
    | .x => !(piece.port true).upper
    | .y => (piece.port true).upper) = _
  rw [same, sweepFace_upper piece clock positive same]
  unfold ContactPiece.forwardClock
  dsimp only
  generalize (piece.port false).axis = axis
  generalize (piece.port false).rising = rising
  cases axis <;> cases rising <;> rfl

/-- The positive sweep's original outgoing signed pivot reading on its unchanged tags. -/
@[expose] public def exitReading (sideDepth : Nat) (coefficient : Canonical → Rational) : Rational :=
  let marker := Interval.Bisection.midpoint cut.anchor.interval
  let inside : (pivotSpan piece).Contains marker :=
    ⟨cut.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans cut.within.2⟩
  directedCut piece true piece.exitClock.lower marker inside sideDepth coefficient

/-- The short Cartesian sweep side reads the same original coefficient on the same cut tags. -/
public theorem sweepSide_flux (clock : piece.Clock) (positive : 0 < (clock.span piece).width)
    (same : (piece.port true).axis = (piece.port false).axis) (sideDepth : Nat)
    (coefficient : Axis → Canonical → Rational) :
    (cut.sweepSide piece same).flux sideDepth coefficient =
      cut.exitReading piece sideDepth (coefficient (piece.port false).axis) := by
  let side := cut.sweepSide piece same
  let read := ClockCell.taggedReading (ClockCell.dyadic side.span sideDepth)
    (fun pivot => coefficient (piece.port false).axis (point piece piece.exitClock.lower pivot))
  have originalAxis : side.axis = (piece.port false).axis := same
  have sameTags : ClockCell.taggedReading (ClockCell.dyadic side.span sideDepth)
      (fun pivot => coefficient side.axis (side.point pivot)) = read := by
    apply ClockCell.taggedReading_congr
    intro interval _
    rw [originalAxis, cut.sweepSide_point piece same]
  change orientedValue side.increasing _ = orientedValue (!(piece.port false).rising) read
  rw [sameTags, cut.sweepSide_increasing piece clock positive same]

/-- The exact increasing directed-clock interval up to the retained outgoing port marker. -/
@[expose] public def exitWindow : Bounds :=
  ⟨piece.exitClock.lower, timeAt piece cut.finish,
    (exitPort_time piece (piece.port true).midpoint_inside).1⟩

/-- The original Cartesian discarded wall from the certain endpoint to the outgoing marker.

The side keeps its original positive Cartesian orientation. The signed
removal uses this occurrence with the opposite traversal direction.
-/
public def discardedWall (clock : piece.Clock) : FillingSide cell.sample.box :=
  let retained := keptWall piece clock (window := cut.exitWindow piece)
    ⟨clock.ordered, (exitPort_time piece (piece.port true).midpoint_inside).2⟩
  { retained with upper := (piece.port false).rising }

/-- Along the discarded Cartesian side, box orientation follows the original advancing clock. -/
public theorem discardedWall_increasing (clock : piece.Clock) :
    (cut.discardedWall piece clock).increasing = piece.forwardClock := by
  change (match (piece.port false).axis.other with
    | .x => !(piece.port false).rising
    | .y => (piece.port false).rising) = _
  unfold ContactPiece.forwardClock
  dsimp only
  generalize (piece.port false).axis = axis
  cases axis <;> rfl

/-- The physical discarded side reads the exact original contact clock at its discarded pivot. -/
public theorem discardedWall_point (clock : piece.Clock) (time : Rational) :
    (cut.discardedWall piece clock).point (coordinate piece time) =
      point piece time (discardedPivot piece) := by
  change fiberPoint (piece.port false).axis.other
      (faceCoordinate (piece.port false).axis.other.other cell.sample.box (piece.port false).rising)
      (coordinate piece time) =
    fiberPoint (piece.port false).axis (coordinate piece time) (discardedPivot piece)
  unfold discardedPivot
  generalize (coordinate piece time) = parameter
  generalize (piece.port false).axis = axis
  cases axis <;> rfl

/-- The removed wall traverses the same two original retained physical endpoints backwards. -/
public theorem discardedWall_endpoints (clock : piece.Clock)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) :
    (cut.discardedWall piece clock).point (coordinate piece (timeAt piece cut.finish)) = cut.finish ∧
      (cut.discardedWall piece clock).point (coordinate piece piece.exitClock.lower) = cut.discardedCorner piece :=
  ⟨(cut.discardedWall_point piece clock _).trans (cut.finish_on_discardedWall piece axis outside),
    cut.discardedWall_point piece clock _⟩

/-- The removed face uses the original Cartesian wall's endpoints in the negative traversal order. -/
public theorem discardedWall_directed (clock : piece.Clock)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) :
    let side := cut.discardedWall piece clock
    (if !side.increasing then side.point side.span.lower else side.point side.span.upper) = cut.finish ∧
      (if !side.increasing then side.point side.span.upper else side.point side.span.lower) =
        cut.discardedCorner piece := by
  let side := cut.discardedWall piece clock
  change (if !side.increasing then side.point side.span.lower else side.point side.span.upper) = _ ∧ _
  rw [cut.discardedWall_increasing piece clock]
  let span := cut.exitWindow piece
  have same : side.span = orientedRange piece.forwardClock span := rfl
  rw [same]
  have points := cut.discardedWall_endpoints piece clock axis outside
  cases forward : piece.forwardClock <;> unfold coordinate at points
  · rw [forward] at points
    exact points
  · rw [forward] at points
    exact points

/-- The exact forward clock from the original outgoing marker to the end of its retained exit bracket. -/
public def discardedRemainderWindow : Bounds :=
  ⟨timeAt piece cut.finish, piece.exitClock.upper,
    (exitPort_time piece (piece.port true).midpoint_inside).2⟩

/-- Keep the actual outer leaf face after the removed wall, still on the original exit bracket. -/
public def discardedRemainder (clock : piece.Clock) : FillingSide cell.sample.box :=
  let kept := keptWall piece clock (window := cut.discardedRemainderWindow piece)
    ⟨clock.ordered.trans (exitPort_time piece (piece.port true).midpoint_inside).1, le_rfl⟩
  { kept with upper := (piece.port false).rising }

/-- The remaining side uses the same original positive exterior orientation as the removed portion. -/
public theorem discardedRemainder_increasing (clock : piece.Clock) :
    (cut.discardedRemainder piece clock).increasing = (cut.discardedWall piece clock).increasing := by
  unfold discardedRemainder discardedWall FillingSide.increasing
  rfl

/-- The edge following the removed wall starts at the literal original outgoing marker. -/
public theorem discardedRemainder_start (clock : piece.Clock)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) :
    (cut.discardedRemainder piece clock).point (coordinate piece (timeAt piece cut.finish)) = cut.finish :=
  (cut.discardedWall_endpoints piece clock axis outside).1

/-- The retained split wall uses its literal original physical coordinates in increasing order. -/
public def ribbonDiscardedCells (clock : piece.Clock) (depth : Nat) : List ClockCell :=
  let first := ClockCell.dyadic (cut.discardedWall piece clock).span depth
  let last := ClockCell.dyadic (cut.discardedRemainder piece clock).span depth
  if piece.forwardClock then first ++ last else last ++ first

/-- The split wall covers the complete original exit interval and meets at the original outgoing coordinate. -/
public theorem ribbonDiscardedCells_chain (clock : piece.Clock) (depth : Nat) :
    let physical := orientedRange piece.forwardClock piece.exitClock
    ClockCell.Chain physical.lower physical.upper (cut.ribbonDiscardedCells piece clock depth) := by
  let first := orientedRange piece.forwardClock (cut.exitWindow piece)
  let last := orientedRange piece.forwardClock (cut.discardedRemainderWindow piece)
  unfold ribbonDiscardedCells
  change ClockCell.Chain
    (orientedRange piece.forwardClock piece.exitClock).lower
    (orientedRange piece.forwardClock piece.exitClock).upper
    (if piece.forwardClock then ClockCell.dyadic first depth ++ ClockCell.dyadic last depth
      else ClockCell.dyadic last depth ++ ClockCell.dyadic first depth)
  cases forward : piece.forwardClock
  · rw [ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
    dsimp only [first, last]
    rw [forward]
    exact (ClockCell.dyadic_chain (orientedRange false (cut.discardedRemainderWindow piece)) depth).append
      (ClockCell.dyadic_chain (orientedRange false (cut.exitWindow piece)) depth)
  · rw [ite_eq_left (rfl : true = true)]
    dsimp only [first, last]
    rw [forward]
    exact (ClockCell.dyadic_chain (orientedRange true (cut.exitWindow piece)) depth).append
      (ClockCell.dyadic_chain (orientedRange true (cut.discardedRemainderWindow piece)) depth)

/-- Read the entire original discarded ribbon wall using both original tag banks meeting at the marker. -/
public def ribbonDiscardedFlux (clock : piece.Clock) (depth : Nat) (coefficient : Axis → Canonical → Rational) :
    Rational :=
  let wall := cut.discardedWall piece clock
  orientedValue wall.increasing
    (ClockCell.taggedReading (cut.ribbonDiscardedCells piece clock depth)
      (fun parameter => coefficient wall.axis (wall.point parameter)))

/-- The full ribbon wall flux is exactly the removed prefix plus the actual post-marker remainder. -/
public theorem ribbonDiscardedFlux_split (clock : piece.Clock) (depth : Nat)
    (coefficient : Axis → Canonical → Rational) :
    cut.ribbonDiscardedFlux piece clock depth coefficient =
      (cut.discardedWall piece clock).flux depth coefficient +
        (cut.discardedRemainder piece clock).flux depth coefficient := by
  let wall := cut.discardedWall piece clock
  let rest := cut.discardedRemainder piece clock
  let read (parameter : Rational) := coefficient wall.axis (wall.point parameter)
  let before := ClockCell.taggedReading (ClockCell.dyadic wall.span depth) read
  let after := ClockCell.taggedReading (ClockCell.dyadic rest.span depth) read
  have same : rest.increasing = wall.increasing := cut.discardedRemainder_increasing piece clock
  unfold ribbonDiscardedFlux FillingSide.flux
  change orientedValue wall.increasing (ClockCell.taggedReading (cut.ribbonDiscardedCells piece clock depth) read) =
    orientedValue wall.increasing before + orientedValue rest.increasing after
  rw [same, cut.discardedWall_increasing piece clock]
  unfold ribbonDiscardedCells
  change orientedValue piece.forwardClock (ClockCell.taggedReading
      (if piece.forwardClock then ClockCell.dyadic wall.span depth ++ ClockCell.dyadic rest.span depth
        else ClockCell.dyadic rest.span depth ++ ClockCell.dyadic wall.span depth) read) =
    orientedValue piece.forwardClock before + orientedValue piece.forwardClock after
  cases piece.forwardClock <;>
    simp only [-eq_self, ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true),
      ClockCell.taggedReading, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
      orientedValue, before, after] <;> ring1

/-- The full opposite wall of the same original terminal ribbon retains its physical original kept orientation. -/
@[expose] public def ribbonKeptWall (_cut : TerminalCut piece rootDepth) (clock : piece.Clock) :
    FillingSide cell.sample.box :=
  keptWall piece clock (window := piece.exitClock) ⟨clock.ordered, le_rfl⟩

/-- The outgoing full ribbon pivot cut runs toward its original kept wall. -/
@[expose] public def ribbonExitReading (_cut : TerminalCut piece rootDepth) (depth : Nat)
    (coefficient : Canonical → Rational) :
    Rational :=
  orientedValue (!(piece.port false).rising)
    (ClockCell.taggedReading (ClockCell.dyadic (pivotSpan piece) depth)
      (fun pivot => coefficient (point piece piece.exitClock.upper pivot)))

/-- The lower increasing-coordinate portion cut by the original final root tag. -/
private def lowerPivotPart : Bounds :=
  ⟨(pivotSpan piece).lower, Interval.Bisection.midpoint cut.anchor.interval,
    cut.within.1.trans (lower_le_midpoint _)⟩

/-- The upper increasing-coordinate portion cut by the original final root tag. -/
private def upperPivotPart : Bounds :=
  ⟨Interval.Bisection.midpoint cut.anchor.interval, (pivotSpan piece).upper,
    (midpoint_le_upper _).trans cut.within.2⟩

/-- The original pivot support of the removed triangle's return to the last certain root tag. -/
public def discardedReturnSpan : Bounds :=
  if (piece.port false).rising then cut.upperPivotPart piece else cut.lowerPivotPart piece

/-- The removed return runs from the original discarded wall to the original last certain root marker. -/
public theorem discardedReturn_directed :
    let axis := (piece.port false).axis
    let fixed := coordinate piece piece.exitClock.lower
    let span := cut.discardedReturnSpan piece
    let increasing := !(piece.port false).rising
    (if increasing then fiberPoint axis fixed span.lower else fiberPoint axis fixed span.upper) =
      cut.discardedCorner piece ∧
      (if increasing then fiberPoint axis fixed span.upper else fiberPoint axis fixed span.lower) = cut.start := by
  dsimp only
  unfold discardedReturnSpan lowerPivotPart upperPivotPart discardedCorner discardedPivot start point
  cases (piece.port false).rising <;> exact ⟨rfl, rfl⟩

/-- Read the directed return from the discarded wall to the original certain root.

It uses the same increasing-coordinate construction as the complementary
kept cut at the same original certain clock. Both oriented portions point
toward the kept wall.
-/
@[expose] public def discardedReturnReading (depth : Nat) (coefficient : Canonical → Rational) : Rational :=
  orientedValue (!(piece.port false).rising)
    (ClockCell.taggedReading (ClockCell.dyadic (cut.discardedReturnSpan piece) depth)
      (fun pivot => coefficient (point piece piece.exitClock.lower pivot)))

/-- The full ribbon entry keeps both actual dyadic words at the retained root split point. -/
public def ribbonEntryCells (depth : Nat) : List ClockCell :=
  ClockCell.dyadic (cut.lowerPivotPart piece) depth ++ ClockCell.dyadic (cut.upperPivotPart piece) depth

/-- The original ribbon entry vertex chain covers the complete physical pivot interval. -/
public theorem ribbonEntryCells_chain (depth : Nat) :
    ClockCell.Chain (pivotSpan piece).lower (pivotSpan piece).upper (cut.ribbonEntryCells piece depth) :=
  (ClockCell.dyadic_chain (cut.lowerPivotPart piece) depth).append
    (ClockCell.dyadic_chain (cut.upperPivotPart piece) depth)

/-- Read the actual full entry cut of the ribbon using the complementary retained tag banks. -/
public def ribbonEntryReading (depth : Nat) (coefficient : Canonical → Rational) : Rational :=
  -orientedValue (!(piece.port false).rising)
    (ClockCell.taggedReading (cut.ribbonEntryCells piece depth)
      (fun pivot => coefficient (point piece piece.exitClock.lower pivot)))

/-- The original central cut and negative triangle's return cancel the full ribbon entry on their exact tags. -/
public theorem discardedReturn_cancel (depth : Nat) (coefficient : Canonical → Rational) :
    cut.exitReading piece depth coefficient + cut.discardedReturnReading piece depth coefficient +
      cut.ribbonEntryReading piece depth coefficient = 0 := by
  unfold exitReading directedCut cutReading keptPivotSpan discardedReturnReading discardedReturnSpan
    ribbonEntryReading ribbonEntryCells ClockCell.taggedReading
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
  cases rising : (piece.port false).rising <;>
    simp only [-eq_self, orientedValue, Bool.not, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;>
    dsimp only [lowerPivotPart, upperPivotPart] <;> ring1

end TerminalCut

/-- A terminal cut reindexing retains exactly the last original chart's outgoing signed fold. -/
public theorem FilledWindow.terminalCut_exitReading {window : Bounds} (saved : FilledWindow piece window rootDepth)
    (atEnd : window.upper = piece.exitClock.lower) (sideDepth : Nat) (coefficient : Canonical → Rational) :
    (saved.terminalCut piece atEnd).exitReading piece sideDepth coefficient =
      saved.exitCut piece sideDepth coefficient := by
  let cut := saved.terminalCut piece atEnd
  have interval := saved.terminalCut_interval piece atEnd
  have marker := congrArg Interval.Bisection.midpoint interval
  have substitute {a b u v : Rational} (clock : a = b) (same : u = v)
      (first : (pivotSpan piece).Contains u) (last : (pivotSpan piece).Contains v) :
      directedCut piece true a u first sideDepth coefficient =
        directedCut piece true b v last sideDepth coefficient := by
    cases clock
    cases same
    rfl
  exact substitute atEnd.symm marker _ _


namespace ExitTriangle

variable {cut : TerminalCut piece rootDepth} (saved : ExitTriangle piece cut)

/-- The original clock interval of the triangle's kept-wall extension. -/
@[expose] public def wallWindow (_saved : ExitTriangle piece cut) : Bounds := cut.exitWindow piece

/-- Keep the original Cartesian wall between the port marker and the end of the certain chart. -/
@[expose] public def wall (clock : piece.Clock) : FillingSide cell.sample.box :=
  keptWall piece clock (window := saved.wallWindow piece)
    ⟨clock.ordered, (exitPort_time piece (piece.port true).midpoint_inside).2⟩

/-- The extension is directed opposite the advancing clock, from the exit marker back to the terminal corner. -/
public theorem wall_increasing (clock : piece.Clock) :
    (saved.wall piece clock).increasing = !piece.forwardClock :=
  keptWall_increasing piece clock _

/-- The kept extension uses precisely the terminal triangle's two original wall vertices. -/
public theorem wall_endpoints (clock : piece.Clock) :
    (saved.wall piece clock).point (coordinate piece (timeAt piece cut.finish)) = cut.finish ∧
      (saved.wall piece clock).point (coordinate piece piece.exitClock.lower) = cut.corner :=
  ⟨(keptWall_point piece clock _ _).trans saved.finish_on_wall, keptWall_point piece clock _ _⟩

/-- The triangle's wall extension is no longer than the original exit uncertainty. -/
public theorem wall_width_le (clock : piece.Clock) : (saved.wall piece clock).span.width ≤ piece.exitClock.width := by
  unfold wall keptWall
  dsimp only
  let window := saved.wallWindow piece
  have size : (orientedRange piece.forwardClock window).width = window.width := by
    cases piece.forwardClock
    · change -window.lower - (-window.upper) = window.upper - window.lower
      ring1
    · rfl
  rw [size]
  exact Arithmetic.sub_le_sub_right_direct (exitPort_time piece (piece.port true).midpoint_inside).2 _

end ExitTriangle

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
