module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
-- Compare the original supported turn case with its exact side and derivative observations.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Turn
import Purelib.Tactic.Ring

/-! # Exact end of the kept support in an admitted adjacent-face turn -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

/-- A signed clock member gives the exact original physical coordinate of the same span. -/
private theorem physicalMember {span : Bounds} {time : Rational} (forward : Bool)
    (inside : (orientedRange forward span).Contains time) : span.Contains (orientedValue forward time) := by
  cases forward
  · have first := Arithmetic.neg_le_neg_direct inside.2
    have last := Arithmetic.neg_le_neg_direct inside.1
    change -(-span.lower) ≤ -time at first
    change -time ≤ -(-span.upper) at last
    rw [neg_neg] at first last
    exact ⟨first, last⟩
  · exact inside

/-- Beyond the high signed bracket endpoint the actual original fixed-face clipping value is strictly positive. -/
private theorem pastBracket {model : Sparse Rational 2} {box : Box} {axis : Axis}
    (ranges : FiberRanges model box axis) (rising : Bool) (regular : 0 < (orientedRange rising ranges.secants).lower)
    (fixed : Rational) (fixedInside : (axisSpan axis.other box).Contains fixed)
    (bracket : Bracket (fiberValue model axis rising fixed) 0)
    (within : bracket.interval.Refines (axisSpan axis box)) {time : Rational}
    (inside : (orientedRange rising (axisSpan axis box)).Contains time)
    (after : (orientedRange rising bracket.interval).upper < time) :
    0 < clipValue model (fiberPoint axis fixed (orientedValue rising time)) := by
  have physical := physicalMember rising inside
  cases rising
  · have afterNeg : -time < bracket.interval.lower := by
      have earlier := Arithmetic.neg_lt_neg_direct after
      change -time < -(-bracket.interval.lower) at earlier
      rw [neg_neg] at earlier
      exact earlier
    have endpoint : (axisSpan axis box).Contains bracket.interval.lower :=
      ⟨within.1, bracket.interval.valid.trans within.2⟩
    have ascending := ranges.oriented_lt false regular fixedInside physical endpoint afterNeg
    rw [← bracket.lower_eq] at ascending
    have negative := ascending.trans_le bracket.below
    change -clipValue model (fiberPoint axis fixed (-time)) < 0 at negative
    have positive := Arithmetic.neg_lt_neg_direct negative
    change -0 < -(-clipValue model (fiberPoint axis fixed (-time))) at positive
    rw [show -(0 : Rational) = 0 by ring1, neg_neg] at positive
    exact positive
  · have endpoint : (axisSpan axis box).Contains bracket.interval.upper :=
      ⟨within.1.trans bracket.interval.valid, within.2⟩
    have ascending := ranges.oriented_lt true regular fixedInside endpoint physical after
    rw [← bracket.upper_eq] at ascending
    exact bracket.above.trans_lt ascending

/-- Beyond the low signed bracket endpoint the original discarded-side value is strictly negative. -/
private theorem pastDiscardedBracket {model : Sparse Rational 2} {box : Box} {axis : Axis}
    (ranges : FiberRanges model box axis) (rising : Bool) (regular : 0 < (orientedRange rising ranges.secants).lower)
    (fixed : Rational) (fixedInside : (axisSpan axis.other box).Contains fixed)
    (bracket : Bracket (fiberValue model axis rising fixed) 0)
    (within : bracket.interval.Refines (axisSpan axis box)) {time : Rational}
    (inside : (orientedRange (!rising) (axisSpan axis box)).Contains time)
    (after : (orientedRange (!rising) bracket.interval).upper < time) :
    clipValue model (fiberPoint axis fixed (orientedValue (!rising) time)) < 0 := by
  have physical := physicalMember (!rising) inside
  cases rising
  · have endpoint : (axisSpan axis box).Contains bracket.interval.upper :=
      ⟨within.1.trans bracket.interval.valid, within.2⟩
    have ascending := ranges.oriented_lt false regular fixedInside endpoint physical after
    rw [← bracket.upper_eq] at ascending
    have positive := bracket.above.trans_lt ascending
    change 0 < -clipValue model (fiberPoint axis fixed time) at positive
    have negative := Arithmetic.neg_lt_neg_direct positive
    change -(-clipValue model (fiberPoint axis fixed time)) < -0 at negative
    rw [neg_neg, show -(0 : Rational) = 0 by ring1] at negative
    exact negative
  · have afterNeg : -time < bracket.interval.lower := by
      have earlier := Arithmetic.neg_lt_neg_direct after
      change -time < -(-bracket.interval.lower) at earlier
      rw [neg_neg] at earlier
      exact earlier
    have endpoint : (axisSpan axis box).Contains bracket.interval.lower :=
      ⟨within.1, bracket.interval.valid.trans within.2⟩
    have ascending := ranges.oriented_lt true regular fixedInside physical endpoint afterNeg
    rw [← bracket.lower_eq] at ascending
    exact ascending.trans_le bracket.below

/-- The literal corner face lies inside the original complete parameter interval. -/
private theorem corner_mem {model : Sparse Rational 2} {box : Box} {axis : Axis}
    (direction : TurnDirection model box axis) (kept : Bool) :
    (axisSpan axis box).Contains (direction.corner kept) := by
  unfold TurnDirection.corner
  cases direction.cornerUpper kept
  · exact ⟨le_rfl, (axisSpan axis box).valid⟩
  · exact ⟨(axisSpan axis box).valid, le_rfl⟩

/-- Both original derivative intervals transport the cut-side sign to every pivot on the exited fiber. -/
private theorem pastTurnSide {model : Sparse Rational 2} {box : Box} {axis : Axis}
    (along : TurnDirection model box axis) (pivotDirection : TurnDirection model box axis.other) (kept : Bool)
    (bracket : Bracket (fiberValue model axis along.rising (pivotDirection.corner kept)) 0)
    (within : bracket.interval.Refines (axisSpan axis box)) {time pivot : Rational}
    (inside : (orientedRange (if kept then along.rising else !along.rising) (axisSpan axis box)).Contains time)
    (after : (orientedRange (if kept then along.rising else !along.rising) bracket.interval).upper < time)
    (pivotInside : (axisSpan axis.other box).Contains pivot) :
    0 < orientedValue kept (clipValue model
      (fiberPoint axis.other (orientedValue (if kept then along.rising else !along.rising) time) pivot)) := by
  let forward := if kept then along.rising else !along.rising
  let coordinate := orientedValue forward time
  have axisTwice : axis.other.other = axis := by cases axis <;> rfl
  have timeInside : (axisSpan axis.other.other box).Contains coordinate := by
    rw [axisTwice]
    exact physicalMember forward inside
  have corner : fiberPoint axis (pivotDirection.corner kept) coordinate =
      fiberPoint axis.other coordinate (pivotDirection.corner kept) := by
    cases axis <;> rfl
  cases kept
  · have endpoint := pastDiscardedBracket along.ranges along.rising along.regular
      (pivotDirection.corner false) (corner_mem pivotDirection false) bracket within inside after
    change clipValue model (fiberPoint axis (pivotDirection.corner false) coordinate) < 0 at endpoint
    rw [corner] at endpoint
    have compare := pivotDirection.highValue_ge timeInside pivotInside
    have negative := compare.trans_lt endpoint
    have positive := Arithmetic.neg_lt_neg_direct negative
    change -0 < -clipValue model (fiberPoint axis.other coordinate pivot) at positive
    rw [show -(0 : Rational) = 0 by ring1] at positive
    exact positive
  · have endpoint := pastBracket along.ranges along.rising along.regular
      (pivotDirection.corner true) (corner_mem pivotDirection true) bracket within inside after
    change 0 < clipValue model (fiberPoint axis (pivotDirection.corner true) coordinate) at endpoint
    rw [corner] at endpoint
    exact endpoint.trans_le (pivotDirection.lowValue_le timeInside pivotInside)

namespace ContactPiece

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}

/-- The turn clock goes up the exit values at a kept minimum and down at a discarded maximum. -/
public theorem turnForward_eq_exitRising (observed : ContactTurn.AtDepth cell depth) :
    (ContactPiece.turn observed).forwardClock =
      (if observed.turn.keptCorner then ((ContactPiece.turn observed).port true).rising
        else !((ContactPiece.turn observed).port true).rising) := by
  unfold forwardClock port ContactTurn.exitAxis ContactTurn.entryAxis ContactTurn.minimumEntryAxis
  cases mode : observed.turn.keptCorner <;> cases horizontal : observed.turn.horizontal.rising <;>
    cases vertical : observed.turn.vertical.rising <;>
    simp only [-eq_self, Axis.other, mode, horizontal, vertical,
      ite_eq_left (rfl : true = true), ite_eq_left (rfl : false = false),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true),
      ite_eq_right (by decide +kernel : ¬ (true : Bool) = false)] <;> rfl

/-- An original adjacent-face exit uses the actual bracket in the transverse direction. -/
public theorem turnExitClock_eq_bracket (observed : ContactTurn.AtDepth cell depth) :
    (ContactPiece.turn observed).exitClock = orientedRange (ContactPiece.turn observed).forwardClock
      ((ContactPiece.turn observed).port true).bracket.interval := by
  have different : axisIndex ((ContactPiece.turn observed).port false).axis ≠
      axisIndex ((ContactPiece.turn observed).port true).axis := by
    cases entered : observed.turn.entryAxis <;>
      simp only [-eq_self, port, ContactTurn.exitAxis, entered, Axis.other, axisIndex,
        ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> decide +kernel
  unfold exitClock
  dsimp only
  rw [ite_eq_right different]

/-- The signed turn entry is exactly the first transverse face of the original retained contact leaf. -/
public theorem turnEntryClock_eq_lower (observed : ContactTurn.AtDepth cell depth) :
    (ContactPiece.turn observed).entryClock = (ContactPiece.turn observed).clockExtent.lower := by
  unfold entryClock clockExtent forwardClock port ContactPort.clock ContactTurn.entryAxis ContactTurn.minimumEntryAxis
  cases mode : observed.turn.keptCorner <;> cases horizontal : observed.turn.horizontal.rising <;>
    cases vertical : observed.turn.vertical.rising <;>
    simp only [-eq_self, Axis.other, ContactTurn.sideUpper, TurnDirection.cornerUpper, mode, horizontal, vertical,
      ite_eq_left (rfl : true = true), ite_eq_left (rfl : false = false),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true),
      ite_eq_right (by decide +kernel : ¬ (true : Bool) = false)] <;> rfl

/-- The original upper exit bracket separates the entire surviving tail of either original corner mode.

The strict signs use the two actual derivative intervals and the original
exit bracket. No coordinate at the nonrational meet is needed.
-/
public theorem turnAfterExit_signed (observed : ContactTurn.AtDepth cell depth) {time pivot : Rational}
    (inside : (ContactPiece.turn observed).clockExtent.Contains time)
    (after : (ContactPiece.turn observed).exitClock.upper < time)
    (pivotInside : (Clock.pivotSpan (ContactPiece.turn observed)).Contains pivot) :
    0 < orientedValue observed.turn.keptCorner
      (clipValue model (Clock.point (ContactPiece.turn observed) time pivot)) := by
  let piece := ContactPiece.turn observed
  change piece.clockExtent.Contains time at inside
  change piece.exitClock.upper < time at after
  change (Clock.pivotSpan piece).Contains pivot at pivotInside
  change 0 < orientedValue observed.turn.keptCorner (clipValue model (Clock.point piece time pivot))
  have entering : (piece.port false).axis = observed.turn.entryAxis := by
    simp only [-eq_self, piece, port, ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
    cases observed.turn.entryAxis <;> rfl
  have exitSign := turnForward_eq_exitRising observed
  have exitClock : piece.exitClock = orientedRange piece.forwardClock (piece.port true).bracket.interval :=
    turnExitClock_eq_bracket observed
  cases axis : observed.turn.entryAxis
  · have entry : (piece.port false).axis = .x := entering.trans axis
    have originalExit : observed.turn.exitAxis = .y := by
      unfold ContactTurn.exitAxis
      rw [axis]
      rfl
    have restored : piece.port true = (⟨.y, observed.turn.sideUpper .y, observed.turn.vertical.rising,
        observed.vertical⟩ : ContactPort model cell.sample.box) := by
      simp only [-eq_self, piece, port, ite_eq_left (rfl : true = true), originalExit]
      rfl
    have rising := congrArg ContactPort.rising restored
    have interval := congrArg (fun side : ContactPort model cell.sample.box => side.bracket.interval) restored
    have forward : piece.forwardClock = (if observed.turn.keptCorner then _ else !_) :=
      exitSign.trans (congrArg (fun sign => if observed.turn.keptCorner then sign else !sign) rising)
    unfold clockExtent at inside
    rw [entry, forward] at inside
    have bound := (congrArg (fun sign => orientedRange sign (piece.port true).bracket.interval) forward).trans
      (congrArg (orientedRange _) interval)
    have old : piece.exitClock.upper = (orientedRange _ _).upper := congrArg Bounds.upper (exitClock.trans bound)
    rw [old] at after
    rw [Clock.pivotSpan, entry] at pivotInside
    have sourcePoint : Clock.point piece time pivot = fiberPoint (piece.port false).axis
        (orientedValue piece.forwardClock time) pivot := rfl
    rw [sourcePoint, entry, forward]
    have within : observed.vertical.interval.Refines (axisSpan .y cell.sample.box) := by
      rw [observed.vertical_eq]
      exact observed.turn.bracket_within .y depth
    exact pastTurnSide observed.turn.vertical observed.turn.horizontal observed.turn.keptCorner
      observed.vertical within inside after pivotInside
  · have entry : (piece.port false).axis = .y := entering.trans axis
    have originalExit : observed.turn.exitAxis = .x := by
      unfold ContactTurn.exitAxis
      rw [axis]
      rfl
    have restored : piece.port true = (⟨.x, observed.turn.sideUpper .x, observed.turn.horizontal.rising,
        observed.horizontal⟩ : ContactPort model cell.sample.box) := by
      simp only [-eq_self, piece, port, ite_eq_left (rfl : true = true), originalExit]
      rfl
    have rising := congrArg ContactPort.rising restored
    have interval := congrArg (fun side : ContactPort model cell.sample.box => side.bracket.interval) restored
    have forward : piece.forwardClock = (if observed.turn.keptCorner then _ else !_) :=
      exitSign.trans (congrArg (fun sign => if observed.turn.keptCorner then sign else !sign) rising)
    unfold clockExtent at inside
    rw [entry, forward] at inside
    have bound := (congrArg (fun sign => orientedRange sign (piece.port true).bracket.interval) forward).trans
      (congrArg (orientedRange _) interval)
    have old : piece.exitClock.upper = (orientedRange _ _).upper := congrArg Bounds.upper (exitClock.trans bound)
    rw [old] at after
    rw [Clock.pivotSpan, entry] at pivotInside
    have sourcePoint : Clock.point piece time pivot = fiberPoint (piece.port false).axis
        (orientedValue piece.forwardClock time) pivot := rfl
    rw [sourcePoint, entry, forward]
    have within : observed.horizontal.interval.Refines (axisSpan .x cell.sample.box) := by
      rw [observed.horizontal_eq]
      exact observed.turn.bracket_within .x depth
    exact pastTurnSide observed.turn.horizontal observed.turn.vertical observed.turn.keptCorner
      observed.horizontal within inside after pivotInside

/-- The actual original trim's far clock tail is kept exactly for the discarded-corner turn. -/
public theorem turnAfterExit_kept_iff (observed : ContactTurn.AtDepth cell depth) {time pivot : Rational}
    (inside : (ContactPiece.turn observed).clockExtent.Contains time)
    (after : (ContactPiece.turn observed).exitClock.upper < time)
    (pivotInside : (Clock.pivotSpan (ContactPiece.turn observed)).Contains pivot) :
    clipValue model (Clock.point (ContactPiece.turn observed) time pivot) ≤ 0 ↔
      observed.turn.keptCorner = false := by
  have selected (kept : Bool) (value : Rational) (signed : 0 < orientedValue kept value) :
      value ≤ 0 ↔ kept = false := by
    cases kept
    · change 0 < -value at signed
      have negative := Arithmetic.neg_lt_neg_direct signed
      rw [neg_neg, show -(0 : Rational) = 0 by ring1] at negative
      exact ⟨fun _ => rfl, fun _ => negative.le⟩
    · exact ⟨fun retained => False.elim (signed.2 retained), fun impossible => Bool.noConfusion impossible⟩
  exact selected _ _ (turnAfterExit_signed observed inside after pivotInside)

end ContactPiece
end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
