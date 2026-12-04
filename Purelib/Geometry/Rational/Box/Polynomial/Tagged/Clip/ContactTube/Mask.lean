module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Partition
-- Area uses the original tube window and paid pivot, without reconstructing it.
public import Purelib.Geometry.Rational.Box.Content
-- Signed exclusion reads the two clamped endpoints of the original tube constructor.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Box
import Purelib.Algebra.FiniteSum.Rational.Order
public import Purelib.Integration.Partition.Interval.Dyadic.Refinement
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Clipped sign and area support on the original contact-clock tubes -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_sub_comm_direct)
open Interval (Bounds)
open Purelib.Geometry.Rational (Box)
open Box.Content (boxContent)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

/-- The original coordinate orientation leaves the area of a window and pivot product unchanged. -/
public theorem tubeBox_content (window pivot : Bounds) :
    boxContent (tubeBox piece window pivot) = window.width * pivot.width := by
  have across : (orientedRange piece.forwardClock window).width = window.width := by
    cases piece.forwardClock
    · change -window.lower - (-window.upper) = window.width
      dsimp only [Bounds.width]
      ring1
    · rfl
  unfold tubeBox boxContent
  cases (piece.port false).axis
  · change pivot.width * (orientedRange piece.forwardClock window).width = _
    rw [across, mul_comm]
  · change (orientedRange piece.forwardClock window).width * pivot.width = _
    rw [across]

/-- The whole uncertain original exit lies in a ribbon along the original pivot face span. -/
public theorem exitRibbon_content :
    boxContent (tubeBox piece piece.exitClock (pivotSpan piece)) = piece.exitClock.width * (pivotSpan piece).width :=
  tubeBox_content piece _ _

private theorem drift_le (clock : piece.Clock) {window : Bounds}
    (windowInside : window.Refines (clock.fullSpan piece)) {time parameter : Rational}
    (timeInside : window.Contains time) (pivotInside : (pivotSpan piece).Contains parameter) :
    Fraction.abs (value piece time parameter - value piece window.lower parameter) ≤
      window.width * transverseMagnitude piece := by
  have anchor : (clock.fullSpan piece).Contains window.lower :=
    ⟨windowInside.1, window.valid.trans windowInside.2⟩
  have located : (clock.fullSpan piece).Contains time :=
    ⟨windowInside.1.trans timeInside.1, timeInside.2.trans windowInside.2⟩
  exact (transverse_variation piece clock anchor located pivotInside timeInside.1).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.sub_le_sub_right_direct timeInside.2 window.lower) (transverseMagnitude_nonneg piece))

private theorem variation_lt_growth {width gap : Rational} (far : transverseAllowance piece width < gap) :
    width * transverseMagnitude piece < gap * (piece.portDerivativeRange false).lower := by
  have positive := piece.port_regular false
  have cleared := Arithmetic.mul_lt_mul_of_pos_right_direct far positive
  unfold transverseAllowance at cleared
  rwa [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne'] at cleared

namespace Tube

variable {piece} {window : Bounds} {rootDepth : Nat} (tube : Tube piece window rootDepth)

/-- Strictly below the computed tube, the original signed fiber has strictly negative value. -/
public theorem value_neg (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {time parameter : Rational} (timeInside : window.Contains time) (within : (pivotSpan piece).Contains parameter)
    (below : parameter < tube.pivot.lower) : value piece time parameter < 0 := by
  let atAnchor := tube.anchor.interval.lower
  let padding := transverseAllowance piece window.width + rootBracketWidth piece rootDepth
  have inPivot : (pivotSpan piece).Contains atAnchor :=
    ⟨tube.within.1, tube.anchor.interval.valid.trans tube.within.2⟩
  have a : parameter < atAnchor - padding := by
    apply Arithmetic.lt_of_not_ge_direct
    intro near
    rw [tube.pivot_eq] at below
    exact below.2 (Basic.max_le within.1 near)
  have gap : transverseAllowance piece window.width < atAnchor - parameter := by
    have larger := Arithmetic.sub_lt_sub_left_direct a atAnchor
    have noLess : transverseAllowance piece window.width ≤ padding := by
      apply Arithmetic.le_of_sub_nonneg_direct
      rw [show padding - transverseAllowance piece window.width = rootBracketWidth piece rootDepth by
        dsimp only [padding]; ring1]
      exact rootBracketWidth_nonneg piece rootDepth
    exact noLess.trans_lt ((show atAnchor - (atAnchor - padding) = padding by ring1) ▸ larger)
  have clockInside : (clock.fullSpan piece).Contains time :=
    ⟨windowInside.1.trans timeInside.1, timeInside.2.trans windowInside.2⟩
  have beforeAnchor : parameter ≤ atAnchor :=
    Arithmetic.le_of_sub_nonneg_direct ((transverseAllowance_nonneg piece window.width_nonneg).trans_lt gap).le
  have larger := (variation_lt_growth piece gap).trans_le
    (pivot_growth piece clock clockInside within inPivot beforeAnchor)
  have drift := (Basic.le_max_left _ _).trans (drift_le piece clock windowInside timeInside inPivot)
  have original : value piece window.lower atAnchor ≤ 0 := tube.anchor.lower_eq ▸ tube.anchor.below
  have clearance := Arithmetic.sub_pos_direct (drift.trans_lt larger)
  rw [show _ - _ = value piece window.lower atAnchor - value piece time parameter by ring1] at clearance
  exact (Arithmetic.lt_of_sub_pos_direct clearance).trans_le original

/-- Strictly above the computed tube, the original signed fiber has strictly positive value. -/
public theorem value_pos (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {time parameter : Rational} (timeInside : window.Contains time) (within : (pivotSpan piece).Contains parameter)
    (above : tube.pivot.upper < parameter) : 0 < value piece time parameter := by
  let atAnchor := tube.anchor.interval.upper
  let padding := transverseAllowance piece window.width + rootBracketWidth piece rootDepth
  have inPivot : (pivotSpan piece).Contains atAnchor :=
    ⟨tube.within.1.trans tube.anchor.interval.valid, tube.within.2⟩
  have a : atAnchor + padding < parameter := by
    apply Arithmetic.lt_of_not_ge_direct
    intro near
    rw [tube.pivot_eq] at above
    exact above.2 (Basic.le_min within.2 near)
  have gap : transverseAllowance piece window.width < parameter - atAnchor := by
    have larger := Arithmetic.sub_lt_sub_right_direct a atAnchor
    have noLess : transverseAllowance piece window.width ≤ padding := by
      apply Arithmetic.le_of_sub_nonneg_direct
      rw [show padding - transverseAllowance piece window.width = rootBracketWidth piece rootDepth by
        dsimp only [padding]; ring1]
      exact rootBracketWidth_nonneg piece rootDepth
    exact noLess.trans_lt ((show atAnchor + padding - atAnchor = padding by ring1) ▸ larger)
  have clockInside : (clock.fullSpan piece).Contains time :=
    ⟨windowInside.1.trans timeInside.1, timeInside.2.trans windowInside.2⟩
  have afterAnchor := Arithmetic.le_of_sub_nonneg_direct
    (transverseAllowance_nonneg piece window.width_nonneg |>.trans_lt gap).le
  have larger := (variation_lt_growth piece gap).trans_le
    (pivot_growth piece clock clockInside inPivot within afterAnchor)
  have drift := drift_le piece clock windowInside timeInside inPivot
  rw [abs_sub_comm_direct] at drift
  have original : 0 ≤ value piece window.lower atAnchor := tube.anchor.upper_eq ▸ tube.anchor.above
  have clearance := Arithmetic.sub_pos_direct ((Basic.le_max_left _ _).trans drift |>.trans_lt larger)
  rw [show _ - _ = value piece time parameter - value piece window.lower atAnchor by ring1] at clearance
  exact original.trans_lt (Arithmetic.lt_of_sub_pos_direct clearance)

/-- Outside the computed tube, the actual kept side is determined by the original pivot orientation.

This tests the clipping polynomial at the original parameter point. The
proof covers every original clock in the window from its single retained
anchor even when that clock has no representable rational boundary point.
-/
public theorem clipValue_nonpos_iff (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {time parameter : Rational} (timeInside : window.Contains time) (within : (pivotSpan piece).Contains parameter)
    (outside : parameter < tube.pivot.lower ∨ tube.pivot.upper < parameter) :
    clipValue model (point piece time parameter) ≤ 0 ↔
      (if (piece.port false).rising then parameter < tube.pivot.lower else tube.pivot.upper < parameter) := by
  have lowerBound : tube.pivot.lower ≤ tube.pivot.upper := tube.pivot.valid
  cases rising : (piece.port false).rising
  · rw [ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
    rcases outside with below | above
    · have positive := tube.value_neg clock windowInside timeInside within below
      change orientedValue (piece.port false).rising (clipValue model (point piece time parameter)) < 0 at positive
      rw [rising] at positive
      have raw := Arithmetic.neg_lt_neg_direct positive
      change -(0 : Rational) < -(-clipValue model (point piece time parameter)) at raw
      rw [neg_zero, neg_neg] at raw
      exact ⟨fun negative => False.elim ((raw.trans_le negative).false),
        fun above => False.elim ((above.trans (below.trans_le lowerBound)).false)⟩
    · have negative := tube.value_pos clock windowInside timeInside within above
      change 0 < orientedValue (piece.port false).rising (clipValue model (point piece time parameter)) at negative
      rw [rising] at negative
      have raw := Arithmetic.neg_lt_neg_direct negative
      change -(-clipValue model (point piece time parameter)) < -(0 : Rational) at raw
      rw [neg_zero, neg_neg] at raw
      exact ⟨fun _ => above, fun _ => raw.le⟩
  · rw [ite_eq_left rfl]
    rcases outside with below | above
    · have negative := tube.value_neg clock windowInside timeInside within below
      change orientedValue (piece.port false).rising (clipValue model (point piece time parameter)) < 0 at negative
      rw [rising] at negative
      exact ⟨fun _ => below, fun _ => negative.le⟩
    · have positive := tube.value_pos clock windowInside timeInside within above
      change 0 < orientedValue (piece.port false).rising (clipValue model (point piece time parameter)) at positive
      rw [rising] at positive
      exact ⟨fun negative => False.elim ((positive.trans_le negative).false),
        fun below => False.elim ((above.trans (below.trans_le lowerBound)).false)⟩

/-- The paid pivot bounds remain within the original admissible pivot interval. -/
public theorem pivot_refines : tube.pivot.Refines (pivotSpan piece) := by
  rw [tube.pivot_eq]
  exact tubePivot_refines piece _ _ _ _ _

/-- The certain first and last rectangles adjoining the original uncertainty ribbon. -/
public def sideSpan (upper : Bool) : Bounds :=
  if upper then ⟨tube.pivot.upper, (pivotSpan piece).upper, tube.pivot_refines.2⟩
  else ⟨(pivotSpan piece).lower, tube.pivot.lower, tube.pivot_refines.1⟩

/-- The corresponding original signed-coordinate rectangle on one side of the ribbon. -/
public def sideBox (upper : Bool) : Box := tubeBox piece window (tube.sideSpan upper)

/-- The two certain rectangles and the ambiguous ribbon account for the original window content exactly. -/
public theorem content_split :
    boxContent (tube.sideBox false) + boxContent tube.box + boxContent (tube.sideBox true) =
      boxContent (tubeBox piece window (pivotSpan piece)) := by
  rw [sideBox, sideBox, box, tubeBox_content, tubeBox_content, tubeBox_content, tubeBox_content]
  change window.width * (tube.pivot.lower - (pivotSpan piece).lower) + window.width * tube.pivot.width +
    window.width * ((pivotSpan piece).upper - tube.pivot.upper) = window.width * (pivotSpan piece).width
  unfold Bounds.width
  ring1

end Tube

/-- The original central area uncertainty uses the actual common tube width and original clock mass. -/
public def centralRibbonAllowance (clock : piece.Clock) (clockDepth rootDepth : Nat) : Rational :=
  (clock.span piece).width * dyadicTubeWidth piece (clock.span piece) clockDepth rootDepth

/-- In the original contact clock the total ribbon content is bounded by its two finite resolutions. -/
public theorem centralRibbon_content_le (clock : piece.Clock) (clockDepth rootDepth : Nat)
    (tubes : ∀ index : Fin (2 ^ clockDepth),
      Tube piece (ClockCell.dyadicPart (clock.span piece) clockDepth index) rootDepth) :
    sumFin (fun index => boxContent (tubes index).box) ≤ centralRibbonAllowance piece clock clockDepth rootDepth := by
  let domain := clock.span piece
  let bound := dyadicTubeWidth piece domain clockDepth rootDepth
  have every (index : Fin (2 ^ clockDepth)) :
      boxContent (tubes index).box ≤ (ClockCell.dyadicCell domain clockDepth index).signedLength * bound := by
    let window := ClockCell.dyadicPart domain clockDepth index
    change boxContent (tubeBox piece window (tubes index).pivot) ≤ _
    rw [tubeBox_content, ClockCell.dyadicCell_signedLength]
    have pivot := (tubes index).pivot_width_le
    rw [ClockCell.dyadicPart_width] at pivot
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct pivot window.width_nonneg
  have paid := sumFin_le every
  rw [sumFin_mul_right, ClockCell.sumFin_dyadicLength] at paid
  exact paid

/-- The central area allowance halves when both original resolutions advance in tandem. -/
public theorem centralRibbonAllowance_halve (clock : piece.Clock) (clockDepth rootDepth : Nat) :
    centralRibbonAllowance piece clock (clockDepth + 1) (rootDepth + 1) =
      (1 / 2 : Rational) * centralRibbonAllowance piece clock clockDepth rootDepth := by
  unfold centralRibbonAllowance
  rw [dyadicTubeWidth_halve]
  ring1

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
