module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Clock
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber.Secants
-- The pivot law reads the exact retained sweep or turn secant selected by the port.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Finite transverse transport of an admitted original root bracket -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_neg_direct abs_of_nonnegative)
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (piece : ContactPiece cell depth)

/-- The original contact pivot has the same signed secant clearance at every admitted clock. -/
public theorem pivot_growth (observed : piece.Clock) {time first last : Rational}
    (clockInside : (observed.fullSpan piece).Contains time)
    (firstInside : (pivotSpan piece).Contains first) (lastInside : (pivotSpan piece).Contains last)
    (ordered : first ≤ last) :
    (last - first) * (piece.portDerivativeRange false).lower ≤ value piece time last - value piece time first := by
  have across := coordinate_inside piece observed clockInside
  cases piece with
  | sweep _ arc => exact arc.sweep.ranges.oriented_growth _ across firstInside lastInside ordered
  | turn cut =>
    simp only [value, pivotSpan, ContactPiece.port, ContactPiece.portDerivativeRange,
      ite_eq_right (by decide +kernel : (false : Bool) ≠ true)] at across firstInside lastInside ⊢
    generalize cut.turn.entryAxis = axis at across firstInside lastInside ⊢
    cases axis
    · exact cut.turn.horizontal.ranges.oriented_growth _ across firstInside lastInside ordered
    · exact cut.turn.vertical.ranges.oriented_growth _ across firstInside lastInside ordered

/-- The absolute original transverse secant bound on this contact leaf. -/
public def transverseMagnitude : Rational :=
  let across := (piece.port false).axis.other
  (model.encloseSecant (clipCoordinates cell.sample.box) (axisIndex across)).magnitude

/-- The exact transverse magnitude is nonnegative. -/
public theorem transverseMagnitude_nonneg : 0 ≤ transverseMagnitude piece := Bounds.magnitude_nonneg _

/-- Interchanging which coordinate is fixed retains the same original parameter point. -/
private theorem swapFiber (axis : Axis) (clock pivot : Rational) :
    fiberPoint axis clock pivot = fiberPoint axis.other pivot clock := by
  cases axis <;> rfl

/-- Swapping the axis twice preserves the original axis. -/
private theorem other_other (axis : Axis) : axis.other.other = axis := by cases axis <;> rfl

/-- Signed coordinates preserve the absolute difference of the original scalar readings. -/
private theorem absSignedDifference (rising : Bool) (first last : Rational) :
    Fraction.abs (orientedValue rising last - orientedValue rising first) = Fraction.abs (last - first) := by
  cases rising
  · change Fraction.abs ((-last) - (-first)) = _
    rw [show -last - (-first) = -(last - first) by ring1, abs_neg_direct]
  · rfl

/-- A fixed original pivot parameter changes at most by the retained transverse secant magnitude times the clock gap. -/
public theorem transverse_variation (observed : piece.Clock) {first last pivot : Rational}
    (firstInside : (observed.fullSpan piece).Contains first) (lastInside : (observed.fullSpan piece).Contains last)
    (pivotInside : (pivotSpan piece).Contains pivot) (ordered : first ≤ last) :
    Fraction.abs (value piece last pivot - value piece first pivot) ≤
      (last - first) * transverseMagnitude piece := by
  let axis := (piece.port false).axis
  let saved := FiberRanges.ofBox model cell.sample.box axis.other
  have fixed : (axisSpan axis.other.other cell.sample.box).Contains pivot := (other_other axis).symm ▸ pivotInside
  have variation := saved.variation_le fixed (coordinate_inside piece observed firstInside)
    (coordinate_inside piece observed lastInside)
  dsimp only [value, fiberValue]
  rw [absSignedDifference, swapFiber axis (coordinate piece last) pivot,
    swapFiber axis (coordinate piece first) pivot]
  refine variation.trans_eq ?_
  rw [saved.secants_eq]
  unfold coordinate transverseMagnitude
  dsimp only
  rw [absSignedDifference, abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered)]

/-- Pay the exact nonnegative transverse motion across the displayed forward clock width. -/
@[expose] public def transverseAllowance (width : Rational) : Rational :=
  width * transverseMagnitude piece / (piece.portDerivativeRange false).lower

/-- Transverse clock variation pays a nonnegative pivot displacement. -/
public theorem transverseAllowance_nonneg {width : Rational} (nonnegative : 0 ≤ width) :
    0 ≤ transverseAllowance piece width :=
  Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct nonnegative (transverseMagnitude_nonneg piece))
    (piece.port_regular false).le

/-- The actual anchor fiber and a later finite root bracket have nearby crossed endpoints.

The lower endpoint of the later bracket cannot lie past the upper anchor
endpoint plus the paid motion. Its upper endpoint cannot lie before the
lower anchor endpoint minus the same motion. Only the literal bracket
signs are needed, so neither fiber needs a supplied rational root.
-/
public theorem bracketEndpoints_near (observed : piece.Clock) (window : Bounds)
    (windowInside : window.Refines (observed.fullSpan piece)) {time : Rational} (timeInside : window.Contains time)
    (anchor : Bracket (value piece window.lower) 0) (later : Bracket (value piece time) 0)
    (anchorInside : anchor.interval.Refines (pivotSpan piece))
    (laterInside : later.interval.Refines (pivotSpan piece)) :
    let delta := transverseAllowance piece window.width
    anchor.interval.lower - delta ≤ later.interval.upper ∧ later.interval.lower ≤ anchor.interval.upper + delta := by
  let m := (piece.portDerivativeRange false).lower
  let M := transverseMagnitude piece
  let delta := transverseAllowance piece window.width
  have mPos : 0 < m := piece.port_regular false
  have deltaNonnegative : 0 ≤ delta := transverseAllowance_nonneg piece window.width_nonneg
  have anchorClock : (observed.fullSpan piece).Contains window.lower :=
    ⟨windowInside.1, window.valid.trans windowInside.2⟩
  have laterClock : (observed.fullSpan piece).Contains time :=
    ⟨windowInside.1.trans timeInside.1, timeInside.2.trans windowInside.2⟩
  have aLow : (pivotSpan piece).Contains anchor.interval.lower :=
    ⟨anchorInside.1, anchor.interval.valid.trans anchorInside.2⟩
  have aHigh : (pivotSpan piece).Contains anchor.interval.upper :=
    ⟨anchorInside.1.trans anchor.interval.valid, anchorInside.2⟩
  have bLow : (pivotSpan piece).Contains later.interval.lower :=
    ⟨laterInside.1, later.interval.valid.trans laterInside.2⟩
  have bHigh : (pivotSpan piece).Contains later.interval.upper :=
    ⟨laterInside.1.trans later.interval.valid, laterInside.2⟩
  have clockGap : time - window.lower ≤ window.width :=
    Arithmetic.sub_le_sub_right_direct timeInside.2 window.lower
  have drift (pivot : Rational) (located : (pivotSpan piece).Contains pivot) :
      Fraction.abs (value piece time pivot - value piece window.lower pivot) ≤ window.width * M :=
    (transverse_variation piece observed anchorClock laterClock located timeInside.1).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct clockGap (transverseMagnitude_nonneg piece))
  have belowAnchor : value piece window.lower anchor.interval.lower ≤ 0 := anchor.lower_eq ▸ anchor.below
  have aboveAnchor : 0 ≤ value piece window.lower anchor.interval.upper := anchor.upper_eq ▸ anchor.above
  have belowLater : value piece time later.interval.lower ≤ 0 := later.lower_eq ▸ later.below
  have aboveLater : 0 ≤ value piece time later.interval.upper := later.upper_eq ▸ later.above
  constructor
  · by_cases ordered : later.interval.upper ≤ anchor.interval.lower
    · have growth := pivot_growth piece observed laterClock bHigh aLow ordered
      have first : value piece time anchor.interval.lower - value piece time later.interval.upper ≤
          value piece time anchor.interval.lower - value piece window.lower anchor.interval.lower :=
        Arithmetic.sub_le_sub_left_direct (belowAnchor.trans aboveLater) _
      have last := (Basic.le_max_left _ _).trans (drift anchor.interval.lower aLow)
      have gap : anchor.interval.lower - later.interval.upper ≤ delta :=
        (Field.le_div_iff_pos mPos).mpr (growth.trans (first.trans last))
      apply Arithmetic.le_of_sub_nonneg_direct
      rw [show later.interval.upper - (anchor.interval.lower - delta) =
        delta - (anchor.interval.lower - later.interval.upper) by ring1]
      exact Arithmetic.sub_nonneg_direct gap
    · have weaker : anchor.interval.lower - delta ≤ anchor.interval.lower := by
        exact (Arithmetic.sub_le_sub_left_direct deltaNonnegative _).trans_eq (by ring1)
      exact weaker.trans (Arithmetic.le_of_not_gt_direct (fun reverse => ordered reverse.le))
  · by_cases ordered : anchor.interval.upper ≤ later.interval.lower
    · have growth := pivot_growth piece observed laterClock aHigh bLow ordered
      have first : value piece time later.interval.lower - value piece time anchor.interval.upper ≤
          value piece window.lower anchor.interval.upper - value piece time anchor.interval.upper :=
        Arithmetic.sub_le_sub_right_direct (belowLater.trans aboveAnchor) _
      have last : value piece window.lower anchor.interval.upper - value piece time anchor.interval.upper ≤
          window.width * M := by
        have opposite : value piece window.lower anchor.interval.upper - value piece time anchor.interval.upper =
            -(value piece time anchor.interval.upper - value piece window.lower anchor.interval.upper) := by ring1
        rw [opposite]
        exact (Basic.le_max_right _ _).trans (drift anchor.interval.upper aHigh)
      have gap : later.interval.lower - anchor.interval.upper ≤ delta :=
        (Field.le_div_iff_pos mPos).mpr (growth.trans (first.trans last))
      apply Arithmetic.le_of_sub_nonneg_direct
      rw [show anchor.interval.upper + delta - later.interval.lower =
        delta - (later.interval.lower - anchor.interval.upper) by ring1]
      exact Arithmetic.sub_nonneg_direct gap
    · have weaker : anchor.interval.upper ≤ anchor.interval.upper + delta := by
        exact (show anchor.interval.upper = anchor.interval.upper + (0 : Rational) by ring1).trans_le
          (Arithmetic.add_le_add_direct le_rfl deltaNonnegative)
      exact (Arithmetic.le_of_not_gt_direct (fun reverse => ordered reverse.le)).trans weaker

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
