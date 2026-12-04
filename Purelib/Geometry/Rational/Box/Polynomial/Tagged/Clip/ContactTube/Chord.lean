module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Partition
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber.Linearization
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber.Secants
import Purelib.Polynomial.Multivariate.Rational.Enclosure
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Rational contact chord error on the original local clock -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct abs_sub_comm_direct abs_of_nonnegative)
open Interval
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

/-- Differentiate the original pivot coordinate in the original forward transverse clock. -/
public def pivotSlope (tag : Canonical) : Rational :=
  let axis := (piece.port false).axis
  (-orientedValue piece.forwardClock (clipDerivative model axis.other tag)) / clipDerivative model axis tag

/-- The original implicit tangent has one signed unit component in the selected transverse clock. -/
@[expose] public def tangent (tag : Canonical) : Canonical :=
  fiberPoint (piece.port false).axis (orientedValue piece.forwardClock 1) (pivotSlope piece tag)

private theorem originalPivot_nonzero {tag : Canonical} (inside : cell.sample.box.Contains tag) :
    clipDerivative model (piece.port false).axis tag ≠ 0 := by
  have positive := (piece.port_regular false).trans_le (piece.port_derivative_inside false inside).1
  intro zero
  rw [zero] at positive
  cases rising : (piece.port false).rising <;> rw [rising] at positive
  · change (0 : Rational) < -0 at positive
    rw [neg_zero] at positive
    exact positive.false
  · exact positive.false

private theorem div_mul_oriented (rising : Bool) (numerator denominator : Rational) (nonzero : denominator ≠ 0) :
    (numerator / denominator) * orientedValue rising denominator = orientedValue rising numerator := by
  have cancel := Fraction.Field.div_mul_cancel_of_ne numerator denominator nonzero
  cases rising
  · change numerator / denominator * (-denominator) = -numerator
    calc
      _ = -(numerator / denominator * denominator) := by ring1
      _ = _ := congrArg Neg.neg cancel
  · exact cancel

/-- Multiplying the clock tangent by its genuine directed speed recovers both original level-tangent coordinates. -/
public theorem tangent_mul_speed {tag : Canonical} (inside : cell.sample.box.Contains tag) :
    let speed := orientedValue (piece.port false).rising (clipDerivative model (piece.port false).axis tag)
    (tangent piece tag).re * speed = (clipTangent model tag).re ∧
      (tangent piece tag).im * speed = (clipTangent model tag).im := by
  let axis := (piece.port false).axis
  let dp := clipDerivative model axis tag
  let dt := clipDerivative model axis.other tag
  let rising := (piece.port false).rising
  have pivot := div_mul_oriented rising (-orientedValue piece.forwardClock dt) dp (originalPivot_nonzero piece inside)
  change pivotSlope piece tag * orientedValue rising dp = _ at pivot
  unfold tangent
  change (fiberPoint axis (orientedValue piece.forwardClock 1) (pivotSlope piece tag)).re * orientedValue rising dp =
    (clipTangent model tag).re ∧
    (fiberPoint axis (orientedValue piece.forwardClock 1) (pivotSlope piece tag)).im * orientedValue rising dp =
    (clipTangent model tag).im
  have ordered : piece.forwardClock = (match axis with | .x => rising | .y => !rising) := rfl
  rw [ordered] at pivot ⊢
  cases direction : axis <;> cases sign : rising <;>
    simp only [-eq_self, -iff_self, dp, dt, direction, sign, fiberPoint, Axis.replace, Axis.other,
      orientedValue, clipTangent, Bool.not, neg_neg, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] at pivot ⊢
  all_goals first | exact ⟨pivot, by ring1⟩ | exact ⟨by ring1, pivot⟩

/-- A forward signed transverse displacement and physical pivot displacement give the exact original affine term. -/
private theorem chord_affine (model : Sparse Rational 2) (axis : Axis) (forward : Bool)
    (firstTime lastTime firstPivot lastPivot : Rational) :
    let first := fiberPoint axis (orientedValue forward firstTime) firstPivot
    let last := fiberPoint axis (orientedValue forward lastTime) lastPivot
    let gap := lastTime - firstTime
    (last.re - first.re) * clipDerivative model .x first + (last.im - first.im) * clipDerivative model .y first =
      (lastPivot - firstPivot) * clipDerivative model axis first +
        gap * orientedValue forward (clipDerivative model axis.other first) := by
  cases axis <;> cases forward <;> simp only [-eq_self, -iff_self, fiberPoint, Axis.replace, Axis.other, orientedValue,
    ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- The original whole-leaf secant magnitude for the measured pivot coordinate. -/
public def pivotMagnitude : Rational :=
  (model.encloseSecant (clipCoordinates cell.sample.box) (axisIndex (piece.port false).axis)).magnitude

/-- The original polynomial residual at the chosen rational midpoint is paid by its actual root bracket width. -/
public theorem bracketMidpoint_residual_le (clock : piece.Clock) {time : Rational}
    (clockInside : (clock.fullSpan piece).Contains time)
    (bracket : Bracket (value piece time) 0) (within : bracket.interval.Refines (pivotSpan piece)) :
    Fraction.abs (clipValue model (point piece time (Bisection.midpoint bracket.interval))) ≤
      bracket.interval.width * pivotMagnitude piece := by
  let axis := (piece.port false).axis
  let sign := (piece.port false).rising
  let span := bracket.interval
  let folded := Bisection.midpoint span
  let secants := FiberRanges.ofBox model cell.sample.box axis
  have across := coordinate_inside piece clock clockInside
  have inner : (pivotSpan piece).Contains folded :=
    ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
  have low : (pivotSpan piece).Contains span.lower := ⟨within.1, span.valid.trans within.2⟩
  have high : (pivotSpan piece).Contains span.upper := ⟨within.1.trans span.valid, within.2⟩
  have left := secants.variation_le across low inner
  have right := secants.variation_le across inner high
  have magnitude : secants.secants.magnitude = pivotMagnitude piece := by
    rw [secants.secants_eq]
    rfl
  have weighted {a b : Rational} (aInside : span.Contains a) (bInside : span.Contains b) (ordered : a ≤ b) :
      Fraction.abs (b - a) * secants.secants.magnitude ≤ span.width * pivotMagnitude piece := by
    rw [magnitude, abs_of_nonnegative (Arithmetic.sub_nonneg_direct ordered)]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.sub_le_sub_direct bInside.2 aInside.1)
      (Bounds.magnitude_nonneg _)
  have first := left.trans (weighted ⟨le_rfl, span.valid⟩ ⟨lower_le_midpoint _, midpoint_le_upper _⟩
    (lower_le_midpoint _))
  have last := right.trans (weighted ⟨lower_le_midpoint _, midpoint_le_upper _⟩ ⟨span.valid, le_rfl⟩
    (midpoint_le_upper _))
  let raw (parameter : Rational) := clipValue model (point piece time parameter)
  have diff (first last : Rational) :
      Fraction.abs (orientedValue sign last - orientedValue sign first) = Fraction.abs (last - first) := by
    cases rising : sign
    · change Fraction.abs (-last - -first) = _
      rw [show -last - -first = first - last by ring1, abs_sub_comm_direct]
    · rfl
  have early : value piece time folded - value piece time span.lower ≤ span.width * pivotMagnitude piece := by
    apply (Basic.le_max_left _ _).trans
    change Fraction.abs (orientedValue sign (raw folded) - orientedValue sign (raw span.lower)) ≤ _
    rw [diff]
    exact first
  have late : value piece time span.upper - value piece time folded ≤ span.width * pivotMagnitude piece := by
    apply (Basic.le_max_left _ _).trans
    change Fraction.abs (orientedValue sign (raw span.upper) - orientedValue sign (raw folded)) ≤ _
    rw [diff]
    exact last
  have below : value piece time span.lower ≤ 0 := bracket.lower_eq ▸ bracket.below
  have above : 0 ≤ value piece time span.upper := bracket.upper_eq ▸ bracket.above
  have positive : value piece time folded ≤ span.width * pivotMagnitude piece := by
    have paid := Arithmetic.sub_le_sub_left_direct below (value piece time folded)
    exact (show value piece time folded = value piece time folded - 0 by ring1).trans_le (paid.trans early)
  have negative : -value piece time folded ≤ span.width * pivotMagnitude piece := by
    have paid := Arithmetic.sub_le_sub_right_direct above (value piece time folded)
    exact (show -value piece time folded = 0 - value piece time folded by ring1).trans_le (paid.trans late)
  have estimated : Fraction.abs (value piece time folded) ≤ span.width * pivotMagnitude piece :=
    Basic.max_le positive negative
  change Fraction.abs (orientedValue sign (raw folded)) ≤ _ at estimated
  cases rising : sign
  · rw [rising] at estimated
    change Fraction.abs (-raw folded) ≤ _ at estimated
    rw [abs_neg_direct] at estimated
    exact estimated
  · rw [rising] at estimated
    exact estimated

/-- The actual checked midpoint residual decreases by half with each original bisection. -/
public theorem checkFiber_midpoint_residual_le (clock : piece.Clock) {time : Rational}
    (clockInside : (clock.fullSpan piece).Contains time) (rootDepth : Nat)
    (bracket : Bracket (value piece time) 0) (within : bracket.interval.Refines (pivotSpan piece))
    (actual : checkFiber piece time rootDepth = .bracketed bracket within) :
    Fraction.abs (clipValue model (point piece time (Bisection.midpoint bracket.interval))) ≤
      rootBracketWidth piece rootDepth * pivotMagnitude piece := by
  have paid := bracketMidpoint_residual_le piece clock clockInside bracket within
  rw [checkFiber_width_eq piece time rootDepth bracket within actual] at paid
  exact paid

namespace Tube

variable {piece} {window : Bounds} {rootDepth : Nat} (tube : Tube piece window rootDepth)

/-- Pay the contact chord's deviation from the original implicit derivative in one retained clock tube.

The two literal polynomial residuals pay endpoint approximation. The
remaining allowance uses the differences in the two physical coordinates
and their original shrinking secant enclosures. The denominator is the
original uniform positive pivot floor of the same admitted contact leaf.
-/
public theorem pivotChord_error_le (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {firstTime lastTime firstPivot lastPivot : Rational}
    (firstInside : tube.box.Contains (point piece firstTime firstPivot))
    (lastInside : tube.box.Contains (point piece lastTime lastPivot)) :
    let first := point piece firstTime firstPivot
    let last := point piece lastTime lastPivot
    let gap := lastTime - firstTime
    let xRange := (FiberRanges.ofBox model tube.box .x).secants
    let yRange := (FiberRanges.ofBox model tube.box .y).secants
    Fraction.abs ((lastPivot - firstPivot) - gap * pivotSlope piece first) ≤
      (Fraction.abs (clipValue model first) + Fraction.abs (clipValue model last) +
        (Fraction.abs (last.re - first.re) * xRange.width + Fraction.abs (last.im - first.im) * yRange.width)) /
          (piece.portDerivativeRange false).lower := by
  let first := point piece firstTime firstPivot
  let last := point piece lastTime lastPivot
  let gap := lastTime - firstTime
  let axis := (piece.port false).axis
  let dp := clipDerivative model axis first
  let dt := orientedValue piece.forwardClock (clipDerivative model axis.other first)
  let floor := (piece.portDerivativeRange false).lower
  let affine := (last.re - first.re) * clipDerivative model .x first +
    (last.im - first.im) * clipDerivative model .y first
  let xRange := (FiberRanges.ofBox model tube.box .x).secants
  let yRange := (FiberRanges.ofBox model tube.box .y).secants
  let remainder := Fraction.abs (last.re - first.re) * xRange.width +
    Fraction.abs (last.im - first.im) * yRange.width
  have signedFloor : floor ≤ orientedValue (piece.port false).rising dp :=
    (piece.port_derivative_inside false (tube.box_inside clock windowInside firstInside)).1
  have positive : 0 < floor := piece.port_regular false
  have nonzero : dp ≠ 0 := originalPivot_nonzero piece (tube.box_inside clock windowInside firstInside)
  have absFloor : floor ≤ Fraction.abs dp := by
    cases rising : (piece.port false).rising <;> rw [rising] at signedFloor
    · exact signedFloor.trans (Basic.le_max_right _ _)
    · exact signedFloor.trans (Basic.le_max_left _ _)
  have signed : dp * pivotSlope piece first = -dt := by
    unfold pivotSlope
    change dp * (-dt / dp) = -dt
    rw [Fraction.Field.mul_comm, Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
  let displacement := lastPivot - firstPivot - gap * pivotSlope piece first
  have factor : Fraction.abs (displacement * dp) = Fraction.abs affine := by
    apply congrArg Fraction.abs
    have original : affine = (lastPivot - firstPivot) * dp + gap * dt :=
      chord_affine model axis piece.forwardClock firstTime lastTime firstPivot lastPivot
    rw [original]
    calc
      displacement * dp = (lastPivot - firstPivot) * dp - gap * (dp * pivotSlope piece first) := by
        unfold displacement
        ring1
      _ = _ := by rw [signed]; ring1
  have Taylor : Fraction.abs (clipValue model last - clipValue model first - affine) ≤ remainder :=
    FiberRanges.affineResidual_le model tube.box firstInside lastInside
  have total : Fraction.abs affine ≤ Fraction.abs (clipValue model first) + Fraction.abs (clipValue model last) +
      remainder := by
    let defect := clipValue model last - clipValue model first - affine
    have split : affine = clipValue model last + (-clipValue model first + -defect) := by
      unfold defect
      ring1
    conv_lhs => rw [split]
    refine (abs_add_le_direct _ _).trans ?_
    have remaining := abs_add_le_direct (-clipValue model first) (-defect)
    rw [abs_neg_direct, abs_neg_direct] at remaining
    have value := Arithmetic.add_le_add_direct (le_refl (Fraction.abs (clipValue model last)))
      (remaining.trans (Arithmetic.add_le_add_direct (le_refl _) Taylor))
    exact value.trans_eq (by ring1)
  dsimp only
  apply (Field.le_div_iff_pos positive).mpr
  change Fraction.abs displacement * floor ≤ _
  have left := Arithmetic.mul_le_mul_of_nonneg_left_direct absFloor (Arithmetic.abs_nonneg_direct displacement)
  rw [← abs_mul_direct, factor] at left
  exact left.trans total

/-- Bound the actual original retained midpoint chord with two finite root budgets and the original tube secants.

Both root attempts may use independent precisions. Their bracket tags
remain attached to the original fibers, and the derivative is read at
the first selected tag without requiring an exact rational zero.
-/
public theorem bracketChord_error_le (clock : piece.Clock) (windowInside : window.Refines (clock.fullSpan piece))
    {firstTime lastTime : Rational} (firstTimeInside : window.Contains firstTime)
    (lastTimeInside : window.Contains lastTime) {firstDepth lastDepth : Nat}
    (firstDeeper : rootDepth ≤ firstDepth) (lastDeeper : rootDepth ≤ lastDepth)
    (first : Bracket (value piece firstTime) 0) (last : Bracket (value piece lastTime) 0)
    (firstWithin : first.interval.Refines (pivotSpan piece)) (lastWithin : last.interval.Refines (pivotSpan piece))
    (firstRetained : checkFiber piece firstTime firstDepth = .bracketed first firstWithin)
    (lastRetained : checkFiber piece lastTime lastDepth = .bracketed last lastWithin) :
    let firstPivot := Bisection.midpoint first.interval
    let lastPivot := Bisection.midpoint last.interval
    let a := point piece firstTime firstPivot
    let b := point piece lastTime lastPivot
    let xRange := (FiberRanges.ofBox model tube.box .x).secants
    let yRange := (FiberRanges.ofBox model tube.box .y).secants
    Fraction.abs ((lastPivot - firstPivot) - (lastTime - firstTime) * pivotSlope piece a) ≤
      (rootBracketWidth piece firstDepth * pivotMagnitude piece +
        rootBracketWidth piece lastDepth * pivotMagnitude piece +
        (Fraction.abs (b.re - a.re) * xRange.width + Fraction.abs (b.im - a.im) * yRange.width)) /
          (piece.portDerivativeRange false).lower := by
  have firstInside := tube.contains_bracket clock windowInside firstTimeInside firstDeeper first firstWithin
    firstRetained ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have lastInside := tube.contains_bracket clock windowInside lastTimeInside lastDeeper last lastWithin lastRetained
    ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have clockContained {time : Rational} (inside : window.Contains time) : (clock.fullSpan piece).Contains time :=
    ⟨windowInside.1.trans inside.1, inside.2.trans windowInside.2⟩
  have firstError := checkFiber_midpoint_residual_le piece clock (clockContained firstTimeInside) firstDepth
    first firstWithin firstRetained
  have lastError := checkFiber_midpoint_residual_le piece clock (clockContained lastTimeInside) lastDepth
    last lastWithin lastRetained
  have paid := tube.pivotChord_error_le clock windowInside firstInside lastInside
  refine paid.trans ?_
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.add_le_add_right_direct
    (Arithmetic.add_le_add_direct firstError lastError) _) (Field.inv_pos_direct (piece.port_regular false)).le

end Tube

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
