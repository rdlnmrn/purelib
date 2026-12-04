module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChord
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameExpression
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Chord
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Fiber.LinearizationQuotient
-- Read the same original unit clock tangent in both physical coordinates.
-- The tube controls the already defined nominal increment and its original coordinate fee.
import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # First-order bounds on the actual calibrated contact chord -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth}
variable {windowDepth : Nat} {firstRoot lastRoot : Nat}
variable {firstClock lastClock : Rational} {window : Bounds}

/-- A zero component has zero absolute error, paid by any other component's magnitude. -/
private theorem abs_zero_paid {value fee : Rational} (zero : value = 0) : Fraction.abs value ≤ Fraction.abs fee := by
  rw [zero, abs_of_nonnegative (Basic.le_refl (0 : Rational))]
  exact Arithmetic.abs_nonneg_direct _

/-- The nominal implicit clock tangent has no secant error in its transverse coordinate. -/
private theorem physical_gap_le (piece : ContactPiece cell contactDepth)
    (firstClock lastClock firstPivot lastPivot : Rational) :
    let first := point piece firstClock firstPivot
    let last := point piece lastClock lastPivot
    let gap := lastClock - firstClock
    let native := tangent piece first
    let error := Fraction.abs ((lastPivot - firstPivot) - gap * pivotSlope piece first)
    Fraction.abs (last.re - first.re - gap * native.re) ≤ error ∧
      Fraction.abs (last.im - first.im - gap * native.im) ≤ error := by
  cases axis : (piece.port false).axis <;> cases direction : piece.forwardClock <;>
    simp only [-eq_self, -iff_self, point, coordinate, tangent, axis, direction, fiberPoint, Axis.replace,
      orientedValue, ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)]
  all_goals constructor
  all_goals first | exact Basic.le_refl _ | apply abs_zero_paid; ring1

/-- The original interval's literal pivot slack includes both root resolutions and both secant widths. -/
private def framePivotFee (tube : Tube piece window windowDepth)
    (first : ContactFiberSample piece firstClock firstRoot) (last : ContactFiberSample piece lastClock lastRoot) :
    Rational :=
  (rootBracketWidth piece firstRoot * pivotMagnitude piece + rootBracketWidth piece lastRoot * pivotMagnitude piece +
    FiberRanges.affineFee level tube.box first.midpointTag last.midpointTag) /
      (piece.portDerivativeRange false).lower

/-- Scaling the original level velocity by its inverse speed recovers the actual unit clock derivative. -/
private theorem clockMove (gap speed coordinate velocity : Rational) (positive : 0 < speed)
    (same : coordinate * speed = velocity) :
    (gap / speed) * velocity = gap * coordinate := by
  rw [← same]
  calc
    _ = ((gap / speed) * speed) * coordinate := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']

/-- Both clock displacement components are paid by the exact tube bracket error. -/
private theorem framePhysicalGap_le (clock : piece.Clock) (tube : Tube piece window windowDepth)
    (windowInside : window.Refines (clock.fullSpan piece))
    (first : ContactFiberSample piece firstClock firstRoot) (last : ContactFiberSample piece lastClock lastRoot)
    (firstInside : window.Contains firstClock) (lastInside : window.Contains lastClock)
    (firstDeeper : windowDepth ≤ firstRoot) (lastDeeper : windowDepth ≤ lastRoot) :
    let start := first.midpointTag
    let finish := last.midpointTag
    let velocity := levelVelocity level ⟨start.re, start.im⟩
    let scalar := (lastClock - firstClock) / contactClockSpeed piece start
    Fraction.abs (finish.re - start.re - scalar * velocity.x) ≤ framePivotFee tube first last ∧
      Fraction.abs (finish.im - start.im - scalar * velocity.y) ≤ framePivotFee tube first last := by
  let start := first.midpointTag
  let finish := last.midpointTag
  let velocity := levelVelocity level ⟨start.re, start.im⟩
  let speed := contactClockSpeed piece start
  let native := tangent piece start
  let gap := lastClock - firstClock
  have contained := first.midpointTag_inside (clock := clock)
    ⟨windowInside.1.trans firstInside.1, firstInside.2.trans windowInside.2⟩
  have positive : 0 < speed := (piece.port_regular false).trans_le
    (piece.port_derivative_inside false contained).1
  have actual := tangent_mul_speed piece contained
  have levelRead := levelVelocity_eq_clipTangent level start
  have x : native.re * speed = velocity.x :=
    actual.1.trans (congrArg Point.x levelRead).symm
  have y : native.im * speed = velocity.y :=
    actual.2.trans (congrArg Point.y levelRead).symm
  have movement := physical_gap_le piece firstClock lastClock
    (midpoint first.bracket.interval) (midpoint last.bracket.interval)
  have paid := tube.bracketChord_error_le clock windowInside firstInside lastInside firstDeeper lastDeeper
    first.bracket last.bracket first.within last.within first.checked last.checked
  dsimp only
  change Fraction.abs (finish.re - start.re - (gap / speed) * velocity.x) ≤ framePivotFee tube first last ∧
    Fraction.abs (finish.im - start.im - (gap / speed) * velocity.y) ≤ framePivotFee tube first last
  rw [clockMove gap speed native.re velocity.x positive x, clockMove gap speed native.im velocity.y positive y]
  exact ⟨movement.1.trans paid, movement.2.trans paid⟩

/-- The magnitude of the exact original contact-frame partials at the initial tag. -/
private def frameDerivativeMagnitude (input : RationalFunction 2) (tag : Canonical) : Rational :=
  let point : Point Rational := ⟨tag.re, tag.im⟩
  Fraction.abs ((input.derivative 0).eval point.environment) +
    Fraction.abs ((input.derivative 1).eval point.environment)

/-- The original quotient pays its affine remainder plus both exact clock displacement errors. -/
private def frameCoordinateFee (input : RationalFunction 2) (box : Box) (first last : Canonical)
    (physicalFee : Rational) : Rational :=
  FiberRanges.quotientAffineFee input box first last + frameDerivativeMagnitude input first * physicalFee

/-- First-order error of the same quotient about a specified nominal physical displacement. -/
private theorem frameCoordinateFee_paid (input : RationalFunction 2) (box : Box) {first last : Canonical}
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (firstDefined : input.Defined (⟨first.re, first.im⟩ : Point Rational).environment)
    (lastDefined : input.Defined (⟨last.re, last.im⟩ : Point Rational).environment)
    (dx dy physicalFee : Rational)
    (horizontal : Fraction.abs (last.re - first.re - dx) ≤ physicalFee)
    (vertical : Fraction.abs (last.im - first.im - dy) ≤ physicalFee) :
    let start : Point Rational := ⟨first.re, first.im⟩
    let finish : Point Rational := ⟨last.re, last.im⟩
    Fraction.abs (input.eval finish.environment - input.eval start.environment -
      FiberRanges.quotientDifferential input first dx dy) ≤ frameCoordinateFee input box first last physicalFee := by
  let start : Point Rational := ⟨first.re, first.im⟩
  let finish : Point Rational := ⟨last.re, last.im⟩
  let a := (input.derivative 0).eval start.environment
  let b := (input.derivative 1).eval start.environment
  let x := last.re - first.re
  let y := last.im - first.im
  let exactLinear := FiberRanges.quotientDifferential input first x y
  let nominal := FiberRanges.quotientDifferential input first dx dy
  have affine := FiberRanges.quotientAffineResidual_le input box firstInside lastInside firstDefined lastDefined
  have defect : exactLinear - nominal = (x - dx) * a + (y - dy) * b := by
    dsimp only [exactLinear, nominal, FiberRanges.quotientDifferential, a, b]
    ring1
  have paid : Fraction.abs (exactLinear - nominal) ≤ (Fraction.abs a + Fraction.abs b) * physicalFee := by
    rw [defect]
    apply (abs_add_le_direct _ _).trans
    rw [abs_mul_direct, abs_mul_direct]
    exact (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct horizontal (Arithmetic.abs_nonneg_direct a))
      (Arithmetic.mul_le_mul_of_nonneg_right_direct vertical (Arithmetic.abs_nonneg_direct b))).trans_eq (by ring1)
  change Fraction.abs (input.eval finish.environment - input.eval start.environment - nominal) ≤ _
  rw [show input.eval finish.environment - input.eval start.environment - nominal =
    (input.eval finish.environment - input.eval start.environment - exactLinear) + (exactLinear - nominal) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct affine paid)

/-- The original tube supplies both exact coordinate allowances on the calibrated contact-ray secant. -/
public def contactFramedChordSecantFees (height : Sparse Rational 2) (grid : Quadrature)
    (tube : Tube piece window windowDepth)
    (first : ContactFiberSample piece firstClock firstRoot) (last : ContactFiberSample piece lastClock lastRoot) :
    Rational × Rational :=
  let fields := contactFrameExpressions level height grid
  let fee := framePivotFee tube first last
  (frameCoordinateFee fields.1 tube.box first.midpointTag last.midpointTag fee,
    frameCoordinateFee fields.2 tube.box first.midpointTag last.midpointTag fee)

/-- The shrinking original tube controls both exact calibrated frame secant residuals.

The two quotient remainder allowances read their own original polynomial
secant enclosures. Both physical source tags are the original retained
bracket midpoints. Their actual clock slope and root widths enter through
the same checked local tube.
-/
public theorem contactFramedChordJet_tube_le (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) (tube : Tube piece window windowDepth)
    (windowInside : window.Refines (clock.fullSpan piece))
    (first : ContactFiberSample piece firstClock firstRoot) (last : ContactFiberSample piece lastClock lastRoot)
    (firstInside : window.Contains firstClock) (lastInside : window.Contains lastClock)
    (firstDeeper : windowDepth ≤ firstRoot) (lastDeeper : windowDepth ≤ lastRoot) :
    let base := (contactFrameJet level height grid first.midpointTag).1
    let head := (contactFrameJet level height grid last.midpointTag).1
    let nominal := contactFramedChordJet height grid first lastClock
    let fees := contactFramedChordSecantFees height grid tube first last
    Fraction.abs (head.re - base.re - nominal.re) ≤ fees.1 ∧
      Fraction.abs (head.im - base.im - nominal.im) ≤ fees.2 := by
  let firstTag := first.midpointTag
  let lastTag := last.midpointTag
  let point : Point Rational := ⟨firstTag.re, firstTag.im⟩
  let finish : Point Rational := ⟨lastTag.re, lastTag.im⟩
  let fields := contactFrameExpressions level height grid
  let velocity := levelVelocity level point
  let scalar := (lastClock - firstClock) / contactClockSpeed piece firstTag
  let dx := scalar * velocity.x
  let dy := scalar * velocity.y
  have insideStart : tube.box.Contains firstTag := tube.contains_bracket clock windowInside firstInside firstDeeper
    first.bracket first.within first.checked ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have insideFinish : tube.box.Contains lastTag := tube.contains_bracket clock windowInside lastInside lastDeeper
    last.bracket last.within last.checked ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have firstDefined := contactFrameExpressions_defined level height grid point
  have lastDefined := contactFrameExpressions_defined level height grid finish
  have physical := framePhysicalGap_le clock tube windowInside first last firstInside lastInside firstDeeper lastDeeper
  dsimp only at physical
  have x := frameCoordinateFee_paid fields.1 tube.box insideStart insideFinish firstDefined.1 lastDefined.1
    dx dy (framePivotFee tube first last) physical.1 physical.2
  have y := frameCoordinateFee_paid fields.2 tube.box insideStart insideFinish firstDefined.2 lastDefined.2
    dx dy (framePivotFee tube first last) physical.1 physical.2
  have original := contactFrameExpressions_tangent level height grid firstTag
  have nominal : contactFramedChordJet height grid first lastClock =
      ⟨FiberRanges.quotientDifferential fields.1 firstTag dx dy,
        FiberRanges.quotientDifferential fields.2 firstTag dx dy⟩ := by
    dsimp only [contactFramedChordJet]
    rw [original]
    apply Pair.ext <;> dsimp only [Pair.scale, FiberRanges.quotientDifferential, velocity, dx, dy, scalar, point] <;>
      ring1
  dsimp only
  rw [contactFrameExpressions_position, contactFrameExpressions_position, nominal]
  exact ⟨x, y⟩

/-- The original tube's root fees and shared coordinate width pay the local physical secant error. -/
private def framePivotWidthFee (piece : ContactPiece cell contactDepth) (firstRoot lastRoot : Nat)
    (radius width : Rational) : Rational :=
  (rootBracketWidth piece firstRoot * pivotMagnitude piece + rootBracketWidth piece lastRoot * pivotMagnitude piece +
    (level.secantWidthCoefficient radius 0 + level.secantWidthCoefficient radius 1) * width ^ 2) /
      (piece.portDerivativeRange false).lower

/-- The calibrated frame secant coefficients separate quadratic width from the two retained root costs. -/
public def contactFramedChordSecantWidthFees (height : Sparse Rational 2) (grid : Quadrature)
    (first : ContactFiberSample piece firstClock firstRoot) (last : ContactFiberSample piece lastClock lastRoot)
    (radius width : Rational) : Rational × Rational :=
  let fields := contactFrameExpressions level height grid
  let pivot := framePivotWidthFee piece firstRoot lastRoot radius width
  let start := first.midpointTag
  let finish := last.midpointTag
  let fee (input : RationalFunction 2) :=
    FiberRanges.quotientAffineWidthCoefficient input radius start finish * width ^ 2 +
      frameDerivativeMagnitude input start * pivot
  (fee fields.1, fee fields.2)

/-- Both actual frame secant fees use squared physical width plus the two original root resolutions.

The radius and width bound only the actual rational coordinate intervals.
All coefficients and endpoint quotient corrections come from the retained
frame expressions. In particular, the radius can be a common bound of the
whole original leaf, while each width is paid by its own dyadic tube.
-/
public theorem contactFramedChordSecantFees_le_width (height : Sparse Rational 2) (grid : Quadrature)
    (clock : piece.Clock) (tube : Tube piece window windowDepth)
    (windowInside : window.Refines (clock.fullSpan piece))
    (first : ContactFiberSample piece firstClock firstRoot) (last : ContactFiberSample piece lastClock lastRoot)
    (firstInside : window.Contains firstClock) (lastInside : window.Contains lastClock)
    (firstDeeper : windowDepth ≤ firstRoot) (lastDeeper : windowDepth ≤ lastRoot)
    (radius width : Rational) (nonnegative : 0 ≤ width)
    (magnitudes : ∀ axis, (clipCoordinates tube.box axis).magnitude ≤ radius)
    (widths : ∀ axis, (clipCoordinates tube.box axis).width ≤ width) :
    let original := contactFramedChordSecantFees height grid tube first last
    let budget := contactFramedChordSecantWidthFees height grid first last radius width
    original.1 ≤ budget.1 ∧ original.2 ≤ budget.2 := by
  let start := first.midpointTag
  let finish := last.midpointTag
  let fields := contactFrameExpressions level height grid
  have firstMem : tube.box.Contains start := tube.contains_bracket clock windowInside firstInside firstDeeper
    first.bracket first.within first.checked ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have lastMem : tube.box.Contains finish := tube.contains_bracket clock windowInside lastInside lastDeeper
    last.bracket last.within last.checked ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have x : Fraction.abs (finish.re - start.re) ≤ width :=
    (Bounds.abs_sub_le_width (clipCoordinates_mem lastMem 0) (clipCoordinates_mem firstMem 0)).trans (widths 0)
  have y : Fraction.abs (finish.im - start.im) ≤ width :=
    (Bounds.abs_sub_le_width (clipCoordinates_mem lastMem 1) (clipCoordinates_mem firstMem 1)).trans (widths 1)
  have pivot : framePivotFee tube first last ≤ framePivotWidthFee piece firstRoot lastRoot radius width := by
    have nonlinear := FiberRanges.affineFee_le_width level tube.box radius width nonnegative magnitudes widths x y
    dsimp only [framePivotFee, framePivotWidthFee]
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.add_le_add_direct le_rfl nonlinear)
      (Field.inv_pos_direct (piece.port_regular false)).le
  have terminal := contactFrameExpressions_defined level height grid ⟨finish.re, finish.im⟩
  let pivotWidth := framePivotWidthFee piece firstRoot lastRoot radius width
  have each (input : RationalFunction 2)
      (defined : input.Defined (⟨finish.re, finish.im⟩ : Point Rational).environment) :
      frameCoordinateFee input tube.box start finish (framePivotFee tube first last) ≤
        FiberRanges.quotientAffineWidthCoefficient input radius start finish * width ^ 2 +
          frameDerivativeMagnitude input start * pivotWidth := by
    have affine := FiberRanges.quotientAffineFee_le_width input tube.box radius width nonnegative magnitudes widths
      firstMem lastMem defined
    have derivativeNonneg : 0 ≤ frameDerivativeMagnitude input start := by
      change 0 ≤ Fraction.abs _ + Fraction.abs _
      exact (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct _) (Arithmetic.abs_nonneg_direct _))
    exact Arithmetic.add_le_add_direct affine (Arithmetic.mul_le_mul_of_nonneg_left_direct pivot derivativeNonneg)
  exact ⟨each fields.1 terminal.1, each fields.2 terminal.2⟩

/-- The actual normalized chord-to-angular error paid by the original finite tube.

The two linearization allowances use the original root and clock
resolutions. The affine chord's own denominator variation is computed
from its actual two calibrated rays.
-/
public def contactFramedChordTubeFee (height : Sparse Rational 2) (grid : Quadrature)
    (tube : Tube piece window windowDepth)
    (first : ContactFiberSample piece firstClock firstRoot) (last : ContactFiberSample piece lastClock lastRoot) :
    Rational :=
  let start := (contactFrameJet level height grid first.midpointTag).1
  let finish := (contactFrameJet level height grid last.midpointTag).1
  let fees := contactFramedChordSecantFees height grid tube first last
  (grid.read 1 / grid.fullTurnDenominator) *
    ((Fraction.abs start.re * fees.2 + Fraction.abs start.im * fees.1) / start.norm +
      Differential.chordVariationFee start finish start.norm)

attribute [local irreducible] contactFrameJet contactFramedChordJet contactClockFramedAngular in
/-- Compare one original weighted angular sample with its affine calibrated chord using only its actual tube.

The overlap proof identifies both original bracket midpoints with the
tube. Checked squared nearness pays the affine chord's original norm.
The other allowances are derived from the displayed polynomial secants
and the actual original transverse clock and root brackets.
-/
public theorem contactFramedChord_sub_le_of_tube (height : Sparse Rational 2) (grid chordClock : Quadrature)
    (clock : piece.Clock) (tube : Tube piece window windowDepth)
    (windowInside : window.Refines (clock.fullSpan piece))
    (first : ContactFiberSample piece firstClock firstRoot) (last : ContactFiberSample piece lastClock lastRoot)
    (firstInside : window.Contains firstClock) (lastInside : window.Contains lastClock)
    (firstDeeper : windowDepth ≤ firstRoot) (lastDeeper : windowDepth ≤ lastRoot)
    (near : (Differential.chordIncrement (contactFrameJet level height grid first.midpointTag).1
      (contactFrameJet level height grid last.midpointTag).1).norm ≤
        (contactFrameJet level height grid first.midpointTag).1.norm / 4) :
    Fraction.abs (contactFramedChordReading height grid chordClock first last -
      (lastClock - firstClock) * contactClockFramedAngular piece height grid first.midpointTag) ≤
        contactFramedChordTubeFee height grid tube first last := by
  let start := (contactFrameJet level height grid first.midpointTag).1
  let finish := (contactFrameJet level height grid last.midpointTag).1
  let nominal := contactFramedChordJet height grid first lastClock
  let fees := contactFramedChordSecantFees height grid tube first last
  let factor := grid.read 1 / grid.fullTurnDenominator
  have contained := first.midpointTag_inside (clock := clock)
    ⟨windowInside.1.trans firstInside.1, firstInside.2.trans windowInside.2⟩
  have main := contactFramedChord_sub_le height grid chordClock first last contained near
  have paid := contactFramedChordJet_tube_le height grid clock tube windowInside first last
    firstInside lastInside firstDeeper lastDeeper
  have normPositive : 0 < start.norm :=
    (contactFrameInterpolationFloor piece height).property.1.trans_le
      (contactFrameJet_norm_floor piece height grid first.midpointTag contained)
  have factorPos : 0 ≤ factor := (Field.div_pos_direct
    ((show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one)
    ((show (0 : Rational) < 4 by decide +kernel).trans_le grid.four_le_fullTurnDenominator)).le
  have bound : Differential.chordJetFee start finish nominal start.norm ≤
      (Fraction.abs start.re * fees.2 + Fraction.abs start.im * fees.1) / start.norm := by
    change (Fraction.abs start.re * Fraction.abs (finish.im - start.im - nominal.im) +
      Fraction.abs start.im * Fraction.abs (finish.re - start.re - nominal.re)) / start.norm ≤ _
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.add_le_add_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct paid.2 (Arithmetic.abs_nonneg_direct _))
        (Arithmetic.mul_le_mul_of_nonneg_left_direct paid.1 (Arithmetic.abs_nonneg_direct _)))
      (Field.inv_pos_direct normPositive).le
  exact main.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_right_direct bound _) factorPos)

end Purelib.Geometry.Surfaces.Implicit.Graph
