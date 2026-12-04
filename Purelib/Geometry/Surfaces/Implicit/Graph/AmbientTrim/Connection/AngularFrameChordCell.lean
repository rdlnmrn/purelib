module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordSecant
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # An angular chord observation on one original clock cell -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds}

set_option genInjectivity false in
/-- The two original certified endpoint samples of a clock cell, with independent root depths. -/
public structure ContactFrameCell (piece : ContactPiece cell contactDepth) (window : Bounds) where
  /-- The original starting root depth. -/
  firstDepth : Nat
  /-- The original ending root depth. -/
  lastDepth : Nat
  /-- The actual scheduled left root bracket. -/
  first : ContactFiberSample piece window.lower firstDepth
  /-- The actual successive right root bracket. -/
  last : ContactFiberSample piece window.upper lastDepth

namespace ContactFrameCell

variable (original : ContactFrameCell piece window)
variable (height : Sparse Rational 2) (grid chordClock : Quadrature)

/-- The squared separation of the two actual calibrated sample rays. -/
public def distanceSq : Rational :=
  (Differential.chordIncrement (contactFrameJet level height grid original.first.midpointTag).1
    (contactFrameJet level height grid original.last.midpointTag).1).norm

/-- A quarter of the actual initial calibrated squared norm pays the affine chord's clearance. -/
public def clearanceBudget : Rational :=
  (contactFrameJet level height grid original.first.midpointTag).1.norm / 4

/-- The original clock mass used to measure the framed angular sample at the left endpoint. -/
@[expose] public def angular : Rational :=
  window.width * contactClockFramedAngular piece height grid original.first.midpointTag

set_option genInjectivity false in
/-- The same physical tube pays both actual root samples and the retained comparison. -/
public structure Observation where
  /-- The actual tube can be used with both original endpoint resolutions. -/
  tubeDepth : Nat
  /-- The original containing tube, with its own retained midpoint root evidence. -/
  tube : Tube piece window tubeDepth
  /-- The left endpoint really belongs to the same resolution comparison. -/
  firstDeeper : tubeDepth ≤ original.firstDepth
  /-- The right endpoint really belongs to the same resolution comparison. -/
  lastDeeper : tubeDepth ≤ original.lastDepth
  /-- Both actual framed rays meet the original squared clearance budget. -/
  near : original.distanceSq height grid ≤ original.clearanceBudget height grid
  /-- The retained tagged affine chord value in full turns. -/
  chord : Rational
  /-- The value uses these two same original endpoint samples and the supplied chord clock. -/
  chord_eq : chord = contactFramedChordReading height grid chordClock original.first original.last
  /-- The actual comparison fee from the original tube and exact framed endpoint rays. -/
  fee : Rational
  /-- The stored fee is the original tube's comparison allowance. -/
  fee_eq : fee = contactFramedChordTubeFee height grid tube original.first original.last
  /-- The actual original angular and chord observations satisfy the retained fee. -/
  paid : Fraction.abs (chord - original.angular height grid) ≤ fee

set_option genInjectivity false in
/-- The bounded cell attempt keeps the original endpoint tubes and precise unresolved comparisons. -/
public inductive Check
  | ready (actual : original.Observation height grid chordClock)
  | tubeUnresolved (lower upper : Rational)
      (lower_eq : lower = value piece window.lower (pivotSpan piece).lower)
      (upper_eq : upper = value piece window.lower (pivotSpan piece).upper)
      (failed : ¬ (lower ≤ 0 ∧ 0 ≤ upper))
      (checkedAnchor : checkFiber piece window.lower original.lastDepth =
        .unresolved lower upper lower_eq upper_eq failed)
      (checked : checkTube piece window original.lastDepth =
        .unresolved lower upper lower_eq upper_eq failed checkedAnchor)
  | displacementUnresolved (tubeDepth : Nat) (tube : Tube piece window tubeDepth)
      (firstDeeper : tubeDepth ≤ original.firstDepth) (lastDeeper : tubeDepth ≤ original.lastDepth)
      (distance budget : Rational) (distance_eq : distance = original.distanceSq height grid)
      (budget_eq : budget = original.clearanceBudget height grid) (exceeds : budget < distance)

/-- Project the exact original paid observation when its own cell checks succeeded. -/
public def Check.ready? {original : ContactFrameCell piece window} {height : Sparse Rational 2}
    {grid chordClock : Quadrature} :
    original.Check height grid chordClock → Option (original.Observation height grid chordClock)
  | .ready actual => some actual
  | .tubeUnresolved .. | .displacementUnresolved .. => none

/-- The actual left scheduled bracket prepares its own same-depth tube without another root attempt. -/
private def leftTube : Tube piece window original.firstDepth :=
  let first := original.first
  let pivot := tubePivot piece window first.bracket first.within (rootBracketWidth piece original.firstDepth)
    (rootBracketWidth_nonneg piece original.firstDepth)
  ⟨first.bracket, first.within, first.checked, pivot, rfl⟩

/-- Pay the original weighted angular tag against the same cell's two actual framed endpoint rays. -/
public def read (clock : piece.Clock) (within : window.Refines (clock.fullSpan piece)) :
    original.Check height grid chordClock := by
  let throughTube {tubeDepth : Nat} (tube : Tube piece window tubeDepth)
      (firstDeeper : tubeDepth ≤ original.firstDepth) (lastDeeper : tubeDepth ≤ original.lastDepth) :=
    let distance := original.distanceSq height grid
    let budget := original.clearanceBudget height grid
    if near : distance ≤ budget then
      let chord := contactFramedChordReading height grid chordClock original.first original.last
      let fee := contactFramedChordTubeFee height grid tube original.first original.last
      have paid := contactFramedChord_sub_le_of_tube height grid chordClock clock tube within
        original.first original.last ⟨le_rfl, window.valid⟩ ⟨window.valid, le_rfl⟩ firstDeeper lastDeeper near
      Check.ready ⟨tubeDepth, tube, firstDeeper, lastDeeper, near, chord, rfl, fee, rfl, paid⟩
    else Check.displacementUnresolved tubeDepth tube firstDeeper lastDeeper distance budget rfl rfl
      (Arithmetic.lt_of_not_ge_direct near)
  by_cases leftFine : original.firstDepth ≤ original.lastDepth
  · exact throughTube original.leftTube (Nat.le_refl _) leftFine
  · have rightCoarse : original.lastDepth ≤ original.firstDepth := Nat.le_of_lt (Nat.lt_of_not_ge leftFine)
    exact match selected : checkTube piece window original.lastDepth with
      | .ready tube => throughTube tube rightCoarse (Nat.le_refl _)
      | .unresolved lower upper lower_eq upper_eq failed checkedAnchor =>
          .tubeUnresolved lower upper lower_eq upper_eq failed checkedAnchor selected

end ContactFrameCell

end Purelib.Geometry.Surfaces.Implicit.Graph
