module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameDirection
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.TubeComparison
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord
-- The clock-rate readback uses the original scalar normalization of the retained contact.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrame
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Calibrated chord observations on the original signed contact brackets -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth}
variable {firstTime lastTime : Rational} {firstDepth lastDepth : Nat}

/-- Parameter one gives the literal sum of the two original coordinate squares. -/
private theorem framePairNorm (x y : Rational) : (⟨x, y⟩ : Pair Rational 1).norm = x ^ 2 + y ^ 2 := by
  dsimp only [Pair.norm]
  ring1

/-- The original positive frame floor pays the original calibrated position's exact norm. -/
public theorem contactFrameJet_norm_floor (piece : ContactPiece cell contactDepth)
    (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) (inside : cell.sample.box.Contains tag) :
    (contactFrameInterpolationFloor piece height).val ≤ (contactFrameJet level height grid tag).1.norm := by
  let floor := contactFrameInterpolationFloor piece height
  let image := contactFrameInterpolation level height grid tag 1
  have unit : (0 : Rational) ≤ 1 := by decide +kernel
  have paid : floor.val ≤ image.x ^ 2 + image.y ^ 2 := floor.property.2 grid tag inside 1 unit le_rfl
  have position : (contactFrameJet level height grid tag).1 = ⟨image.x, image.y⟩ :=
    contactFrameInterpolation_one level height grid tag
  exact paid.trans_eq ((framePairNorm image.x image.y).symm.trans (congrArg Pair.norm position).symm)

/-- The angular phase between two original retained midpoint brackets is observed on their actual framed ray chord.

Both endpoint rays are those at the original physical samples. The
independent chord clock contributes its genuine unit weights. The same
period parameter normalizes all readings into full turns.
-/
@[expose] public def contactFramedChordReading (height : Sparse Rational 2) (grid chordClock : Quadrature)
    (first : ContactFiberSample piece firstTime firstDepth) (last : ContactFiberSample piece lastTime lastDepth) :
    Rational :=
  let start := (contactFrameJet level height grid first.midpointTag).1
  let finish := (contactFrameJet level height grid last.midpointTag).1
  (grid.read 1 / grid.fullTurnDenominator) * Differential.chordReading start finish chordClock

/-- A contact chord's nominal increment uses the exact retained first jet and its own inverse clock speed. -/
@[expose] public def contactFramedChordJet (height : Sparse Rational 2) (grid : Quadrature)
    (first : ContactFiberSample piece firstTime firstDepth) (lastTime : Rational) : Pair Rational 1 :=
  let tag := first.midpointTag
  let jet := contactFrameJet level height grid tag
  Pair.scale ((lastTime - firstTime) / contactClockSpeed piece tag) jet.2

/-- The actual chord-to-tag fee uses the literal secant discrepancy and the actual affine ray norm variation. -/
@[expose] public def contactFramedChordFee (height : Sparse Rational 2) (grid : Quadrature)
    (first : ContactFiberSample piece firstTime firstDepth) (last : ContactFiberSample piece lastTime lastDepth) :
    Rational :=
  let start := (contactFrameJet level height grid first.midpointTag).1
  let finish := (contactFrameJet level height grid last.midpointTag).1
  let nominal := contactFramedChordJet height grid first lastTime
  let floor := start.norm
  (grid.read 1 / grid.fullTurnDenominator) *
    (Differential.chordJetFee start finish nominal floor + Differential.chordVariationFee start finish floor)

/-- The same clock scaling reads one original nominal increment and the actual weighted left angular sample. -/
private theorem contactFramedChordJet_read (height : Sparse Rational 2) (grid : Quadrature)
    (first : ContactFiberSample piece firstTime firstDepth) (lastTime : Rational) :
    let ray := (contactFrameJet level height grid first.midpointTag).1
    (grid.read 1 / grid.fullTurnDenominator) *
      Differential.eta ray (contactFramedChordJet height grid first lastTime) =
      (lastTime - firstTime) * contactClockFramedAngular piece height grid first.midpointTag := by
  dsimp only [contactFramedChordJet, contactClockFramedAngular]
  rw [Differential.tangent_scale]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_mul_direct]
  ring1

/-- Pay one actual weighted contact angular sample by the finite tagged turn of its actual framed ray chord.

The only geometric check is squared displacement of the two retained
framed rays against the actual starting norm. It excludes a zero
through the affine chord. The error uses
the same original inverse clock speed and secant, and separately pays
the entire chord clock at any dyadic resolution.
-/
public theorem contactFramedChord_sub_le (height : Sparse Rational 2) (grid chordClock : Quadrature)
    (first : ContactFiberSample piece firstTime firstDepth) (last : ContactFiberSample piece lastTime lastDepth)
    (inside : cell.sample.box.Contains first.midpointTag)
    (near : (Differential.chordIncrement (contactFrameJet level height grid first.midpointTag).1
      (contactFrameJet level height grid last.midpointTag).1).norm ≤
        (contactFrameJet level height grid first.midpointTag).1.norm / 4) :
    Fraction.abs (contactFramedChordReading height grid chordClock first last -
      (lastTime - firstTime) * contactClockFramedAngular piece height grid first.midpointTag) ≤
        contactFramedChordFee height grid first last := by
  let start := (contactFrameJet level height grid first.midpointTag).1
  let finish := (contactFrameJet level height grid last.midpointTag).1
  let nominal := contactFramedChordJet height grid first lastTime
  let floor := contactFrameInterpolationFloor piece height
  let unitScale := grid.read 1 / grid.fullTurnDenominator
  have scalePositive : 0 < unitScale := Field.div_pos_direct
    ((show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one)
    ((show (0 : Rational) < 4 by decide +kernel).trans_le grid.four_le_fullTurnDenominator)
  have normPositive : 0 < start.norm :=
    floor.property.1.trans_le (contactFrameJet_norm_floor piece height grid first.midpointTag inside)
  have known := Differential.chordReading_sub_eta_le start finish chordClock nominal normPositive le_rfl near
  have sample := contactFramedChordJet_read height grid first lastTime
  change unitScale * Differential.eta start nominal = _ at sample
  change Fraction.abs (unitScale * Differential.chordReading start finish chordClock - _) ≤ _
  rw [← sample, ← mul_sub, abs_mul_direct, abs_of_nonnegative scalePositive.le]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct known scalePositive.le

end Purelib.Geometry.Surfaces.Implicit.Graph
