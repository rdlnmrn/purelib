module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingFrameWord
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimEndpoint.PolygonWindingAffine
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Curve.Word
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Exact winding and rational period cutoff of the original attached trim frame word -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank

open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Polygon.Vertical (Region)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Boundary (ReadingRequest)
open Purelib.Geometry.Rational.Plane.Turn.Differential (phasedWordReading phasedWordCutoff)

variable {equation trim : Sparse Rational 3} {count : Nat} {bank : Fin count → ChartArc equation trim}
variable {attempts : FaceAttempts bank} {closed : ClosedBank attempts} {start : Fin count}
variable {orbit : Orbit closed.permutation start}
variable {requests : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit requests} {grid : Quadrature}
variable {angles : AngularAttempts observed grid} {depth : Nat} {walls : closed.WallReadings orbit depth}
variable {frameGrid : Quadrature} (frames : closed.WallFrameReadings orbit walls frameGrid)
variable (frameForward : ∀ position, closed.FrameForward orbit position
  (frames.get (orbit.previousIndex position)).val (frames.get position).val)
variable (chords : closed.ChordReadings orbit)
variable (forward : ∀ position, closed.ChordForward orbit position (chords.get position).val)
variable (region : Region [closed.keptPolygon orbit])
variable (winding : region.WindingCheck) (accepted : winding.fans.Accepted)

include chords forward winding accepted in
/-- The original calibrated lift has the independent triangulated Euler value in positive chart orientation. -/
public theorem frameTurn_eq_euler :
    normalizeTurn (bank := bank) (start := start) (closed.frameTurn orbit walls frames frameForward) =
      Lifted.integerTurns (by decide +kernel) region.triangles.mesh.triangulation.eulerCharacteristic :=
  (congrArg (normalizeTurn (bank := bank) (start := start))
    (closed.frameTurn_eq_tangentTurn orbit walls frames frameForward chords forward)).trans
      (closed.tangentTurn_eq_euler orbit chords forward walls region winding accepted)

include chords forward winding accepted in
/-- The ambient-directed winding keeps the original normal sign of the checked orbit. -/
private theorem frameTurn_eq_signedEuler :
    closed.frameTurn orbit walls frames frameForward =
      Lifted.integerTurns (by decide +kernel) (if (bank start).projectionFrame.2
        then region.triangles.mesh.triangulation.eulerCharacteristic
        else -region.triangles.mesh.triangulation.eulerCharacteristic) := by
  have normalized := frameTurn_eq_euler frames frameForward chords forward region winding accepted
  rw [normalizeTurn_read] at normalized
  cases positive : (bank start).projectionFrame.2 with
  | true =>
    rw [positive] at normalized
    exact normalized
  | false =>
    rw [positive] at normalized
    let framed := closed.frameTurn orbit walls frames frameForward
    have reversed : framed.inverse = Lifted.integerTurns (by decide +kernel)
        region.triangles.mesh.triangulation.eulerCharacteristic := normalized
    exact (Lifted.inverse_inverse framed).symm.trans
      ((congrArg Lifted.inverse reversed).trans (Lifted.inverse_integerTurns _ _))

/-- Negation commutes with the exact canonical integer embedding into rational turns. -/
private theorem integer_neg (count : Int) : ((-count : Int) : Rational) = -(count : Rational) := by
  have cancel := Fraction.Cast.intCast_add_direct count (-count)
  have summed := Int.add_neg_cancel_right 0 count
  rw [Int.zero_add] at summed
  rw [summed] at cancel
  have zero : (count : Rational) + ((-count : Int) : Rational) = 0 := cancel.symm
  calc
    ((-count : Int) : Rational) =
        ((count : Rational) + ((-count : Int) : Rational)) - (count : Rational) := by ring1
    _ = -(count : Rational) := by rw [zero]; ring1

/-- The raw signed bound is unchanged after orienting both sides by the original normal. -/
private theorem directed_gap (positive : Bool) (value : Rational) (euler : Int) :
    Fraction.abs (Differential.directed positive value - (euler : Rational)) =
      Fraction.abs (value - ((if positive then euler else -euler : Int) : Rational)) := by
  cases positive with
  | true => rfl
  | false =>
    change Fraction.abs (-value - (euler : Rational)) =
      Fraction.abs (value - ((-euler : Int) : Rational))
    rw [integer_neg]
    rw [show -value - (euler : Rational) = -(value - -(euler : Rational)) by ring1, Bounds.Abs.abs_neg_direct]

namespace FrameWord

variable (word : FrameWord angles)

/-- Read the exact attached affine word in rational full-turn units and the positive chart orientation. -/
public def periodValue (period clock : Quadrature) : Rational :=
  Differential.directed (bank start).projectionFrame.2
    ((period.read 1 / period.fullTurnDenominator) *
      phasedWordReading (word.rows frames frameForward) FrameScan.ends FrameScan.ascending clock)

/-- Read the common period and original chord clock in the positive orientation of the retained frame word. -/
public theorem periodValue_read (period clock : Quadrature) :
    word.periodValue frames frameForward period clock =
      Differential.directed (bank start).projectionFrame.2
        ((period.read 1 / period.fullTurnDenominator) *
          phasedWordReading (word.rows frames frameForward) FrameScan.ends FrameScan.ascending clock) := (rfl)

/-- The exact original frame scans and independent Euler winding supply both rational depth cutoffs.

The retained raw scan is evaluated using the requested period and chord
clock independently. Its positive-chart sign comes from the original
projection frame, and every stage that pays both cutoffs shares the same
original affine scan geometry and integer Euler charge.
-/
public def eulerPeriodCutoff (radius : Rational) (positive : 0 < radius) :
    {depths : Nat × Nat // ∀ (period clock : Quadrature), depths.1 ≤ period.depth → depths.2 ≤ clock.depth →
      Fraction.abs (word.periodValue frames frameForward period clock -
        (region.triangles.mesh.triangulation.eulerCharacteristic : Rational)) ≤ radius} := by
  have one : (0 : Rational) < 1 := by decide +kernel
  let rows := word.rows frames frameForward
  let euler := region.triangles.mesh.triangulation.eulerCharacteristic
  let sign := (bank start).projectionFrame.2
  let signed := if sign then euler else -euler
  have saved := frameTurn_eq_signedEuler frames frameForward chords forward region winding accepted
  have charge := (word.rows_integer_turn frames frameForward).trans (congrArg (fun turn : Lifted (1 : Rational) =>
    Lifted.integerTurns one turn.winding) saved)
  let cutoff := phasedWordCutoff rows FrameScan.ends FrameScan.ascending FrameScan.scan signed
    (word.rows_direction_path frames frameForward) charge radius positive
  refine ⟨cutoff.val, ?_⟩
  intro period clock periodEnough clockEnough
  unfold periodValue
  rw [directed_gap]
  exact cutoff.property period clock periodEnough clockEnough

end FrameWord
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.ClosedBank
