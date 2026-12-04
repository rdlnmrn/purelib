module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Quadrature
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimCrossing.ConnectionChord
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Directed connection chords from the original paired finite trim tags -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Sample

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order (weight_le_sum)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open FirstAxisConnection (chordPeriod slopeTag)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3} {patch : Patch equation box normal}
variable {firstClock : Bool} {direction : SolveDirection patch trim firstClock} {request : ReadingRequest patch trim}
variable {solve : Bounds} {start finish : Rational}
variable {atStart : (box.axis (clockAxis normal firstClock)).Contains start}
variable {atFinish : (box.axis (clockAxis normal firstClock)).Contains finish}

/-- The checked original slope read at this finite joint sample. -/
public def connectionSlope (sample : Sample direction request solve start atStart) : Point Rational :=
  slopeTag request.graphRanges normal sample.retained.first.point

/-- Reversing the original clock changes the same sign on its rate and chord. -/
private theorem signedDifference_abs (forward : Bool) (width rate weight chord : Rational) :
    Fraction.abs (width * (Differential.directed forward rate * weight) - Differential.directed forward chord) =
      Fraction.abs (width * (rate * weight) - chord) := by
  cases forward
  · change Fraction.abs (width * (-rate * weight) - -chord) = _
    rw [show width * (-rate * weight) - -chord = -(width * (rate * weight) - chord) by ring1,
      Bounds.Abs.abs_neg_direct]
  · rfl

set_option genInjectivity false in
/-- The original first-axis slope chord and paid error on a pair of original finite trim tags. -/
public structure ConnectionChord (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) where
  /-- The checked slopes are the actual original endpoint readings. -/
  source : Point Rational
  target : Point Rational
  source_eq : source = first.connectionSlope
  target_eq : target = last.connectionSlope
  /-- The original physical clock fixes the sign of the connection chord. -/
  chord : Rational
  chord_eq : chord = Differential.directed (direction.clockSlice start atStart).boundaryForward
    (chordPeriod request.period source target)
  /-- The original retagging allowance on these same two finite samples. -/
  allowance : Rational
  /-- The same clock step weights the original stored connection rate. -/
  paid : Fraction.abs ((finish - start) * first.terms.connection - chord) ≤ allowance

/-- Compute the signed slope chord from two original clock samples and their exact cached slopes.

The coordinate magnitudes come from the original chart. The displacement
uses these very two finite ambient points. The checked trim tangent
defect also uses the original two polynomial residuals.
-/
public def checkConnectionChord (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish)
    (startSlope : Point Rational) (source_eq : startSlope = first.connectionSlope)
    (endSlope : Point Rational) (target_eq : endSlope = last.connectionSlope) : ConnectionChord first last :=
  let before := first.retained.first
  let after := last.retained.first
  let magnitudes := fun axis : Fin 3 => (box.axis axis).magnitude
  let gaps := fun axis : Fin 3 => Fraction.abs (after.point axis - before.point axis)
  let radius := sumFin magnitudes
  let diameter := sumFin gaps
  let sourceError := before.solveTangentAllowance after request.graphJet request.trimJet
  let fee := before.slopeTangentPeriodAllowance after request.graphJet request.period radius diameter sourceError
  let forward := (direction.clockSlice start atStart).boundaryForward
  let step := finish - start
  let chord := chordPeriod request.period startSlope endSlope
  let oriented := Differential.directed forward chord
  have sameSolve := (clockFiber_direction firstClock finish atFinish).trans
    (clockFiber_direction firstClock start atStart).symm
  have magPaid : ∀ axis, (box.axis axis).magnitude ≤ radius :=
    weight_le_sum magnitudes (fun axis => (box.axis axis).magnitude_nonneg)
  have gapPaid : ∀ axis, Fraction.abs (after.point axis - before.point axis) ≤ diameter :=
    weight_le_sum gaps (fun _ => Arithmetic.abs_nonneg_direct _)
  have raw := before.abs_periodConnection_sub_chord_le after sameSolve request.graphJet request.trimJet
    request.period magPaid gapPaid
  let motion := before.differential request.graphJet request.trimJet
  let axis := clockAxis normal (direction.clockSlice start atStart).boundaryClock
  let parameter := Differential.areaDeterminant (PolynomialJet.gradient request.graphRanges normal before.point)
  let weight := request.period.density parameter / request.period.fullTurnDenominator
  have firstClockRead : (clockFiber firstClock start atStart).base axis = start := by
    unfold axis
    rw [direction.clockSlice_clock]
    exact clockFiber_base firstClock start atStart
  have lastClockRead : (clockFiber firstClock finish atFinish).base axis = finish := by
    unfold axis
    rw [direction.clockSlice_clock]
    exact clockFiber_base firstClock finish atFinish
  have central : Fraction.abs (step * motion.periodConnection request.period true - chord) ≤ fee := by
    let oldWidth := (clockFiber firstClock finish atFinish).base axis - (clockFiber firstClock start atStart).base axis
    have read : oldWidth = step := by unfold oldWidth step; rw [firstClockRead, lastClockRead]
    have exactChord : chord = chordPeriod request.period first.connectionSlope last.connectionSlope :=
      congrArg₂ (chordPeriod request.period) source_eq target_eq
    have paid : Fraction.abs (oldWidth * motion.periodConnection request.period true -
        chordPeriod request.period first.connectionSlope last.connectionSlope) ≤ fee := raw
    rw [← exactChord] at paid
    rw [read] at paid
    exact paid
  have paid : Fraction.abs (step * first.terms.connection - oriented) ≤ fee := by
    rw [first.connection_eq]
    change Fraction.abs (step * motion.periodConnection request.period forward - oriented) ≤ fee
    rw [motion.periodConnection_read]
    change Fraction.abs (step * (Differential.directed forward motion.connectionRate * weight) -
      Differential.directed forward chord) ≤ fee
    rw [signedDifference_abs]
    have native : motion.periodConnection request.period true = motion.connectionRate * weight := by
      rw [motion.periodConnection_read]
      rfl
    rw [← native]
    exact central
  ⟨startSlope, endSlope, source_eq, target_eq, oriented, rfl, fee, paid⟩

/-- Read the signed connection chord and error allowance for two original finite samples. -/
public def readConnectionChord (first : Sample direction request solve start atStart)
    (last : Sample direction request solve finish atFinish) : ConnectionChord first last :=
  first.checkConnectionChord last first.connectionSlope rfl last.connectionSlope rfl

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.Sample
