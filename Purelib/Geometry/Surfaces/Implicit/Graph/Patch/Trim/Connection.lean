module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Pullback
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Frame
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # The original trimmed graph motion reads the same rational first-axis slope form -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential

open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)

variable {first last : Vector3 Rational} {firstHessian lastHessian : Matrix3 Rational} {clock : Bool}
variable (motion : Differential first last firstHessian lastHessian clock)

/-- The actual trim direction differentiates both of the original graph slopes in the same spatial clock. -/
@[expose] public def slopeVelocity : Point Rational := ⟨motion.firstSlopeRate, motion.secondSlopeRate⟩

/-- The actual tangent velocity pairs linearly through the original ambient Hessian. -/
private theorem tangent_pairing (regular : first.s ≠ 0) (direction : Vector3 Rational) :
    pairing firstHessian motion.velocity direction =
      motion.velocity.t * pairing firstHessian (tangentX (slope first)) direction +
      motion.velocity.r * pairing firstHessian (tangentY (slope first)) direction := by
  dsimp only [pairing, tangentX, tangentY, Matrix3.rowMul, Vector3.dot]
  rw [motion.velocity_height regular]
  ring1

/-- Both actual original slope velocities use the same graph differential as its oriented area pullback. -/
public theorem slopeVelocity_eq (regular : first.s ≠ 0) :
    motion.slopeVelocity = Point.Vector.transform (FirstAxisConnection.slopeDerivative first firstHessian)
      motion.planarVelocity := by
  unfold slopeVelocity
  apply Point.ext
  · change motion.firstSlopeRate = _
    unfold firstSlopeRate
    rw [motion.tangent_pairing regular]
    dsimp only [FirstAxisConnection.slopeDerivative, Matrix.transpose, hessian, planarVelocity,
      Point.Vector.transform]
    simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · change motion.secondSlopeRate = _
    unfold secondSlopeRate
    rw [motion.tangent_pairing regular]
    dsimp only [FirstAxisConnection.slopeDerivative, Matrix.transpose, hessian, planarVelocity,
      Point.Vector.transform]
    simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Each actual original boundary coefficient is one explicit rational slope-form slice. -/
public theorem connectionSlice_eq (time : Rational) :
    value (FirstAxisConnection.slice time) (slope first) motion.slopeVelocity =
      motion.connectionRate * QuarterPeriod.densityKernel (areaDeterminant first) time := by
  rw [FirstAxisConnection.slice_value]
  rfl

/-- The original directed boundary period reads the same rational slope form at all original auxiliary tags. -/
public theorem periodConnection_eq_slopeReading (grid : Quadrature) (forward : Bool) :
    motion.periodConnection grid forward =
      ClockCell.taggedReading grid.cells (fun time =>
        directed forward (value (FirstAxisConnection.slice time) (slope first) motion.slopeVelocity)) /
        grid.fullTurnDenominator := by
  let kernel := QuarterPeriod.densityKernel (areaDeterminant first)
  let rate := directed forward motion.connectionRate
  have readback : ClockCell.taggedReading grid.cells (fun time =>
      directed forward (value (FirstAxisConnection.slice time) (slope first) motion.slopeVelocity)) =
      grid.density (areaDeterminant first) * rate := by
    rw [grid.density_eq_tagged]
    change (grid.cells.map fun cell => cell.signedLength * directed forward
      (value (FirstAxisConnection.slice cell.start) (slope first) motion.slopeVelocity)).sum =
      (grid.cells.map fun cell => cell.signedLength * kernel cell.start).sum * rate
    rw [← sum_mul_right]
    apply sum_congr
    intro cell _
    rw [motion.connectionSlice_eq]
    unfold rate kernel directed
    cases forward
    · rw [ite_eq_right (by decide +kernel : (false : Bool) ≠ true),
        ite_eq_right (by decide +kernel : (false : Bool) ≠ true)]
      ring1
    · rw [ite_eq_left (rfl : (true : Bool) = true), ite_eq_left (rfl : (true : Bool) = true)]
      ring1
  rw [motion.periodConnection_read, readback]
  change rate * (grid.density (areaDeterminant first) / grid.fullTurnDenominator) = _
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Differential
