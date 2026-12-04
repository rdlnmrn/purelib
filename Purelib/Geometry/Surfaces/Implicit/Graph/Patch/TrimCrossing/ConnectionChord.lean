module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Connection
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimCrossing.MotionTangent
public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Tangent
public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Period
-- The normalized chord comparison retains the literal auxiliary tagged fold.
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.Rat.Linear
import Purelib.Geometry.Surfaces.Implicit.Graph.Sample.Hessian
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Actual implicit trim tangents read on their original slope endpoint chords -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice.Reading

open Purelib.Data.Rat
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear (sum_congr sum_mul_right)
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_sub_comm_direct abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open FirstAxisConnection (chordPeriod chordSlice tangentChordAllowance abs_tangentSlice_sub_chord_le)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {patch : Patch equation box normal} {firstFiber lastFiber : Fiber box}
  {firstSlice : Slice patch trim firstFiber} {lastSlice : Slice patch trim lastFiber}
  {first : DerivativeRanges equation box} {last : DerivativeRanges trim box}
  {start finish : Rational}

/-- The original physical clock step times the actual tangent payment in the first slope coordinate.

The graph Hessian transforms the solved-coordinate residual. The
clock-coordinate displacement is exact, so only the corresponding
single Hessian entry contributes to the source motion fee.
-/
public def slopeTangentAllowance (before : firstSlice.Reading start) (after : lastSlice.Reading finish)
    (firstJet : PolynomialJet first) (radius diameter sourceError : Rational) : Rational :=
  let gradient := PolynomialJet.gradient first normal before.point
  let matrix := hessian gradient.s (firstJet.hessian normal before.point) (slope gradient)
  let entry := if firstSlice.boundaryClock then matrix.b else matrix.a
  let residual := Fraction.abs (equation.eval after.point) + Fraction.abs (equation.eval before.point)
  (slopeSampleBudget firstJet normal before.point radius diameter patch.orientation.margin residual).x +
    Fraction.abs entry * sourceError

/-- The tangent's first slope component and the actual endpoint slope step obey a common finite bound.

The slope jet is the original polynomial graph jet at the actual first
joint tag. Each endpoint retains its original graph-equation residual.
The source tangent error can be supplied by the checked trim-slope and
level-width bound on these very two retained slices.
-/
public theorem abs_slopeTangentDefect_le (before : firstSlice.Reading start) (after : lastSlice.Reading finish)
    (sameSolve : lastFiber.direction = firstFiber.direction)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last)
    {radius diameter sourceError : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (gaps : ∀ axis, Fraction.abs (after.point axis - before.point axis) ≤ diameter)
    (sourcePaid : let along := clockAxis normal firstSlice.boundaryClock
      let tangent := clockCoordinate (!firstSlice.boundaryClock) (before.differential firstJet lastJet).velocity
      Fraction.abs (finish - start - (lastFiber.base along - firstFiber.base along) * tangent) ≤ sourceError) :
    let motion := before.differential firstJet lastJet
    let startSlope := slope (PolynomialJet.gradient first normal before.point)
    let endSlope := slope (PolynomialJet.gradient first normal after.point)
    let along := clockAxis normal firstSlice.boundaryClock
    let clockStep := lastFiber.base along - firstFiber.base along
    Fraction.abs (clockStep * motion.slopeVelocity.x - (endSlope.x - startSlope.x)) ≤
      before.slopeTangentAllowance after firstJet radius diameter sourceError := by
  let clock := firstSlice.boundaryClock
  let axes := graphAxes normal
  let motion := before.differential firstJet lastJet
  let startSlope := slope (PolynomialJet.gradient first normal before.point)
  let endSlope := slope (PolynomialJet.gradient first normal after.point)
  let along := clockAxis normal clock
  let clockStep := lastFiber.base along - firstFiber.base along
  let dx := after.point axes.t - before.point axes.t
  let dy := after.point axes.r - before.point axes.r
  let gradient := PolynomialJet.gradient first normal before.point
  let matrix := hessian gradient.s (firstJet.hessian normal before.point) startSlope
  let entry := if clock then matrix.b else matrix.a
  let v := motion.velocity
  have pivot (point : Fin 3 → Rational) (inside : box.Contains point) :
      patch.orientation.margin ≤ Fraction.abs (PolynomialJet.gradient first normal point).s := by
    rw [PolynomialJet.gradient_pivot]
    exact patch.orientation.margin_le_abs ((patch.tests.secants normal).derivative_contains inside)
  have model := abs_slopeSampleError_le_of_pivots firstJet normal before.point_inside after.point_inside magnitudes gaps
    (le_rfl : Fraction.abs (equation.eval before.point) ≤ _) (le_rfl : Fraction.abs (equation.eval after.point) ≤ _)
    patch.orientation.margin_pos (pivot _ before.point_inside) (pivot _ after.point_inside)
  have clockRead : after.point along - before.point along = clockStep := by
    have sameClock : lastSlice.boundaryClock = firstSlice.boundaryClock := by
      unfold boundaryClock
      rw [sameSolve]
    have afterRead : after.point along = lastFiber.base along := by
      change after.point (clockAxis normal firstSlice.boundaryClock) =
        lastFiber.base (clockAxis normal firstSlice.boundaryClock)
      rw [← sameClock]
      exact after.point_boundaryClock
    rw [afterRead, before.point_boundaryClock]
  have solveRead : after.point (solvingAxis normal clock) -
      before.point (solvingAxis normal clock) = finish - start := by
    unfold clock
    rw [firstSlice.solvingAxis_eq]
    have beforeRead := before.point_clock
    have afterRead := after.point_clock
    rw [sameSolve] at afterRead
    rw [beforeRead, afterRead]
  have tangent : clockCoordinate clock v = 1 := motion.velocity_clock
  have firstRate : motion.slopeVelocity.x = matrix.a * v.t + matrix.b * v.r := by
    rw [before.slopeVelocity_eq_hessian firstJet lastJet]
    rfl
  have linearExact : (matrix.a * dx + matrix.b * dy) - clockStep * motion.slopeVelocity.x =
      entry * (finish - start - clockStep * clockCoordinate (!clock) v) := by
    rw [firstRate]
    unfold along at clockRead
    unfold entry
    generalize selected : clock = direction at clockRead solveRead tangent ⊢
    cases direction
    · change dy = clockStep at clockRead
      change dx = finish - start at solveRead
      change v.r = 1 at tangent
      change matrix.a * dx + matrix.b * dy - clockStep * (matrix.a * v.t + matrix.b * v.r) =
        matrix.a * (finish - start - clockStep * v.t)
      rw [clockRead, solveRead, tangent]
      ring1
    · change dx = clockStep at clockRead
      change dy = finish - start at solveRead
      change v.t = 1 at tangent
      change matrix.a * dx + matrix.b * dy - clockStep * (matrix.a * v.t + matrix.b * v.r) =
        matrix.b * (finish - start - clockStep * v.r)
      rw [clockRead, solveRead, tangent]
      ring1
  change Fraction.abs (clockStep * motion.slopeVelocity.x - (endSlope.x - startSlope.x)) ≤ _
  rw [abs_sub_comm_direct]
  rw [show endSlope.x - startSlope.x - clockStep * motion.slopeVelocity.x =
    (endSlope.x - startSlope.x - (matrix.a * dx + matrix.b * dy)) +
      (matrix.a * dx + matrix.b * dy - clockStep * motion.slopeVelocity.x) by ring1, linearExact]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct]
  exact Arithmetic.add_le_add_direct model.1 (Arithmetic.mul_le_mul_of_nonneg_left_direct sourcePaid
    (Arithmetic.abs_nonneg_direct entry))

/-- A finite original trim clock slice and its actual slope chord differ by paid motion and coefficient variation.

This is the undivided auxiliary integrand readback. The clock step is
signed by the original endpoint order. Reversing it uses the
correspondingly directed boundary side.
-/
public theorem abs_slopeSlice_sub_chord_le (before : firstSlice.Reading start) (after : lastSlice.Reading finish)
    (sameSolve : lastFiber.direction = firstFiber.direction)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (time : Rational)
    {radius diameter sourceError : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (gaps : ∀ axis, Fraction.abs (after.point axis - before.point axis) ≤ diameter)
    (sourcePaid : let along := clockAxis normal firstSlice.boundaryClock
      let tangent := clockCoordinate (!firstSlice.boundaryClock) (before.differential firstJet lastJet).velocity
      Fraction.abs (finish - start - (lastFiber.base along - firstFiber.base along) * tangent) ≤ sourceError) :
    let motion := before.differential firstJet lastJet
    let startSlope := slope (PolynomialJet.gradient first normal before.point)
    let endSlope := slope (PolynomialJet.gradient first normal after.point)
    let along := clockAxis normal firstSlice.boundaryClock
    let clockStep := lastFiber.base along - firstFiber.base along
    Fraction.abs (clockStep * value (FirstAxisConnection.slice time) startSlope motion.slopeVelocity -
      chordSlice time startSlope endSlope) ≤
        tangentChordAllowance time startSlope endSlope
          (before.slopeTangentAllowance after firstJet radius diameter sourceError) :=
  abs_tangentSlice_sub_chord_le _ _ _ _ _
    (before.abs_slopeTangentDefect_le after sameSolve firstJet lastJet magnitudes gaps sourcePaid)

/-- Normalize the actual endpoint and tangent retagging fees over the same auxiliary cells. -/
public def slopeTangentPeriodAllowance (before : firstSlice.Reading start) (after : lastSlice.Reading finish)
    (firstJet : PolynomialJet first) (grid : Quadrature) (radius diameter sourceError : Rational) : Rational :=
  let startSlope := slope (PolynomialJet.gradient first normal before.point)
  let endSlope := slope (PolynomialJet.gradient first normal after.point)
  let error := before.slopeTangentAllowance after firstJet radius diameter sourceError
  ClockCell.taggedReading grid.cells (fun time => tangentChordAllowance time startSlope endSlope error) /
    grid.fullTurnDenominator

/-- The original finite connection term and original slope chord compare over the full auxiliary period.

The signed physical clock step multiplies the same finite connection
term used by the boundary differential. Both sides retain their
original auxiliary tags and divisor.
-/
private theorem abs_periodConnection_sub_chord_le_of_defect (before : firstSlice.Reading start)
    (after : lastSlice.Reading finish) (sameSolve : lastFiber.direction = firstFiber.direction)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (grid : Quadrature)
    {radius diameter sourceError : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (gaps : ∀ axis, Fraction.abs (after.point axis - before.point axis) ≤ diameter)
    (sourcePaid : let along := clockAxis normal firstSlice.boundaryClock
      let tangent := clockCoordinate (!firstSlice.boundaryClock) (before.differential firstJet lastJet).velocity
      Fraction.abs (finish - start - (lastFiber.base along - firstFiber.base along) * tangent) ≤ sourceError) :
    let motion := before.differential firstJet lastJet
    let startSlope := slope (PolynomialJet.gradient first normal before.point)
    let endSlope := slope (PolynomialJet.gradient first normal after.point)
    let along := clockAxis normal firstSlice.boundaryClock
    let clockStep := lastFiber.base along - firstFiber.base along
    Fraction.abs (clockStep * motion.periodConnection grid true - chordPeriod grid startSlope endSlope) ≤
      before.slopeTangentPeriodAllowance after firstJet grid radius diameter sourceError := by
  let motion := before.differential firstJet lastJet
  let startSlope := slope (PolynomialJet.gradient first normal before.point)
  let endSlope := slope (PolynomialJet.gradient first normal after.point)
  let along := clockAxis normal firstSlice.boundaryClock
  let clockStep := lastFiber.base along - firstFiber.base along
  let divisor := grid.fullTurnDenominator
  let tangent time := value (FirstAxisConnection.slice time) startSlope motion.slopeVelocity
  let chord time := chordSlice time startSlope endSlope
  let error := before.slopeTangentAllowance after firstJet radius diameter sourceError
  let fee time := tangentChordAllowance time startSlope endSlope error
  have tags : motion.periodConnection grid true = ClockCell.taggedReading grid.cells tangent / divisor := by
    rw [motion.periodConnection_eq_slopeReading]
    rfl
  have scaled : ClockCell.taggedReading grid.cells (fun time => clockStep * tangent time) =
      clockStep * ClockCell.taggedReading grid.cells tangent := by
    unfold ClockCell.taggedReading
    calc
      _ = (grid.cells.map fun cell => (cell.signedLength * tangent cell.start) * clockStep).sum :=
        sum_congr _ _ _ (fun _ _ => by ring1)
      _ = _ := (sum_mul_right _ _ _).trans (Fraction.Field.mul_comm _ _)
  have raw : Fraction.abs (ClockCell.taggedReading grid.cells (fun time => clockStep * tangent time) -
      ClockCell.taggedReading grid.cells chord) ≤ ClockCell.taggedReading grid.cells fee := by
    unfold ClockCell.taggedReading
    apply sum_sub_le
    intro cell belongs
    have nonnegative : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (grid.ordered cell belongs)
    change Fraction.abs (cell.signedLength * (clockStep * tangent cell.start) -
      cell.signedLength * chord cell.start) ≤ _
    rw [show cell.signedLength * (clockStep * tangent cell.start) - cell.signedLength * chord cell.start =
      cell.signedLength * (clockStep * tangent cell.start - chord cell.start) by ring1,
      abs_mul_direct, abs_of_nonnegative nonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (before.abs_slopeSlice_sub_chord_le after sameSolve firstJet lastJet cell.start magnitudes gaps sourcePaid)
      nonnegative
  change Fraction.abs (clockStep * motion.periodConnection grid true - chordPeriod grid startSlope endSlope) ≤ _
  rw [tags, chordPeriod]
  have positive : 0 < divisor := (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have inverseNonnegative := (Field.inv_pos_direct positive).le
  change Fraction.abs (clockStep * (ClockCell.taggedReading grid.cells tangent / divisor) -
    ClockCell.taggedReading grid.cells chord / divisor) ≤ ClockCell.taggedReading grid.cells fee / divisor
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  rw [show clockStep * (ClockCell.taggedReading grid.cells tangent * divisor⁻¹) -
    ClockCell.taggedReading grid.cells chord * divisor⁻¹ =
      (ClockCell.taggedReading grid.cells (fun time => clockStep * tangent time) -
        ClockCell.taggedReading grid.cells chord) * divisor⁻¹ by rw [scaled]; ring1,
    abs_mul_direct, abs_of_nonnegative inverseNonnegative]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct raw inverseNonnegative

/-- The actual signed connection step and original slope chord use the checked local trim secant fee.

The original graph and trim residuals, actual coordinate slope
widths, and accepted pivot floors determine the fee. A local ambient
diameter controls the original shared Hessian retagging calculation.
-/
public theorem abs_periodConnection_sub_chord_le (before : firstSlice.Reading start)
    (after : lastSlice.Reading finish) (sameSolve : lastFiber.direction = firstFiber.direction)
    (firstJet : PolynomialJet first) (lastJet : PolynomialJet last) (grid : Quadrature)
    {radius diameter : Rational} (magnitudes : ∀ axis, (box.axis axis).magnitude ≤ radius)
    (gaps : ∀ axis, Fraction.abs (after.point axis - before.point axis) ≤ diameter) :
    let motion := before.differential firstJet lastJet
    let startSlope := slope (PolynomialJet.gradient first normal before.point)
    let endSlope := slope (PolynomialJet.gradient first normal after.point)
    let along := clockAxis normal firstSlice.boundaryClock
    let clockStep := lastFiber.base along - firstFiber.base along
    Fraction.abs (clockStep * motion.periodConnection grid true - chordPeriod grid startSlope endSlope) ≤
      before.slopeTangentPeriodAllowance after firstJet grid radius diameter
        (before.solveTangentAllowance after firstJet lastJet) :=
  abs_periodConnection_sub_chord_le_of_defect before after sameSolve firstJet lastJet grid magnitudes gaps
    (before.abs_solve_tangent_defect_le after sameSolve firstJet lastJet)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Slice.Reading
