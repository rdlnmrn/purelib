module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftOccurrence
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Bounds
-- The port estimate bounds the literal two endpoint kernels of the original occurrence readback.
import Purelib.Data.Rat.Bounds.Abs
-- Use the same indexed absolute-error fold as the original angular schedule.
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameSchedule
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-! # Uniform chord clock allowances on the actual original port corrections -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactArcSchedule

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn.Differential (chordIncrement chordReading_abs_le_gap)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)
variable (height : Sparse Rational 2) (grid : Quadrature)

/-- The first and last actual pairs of original physical tags in the port correction. -/
@[expose] public def portTags (outgoing : Bool) : Canonical × Canonical :=
  if outgoing then (saved.terminal.finish.midpointTag, (piece.port true).tag)
  else ((piece.port false).tag, (saved.central ⟨0, Nat.pow_pos (by decide +kernel)⟩).midpointTag)

/-- The four original endpoint rays use the one actual selected calibrated frame. -/
@[expose] public def portRays (outgoing : Bool) : Pair Rational 1 × Pair Rational 1 :=
  let tags := portTags saved outgoing
  ((contactFrameJet level height grid tags.1).1, (contactFrameJet level height grid tags.2).1)

include saved in
/-- The recorded initial tag of each genuine port correction lies in the same original contact leaf. -/
public theorem portFirst_inside (outgoing : Bool) : cell.sample.box.Contains (portTags saved outgoing).1 := by
  cases outgoing with
  | false => exact piece.port_point_inside false (piece.port false).midpoint_inside
  | true =>
    exact saved.terminal.finish.midpointTag_inside (clock := clock)
      ⟨clock.ordered.trans (saved.terminal.within.1.trans saved.terminal.span.valid), saved.terminal.within.2⟩

/-- The closed original physical leaf pays the first squared norm of both actual calibrated port chords. -/
private theorem portRays_first_floor (outgoing : Bool) :
    (contactFrameInterpolationFloor piece height).val ≤ (portRays saved height grid outgoing).1.norm :=
  contactFrameJet_norm_floor piece height grid (portTags saved outgoing).1 (portFirst_inside saved outgoing)

/-- The exact original squared endpoint displacements for the entering and exiting chord corrections. -/
@[expose] public def portChordDisplacements : Rational × Rational :=
  let entry := portRays saved height grid false
  let exit := portRays saved height grid true
  ((chordIncrement entry.1 entry.2).norm, (chordIncrement exit.1 exit.2).norm)

/-- Each original endpoint displacement uses its own actual initial-ray squared norm. -/
public def portChordBudgets : Rational × Rational :=
  ((portRays saved height grid false).1.norm / 4, (portRays saved height grid true).1.norm / 4)

/-- The two original port correction magnitudes are paid linearly in their exact calibrated endpoint gaps. -/
public def portChordAllowance : Rational :=
  let rate (outgoing : Bool) :=
    let rays := portRays saved height grid outgoing
    let first := rays.1
    let last := rays.2
    (Fraction.abs first.re + Fraction.abs first.im) *
      max (Fraction.abs (last.re - first.re)) (Fraction.abs (last.im - first.im)) /
        (first.norm / 4)
  (grid.read 1 / grid.fullTurnDenominator) * (rate false + rate true)

/-- The same actual port corrections admit this bound on every independent chord clock.

Exact calibrated endpoint displacement is tested against the true initial
squared norm. The original physical leaf's uniform positive frame floor
bounds both such norms at every period grid. The fee vanishes when both
pairs agree and is linear in their exact Cartesian displacement at fixed
norm lower and magnitude upper bounds.
-/
public theorem portChordReading_abs_le (chordClock : Quadrature)
    (entries : (portChordDisplacements saved height grid).1 ≤ (portChordBudgets saved height grid).1)
    (exits : (portChordDisplacements saved height grid).2 ≤ (portChordBudgets saved height grid).2) :
    Fraction.abs (saved.portChordReading (height := height) (grid := grid) (chordClock := chordClock)) ≤
      portChordAllowance saved height grid := by
  let scale := grid.read 1 / grid.fullTurnDenominator
  let floor := contactFrameInterpolationFloor piece height
  have denominator : 0 < grid.fullTurnDenominator := ((by decide +kernel : (0 : Rational) < 4)).trans_le
    grid.four_le_fullTurnDenominator
  have scaleNonnegative : 0 ≤ scale :=
    Field.div_nonneg_direct (((by decide +kernel : (0 : Rational) ≤ 1)).trans grid.one_le_read_one) denominator.le
  let first := portRays saved height grid false
  let last := portRays saved height grid true
  have entryPaid := chordReading_abs_le_gap first.1 first.2 chordClock
    (floor.property.1.trans_le (portRays_first_floor saved height grid false)) le_rfl entries
  have exitPaid := chordReading_abs_le_gap last.1 last.2 chordClock
    (floor.property.1.trans_le (portRays_first_floor saved height grid true)) le_rfl exits
  unfold portChordReading normalizedChordAt
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_mul_direct, abs_of_nonnegative scaleNonnegative]
  exact (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct entryPaid scaleNonnegative)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct exitPaid scaleNonnegative)).trans_eq (by
      unfold portChordAllowance
      change scale * _ + scale * _ = scale * (_ + _)
      ring1)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactArcSchedule

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_zero)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {clocks : Clocks cycle}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (schedules : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot) (grid : Quadrature)

/-- The sum of the original two per-arc endpoint-motion allowances. -/
public def schedulePortChordAllowance : Rational :=
  sumFin fun index => (schedules index).portChordAllowance height grid

/-- The same finite displacement checks pay the entire port term for every independent chord clock. -/
public theorem schedulePortChordReading_abs_le (chordClock : Quadrature)
    (within : ∀ index : Fin cycle.word.length,
      let shifted := (schedules index).portChordDisplacements height grid
      let budgets := (schedules index).portChordBudgets height grid
      shifted.1 ≤ budgets.1 ∧ shifted.2 ≤ budgets.2) :
    Purelib.Data.Rat.Fraction.abs (schedulePortChordReading schedules grid chordClock) ≤
      schedulePortChordAllowance schedules grid := by
  let measured := fun index : Fin cycle.word.length => (schedules index).portChordReading
    (height := height) (grid := grid) (chordClock := chordClock)
  let allowance := fun index : Fin cycle.word.length => (schedules index).portChordAllowance height grid
  have paid (index : Fin cycle.word.length) : Purelib.Data.Rat.Fraction.abs (measured index - 0) ≤ allowance index := by
    rw [show measured index - 0 = measured index by ring1]
    exact (schedules index).portChordReading_abs_le height grid chordClock (within index).1 (within index).2
  have total := sum_gap_le measured (fun _ => 0) allowance paid
  rw [sumFin_zero, show sumFin measured - 0 = sumFin measured by ring1] at total
  exact total

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
