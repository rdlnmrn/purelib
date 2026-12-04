module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Loop
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.TubeTerminal
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Interval.Arithmetic.Width

/-! # Compare independently refined clocks on the same original directed ambient loop -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (finSum finSum_contains finSum_width)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} (cycle : Cycle seen)

/-- The exact original clocks indexed by the already discovered ordered directed word. -/
public abbrev Clocks := (index : Fin cycle.word.length) → (cycle.word.get index).2.Clock

variable (clocks : Clocks cycle)

/-- Each original arc retains its own common finite central tube grid. -/
public abbrev CentralTubes (clockDepth rootDepth : Nat) :=
  (index : Fin cycle.word.length) → ContactCentralTubes (cycle.word.get index).2 (clocks index) clockDepth rootDepth

/-- Every original arc retains its independently sampled central and terminal clock values. -/
public abbrev ClockSchedules (clockDepth rootDepth tailDepth tailRoot : Nat) :=
  (index : Fin cycle.word.length) →
    ContactArcSchedule (cycle.word.get index).2 (clocks index) clockDepth rootDepth tailDepth tailRoot

/-- Sum the independently retained signed arc schedules in their original directed loop order. -/
@[expose] public def clockScheduleReading (grid : Quadrature)
    {clockDepth rootDepth terminalDepth terminalRoot : Nat}
    (samples : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot) : Rational :=
  sumFin fun index => (samples index).reading height grid

/-- The shrinking central allowance uses the same original clock mass and tube bound on every arc. -/
public def centralAllowance (grid : Quadrature) (base rootDepth : Nat) : Rational :=
  sumFin fun index => contactTubeCentralAllowance (cycle.word.get index).2 height grid (clocks index) base rootDepth

/-- Terminal uncertainty is counted once for every original directed terminal bracket. -/
public def terminalAllowance (grid : Quadrature) : Rational :=
  sumFin fun index => (contactTerminalEnclosure (cycle.word.get index).2 height grid).width

/-- One common signed loop enclosure retains the original central read and separate terminal allowance. -/
public def clockScheduleEnclosure (grid : Quadrature) (base rootDepth : Nat)
    (tubes : CentralTubes cycle clocks base rootDepth) : Bounds :=
  finSum fun index => contactArcScheduleEnclosure (cycle.word.get index).2 height grid (clocks index)
    base rootDepth (tubes index)

/-- The whole original loop width sums the separately retained central and terminal allowances. -/
public theorem clockScheduleEnclosure_width_le (grid : Quadrature) (base rootDepth : Nat)
    (tubes : CentralTubes cycle clocks base rootDepth) :
    (clockScheduleEnclosure cycle clocks grid base rootDepth tubes).width ≤
      centralAllowance cycle clocks grid base rootDepth + terminalAllowance cycle grid := by
  rw [clockScheduleEnclosure, finSum_width, centralAllowance, terminalAllowance, ← sumFin_add]
  exact sumFin_le fun index => contactArcScheduleEnclosure_width_le (cycle.word.get index).2 height grid (clocks index)
    base rootDepth (tubes index)

/-- The observed signed original loop, including its actual terminal readings, lies in the common enclosure. -/
public theorem clockScheduleReading_enclosed (grid : Quadrature) (base extra rootDepth laterRoot : Nat)
    (deeper : rootDepth ≤ laterRoot) (tubes : CentralTubes cycle clocks base rootDepth)
    {terminalDepth terminalRoot : Nat}
    (samples : ClockSchedules cycle clocks (base + extra) laterRoot terminalDepth terminalRoot) :
    (clockScheduleEnclosure cycle clocks grid base rootDepth tubes).Contains
      (clockScheduleReading cycle clocks grid samples) :=
  finSum_contains _ _ fun index => contactArcSchedule_enclosed (cycle.word.get index).2 height grid (clocks index)
    base extra rootDepth laterRoot deeper (tubes index) (samples index)

/-- Two independently refined whole-loop schedules differ by the common central and original terminal allowances. -/
public theorem clockScheduleReading_sub_le (grid : Quadrature)
    (base extra₁ extra₂ rootDepth firstRoot lastRoot : Nat)
    (firstDeeper : rootDepth ≤ firstRoot) (lastDeeper : rootDepth ≤ lastRoot)
    (tubes : CentralTubes cycle clocks base rootDepth) {firstTail firstTailRoot lastTail lastTailRoot : Nat}
    (first : ClockSchedules cycle clocks (base + extra₁) firstRoot firstTail firstTailRoot)
    (last : ClockSchedules cycle clocks (base + extra₂) lastRoot lastTail lastTailRoot) :
    Fraction.abs (clockScheduleReading cycle clocks grid first - clockScheduleReading cycle clocks grid last) ≤
      centralAllowance cycle clocks grid base rootDepth + terminalAllowance cycle grid :=
  (Bounds.abs_sub_le_width
    (clockScheduleReading_enclosed cycle clocks grid base extra₁ rootDepth firstRoot firstDeeper tubes first)
    (clockScheduleReading_enclosed cycle clocks grid base extra₂ rootDepth lastRoot lastDeeper tubes last)).trans
    (clockScheduleEnclosure_width_le cycle clocks grid base rootDepth tubes)

/-- Advancing both common central depths halves the whole original loop's central allowance. -/
public theorem centralAllowance_halve (grid : Quadrature) (base rootDepth : Nat) :
    centralAllowance cycle clocks grid (base + 1) (rootDepth + 1) =
      (1 / 2 : Rational) * centralAllowance cycle clocks grid base rootDepth := by
  unfold centralAllowance
  rw [← sumFin_mul_left]
  exact sumFin_congr fun index => contactTubeCentralAllowance_halve (cycle.word.get index).2 height grid (clocks index)
    base rootDepth

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
