module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleAngular
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycleTerminal
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Dependent.Subtype
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Signed angular chord totals and terminal allowances on the original trim orbit -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Boundary (ReadingRequest TurningTerms)

variable {equation trim : Sparse Rational 3} {arc : ChartArc equation trim} {request : ReadingRequest arc.patch trim}

namespace Observation.AngularOutcome

variable {original : Observation arc request} {chordGrid : Quadrature}

/-- Sum the completed original chart's chord values and allowances, if the retained attempts permit it. -/
public def values : AngularOutcome original chordGrid → Option (Rational × Rational)
  | .originalUnresolved _ => none
  | .finalUnresolved _ _ => none
  | .observed saved => saved.path.chordValues

/-- The charged values of an observed row are the values of its same cached path. -/
public theorem observed_values (saved : AngularObservation original chordGrid) :
    (AngularOutcome.observed saved).values = saved.path.chordValues := (rfl)

/-- A successful angular-path total pays the difference from the actual original chart quadrature. -/
public theorem gap_le (outcome : AngularOutcome original chordGrid)
    {terms : TurningTerms} (complete : original.terms = some terms)
    {chord allowance : Rational} (read : outcome.values = some (chord, allowance)) :
    Fraction.abs (chord - terms.angular) ≤ allowance := by
  cases outcome with
  | originalUnresolved _ =>
    change none = some (chord, allowance) at read
    exact Bool.noConfusion (congrArg Option.isSome read)
  | finalUnresolved _ _ =>
    change none = some (chord, allowance) at read
    exact Bool.noConfusion (congrArg Option.isSome read)
  | observed saved => exact AngularObservation.gap_le original saved complete read

end Observation.AngularOutcome

namespace ClosedBank

variable {count : Nat} {bank : Fin count → ChartArc equation trim} {attempts : FaceAttempts bank}
variable {closed : ClosedBank attempts} {start : Fin count} {orbit : Orbit closed.permutation start}
variable {requests : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit requests}

/-- The original per-arc angular attempts, retained at the same cyclic positions as the original quadrature. -/
public abbrev AngularAttempts (observed : BoundaryObservation orbit requests) (grid : Quadrature) :=
  DependentVector fun position : Fin orbit.length =>
    {outcome : Observation.AngularOutcome (observed.get position) grid //
      outcome = (observed.get position).inspectAngular grid}

/-- Add the actual original final clock and angular path to each cached boundary observation. -/
public def observeAngular (observed : BoundaryObservation orbit requests) (grid : Quadrature) :
    AngularAttempts observed grid :=
  DependentVector.ofFnWithEq fun position => (observed.get position).inspectAngular grid

variable {grid : Quadrature}

set_option genInjectivity false in
/-- The signed sum of the exact original central angular chords with their independent allowances. -/
public structure AngularTotal (attempts : AngularAttempts observed grid) where
  /-- Every original arc completed its chord reading. -/
  complete : ∀ position, (attempts.get position).val.values.isSome = true
  /-- The signed full-turn chord sum in the positive graph chart orientation. -/
  value : Rational
  /-- The same original attempts supply every summand. -/
  value_eq : value = sumFin fun position => ((attempts.get position).val.values.get (complete position)).1
  /-- Sum of all original calibration and chord fees. -/
  allowance : Rational
  /-- The fee uses the same completed original outcomes and the original cyclic index. -/
  allowance_eq : allowance = sumFin fun position => ((attempts.get position).val.values.get (complete position)).2

set_option genInjectivity false in
/-- A checked angular sum or one original obstructed arc, with all attempted arc paths retained. -/
public inductive AngularOutcome (attempts : AngularAttempts observed grid) where
  /-- The original chart's final sample or one original chord could not be certified. -/
  | unresolved (position : Fin orbit.length) (failed : ¬ (attempts.get position).val.values.isSome = true)
  /-- Every original per-arc chord comparison was certified. -/
  | ready (total : AngularTotal attempts)

/-- Sum only the original chart chord values and allowances retained in the completed angular attempts. -/
public def checkAngular (attempts : AngularAttempts observed grid) : AngularOutcome attempts :=
  match Check.check (fun position => (attempts.get position).val.values.isSome = true) with
  | .invalid position failed => .unresolved position failed
  | .valid complete =>
    let chords := sumFin fun position => ((attempts.get position).val.values.get (complete position)).1
    let allowances := sumFin fun position => ((attempts.get position).val.values.get (complete position)).2
    .ready ⟨complete, chords, rfl, allowances, rfl⟩

namespace AngularTotal

variable {attempts : AngularAttempts observed grid} (total : AngularTotal attempts) (boundary : BoundaryTotal observed)

/-- The sum of the two magnitudes pays the original difference. -/
private theorem abs_difference_le (first last : Rational) :
    Fraction.abs (first - last) ≤ Fraction.abs first + Fraction.abs last := by
  have added := Bounds.Abs.abs_add_le_direct first (-last)
  rw [← Fraction.Arithmetic.sub_eq_add_neg_direct, Bounds.Abs.abs_neg_direct] at added
  exact added

/-- The retained orbit chord sum and original central angular quadrature agree within the summed local allowances. -/
public theorem central_gap_le : Fraction.abs (total.value - boundary.terms.angular) ≤ total.allowance := by
  rw [total.value_eq, boundary.angular_eq, total.allowance_eq, ← sumFin_sub]
  apply (abs_sumFin_le _).trans
  apply sumFin_le
  intro position
  let outcome := (attempts.get position).val
  let row := observed.get position
  let result := outcome.values.get (total.complete position)
  have read : outcome.values = some (result.1, result.2) :=
    (Option.some_get (total.complete position)).symm
  exact outcome.gap_le (Option.some_get (boundary.complete position)).symm read

/-- The original finite terminal angular correction is paid by the retained geodesic and connection allowances. -/
public theorem terminalAngular_le (tails : TerminalReadings orbit requests) :
    Fraction.abs (sumFin fun position => (tails position).terms.angular) ≤
      boundary.terminalGeodesic + boundary.terminalConnection := by
  let geodesic := fun position : Fin orbit.length => (tails position).terms.geodesic
  let connection := fun position : Fin orbit.length => (tails position).terms.connection
  have split : (sumFin fun position => (tails position).terms.angular) =
      sumFin geodesic - sumFin connection := by
    rw [← sumFin_sub]
    apply Purelib.Algebra.FiniteSum.Fin.sumFin_congr
    intro position
    change (tails position).terms.angular =
      ((tails position).terms.angular + (tails position).terms.connection) - (tails position).terms.connection
    ring1
  rw [split]
  exact (abs_difference_le _ _).trans
    (Arithmetic.add_le_add_direct (boundary.terminalTotals_le tails).1 (boundary.terminalTotals_le tails).2)

/-- All admissible original finite terminal angular readings preserve the completed orbit chord bound. -/
public theorem completed_gap_le (tails : TerminalReadings orbit requests) :
    Fraction.abs (total.value - (boundary.terms.angular + sumFin fun position => (tails position).terms.angular)) ≤
      total.allowance + (boundary.terminalGeodesic + boundary.terminalConnection) := by
  let extra := sumFin fun position => (tails position).terms.angular
  rw [show total.value - (boundary.terms.angular + extra) =
    (total.value - boundary.terms.angular) - extra by ring1]
  exact (abs_difference_le _ _).trans
    (Arithmetic.add_le_add_direct (total.central_gap_le boundary) (terminalAngular_le boundary tails))

end AngularTotal
end ClosedBank
end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc
