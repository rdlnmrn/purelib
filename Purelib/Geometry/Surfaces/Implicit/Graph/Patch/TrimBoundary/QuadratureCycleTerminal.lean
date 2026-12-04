module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycle
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Signed terminal contributions of the same retained closed contour -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Data.Fin.Bijection (Orbit)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Boundary (ReadingRequest TurningTerms)

variable {equation trim : Sparse Rational 3}

set_option genInjectivity false in
/-- A finite terminal reading uses the same original arc, request and retained terminal span. -/
public inductive TerminalReading (arc : ChartArc equation trim) (request : ReadingRequest arc.patch trim) where
  /-- An omitted terminal contributes zero to the finite observation. -/
  | omitted
  /-- The retained terminal span contains the actual completed interval quadrature. -/
  | sampled (exit : Bounds) (selected : arc.terminalSpan = some exit)
      (span : Bounds) (inside : span.Refines exit)
      (reading : Boundary.Reading arc.readingDirection request
        (arc.box.axis (solvingAxis arc.normal arc.readingClock)) (ClockCell.dyadic span request.clockDepth))
      (terms : TurningTerms) (complete : reading.totals = some terms)

namespace TerminalReading

variable {arc : ChartArc equation trim} {request : ReadingRequest arc.patch trim}

/-- Read the actual signed terminal terms, using zero for an omitted terminal. -/
public def terms : TerminalReading arc request → TurningTerms
  | .omitted => ⟨0, 0⟩
  | .sampled _ _ _ _ _ total _ => total

/-- The actual terminal terms are paid by the same arc's two original allowances. -/
public theorem terms_le (tail : TerminalReading arc request) :
    Fraction.abs tail.terms.geodesic ≤ (arc.terminalAllowance request).1 ∧
      Fraction.abs tail.terms.connection ≤ (arc.terminalAllowance request).2 := by
  cases tail with
  | omitted =>
    have zero₁ : Fraction.abs ((0 : Rational) + 0) = 0 := by decide +kernel
    have zero₂ : Fraction.abs (0 : Rational) = 0 := by decide +kernel
    change Fraction.abs ((0 : Rational) + 0) ≤ _ ∧ Fraction.abs (0 : Rational) ≤ _
    rw [zero₁, zero₂]
    exact arc.terminalAllowance_nonneg request
  | sampled exit selected span inside reading total complete =>
    exact arc.terminalTotals_le request selected span inside reading complete

end TerminalReading

namespace ClosedBank

variable {count : Nat} {bank : Fin count → ChartArc equation trim} {attempts : FaceAttempts bank}
variable {closed : ClosedBank attempts} {start : Fin count} {orbit : Orbit closed.permutation start}
variable {request : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim}
variable {observed : BoundaryObservation orbit request}

/-- The signed terminal correction uses the original arc and request at every orbit position. -/
public abbrev TerminalReadings (orbit : Orbit closed.permutation start)
    (request : ∀ position : Fin orbit.length, ReadingRequest (bank (orbit.node position)).patch trim) :=
  ∀ position : Fin orbit.length, TerminalReading (bank (orbit.node position)) (request position)

/-- The magnitude of each total terminal correction is bounded by the stored original orbit allowance. -/
public theorem BoundaryTotal.terminalTotals_le (total : BoundaryTotal observed)
    (tails : TerminalReadings orbit request) :
    Fraction.abs (sumFin fun position => (tails position).terms.geodesic) ≤ total.terminalGeodesic ∧
      Fraction.abs (sumFin fun position => (tails position).terms.connection) ≤ total.terminalConnection := by
  rw [total.terminalGeodesic_eq, total.terminalConnection_eq]
  exact ⟨(abs_sumFin_le _).trans (sumFin_le fun position => by
    rw [(observed.get position).allowance_eq]
    exact (tails position).terms_le.1),
    (abs_sumFin_le _).trans (sumFin_le fun position => by
      rw [(observed.get position).allowance_eq]
      exact (tails position).terms_le.2)⟩

/-- Compare a completed finite geodesic reading with the same reference as its original central reading. -/
public theorem BoundaryTotal.completedGeodesic_gap_le (total : BoundaryTotal observed)
    (tails : TerminalReadings orbit request) (reference : Rational) :
    Fraction.abs (total.terms.geodesic + (sumFin fun position => (tails position).terms.geodesic) - reference) ≤
      Fraction.abs (total.terms.geodesic - reference) + total.terminalGeodesic := by
  let extension := sumFin fun position => (tails position).terms.geodesic
  calc
    _ = Fraction.abs (total.terms.geodesic - reference + extension) := by
      apply congrArg Fraction.abs
      change total.terms.geodesic + extension - reference = total.terms.geodesic - reference + extension
      ring1
    _ ≤ Fraction.abs (total.terms.geodesic - reference) + Fraction.abs extension :=
      Bounds.Abs.abs_add_le_direct _ _
    _ ≤ _ := Arithmetic.add_le_add_direct le_rfl (total.terminalTotals_le tails).1

/-- A paid squared gap applies to every completed finite terminal reading of the same original orbit. -/
public theorem BoundaryTotal.completedGeodesic_sq_lt (total : BoundaryTotal observed)
    (tails : TerminalReadings orbit request) (reference errorSq : Rational)
    (paid : (Fraction.abs (total.terms.geodesic - reference) + total.terminalGeodesic) ^ 2 < errorSq) :
    (total.terms.geodesic + (sumFin fun position => (tails position).terms.geodesic) - reference) ^ 2 <
      errorSq := by
  have bounded := total.completedGeodesic_gap_le tails reference
  have signed := Arithmetic.abs_nonneg_direct
    (total.terms.geodesic + (sumFin fun position => (tails position).terms.geodesic) - reference)
  have squared := Bounds.Square.sq_le_sq_of_nonneg bounded signed (signed.trans bounded)
  rw [Bounds.Abs.abs_sq_direct] at squared
  exact squared.trans_lt paid

end ClosedBank

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc
