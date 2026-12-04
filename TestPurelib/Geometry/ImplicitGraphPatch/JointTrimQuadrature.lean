module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnectionParentPath
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnectionParent
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnectionParentPath
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureConnectionParent
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureTerminal
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Residual
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Crossing.Residual
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureTerminal
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Tactic.Ring

/-! # Signed quadrature on a joint crossing of a nonpolynomial implicit graph -/

namespace TestPurelib.Geometry.ImplicitGraphPatch.JointTrimQuadrature

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Keep the positive normal graph over the original transverse rectangle. -/
private def chart : Box :=
  ⟨fun axis => if axis = 0 then ⟨1 / 2, 3 / 4, by decide +kernel⟩
    else if axis = 1 then ⟨0, 1 / 2, by decide +kernel⟩ else ⟨3 / 5, 1, by decide +kernel⟩⟩

/-- The exact graph equation is z² minus x minus y/3. -/
private def equation : Sparse Rational 3 :=
  let height : Sparse Rational 3 := Sparse.atom 2
  (height.mul height).sub ((Sparse.atom 0).add ((Sparse.constant (1 / 3 : Rational)).mul (Sparse.atom 1)))

/-- The original ambient trim is y minus z plus x plus 1/6. -/
private def trim : Sparse Rational 3 :=
  (((Sparse.atom 1).sub (Sparse.atom 2)).add (Sparse.atom 0)).add (Sparse.constant (1 / 6 : Rational))

/-- At the initial clock no ambient rational point satisfies the two original equations. -/
private theorem no_rational_joint (point : Fin 3 → Rational) (clock : point 0 = 1 / 2)
    (onGraph : equation.eval point = 0) (onTrim : trim.eval point = 0) : False := by
  rw [equation, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_atom,
    Sparse.eval_atom, Sparse.eval_atom, Sparse.eval_constant, clock] at onGraph
  rw [trim, Sparse.eval_add, Sparse.eval_add, Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_atom,
    Sparse.eval_atom, Sparse.eval_constant, clock] at onTrim
  apply (Fraction.Square.inspect (11 : Rational)).not_square_of_missing (by decide +kernel) (6 * point 2 - 1)
  calc
    _ = 36 * (point 2 * point 2) - 12 * point 2 + 1 := by ring1
    _ = 36 * (point 2 * point 2) - 36 * (1 / 2) - (36 * (1 / 3)) * point 1 +
        12 * point 1 - 12 * point 2 + 12 * (1 / 2) + 12 * (1 / 6) + 11 := by
      rw [show (36 : Rational) * (1 / 2) = 18 by decide +kernel,
        show (36 : Rational) * (1 / 3) = 12 by decide +kernel,
        show (12 : Rational) * (1 / 2) = 6 by decide +kernel,
        show (12 : Rational) * (1 / 6) = 2 by decide +kernel]
      ring1
    _ = 36 * (point 2 * point 2 - (1 / 2 + 1 / 3 * point 1)) +
        12 * (point 1 - point 2 + 1 / 2 + 1 / 6) + 11 := by
      rw [Fraction.Field.mul_assoc 36 (1 / 3) (point 1)]
      ring1
    _ = 11 := by rw [onGraph, onTrim]; ring1

variable {patch : Patch equation chart 2} {direction : SolveDirection patch trim true}
variable {request : ReadingRequest patch trim} {solve : Interval.Bounds} {cells : List ClockCell}

/-- Inspect two exact original samples and their weighted signed terms. -/
private def twoTags (terminal : Interval.Bounds) (reading : Reading direction request solve cells) : Bool :=
  match reading with
  | .next first (.next second .done) =>
    match reading.totals with
    | some terms =>
      have _originalClock := first.point_clock
      have _exactGeodesic := first.geodesic_eq
      let chordGrid := Quadrature.build 2
      let reference := (first.readConnectionChord second).readParent patch request.graphRanges 3
        (fun _ => ⟨le_rfl, le_rfl⟩)
      have _sameSupport := reference.source_inside
      have _parentPayment := reference.weighted_gap_le
      have _exactDirectedEdge := reference.value_eq_edge
      let chordChecks :=
        match first.inspectAngularChord second chordGrid, second.inspectAngularChord first chordGrid with
        | .paid angularChord, .reversed _ =>
          have _chordBound := angularChord.paid
          decide (angularChord.chord ≠ 0 ∧ 0 < angularChord.allowance)
        | _, _ => false
      chordChecks && decide (0 < reference.retagFee ∧ first.retained.first.point 0 = 1 / 2 ∧
        first.retained.first.point 0 < second.retained.first.point 0 ∧
        first.retained.first.point 1 < first.span.upper ∧
        second.span.width = 1 / 32 ∧
        Fraction.abs (trim.eval second.retained.first.point) ≤ second.retained.trimAllowance ∧
        0 < terminal.width ∧ terminal.width = 1 / 32 ∧
        terms.angular ≠ 0 ∧ terms.connection ≠ 0 ∧ terms.geodesic ≠ 0)
    | none => false
  | _ => false

/-- Inspect the original clock cell and last attempted sign of an incomplete reading. -/
private def firstBlocked (reading : Reading direction request solve cells) : Bool :=
  match reading with
  | .stopped (cell := cell) (.endpoints (.upper first _ last _) _ _) =>
    decide (cell.start = 1 / 2 ∧ cell.finish = 5 / 8 ∧ request.heightDepth = 14 ∧
      first.point 0 = 1 / 2 ∧ last.point 1 = 1 / 256)
  | _ => false

/-- The original ordered interval chain shares its sampled frame at every consecutive clock. -/
private def checkAngularPath (span : Interval.Bounds) (contained : span.Refines (chart.axis 0))
    (reading : Reading direction request (chart.axis 1) (ClockCell.dyadic span request.clockDepth)) : Bool :=
  let finishInside := ⟨contained.1.trans span.valid, contained.2⟩
  match inspectTag direction request (chart.axis 1) ⟨le_rfl, le_rfl⟩ span.upper finishInside with
  | .error _ => false
  | .ok finish =>
    match original : reading.totals with
    | none => false
    | some total =>
      let path := reading.inspectAngularPath (Reading.AngularNode.ofSample finish) (Quadrature.build 2)
        (ClockCell.dyadic_chain span request.clockDepth) (congrArg Option.isSome original)
      match values : path.2.chordValues with
      | none => false
      | some (chord, allowance) =>
        have payment := path.2.gap_le original values
        let difference : {value : Rational // Fraction.abs (value - total.angular) ≤ allowance} := ⟨chord, payment⟩
        let connected := path.2.readConnectionPath
        let terms := connected.2.1
        let common := connected.2.2.readParentWord patch request.graphRanges 3 (fun _ => ⟨le_rfl, le_rfl⟩)
        have _sameEdges := common.value_eq
        have _connectionPayment := connected.2.2.gap_le original
        have _commonPayment := connected.2.2.weighted_gap_le common original
        decide (difference.val ≠ 0 ∧ 0 < allowance ∧
          Fraction.abs (difference.val - total.angular) ≤ allowance ∧ terms.1 ≠ 0 ∧
          Fraction.abs (total.connection - terms.1) ≤ terms.2 ∧
          common.value ≠ 0 ∧ 0 < common.fee ∧
          Fraction.abs (total.connection - common.value) ≤ terms.2 + common.fee)

/-- The certified adjacent-wall arc exposes two original signed quadrature tags and an open terminal. -/
private def adjacentReading : Bool :=
  match Patch.inspect equation chart 2 with
  | .certified patch _ =>
    match (inspect patch trim 14).2 with
    | .observed slopes _ walls =>
      match walls.inspectAdjacent with
      | .crossed adjacent =>
        let terminalWall := adjacent.terminalWall true
        match terminalWall.bracket.refine 14 3 with
        | .finished terminal _ crossings =>
          let request := ReadingRequest.ofEquations patch trim (Quadrature.build 1) 1 14 4
          let reading := adjacent.inspectCentral request true crossings
          let terminalSlice : Interval.Bounds := ⟨19 / 32, 77 / 128, by decide +kernel⟩
          if within : terminalSlice.Refines terminal then
            let solve := chart.axis 1
            let tail := inspectReading (slopes.forClock true) request terminalSlice solve
              ⟨crossings.in_axis.1.trans within.1, within.2.trans crossings.in_axis.2⟩
              ⟨le_rfl, le_rfl⟩
            match observed : tail.totals with
            | some totals =>
              have paid := reading.terminalTotals_le terminalSlice within tail observed
              let allowance := reading.terminalAllowance
              let geodesic : {value : Rational // Fraction.abs value ≤ allowance.1} := ⟨totals.geodesic, paid.1⟩
              let connection : {value : Rational // Fraction.abs value ≤ allowance.2} := ⟨totals.connection, paid.2⟩
              let span := adjacent.centralSpan true reading.terminal
              let contained := adjacent.centralSpan_refines true reading.terminal
              twoTags terminal reading.central && checkAngularPath span contained reading.central && decide
                (terminal.lower = 19 / 32 ∧ terminal.upper = 5 / 8 ∧
                  geodesic.val ≠ 0 ∧ connection.val ≠ 0 ∧
                  Fraction.abs geodesic.val ≤ allowance.1 ∧ Fraction.abs connection.val ≤ allowance.2)
            | none => false
          else false
        | _ => false
      | _ => false
    | _ => false
  | _ => false

/-- An underfunded solve interval retains the first actual node and its failed original endpoint. -/
private def stoppedAtFirstClock : Bool :=
  match Patch.inspect equation chart 2 with
  | .certified patch _ =>
    match (inspect patch trim 14).2 with
    | .observed slopes _ _ =>
      let request := ReadingRequest.ofEquations patch trim (Quadrature.build 1) 1 14 4
      let clock := chart.axis 0
      let solve : Interval.Bounds := ⟨0, 1 / 256, by decide +kernel⟩
      let read := inspectReading (slopes.forClock true) request clock solve (by decide +kernel) (by decide +kernel)
      firstBlocked read
    | _ => false
  | _ => false

#guard adjacentReading
#guard stoppedAtFirstClock

end TestPurelib.Geometry.ImplicitGraphPatch.JointTrimQuadrature
