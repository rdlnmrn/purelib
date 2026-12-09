module

import Purelib.RationalFunctions.Curve.Turning.RationalMapScan
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.RationalFunctions.Curve.Logarithm.Parameterization.Stationary
import Purelib.RationalFunctions.Curve.Logarithm.Reversal
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Stationary
import Purelib.Polynomial.Clearance.Pair.Enclosure
import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
import TestPurelib.Approximation.Gaussian.Logarithm.PolynomialPath
import Purelib.Data.Rat.Fraction.Square.Check
import Purelib.Tactic.Ring

/-!
# Sorted polynomial clearing of an original logarithm cell

The original line, reanchored chart, source stages and nonempty word retain
an actual stationary rational parameter map and its primitive program.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.RationalMapScan

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path hiding coordinate
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Cell
open Purelib.Polynomial

/-- The actual physical line. -/
private def curve := Line.imaginaryLine 0
/-- The line’s retained derivative cache. -/
private def differential := Differential.ofCurve curve
/-- The line reads its real coordinate. -/
private theorem point (time : Rational) : curve.point time = coordinate time := Line.imaginaryLine_point 0 time
/-- The original unit anchor. -/
private def seed := Chart.Anchor.Unit.exactOneAnchor.castExact (show (1 : Data.Gaussian.Basic.Canonical) =
    curve.point 1 by rw [point]; rfl)
/-- The original point is nonzero. -/
private theorem nonzero : curve.point 1 ≠ 0 := by rw [point]; decide
/-- The reanchor denominator is nonzero. -/
private theorem denominator : (curve.point 1)⁻¹ * curve.point 1 + 1 ≠ 0 := by rw [point]; decide
/-- The reduced endpoint lies in the source disk. -/
private theorem bound : Data.Gaussian.Norm.Basic.normSq
    (((curve.point 1)⁻¹ * curve.point 1 - 1) / ((curve.point 1)⁻¹ * curve.point 1 + 1)) ≤ 1 / 9 := by
  rw [point]
  decide
/-- The original reanchored chart. -/
private def terminal := seed.reanchorExact nonzero (curve.point 1) denominator bound
/-- The original source branch. -/
private def source : BranchAt curve := BranchAt.ofChart 1 seed
/-- The original target branch. -/
private def target : BranchAt curve := BranchAt.ofChart 1 terminal
/-- The retained reduced endpoint is zero. -/
private theorem reduced : Reconstruction.exactReducedValue (curve.point 1) terminal.chart = coordinate 0 := by
  change ((curve.point 1)⁻¹ * curve.point 1 - 1) / ((curve.point 1)⁻¹ * curve.point 1 + 1) = _
  rw [point]
  decide
/-- The original zero reduced coordinate. -/
private def sourceCoordinate :=
  Spatial.Coordinate.build 0 (Reconstruction.exactReducedValue (curve.point 1) terminal.chart)
/-- The retained original source stages. -/
private def stages depth := Local.Primitive.Stage.build sourceCoordinate depth
/-- The original inverse Cayley parameter map. -/
private def map := Line.Logarithm.parameterMap 1 0
/-- The map denominator stays nonzero. -/
private theorem denominator_ne (time : Rational) : 1 - 0 * time ≠ (0 : Rational) := by
  rw [Rat.Fraction.Field.zero_mul_direct]
  decide
/-- The original map reads the constant physical parameter. -/
private theorem map_eval (time : Rational) : map.eval (Gaussian.Cast.Path.ofCoordinate time) = coordinate 1 := by
  rw [map, Line.Logarithm.eval 1 0 time (denominator_ne time)]
  rw [Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.zero_mul_direct]
  decide
/-- The original map has a zero formal derivative. -/
private theorem map_derivative (time : Rational) :
    map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = 0 := by
  rw [map, Line.Logarithm.derivative 1 0 time (denominator_ne time)]
  rw [Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.zero_mul_direct]
  decide
/-- The original map covers its coincident endpoints. -/
private theorem parameterization : Parameterization map 1 1 := by
  refine ⟨by decide, ?_, ?_, map_eval 0, map_eval 1, ?_, ?_, ?_⟩
  · intro time _ _
    exact Line.Logarithm.defined 1 0 time (denominator_ne time)
  · intro time _ _
    rw [map_eval]
    rfl
  · intro time _ _
    rw [map_eval]
    exact ⟨by decide, by decide⟩
  · intro time lower upper
    have same : time = 1 := upper.antisymm lower
    exact ⟨0, by decide, by decide, (map_eval 0).trans (congrArg coordinate same.symm)⟩
  · intro time _ _
    rw [map_derivative]
    decide

/-- The original map pulls back the physical differential at the actual reduced endpoint. -/
private theorem pullback : Pullback differential source
    (Reconstruction.exactReducedValue (curve.point 1) terminal.chart) map := by
  rw [reduced]
  exact Line.Logarithm.pullback differential source 0 1 (by decide) (by decide) (by decide)
    (by decide) parameterization

/-- The actual original cell retains its source program and stationary map. -/
private def cell : Cell differential source target :=
  Cell.ofReanchor differential source target nonzero denominator bound rfl stages map parameterization pullback

/-- The same original cell has a genuine complementary-parameter reversal. -/
private def reversed : Cell.Reversal cell :=
  Cell.Reversal.ofMap cell (Line.Logarithm.parameterMapReverse 1 0)
    (Line.Logarithm.parameterMapReverse_law 1 0 (by decide) (by decide))

/-- The prepared edge retains the same original differential. -/
private def prepared := Turning.Prepared.ofDifferential differential 0 2

/-- Build the original stationary forward cell's actual sorted clearing. -/
@[irreducible] private def forwardClearing :
    Oriented.SortedClearing prepared (Cell.Oriented.forward cell) :=
  Oriented.SortedClearing.prepare prepared (Cell.Oriented.forward cell)

/-- Build the original stationary backward cell's actual sorted clearing. -/
@[irreducible] private def backwardClearing :
    Oriented.SortedClearing prepared (Cell.Oriented.backward cell reversed) :=
  Oriented.SortedClearing.prepare prepared (Cell.Oriented.backward cell reversed)

/-- The two original branch owners have the same physical time. -/
private theorem same_time : source.time = target.time := by
  change (1 : Rational) = 1
  rfl

/-- The original stationary line edge has positive clearance at its actual physical endpoint. -/
private def physicalClearance : Clearance.Pair.Basic.Certificate
    prepared.edge.realPart prepared.edge.imagPart (Cell.Oriented.physicalInterval (Cell.Oriented.forward cell)) where
  bound := 1
  positive := by decide
  lower := by
    intro time inside
    change (1 : Rational) ≤ time ∧ time ≤ 1 at inside
    have same : time = 1 := inside.2.antisymm inside.1
    rw [same]
    decide

/-- The original stationary cell independently scans its actual cleared unit edge. -/
private def mappedComparison := forwardClearing.comparison physicalClearance (parameter := 1) (by decide)

/-- The original line edge remains clear on its physical interval from one to two. -/
private def wholeClearance : Clearance.Pair.Basic.Certificate
    prepared.edge.realPart prepared.edge.imagPart ⟨1, 2, by decide⟩ where
  bound := 1
  positive := by decide
  lower := by
    intro time inside
    have square := Rat.Fraction.Order.Arithmetic.pow_le_pow_direct (show (0 : Rational) ≤ 1 by decide) inside.1 2
    have norm := prepared.path_normSq time (Line.imaginaryLine_denominator_ne 0 time)
    change prepared.edge.realPart.eval time ^ 2 + prepared.edge.imagPart.eval time ^ 2 =
      ((Line.imaginaryLine 0).denominatorAt time).normSq ^ 2 * ((Line.imaginaryLine 0).point time).normSq at norm
    rw [Line.imaginaryLine_denominatorAt, Line.imaginaryLine_point] at norm
    have identity : (1 : Data.Gaussian.Basic.Canonical).normSq ^ 2 * (coordinate time).normSq = time ^ 2 := by
      change ((1 : Rational) * 1 + 0 * 0) ^ 2 * (time * time + 0 * 0) = time ^ 2
      ring1
    exact square.trans_eq (norm.trans identity).symm

/-- An independent scan of the same original physical edge on its proper interval. -/
private def wholeComparison : Turn.Path.Winding.Comparison (prepared.edge.restrict 1 2) 1 :=
  Turn.Path.Winding.Comparison.ofClearance _ (by decide) (by decide) wholeClearance

/-- The original physical singleton is obtained from the independent whole scan. -/
private def singletonComparison : Turn.Path.Winding.Comparison
    (Cell.Oriented.coverEdge prepared (Cell.Oriented.forward cell)) 1 :=
  Turn.Path.Winding.Stationary.comparison (by decide) wholeComparison wholeClearance 1 (by decide)

/-- The mapped comparison retains the original clearing's actual edge endpoints. -/
example : mappedComparison.interval.lower = forwardClearing.edge.start ∧
    mappedComparison.interval.upper = forwardClearing.edge.stop :=
  ⟨mappedComparison.start_eq, mappedComparison.stop_eq⟩

/-- The actual unit scan of the stationary cell has zero signed crossings and raw winding. -/
example : mappedComparison.traversal.crossings = 0 ∧ forwardClearing.edge.doubledWinding = 0 ∧
    mappedComparison.traversal.turn = Turn.Lifted.zero mappedComparison.traversal.positive :=
  forwardClearing.stationary_readings same_time singletonComparison mappedComparison

/-- The forward finite construction has its own strictly positive denominator floor. -/
example : 0 < forwardClearing.floorBound := forwardClearing.floorBound_positive

/-- The backward finite construction has its own strictly positive denominator floor. -/
example : 0 < backwardClearing.floorBound := backwardClearing.floorBound_positive

/-- Both actual sorted clearings retain the original unit interval. -/
example : forwardClearing.edge.start = 0 ∧ forwardClearing.edge.stop = 1 ∧
    backwardClearing.edge.start = 0 ∧ backwardClearing.edge.stop = 1 :=
  ⟨forwardClearing.edge_start, forwardClearing.edge_stop, backwardClearing.edge_start, backwardClearing.edge_stop⟩

/-- The actual forward edge scales the original prepared edge at the shared endpoint. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    Turn.Path.value forwardClearing.edge 1 time =
      Algebra.Quadratic.Pair.scale
        (Polynomial.Ascending.Rational.Evaluation.scalarEval time forwardClearing.denominator ^ 2)
        (Turn.Path.value prepared.edge 1 source.time) := by
  exact forwardClearing.stationary_value same_time 1 time inside

/-- The actual backward edge scales the same prepared edge at the shared endpoint. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    Turn.Path.value backwardClearing.edge 1 time =
      Algebra.Quadratic.Pair.scale
        (Polynomial.Ascending.Rational.Evaluation.scalarEval time backwardClearing.denominator ^ 2)
        (Turn.Path.value prepared.edge 1 target.time) := by
  exact backwardClearing.stationary_value same_time.symm 1 time inside

/-- The existing nonstationary nonlinear cell retains its own original derivative cache. -/
private def nonlinearPrepared := Turning.Prepared.ofDifferential PolynomialPath.differential
  PolynomialPath.source.time PolynomialPath.target.time

/-- The actual complementary map of the original nonstationary cell. -/
private def nonlinearReverseMap := RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.compose
  (Cell.map PolynomialPath.cell) (RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.affine 1 (-1))

/-- The actual original nonstationary cell's certified reversal. -/
private def nonlinearReversed : Cell.Reversal PolynomialPath.cell :=
  Cell.Reversal.ofMap PolynomialPath.cell nonlinearReverseMap
    (Parameterization.reversal_of_compose _ _ _ (Cell.parameterization PolynomialPath.cell).defined rfl rfl)

/-- The forward clearing of the existing nonstationary cell. -/
@[irreducible] private def nonlinearForward :
    Oriented.SortedClearing nonlinearPrepared (Cell.Oriented.forward PolynomialPath.cell) :=
  Oriented.SortedClearing.prepare nonlinearPrepared (Cell.Oriented.forward PolynomialPath.cell)

/-- The backward clearing of the same existing nonstationary cell. -/
@[irreducible] private def nonlinearBackward :
    Oriented.SortedClearing nonlinearPrepared (Cell.Oriented.backward PolynomialPath.cell nonlinearReversed) :=
  Oriented.SortedClearing.prepare nonlinearPrepared (Cell.Oriented.backward PolynomialPath.cell nonlinearReversed)

/-- Enclose both actual original nonlinear prepared coordinates on the physical unit interval. -/
private def nonlinearEnclosure := Clearance.Pair.Enclosure.Components.prepare
  nonlinearPrepared.edge.realPart nonlinearPrepared.edge.imagPart (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds)

/-- The nonlinear original edge has a positive finite enclosure floor on its whole physical interval. -/
private def nonlinearClearance : Clearance.Pair.Basic.Certificate
    nonlinearPrepared.edge.realPart nonlinearPrepared.edge.imagPart (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds) where
  bound := nonlinearEnclosure.normFloor
  positive := by decide +kernel
  lower := fun _ inside => nonlinearEnclosure.normFloor_le inside

/-- The forward cell consumes the original physical interval's same clearance. -/
private def nonlinearForwardClearance : Clearance.Pair.Basic.Certificate
    nonlinearPrepared.edge.realPart nonlinearPrepared.edge.imagPart
      (Cell.Oriented.physicalInterval (Cell.Oriented.forward PolynomialPath.cell)) := by
  refine ⟨nonlinearClearance.bound, nonlinearClearance.positive, ?_⟩
  intro time inside
  apply nonlinearClearance.lower time
  change PolynomialPath.source.time ≤ time ∧ time ≤ PolynomialPath.target.time at inside
  rw [PolynomialPath.source_time, PolynomialPath.target_time] at inside
  exact inside

/-- The backward cell consumes the same physical interval's clearance in sorted order. -/
private def nonlinearBackwardClearance : Clearance.Pair.Basic.Certificate
    nonlinearPrepared.edge.realPart nonlinearPrepared.edge.imagPart
      (Cell.Oriented.physicalInterval (Cell.Oriented.backward PolynomialPath.cell nonlinearReversed)) := by
  refine ⟨nonlinearClearance.bound, nonlinearClearance.positive, ?_⟩
  intro time inside
  apply nonlinearClearance.lower time
  change PolynomialPath.source.time ≤ time ∧ time ≤ PolynomialPath.target.time at inside
  rw [PolynomialPath.source_time, PolynomialPath.target_time] at inside
  exact inside

/-- The original nonlinear forward clearing owns its independent unit scan. -/
@[irreducible] private def nonlinearForwardComparison : Turn.Path.Winding.Comparison nonlinearForward.edge 1 :=
  nonlinearForward.comparison nonlinearForwardClearance (by decide)

/-- The original nonlinear backward clearing owns its independent sorted unit scan. -/
@[irreducible] private def nonlinearBackwardComparison : Turn.Path.Winding.Comparison nonlinearBackward.edge 1 :=
  nonlinearBackward.comparison nonlinearBackwardClearance (by decide)

/-- Independently scan the original nonlinear physical restriction. -/
@[irreducible] private def nonlinearOriginal : Turn.Path.Winding.Comparison
    (nonlinearPrepared.edge.restrict PolynomialPath.source.time PolynomialPath.target.time) 1 := by
  have proper : PolynomialPath.source.time < PolynomialPath.target.time := by
    rw [PolynomialPath.source_time, PolynomialPath.target_time]
    decide
  apply Turn.Path.Winding.Comparison.ofClearance _ (by decide) proper
  refine ⟨nonlinearClearance.bound, nonlinearClearance.positive, ?_⟩
  intro time inside
  apply nonlinearClearance.lower time
  change PolynomialPath.source.time ≤ time ∧ time ≤ PolynomialPath.target.time at inside
  rw [PolynomialPath.source_time, PolynomialPath.target_time] at inside
  exact inside

/-- Restricting a polynomial edge to its own endpoints retains that edge. -/
private theorem restrict_self (edge : Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge) :
    edge.restrict edge.start edge.stop = edge := by
  cases edge
  rfl

/-- The same original physical scan retains its whole prepared-edge owner. -/
@[irreducible] private def nonlinearWhole : Turn.Path.Winding.Comparison nonlinearPrepared.edge 1 := by
  have same : nonlinearPrepared.edge.restrict PolynomialPath.source.time PolynomialPath.target.time =
      nonlinearPrepared.edge := by
    calc
      _ = nonlinearPrepared.edge.restrict nonlinearPrepared.edge.start nonlinearPrepared.edge.stop := by
        rw [nonlinearPrepared.edge_start, nonlinearPrepared.edge_stop]
      _ = nonlinearPrepared.edge := restrict_self nonlinearPrepared.edge
  exact nonlinearOriginal.cast same

/-- The nonlinear original cell's physical endpoints are strictly ordered. -/
private theorem nonlinearStrict : PolynomialPath.source.time < PolynomialPath.target.time := by
  rw [PolynomialPath.source_time, PolynomialPath.target_time]
  decide

/-- The original whole scan contains the nonlinear source endpoint. -/
private theorem nonlinearSourceInside : nonlinearWhole.interval.Contains PolynomialPath.source.time := by
  have start := nonlinearWhole.start_eq.trans nonlinearPrepared.edge_start
  exact ⟨start.le, start.symm.le.trans nonlinearWhole.interval.valid⟩

/-- The original whole scan contains the nonlinear target endpoint. -/
private theorem nonlinearTargetInside : nonlinearWhole.interval.Contains PolynomialPath.target.time := by
  have stop := nonlinearWhole.stop_eq.trans nonlinearPrepared.edge_stop
  exact ⟨nonlinearWhole.interval.valid.trans stop.le, stop.symm.le⟩

/-- Reversing a polynomial restriction exchanges its actual endpoints. -/
private theorem reverse_restrict (edge : Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge)
    (first last : Rational) : (edge.restrict first last).reverse = edge.restrict last first := by
  cases edge
  rfl

/-- The same original physical comparison retained as a descending traversal. -/
@[irreducible] private def nonlinearOriginalReversal : Winding.Reversal
    (nonlinearPrepared.edge.restrict PolynomialPath.target.time PolynomialPath.source.time) 1 :=
  (reverse_restrict nonlinearPrepared.edge PolynomialPath.source.time PolynomialPath.target.time) ▸
    Winding.Reversal.ofComparison nonlinearOriginal

/-- Compare the actual nonlinear mapped scan with its independently scanned physical restriction. -/
example : nonlinearForwardComparison.traversal.crossings = nonlinearOriginal.traversal.crossings ∧
      nonlinearForward.edge.doubledWinding =
        (nonlinearPrepared.edge.restrict PolynomialPath.source.time PolynomialPath.target.time).doubledWinding ∧
      nonlinearForwardComparison.traversal.turn = nonlinearOriginal.traversal.turn :=
  nonlinearForward.readings_eq nonlinearOriginal nonlinearForwardComparison

/-- Reverse the same actual nonlinear physical scan and compare its retained unit traversal. -/
example : (Winding.Reversal.ofComparison nonlinearBackwardComparison).crossings =
        nonlinearOriginalReversal.crossings ∧
      nonlinearBackward.edge.reverse.doubledWinding =
        (nonlinearPrepared.edge.restrict PolynomialPath.target.time PolynomialPath.source.time).doubledWinding ∧
      (Winding.Reversal.ofComparison nonlinearBackwardComparison).turn =
        nonlinearOriginalReversal.turn :=
  Oriented.SortedClearing.backward_readings (prepared := nonlinearPrepared)
    (source := PolynomialPath.target) (target := PolynomialPath.source)
    PolynomialPath.cell nonlinearReversed nonlinearBackward nonlinearOriginalReversal nonlinearBackwardComparison

/-- The original whole scan's actual forward restriction is compared to the mapped unit scan. -/
example : nonlinearForwardComparison.traversal.crossings =
      (Cell.Oriented.restrictionEntry nonlinearPrepared nonlinearWhole (Cell.Oriented.forward PolynomialPath.cell)
        nonlinearStrict nonlinearSourceInside nonlinearTargetInside).crossings ∧
    nonlinearForward.edge.doubledWinding =
      (nonlinearPrepared.edge.restrict PolynomialPath.source.time PolynomialPath.target.time).doubledWinding ∧
    nonlinearForwardComparison.traversal.turn =
      (Cell.Oriented.restrictionEntry nonlinearPrepared nonlinearWhole (Cell.Oriented.forward PolynomialPath.cell)
        nonlinearStrict nonlinearSourceInside nonlinearTargetInside).turn :=
  Oriented.SortedClearing.forward_restriction_readings (prepared := nonlinearPrepared)
    (source := PolynomialPath.source) (target := PolynomialPath.target) PolynomialPath.cell
    nonlinearForward nonlinearWhole nonlinearStrict nonlinearSourceInside nonlinearTargetInside
    nonlinearForwardComparison

/-- The original whole scan's descending restriction is compared with the actual reversed unit traversal. -/
example : (Winding.Reversal.ofComparison nonlinearBackwardComparison).crossings =
      (Cell.Oriented.restrictionEntry nonlinearPrepared nonlinearWhole
        (Cell.Oriented.backward PolynomialPath.cell nonlinearReversed) nonlinearStrict
        nonlinearTargetInside nonlinearSourceInside).crossings ∧
    nonlinearBackward.edge.reverse.doubledWinding =
      (nonlinearPrepared.edge.restrict PolynomialPath.target.time PolynomialPath.source.time).doubledWinding ∧
    (Winding.Reversal.ofComparison nonlinearBackwardComparison).turn =
      (Cell.Oriented.restrictionEntry nonlinearPrepared nonlinearWhole
        (Cell.Oriented.backward PolynomialPath.cell nonlinearReversed) nonlinearStrict
        nonlinearTargetInside nonlinearSourceInside).turn :=
  Oriented.SortedClearing.backward_restriction_readings (prepared := nonlinearPrepared)
    (source := PolynomialPath.target) (target := PolynomialPath.source) PolynomialPath.cell nonlinearReversed
    nonlinearBackward nonlinearWhole nonlinearStrict nonlinearTargetInside nonlinearSourceInside
    nonlinearBackwardComparison

/-- The reversed unit traversal follows the original selected complementary map. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    Turn.Path.value nonlinearBackward.edge 1 (1 - time) =
      Algebra.Quadratic.Pair.scale
        (Polynomial.Ascending.Rational.Evaluation.scalarEval (1 - time) nonlinearBackward.denominator ^ 2)
        (Turn.Path.value nonlinearPrepared.edge 1
          ((Cell.Reversal.map nonlinearReversed).eval (Gaussian.Cast.Path.ofCoordinate time)).re) :=
  Oriented.SortedClearing.backward_value (prepared := nonlinearPrepared)
    (source := PolynomialPath.target) (target := PolynomialPath.source)
    PolynomialPath.cell nonlinearReversed nonlinearBackward 1 time inside

/-- The original nonstationary forward reading uses the retained cell map. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    Turn.Path.value nonlinearForward.edge 1 time =
      Algebra.Quadratic.Pair.scale
        (Polynomial.Ascending.Rational.Evaluation.scalarEval time nonlinearForward.denominator ^ 2)
        (Turn.Path.value nonlinearPrepared.edge 1
          ((Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) := by
  have reading := nonlinearForward.value 1 time inside
  exact reading

/-- The original nonstationary backward sorted reading uses the same parent map. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    Turn.Path.value nonlinearBackward.edge 1 time =
      Algebra.Quadratic.Pair.scale
        (Polynomial.Ascending.Rational.Evaluation.scalarEval time nonlinearBackward.denominator ^ 2)
        (Turn.Path.value nonlinearPrepared.edge 1
          ((Cell.map PolynomialPath.cell).eval (Gaussian.Cast.Path.ofCoordinate time)).re) := by
  have reading := nonlinearBackward.value 1 time inside
  rewrite (config := {transparency := .default})
    [Cell.Oriented.sortedReading_backward_parent _ _ time inside.1 inside.2] at reading
  exact reading

/-- The retained nonlinear prepared edge has distinct original coordinate-table lengths. -/
example : nonlinearPrepared.edge.realPart.coeffs.length ≠ nonlinearPrepared.edge.imagPart.coeffs.length := by
  decide

/-- The nonlinear word returns to its original source using the actual reversed cell. -/
private theorem nonlinearSourceNonzero : PolynomialPath.curve.point PolynomialPath.source.time ≠ 0 := by
  have nonzero := Cell.Oriented.nonzero (Cell.Oriented.forward PolynomialPath.cell) 0 (by decide) (by decide)
  rw [Cell.Oriented.first] at nonzero
  exact nonzero

/-- The two indexed occurrences retain the original nonlinear forward and reversed cells. -/
private def nonlinearWord : Word.Oriented nonlinearPrepared.differential PolynomialPath.source
    [PolynomialPath.target, PolynomialPath.source] :=
  .cons (Cell.Oriented.forward PolynomialPath.cell)
    (.cons (Cell.Oriented.backward PolynomialPath.cell nonlinearReversed) (.nil _ nonlinearSourceNonzero))

/-- Both moving occurrences have their actual strict physical orientation. -/
private theorem nonlinearWordStrict (index : Fin 2)
    (_different : (nonlinearWord.sourceIndex index).time ≠ (nonlinearWord.targetIndex index).time) :
    Cell.Oriented.Strict (nonlinearWord.step index) := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact nonlinearStrict
  | succ index =>
      cases index with
      | zero => exact nonlinearStrict
      | succ index => exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)))

/-- The whole scan contains the source of each original indexed occurrence. -/
private theorem nonlinearWordSourceInside (index : Fin 2) :
    nonlinearWhole.interval.Contains (nonlinearWord.sourceIndex index).time := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact nonlinearSourceInside
  | succ index =>
      cases index with
      | zero => exact nonlinearTargetInside
      | succ index => exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)))

/-- The whole scan contains the target of each original indexed occurrence. -/
private theorem nonlinearWordTargetInside (index : Fin 2) :
    nonlinearWhole.interval.Contains (nonlinearWord.targetIndex index).time := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact nonlinearTargetInside
  | succ index =>
      cases index with
      | zero => exact nonlinearSourceInside
      | succ index => exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)))

/-- Materialize the existing independent whole scan's original indexed entry bank. -/
@[irreducible] private def nonlinearBank := Word.Oriented.restrictionBank nonlinearPrepared nonlinearWhole nonlinearWord
  nonlinearWordStrict nonlinearWordSourceInside nonlinearWordTargetInside

/-- Save the forward occurrence and its actual original entry. -/
@[irreducible] private def nonlinearFirst := nonlinearBank.mappedOccurrence ⟨0, by decide⟩

/-- Save the reversed occurrence and its actual original entry. -/
@[irreducible] private def nonlinearSecond := nonlinearBank.mappedOccurrence ⟨1, by decide⟩

/-- The original forward occurrence retains its scan, raw winding and turn. -/
example : nonlinearFirst.mapped.traversal.crossings = nonlinearFirst.entry.val.crossings ∧
    nonlinearFirst.clearing.val.edge.doubledWinding =
      (nonlinearPrepared.edge.restrict PolynomialPath.source.time PolynomialPath.target.time).doubledWinding ∧
    nonlinearFirst.mapped.traversal.turn = nonlinearFirst.entry.val.turn := nonlinearFirst.readings

/-- The original reversed occurrence uses its actual reversed unit traversal. -/
example : (Winding.Reversal.ofComparison nonlinearSecond.mapped).crossings =
      nonlinearSecond.entry.val.crossings ∧
    nonlinearSecond.clearing.val.edge.reverse.doubledWinding =
      (nonlinearPrepared.edge.restrict PolynomialPath.target.time PolynomialPath.source.time).doubledWinding ∧
    (Winding.Reversal.ofComparison nonlinearSecond.mapped).turn = nonlinearSecond.entry.val.turn :=
  nonlinearSecond.readings

/-- The stationary word uses the same physical edge with its whole scanned endpoints. -/
private def stationaryPrepared := Turning.Prepared.ofDifferential differential 1 2

/-- Retain the existing whole comparison under its exact prepared-edge identity. -/
@[irreducible] private def stationaryWhole : Turn.Path.Winding.Comparison stationaryPrepared.edge 1 :=
  wholeComparison.cast (by rfl)

/-- The stationary word keeps both original orientations of its actual cell. -/
private def stationaryWord : Word.Oriented stationaryPrepared.differential source [target, source] :=
  .cons (Cell.Oriented.forward cell) (.cons (Cell.Oriented.backward cell reversed) (.nil _ nonzero))

/-- Each stationary occurrence discharges strictness from its equal physical endpoints. -/
private theorem stationaryStrict (index : Fin 2)
    (different : (stationaryWord.sourceIndex index).time ≠ (stationaryWord.targetIndex index).time) :
    Cell.Oriented.Strict (stationaryWord.step index) := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact False.elim (different same_time)
  | succ index =>
      cases index with
      | zero => exact False.elim (different same_time.symm)
      | succ index => exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)))

/-- The independent whole scan contains every original stationary source. -/
private theorem stationarySourceInside (index : Fin 2) :
    stationaryWhole.interval.Contains (stationaryWord.sourceIndex index).time := by
  have inside : stationaryWhole.interval.Contains source.time := by
    have first := stationaryWhole.start_eq.trans stationaryPrepared.edge_start
    exact ⟨first.le, first.symm.le.trans stationaryWhole.interval.valid⟩
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact inside
  | succ index =>
      cases index with
      | zero => exact same_time ▸ inside
      | succ index => exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)))

/-- The independent whole scan contains every original stationary target. -/
private theorem stationaryTargetInside (index : Fin 2) :
    stationaryWhole.interval.Contains (stationaryWord.targetIndex index).time := by
  have inside := stationarySourceInside ⟨0, by decide⟩
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact same_time ▸ inside
  | succ index =>
      cases index with
      | zero => exact inside
      | succ index => exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)))

/-- The stationary bank retains the original whole scan and its two indexed entries. -/
@[irreducible] private def stationaryBank := Word.Oriented.restrictionBank stationaryPrepared stationaryWhole
  stationaryWord stationaryStrict stationarySourceInside stationaryTargetInside

/-- Materialize the forward stationary occurrence from the original bank. -/
@[irreducible] private def stationaryFirst := stationaryBank.mappedOccurrence ⟨0, by decide⟩

/-- Materialize the backward stationary occurrence from the same original bank. -/
@[irreducible] private def stationarySecond := stationaryBank.mappedOccurrence ⟨1, by decide⟩

/-- The forward singleton's mapped scan agrees with its actual stored entry and zero raw index. -/
example : stationaryFirst.mapped.traversal.crossings = stationaryFirst.entry.val.crossings ∧
    stationaryFirst.clearing.val.edge.doubledWinding =
      (stationaryPrepared.edge.restrict source.time target.time).doubledWinding ∧
    stationaryFirst.mapped.traversal.turn = stationaryFirst.entry.val.turn := stationaryFirst.readings

/-- The reversed singleton keeps its selected orientation even though its endpoints coincide. -/
example : (Winding.Reversal.ofComparison stationarySecond.mapped).crossings =
      stationarySecond.entry.val.crossings ∧
    stationarySecond.clearing.val.edge.reverse.doubledWinding =
      (stationaryPrepared.edge.restrict target.time source.time).doubledWinding ∧
    (Winding.Reversal.ofComparison stationarySecond.mapped).turn = stationarySecond.entry.val.turn :=
  stationarySecond.readings

/-- The stored stationary scans have zero actual crossings in both orientations. -/
example : stationaryFirst.mapped.traversal.crossings = 0 ∧
    (Winding.Reversal.ofComparison stationarySecond.mapped).crossings = 0 := by
  have first := stationaryFirst.clearing.val.stationary_readings same_time
    stationaryFirst.original.val stationaryFirst.mapped
  have second := stationarySecond.clearing.val.stationary_readings same_time.symm
    stationarySecond.original.val stationarySecond.mapped
  refine ⟨first.1, ?_⟩
  rw [Winding.Reversal.ofComparison_crossings, second.1]
  rfl

namespace Irrational

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Ascending.Rational.Dense (toDense)
open Purelib.RationalFunctions.Ascending.Rational.Basic

/-- The original, unreduced common-factor expression. -/
private def map : RationalPolynomial := ⟨⟨[0, -(1 / 2), 0, 1]⟩, ⟨[-(1 / 2), 0, 1]⟩⟩

/-- The retained common factor in descending coefficient order. -/
private def factor : DensePolynomial Rational := ⟨[1, 0, -(1 / 2)]⟩

/-- The retained linear numerator factor. -/
private def numerator : DensePolynomial Rational := ⟨[1, 0]⟩

/-- The retained constant denominator factor. -/
private def denominator : DensePolynomial Rational := ⟨[1]⟩

/-- The original numerator is the product of its displayed factors. -/
private theorem numeratorFactor : Dense.Rational.Factorization (toDense map.numerator) factor numerator := by
  apply Dense.Rational.Factorization.factorizationOfEvals
  intro time
  rw [Ascending.Rational.Dense.eval]
  change 0 + time * (-(1 / 2) + time * (0 + time * (1 + time * 0))) =
    (((0 * time + 1) * time + 0) * time + -(1 / 2)) * ((0 * time + 1) * time + 0)
  ring1

/-- The original denominator is the product of its displayed factors. -/
private theorem denominatorFactor : Dense.Rational.Factorization (toDense map.denominator) factor denominator := by
  apply Dense.Rational.Factorization.factorizationOfEvals
  intro time
  rw [Ascending.Rational.Dense.eval]
  change -(1 / 2) + time * (0 + time * (1 + time * 0)) =
    (((0 * time + 1) * time + 0) * time + -(1 / 2)) * (0 * time + 1)
  ring1

/-- The original denominator has no rational zero. -/
private theorem scalarNonzero (time : Rational) :
    Ascending.Rational.Evaluation.scalarEval time map.denominator ≠ 0 := by
  intro zero
  have excluded := (Rat.Fraction.Square.inspect (1 / 2)).not_square_of_missing (by decide +kernel) time
  apply excluded
  change -(1 / 2) + time * (0 + time * (1 + time * 0)) = 0 at zero
  calc
    time * time = (-(1 / 2) + time * (0 + time * (1 + time * 0))) + 1 / 2 := by ring1
    _ = 1 / 2 := by rw [zero]; ring1

/-- The original expression is defined at every rational point. -/
private theorem defined (time : Rational) : map.Defined (Gaussian.Cast.Path.ofCoordinate time) :=
  map.defined_scalar time (scalarNonzero time)

/-- At a rational point the original, unreduced quotient reads that point. -/
private theorem reading (time : Rational) :
    map.eval (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate time := by
  change map.eval ⟨time, 0⟩ = ⟨time, 0⟩
  rw [map.eval_scalar time (scalarNonzero time)]
  apply Gaussian.Basic.ext <;> dsimp only [Gaussian.Cast.Path.ofCoordinate]
  · change (0 + time * (-(1 / 2) + time * (0 + time * (1 + time * 0)))) /
      (-(1 / 2) + time * (0 + time * (1 + time * 0))) = time
    have identity : 0 + time * (-(1 / 2) + time * (0 + time * (1 + time * 0))) =
        time * (-(1 / 2) + time * (0 + time * (1 + time * 0))) := by ring1
    rw [identity]
    have nonzero : -(1 / 2) + time * (0 + time * (1 + time * 0)) ≠ 0 := scalarNonzero time
    apply Rat.Fraction.Field.mul_right_cancel_of_ne nonzero
    rw [Rat.Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]

/-- The original quotient-rule derivative is one at every rational point. -/
private theorem derivative (time : Rational) :
    map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = (1 : Canonical) := by
  have transfer := map.dense_derivativeEval_factor _ _ rfl rfl factor numerator denominator
    numeratorFactor denominatorFactor time (defined time)
  rw [transfer]
  change (⟨((0 * time + 1) * (0 * time + 1) - ((0 * time + 1) * time + 0) * 0) /
    (0 * time + 1) ^ 2, 0⟩ : Canonical) = 1
  have top : (0 * time + 1) * (0 * time + 1) - ((0 * time + 1) * time + 0) * 0 =
      (1 : Rational) := by ring1
  have bottom : (0 * time + 1) ^ 2 = (1 : Rational) := by ring1
  rw [top, bottom]
  decide

/-- The original map supplies the entire parameterization, including its own range and Jacobian. -/
private theorem parameterization : Parameterization map 0 1 := by
  refine ⟨by decide, ?_, ?_, reading 0, reading 1, ?_, ?_, ?_⟩
  · intro time _ _; exact defined time
  · intro time _ _; rw [reading]; rfl
  · intro time lower upper; rw [reading]; exact ⟨lower, upper⟩
  · intro time lower upper; exact ⟨time, lower, upper, reading time⟩
  · intro time _ _; rw [derivative]; decide

/-- The common factor changes sign across the unit interval and has no rational zero. -/
example : factor.eval 0 < 0 ∧ 0 < factor.eval 1 ∧
    ∀ time : Rational, Ascending.Rational.Evaluation.scalarEval time map.denominator ≠ 0 :=
  ⟨by decide, by decide, scalarNonzero⟩

/-- Retain the same original nonlinear source program with its genuine common-factor parameter map. -/
private def cell : Cell PolynomialPath.differential PolynomialPath.source PolynomialPath.target :=
  Cell.ofData PolynomialPath.differential PolynomialPath.source PolynomialPath.target
    (map, Cell.primitive PolynomialPath.cell) ⟨by
      rw [PolynomialPath.source_time, PolynomialPath.target_time]
      exact parameterization, by
      intro depth time lower upper
      have old := Cell.admission PolynomialPath.cell depth time lower upper
      rw [PolynomialPath.cell_map, PolynomialPath.map_eval, PolynomialPath.map_derivative] at old
      rw [reading, derivative]
      exact old⟩

/-- The resulting cell retains the original common-factor map literally. -/
private theorem cell_map : Cell.map cell = map :=
  Cell.ofData_map _ _ _ _ _

/-- The original irrational-factor denominator is retained rather than replaced by its reduced factor. -/
example : (Cell.map cell).denominator.coefficients = [-(1 / 2), 0, 1] := by
  rw [cell_map]
  rfl

/-- The original common-factor cell is cleared using its own reduced denominator floor. -/
@[irreducible] private def clearing :
    Oriented.SortedClearing nonlinearPrepared (Cell.Oriented.forward cell) :=
  Oriented.SortedClearing.prepare nonlinearPrepared (Cell.Oriented.forward cell)

/-- The original common-factor map's clearing has its own strictly positive reduced floor. -/
example : 0 < clearing.floorBound := clearing.floorBound_positive

/-- The positive floor bounds the square of this same actual common denominator. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    clearing.floorBound ≤ Ascending.Rational.Evaluation.scalarEval time clearing.denominator ^ 2 :=
  clearing.floorBound_lower time inside

/-- The common-factor cell reads the actual parent map through the cleared prepared edge. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    Turn.Path.value clearing.edge 1 time =
      Algebra.Quadratic.Pair.scale (Ascending.Rational.Evaluation.scalarEval time clearing.denominator ^ 2)
        (Turn.Path.value nonlinearPrepared.edge 1 time) := by
  have result := clearing.value 1 time inside
  have mapped : Cell.Oriented.sortedReading (Cell.Oriented.forward cell) time = time := by
    rw [Cell.Oriented.sortedReading_forward, cell_map, reading]
    rfl
  exact result.trans (congrArg (fun physical : Rational =>
    Algebra.Quadratic.Pair.scale (Ascending.Rational.Evaluation.scalarEval time clearing.denominator ^ 2)
      (Turn.Path.value nonlinearPrepared.edge 1 physical)) mapped)

end Irrational

end TestPurelib.Approximation.Gaussian.Logarithm.RationalMapScan
