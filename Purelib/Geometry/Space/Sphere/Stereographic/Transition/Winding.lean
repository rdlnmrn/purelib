module
public import Purelib.RationalFunctions.Curve.Turning.Quadratic

public import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path
public import Purelib.Geometry.Space.Sphere.Stereographic.Cells
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Path
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Tactic.QuotientFreeOmega

/-!
# Retained equatorial frame traces and their signed winding

The original quarter preparations compute each actual quadratic edge once.
Their comparisons consume those stored edges and their original clearance.
The four original traversal caches determine the signed whole turn, raw
reading and cut count independently of the original octahedron's Euler law.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Topology.Surface.Triangulation

/-- The polynomial scanner reads the same retained sector interval endpoints and their original order witness. -/
@[expose] def parameterBounds : Interval.Bounds :=
  ⟨Sector.interval.lower, Sector.interval.upper, Sector.interval.valid⟩

/-- A retained bank of actual quadratic edges is indexed by the same original boundary preparations. -/
abbrev Edges {boundaries : Sector.Boundaries} (preparations : boundaries.Preparations) :=
  DependentVector (fun index : Quadrant =>
    { edge : PolynomialEdge // edge = (preparations.get index).edge.negativeConjugateSquare })

namespace Edges

/-- Materialize the four actual quadratic coefficient pairs once from their same original prepared source tables. -/
@[expose] def ofPreparations {boundaries : Sector.Boundaries} (preparations : boundaries.Preparations) :
    Edges preparations :=
  DependentVector.ofFn (fun index => ⟨(preparations.get index).edge.negativeConjugateSquare, rfl⟩)

/-- Read the independent raw programs on the same four stored quadratic edges in their original order. -/
@[expose] def raw {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}
    (edges : Edges preparations) : Int :=
  (edges.get 0).val.doubledWinding + (edges.get 1).val.doubledWinding +
    (edges.get 2).val.doubledWinding + (edges.get 3).val.doubledWinding

/-- Reverse the original edge order and each oriented edge while reusing their same stored coordinate tables. -/
@[expose] def reversedRaw {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}
    (edges : Edges preparations) : Int :=
  (edges.get 3).val.reverse.doubledWinding + (edges.get 2).val.reverse.doubledWinding +
    (edges.get 1).val.reverse.doubledWinding + (edges.get 0).val.reverse.doubledWinding

/-- The actual reversed raw program is the negative of the original raw program on the same retained tables. -/
theorem reversedRaw_eq_neg {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}
    (edges : Edges preparations) : edges.reversedRaw = -edges.raw := by
  unfold reversedRaw raw
  rewrite [(edges.get 3).val.doubledWinding_reverse, (edges.get 2).val.doubledWinding_reverse,
    (edges.get 1).val.doubledWinding_reverse, (edges.get 0).val.doubledWinding_reverse]
  omega0

end Edges

/-- A comparison bank retains the independent scans of those same stored quadratic edges. -/
abbrev Comparisons {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations}
    (edges : Edges preparations) :=
  DependentVector (fun index => Turn.Path.Winding.Comparison (edges.get index).val 1)

/-- The original stored quarter preparation has actual uniform clearance from its same original unit base. -/
@[expose] def sourceClearance {boundaries : Sector.Boundaries} {index : Quadrant}
    (prepared : Turning.Prepared (boundaries.curve index 1) 0 1) :
    Certificate prepared.edge.realPart prepared.edge.imagPart parameterBounds := by
  have fromEquation (curve : Purelib.RationalFunctions.Curve.RationalCurve)
      (same : curve = Circle.circle (Sector.base index)) (original : Turning.Prepared curve 0 1) :
      Certificate original.edge.realPart original.edge.imagPart parameterBounds := by
    cases same
    have unit : (Sector.base index).normSq = 1 := Quadrant.axis_radius index
    exact Circle.unitClearance (base := Sector.base index) unit original parameterBounds
  exact fromEquation _ (boundaries.arc_curve index) prepared

namespace Comparisons

variable {boundaries : Sector.Boundaries} {preparations : boundaries.Preparations} {edges : Edges preparations}

/-- Adopt an actual cached quadratic edge and compute its independent comparison using that exact retained edge.

The source clearance comes from the original prepared circle. Its squared
bound is transported to the supplied stored edge through its defining
equation. The scanner receives that stored edge directly; no coordinate
table is rebuilt for the entry-producing comparison function.
-/
@[expose] def ofEdges (edges : Edges preparations) : Comparisons edges :=
  DependentVector.ofFn (fun index =>
    let edge := (edges.get index).val
    let prepared := preparations.get index
    let source := sourceClearance prepared
    let startEq : edge.start = 0 := (congrArg PolynomialEdge.start (edges.get index).property).trans
      (endpoints prepared).1
    let stopEq : edge.stop = 1 := (congrArg PolynomialEdge.stop (edges.get index).property).trans
      (endpoints prepared).2
    let proper : edge.start < edge.stop := by rewrite [startEq, stopEq]; decide
    let adopted : Certificate prepared.edge.realPart prepared.edge.imagPart ⟨edge.start, edge.stop, proper.le⟩ :=
      ⟨source.bound, source.positive, by
        intro time inside
        have original : parameterBounds.Contains time := by
          change 0 ≤ time ∧ time ≤ 1
          change edge.start ≤ time ∧ time ≤ edge.stop at inside
          rewrite [startEq, stopEq] at inside
          exact inside
        exact source.lower time original⟩
    prepared.negativeConjugateSquareComparison edge (edges.get index).property proper adopted)

/-- View a supplied actual comparison at its exact quadratic equation while retaining all its scanner caches. -/
@[expose] def quadratic (comparisons : Comparisons edges) (index : Quadrant) :
    Turn.Path.Winding.Comparison (preparations.get index).edge.negativeConjugateSquare 1 :=
  (comparisons.get index).cast (edges.get index).property

/-- The quadratic view retains the same complete supplied original comparison. -/
theorem quadratic_original (comparisons : Comparisons edges) (index : Quadrant) :
    HEq (comparisons.quadratic index) (comparisons.get index) :=
  (comparisons.get index).cast_original (edges.get index).property

/-- The actual cached comparison for each original quarter has the independently proved clockwise half turn. -/
theorem quarter_turn (comparisons : Comparisons edges) (index : Quadrant) :
    (comparisons.get index).traversal.turn =
      (Turn.Lifted.halfTurn (by decide : (0 : Rational) < 1)).inverse := by
  have original := FramePath.quarter_turn (preparations.get index) (comparisons.quadratic index)
  exact ((comparisons.get index).cast_turn (edges.get index).property).symm.trans original

/-- The raw program reads the same actual stored quadratic table and retains its original minus-two quarter reading. -/
theorem quarter_raw (comparisons : Comparisons edges) (index : Quadrant) :
    (edges.get index).val.doubledWinding = -2 :=
  (congrArg PolynomialEdge.doubledWinding (edges.get index).property).trans
    (FramePath.quarter_raw (preparations.get index) (comparisons.quadratic index))

/-- Consecutive actual cached frame paths meet at their same original normalized frame axis. -/
theorem meeting (comparisons : Comparisons edges) (index : Quadrant) :
    (comparisons.get index).traversal.terminal.direction =
      (comparisons.get (Quadrant.next index)).traversal.initial.direction := by
  have terminal := FramePath.terminal_direction (preparations.get index) (comparisons.quadratic index)
  have initial := FramePath.initial_direction (preparations.get (Quadrant.next index))
    (comparisons.quadratic (Quadrant.next index))
  have terminalCache := (comparisons.get index).cast_terminal_direction (edges.get index).property
  have initialCache := (comparisons.get (Quadrant.next index)).cast_initial_direction
    (edges.get (Quadrant.next index)).property
  exact terminalCache.symm.trans (terminal.trans (initial.symm.trans initialCache))

/-- Compose the four same retained original frame-path displacements in their actual cyclic order. -/
@[expose] def wholeTurn (comparisons : Comparisons edges) : Turn.Lifted 1 :=
  Turn.Lifted.compose
    (Turn.Lifted.compose (comparisons.get 0).traversal.turn (comparisons.get 1).traversal.turn)
    (Turn.Lifted.compose (comparisons.get 2).traversal.turn (comparisons.get 3).traversal.turn)

/-- Reverse the same retained comparison caches and their original cyclic order without rescanning any edge. -/
@[expose] def reversedTurn (comparisons : Comparisons edges) : Turn.Lifted 1 :=
  Turn.Lifted.compose
    (Turn.Lifted.compose (Turn.Path.Winding.Reversal.ofComparison (comparisons.get 3)).turn
      (Turn.Path.Winding.Reversal.ofComparison (comparisons.get 2)).turn)
    (Turn.Lifted.compose (Turn.Path.Winding.Reversal.ofComparison (comparisons.get 1)).turn
      (Turn.Path.Winding.Reversal.ofComparison (comparisons.get 0)).turn)

/-- The actual reversed cached trace is the inverse of the same independently computed original displacement. -/
theorem reversedTurn_eq_inverse (comparisons : Comparisons edges) :
    comparisons.reversedTurn = comparisons.wholeTurn.inverse := by
  change Turn.Lifted.compose
    (Turn.Lifted.compose (comparisons.get 3).traversal.turn.inverse (comparisons.get 2).traversal.turn.inverse)
    (Turn.Lifted.compose (comparisons.get 1).traversal.turn.inverse (comparisons.get 0).traversal.turn.inverse) =
    (Turn.Lifted.compose
      (Turn.Lifted.compose (comparisons.get 0).traversal.turn (comparisons.get 1).traversal.turn)
      (Turn.Lifted.compose (comparisons.get 2).traversal.turn (comparisons.get 3).traversal.turn)).inverse
  rewrite [Turn.Lifted.inverse_compose_eq, Turn.Lifted.inverse_compose_eq, Turn.Lifted.inverse_compose_eq]
  exact (Turn.Lifted.compose_comm _ _).trans
    (congrArg₂ Turn.Lifted.compose (Turn.Lifted.compose_comm _ _) (Turn.Lifted.compose_comm _ _))

/-- Read the signed cut counts from the four same retained original traversal caches. -/
@[expose] def wholeCrossings (comparisons : Comparisons edges) : Int :=
  (comparisons.get 0).traversal.crossings + (comparisons.get 1).traversal.crossings +
    (comparisons.get 2).traversal.crossings + (comparisons.get 3).traversal.crossings

/-- The actual retained closed frame trace has signed displacement minus two complete turns. -/
theorem wholeTurn_eq (comparisons : Comparisons edges) :
    comparisons.wholeTurn = Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) (-2) := by
  unfold wholeTurn
  rewrite [comparisons.quarter_turn 0, comparisons.quarter_turn 1,
    comparisons.quarter_turn 2, comparisons.quarter_turn 3]
  apply Turn.Lifted.ext <;> decide

/-- The raw reading of the actual retained closed frame trace is minus eight, without renormalizing its raw API. -/
theorem wholeRaw_eq (comparisons : Comparisons edges) : edges.raw = -8 := by
  unfold Edges.raw
  rewrite [comparisons.quarter_raw 0, comparisons.quarter_raw 1,
    comparisons.quarter_raw 2, comparisons.quarter_raw 3]
  decide

/-- The original half-open cut counts for the same retained closed frame trace sum to minus two. -/
theorem wholeCrossings_eq (comparisons : Comparisons edges) : comparisons.wholeCrossings = -2 := by
  have count (index : Quadrant) := FramePath.crossings (preparations.get index) (comparisons.quadratic index)
  have actual (index : Quadrant) := ((comparisons.get index).cast_crossings (edges.get index).property).symm.trans
    (count index)
  unfold wholeCrossings
  rewrite [actual 0, actual 1, actual 2, actual 3]
  decide

/-- The same retained closed frame trace preserves the original raw factor four and its signed complete-turn count. -/
theorem raw_eq_four_mul (comparisons : Comparisons edges) :
    edges.raw = 4 * comparisons.wholeTurn.winding := by
  rewrite [comparisons.wholeRaw_eq, comparisons.wholeTurn_eq]
  decide

/-- The actual reversed trace has two positive complete turns, derived from its retained forward comparisons. -/
theorem reversedTurn_eq (comparisons : Comparisons edges) :
    comparisons.reversedTurn = Turn.Lifted.integerTurns (by decide : (0 : Rational) < 1) 2 := by
  rewrite [comparisons.reversedTurn_eq_inverse, comparisons.wholeTurn_eq]
  apply Turn.Lifted.ext <;> decide

/-- The independently computed original reversed raw reading is eight with the same factor-four convention. -/
theorem reversedRaw_eq (comparisons : Comparisons edges) : edges.reversedRaw = 8 := by
  rewrite [edges.reversedRaw_eq_neg, comparisons.wholeRaw_eq]
  decide

/-- The reversed original trace preserves the same raw factor four and signed complete-turn count. -/
theorem reversed_raw_eq_four_mul (comparisons : Comparisons edges) :
    edges.reversedRaw = 4 * comparisons.reversedTurn.winding := by
  rewrite [comparisons.reversedRaw_eq, comparisons.reversedTurn_eq]
  decide

/-- The actual frame winding has the opposite sign to the independent Euler count of the same original octahedron.

The winding is derived from the actual retained frame traces and their
independent covers. The Euler value comes from the original finite topology;
neither integer is supplied as the definition of the other.
-/
theorem winding_euler (comparisons : Comparisons edges) :
    -comparisons.wholeTurn.winding = Octahedron.owner.eulerCharacteristic := by
  rewrite [comparisons.wholeTurn_eq, Octahedron.euler]
  decide

end Comparisons

end Purelib.Geometry.Space.Sphere.Stereographic.Transition.FramePath
