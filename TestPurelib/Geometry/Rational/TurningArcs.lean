module

import Purelib.Geometry.Rational.Polygon.Turning.Realization.Arc
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Tactic.Ring

/-!
# Independently scanned rational angular arcs

The actual selected positive segments retain all origin, upper, antipodal
and lower-ray cases. Shifted sources retain the same selected steps and
original displacement while their independent cut crossings may change.
-/

namespace TestPurelib.Geometry.Rational.TurningArcs

open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Arc)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial coordinatePolynomial_eval)
open Purelib.Polynomial.Winding.Polygon

/-- The original directed arc construction and every shifted scanner have the same actual projected endpoint. -/
example {parameter : Rational} (positive : 0 < parameter) (phase base : Direction parameter) :
    ((Arc.ofDirection positive phase).realize base).terminal = Direction.multiply positive base phase :=
  (Arc.ofDirection positive phase).realize_terminal base

/-- The same retained original arc steps give every shifted scanner the same independently read displacement. -/
example {parameter : Rational} (positive : 0 < parameter) (phase base : Direction parameter) :
    ((Arc.ofDirection positive phase).realize base).chain.turn = (Arc.ofDirection positive phase).displacement :=
  (Arc.ofDirection positive phase).realize_turn base

/-- Every original shifted angular scanner retains its actual source and target quarter phases beside its cut count. -/
example {parameter : Rational} (positive : 0 < parameter) (phase base : Direction parameter) :
    Basic.chainRaw coordinatePolynomial (point base) ((Arc.ofDirection positive phase).realize base).points =
      vertexQuarterPhase coordinatePolynomial (point (Direction.multiply positive base phase)) -
        vertexQuarterPhase coordinatePolynomial (point base) +
        4 * ((Arc.ofDirection positive phase).realize base).chain.crossings :=
  (Arc.ofDirection positive phase).realize_raw base

/-- The origin arc retains no original positive segment occurrence. -/
example : (Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.one : Direction 1)).entries = [] := by
  change Arc.steps (by decide) (Direction.one : Direction 1) = []
  dsimp only [Arc.steps]
  rewrite [ite_eq_left rfl]
  rfl

/-- The positive imaginary arc retains its single independently compared original step. -/
private theorem quarter_entries :
    (Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)).entries =
    [Lifted.positiveTurn (by decide) Direction.imaginary] := by
  change Arc.steps (by decide) (Direction.imaginary : Direction 1) = _
  dsimp only [Arc.steps]
  rewrite [ite_eq_right (by decide), ite_eq_left (by decide)]
  rfl

/-- The antipodal arc keeps both distinct quarter-step occurrences rather than collapsing their whole path. -/
example : (Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.one.opposite : Direction 1)).entries =
    [Lifted.positiveTurn (by decide) Direction.imaginary,
      Lifted.positiveTurn (by decide) Direction.imaginary] := by
  change Arc.steps (by decide) (Direction.one.opposite : Direction 1) = _
  dsimp only [Arc.steps]
  rewrite [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
  rfl

/-- The lower imaginary arc retains three actual positive quarter-step occurrences. -/
example : (Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.imaginary.opposite : Direction 1)).entries =
    [Lifted.positiveTurn (by decide) Direction.imaginary,
      Lifted.positiveTurn (by decide) Direction.imaginary,
      Lifted.positiveTurn (by decide) Direction.imaginary] := by
  change Arc.steps (by decide) (Direction.imaginary.opposite : Direction 1) = _
  dsimp only [Arc.steps]
  rewrite [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), Direction.opposite_opposite]
  rfl

/-- The retained original quarter arc supplies its actual single-step displacement through its scanner readback. -/
private theorem quarter_displacement :
    (Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)).displacement =
      Lifted.positiveTurn (by decide) Direction.imaginary := by
  let arc := Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)
  have actual := arc.displacement_eq.trans arc.original.chain_turn
  rewrite [quarter_entries] at actual
  exact actual.trans (Lifted.sum_singleton (by decide) id (Lifted.positiveTurn (by decide) Direction.imaginary))

/-- A quarter arc shifted across the included cut has an independently computed crossing count one. -/
private theorem shifted_quarter_crossings :
    ((Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)).realize
      Direction.imaginary.opposite).chain.crossings = 1 := by
  let arc := Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)
  have endpoint : Direction.multiply (by decide) (Direction.imaginary.opposite : Direction 1)
      Direction.imaginary = Direction.one := by
    rewrite [Direction.multiply_opposite_left, Direction.imaginary_multiply, Direction.opposite_opposite]
    rfl
  have branch := arc.realize_branch Direction.imaginary.opposite
  rewrite [quarter_displacement, endpoint] at branch
  have counts := congrArg Lifted.winding branch
  change 0 + 0 + Direction.carry (by decide) Direction.imaginary.opposite Direction.imaginary =
    0 + (arc.realize Direction.imaginary.opposite).chain.crossings +
      Direction.carry (by decide) Direction.one Direction.one at counts
  have crossing : Direction.carry (by decide) (Direction.imaginary.opposite : Direction 1) Direction.imaginary = 1 :=
    by decide
  rewrite [crossing, Direction.carry_one_left] at counts
  have scalar : (1 : Int) = (arc.realize Direction.imaginary.opposite).chain.crossings :=
    (by decide : (1 : Int) = 0 + 0 + 1).trans (counts.trans (by ring1))
  exact scalar.symm

/-- The actual shifted quarter word retains raw one beside its cut crossing one and changed endpoint phases. -/
example : Basic.chainRaw coordinatePolynomial (point (Direction.imaginary.opposite : Direction 1))
    ((Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)).realize
      Direction.imaginary.opposite).points = 1 := by
  let arc := Arc.ofDirection (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1)
  have endpoint : Direction.multiply (by decide) (Direction.imaginary.opposite : Direction 1)
      Direction.imaginary = Direction.one := by
    rewrite [Direction.multiply_opposite_left, Direction.imaginary_multiply, Direction.opposite_opposite]
    rfl
  have initialPhase : vertexQuarterPhase coordinatePolynomial
      (point (Direction.imaginary.opposite : Direction 1)) = 3 := by
    dsimp only [vertexQuarterPhase]
    rewrite [coordinatePolynomial_eval]
    decide
  have finalPhase : vertexQuarterPhase coordinatePolynomial (point (Direction.one : Direction 1)) = 0 := by
    dsimp only [vertexQuarterPhase]
    rewrite [coordinatePolynomial_eval]
    decide
  have raw := arc.realize_raw Direction.imaginary.opposite
  rewrite [endpoint, initialPhase, finalPhase, shifted_quarter_crossings] at raw
  exact raw

/-- Retain an actual nonunit phase above the original positive-real cut. -/
private def phaseFive : Direction 5 := ⟨⟨1 / 3, 2 / 3⟩, by decide⟩

/-- Retain a distinct actual nonunit starting ray below that same original cut. -/
private def baseFive : Direction 5 := ⟨⟨2 / 3, -1 / 3⟩, by decide⟩

/-- Materialize this actual original directed arc and its independent scanner once. -/
private def arcFive := Arc.ofDirection (by decide : (0 : Rational) < 5) phaseFive

/-- Retain its independently scanned original shifted coordinate path at the same actual lower-half base. -/
private def shiftedFive := arcFive.realize baseFive

/-- Its true scanner displacement retains the actual original nonunit canonical phase with zero extra winding. -/
example : shiftedFive.chain.turn = Lifted.positiveTurn (by decide) phaseFive :=
  Arc.ofDirection_realize_turn (by decide) phaseFive baseFive

/-- The same actual nonaxis product crosses the included positive cut once in its independently retained scanner. -/
private theorem five_crossings : shiftedFive.chain.crossings = 1 :=
  (Arc.ofDirection_realize_crossings (by decide) phaseFive baseFive).trans (by decide)

/-- Raw two and crossing one remain distinct after the genuine nonunit original endpoint phase change. -/
example : Basic.chainRaw coordinatePolynomial (point baseFive) shiftedFive.points = 2 := by
  have raw := arcFive.realize_raw baseFive
  have first : vertexQuarterPhase coordinatePolynomial (point baseFive) = 3 := by
    dsimp only [vertexQuarterPhase]
    rewrite [coordinatePolynomial_eval]
    decide
  have last : vertexQuarterPhase coordinatePolynomial
      (point (Direction.multiply (by decide) baseFive phaseFive)) = 1 := by
    dsimp only [vertexQuarterPhase]
    rewrite [coordinatePolynomial_eval]
    decide
  have count : (arcFive.realize baseFive).chain.crossings = 1 := five_crossings
  rewrite [first, last, count] at raw
  exact raw

end TestPurelib.Geometry.Rational.TurningArcs
