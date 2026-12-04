module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Dense.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Algebra.Quadratic (Pair)

/-- The actual original whole comparison supplies zero exclusion at the same original unit-edge parameter. -/
private theorem angular_nonzero (index : Fin 6) (side : Fin 4) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) : Path.value ((whole index).edges side) 1 time ≠ 0 := by
  have actual := ((whole index).comparisons.get side).eval_ne_zero
    ⟨((whole index).unit side).1.trans_le lower, upper.trans_eq ((whole index).unit side).2.symm⟩
  intro zero
  rcases actual with real | imaginary
  · exact real (congrArg Pair.re zero)
  · exact imaginary (congrArg Pair.im zero)

/-- Both original image coordinate values are read at their same actual parameter point. -/
@[expose] public def angularPoint (index : Fin 6) (point : Point Rational) : Pair Rational 1 :=
  ⟨(coordinates index 0).eval (Point.environment point), (coordinates index 1).eval (Point.environment point)⟩

/-- Both actual image-coordinate partials read the retained first-jet direction at that same parameter point. -/
@[expose] public def angularPartial (index : Fin 6) (direction : Fin 2) (point : Point Rational) : Pair Rational 1 :=
  ⟨((coordinates index 0).derivative direction).eval (Point.environment point),
    ((coordinates index 1).derivative direction).eval (Point.environment point)⟩

/-- All twenty-four original whole edges have their genuine signed sparse-jet angular coefficients.

Every edge, derivative and comparison remains the original box occurrence.
The top keeps its negative speed and reflected point. The fourth raw edge
remains forward; its separate reversed-boundary source is not relabelled.
-/
public theorem angular_edges (index : Fin 6) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Path.turning ((whole index).edges 0) ((whole index).edges 0).derivatives 1 time =
      Differential.eta (angularPoint index ⟨time, 0⟩) (angularPartial index 0 ⟨time, 0⟩) ∧
    Path.turning ((whole index).edges 1) ((whole index).edges 1).derivatives 1 time =
      Differential.eta (angularPoint index ⟨1, time⟩) (angularPartial index 1 ⟨1, time⟩) ∧
    Path.turning ((whole index).edges 2) ((whole index).edges 2).derivatives 1 time =
      -Differential.eta (angularPoint index ⟨1 - time, 1⟩) (angularPartial index 0 ⟨1 - time, 1⟩) ∧
    Path.turning ((whole index).edges 3) ((whole index).edges 3).derivatives 1 time =
      Differential.eta (angularPoint index ⟨0, time⟩) (angularPartial index 1 ⟨0, time⟩) := by
  constructor
  · have actual := Grid.segment_horizontal_turning (coordinates index 0) (coordinates index 1)
      0 1 0 ((whole index).edges 0) ((whole index).original 0) _ rfl 1 (by decide) time
      (angular_nonzero index 0 time lower upper)
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at actual
    exact actual.trans (by dsimp only [angularPoint, angularPartial]; ring1)
  constructor
  · have actual := Grid.segment_vertical_turning (coordinates index 0) (coordinates index 1)
      0 1 1 ((whole index).edges 1) ((whole index).original 1) _ rfl 1 (by decide) time
      (angular_nonzero index 1 time lower upper)
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at actual
    exact actual.trans (by dsimp only [angularPoint, angularPartial]; ring1)
  constructor
  · have actual := Grid.segment_horizontal_turning (coordinates index 0) (coordinates index 1)
      1 0 1 ((whole index).edges 2) ((whole index).original 2) _ rfl 1 (by decide) time
      (angular_nonzero index 2 time lower upper)
    rewrite [show (1 : Rational) + (0 - 1) * time = 1 - time by ring1] at actual
    exact actual.trans (by dsimp only [angularPoint, angularPartial]; ring1)
  · have actual := Grid.segment_vertical_turning (coordinates index 0) (coordinates index 1)
      0 1 0 ((whole index).edges 3) ((whole index).original 3) _ rfl 1 (by decide) time
      (angular_nonzero index 3 time lower upper)
    rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1] at actual
    exact actual.trans (by dsimp only [angularPoint, angularPartial]; ring1)

end Coframe.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
