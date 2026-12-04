module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Calibration

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Data.Rat.Interval.Basic
import Purelib.Topology.Chain.PathBoundary
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Basic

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

namespace Coframe.Triangle.Raw.Readings

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Chain
open Purelib.Algebra.Quadratic (Pair)

/-- Original neighboring coframe fields meet on the actual forward raw edge endpoints. -/
private theorem endpoint_values (index : Fin 6) :
    Path.value ((whole (JacobianTriangle.successor index)).edges 3) (1 : Rational) 0 =
      Path.value ((whole index).edges 3) (1 : Rational) 1 := by
  have first := (whole (JacobianTriangle.successor index)).value 3 0
  have last := (whole index).value 3 1
  rewrite [Calibration.raw_parameter] at first last
  have actual := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (field_reflected index 0)
  exact first.trans (actual.trans last.symm)

/-- Actual comparison intervals transport the same endpoint values without a new sample or scan. -/
private theorem sample_values (index : Fin 6) :
    Path.value ((whole (JacobianTriangle.successor index)).edges 3) (1 : Rational)
        ((whole (JacobianTriangle.successor index)).comparisons.get 3).interval.lower =
      Path.value ((whole index).edges 3) (1 : Rational) ((whole index).comparisons.get 3).interval.upper := by
  rewrite [(comparison_interval (JacobianTriangle.successor index) 3).1, (comparison_interval index 3).2]
  exact endpoint_values index

/-- The complete original raw samples have their true successive endpoint directions. -/
private theorem sample_directions (index : Fin 6) :
    ((whole (JacobianTriangle.successor index)).comparisons.get 3).traversal.initial.direction =
      ((whole index).comparisons.get 3).traversal.terminal.direction :=
  Path.Sample.direction_eq_of_positive_scale ((whole index).comparisons.get 3).traversal.terminal
    ((whole (JacobianTriangle.successor index)).comparisons.get 3).traversal.initial
    1 (by decide) ((sample_values index).trans (Pair.scale_one _).symm)

/-- The same six original forward raw comparisons form their actual closed direction path in the original order. -/
private theorem sample_path :
    PathBoundary.PathEndpoints
      (fun index : Fin 6 => ((whole index).comparisons.get 3).traversal.initial.direction)
      (fun index : Fin 6 => ((whole index).comparisons.get 3).traversal.terminal.direction)
      JacobianTriangle.word
      ((whole 0).comparisons.get 3).traversal.initial.direction
      ((whole 0).comparisons.get 3).traversal.initial.direction := by
  have adjacent (index : Fin 5) :
      ((whole index.castSucc).comparisons.get 3).traversal.terminal.direction =
        ((whole index.succ).comparisons.get 3).traversal.initial.direction := by
    have next : JacobianTriangle.successor index.castSucc = index.succ :=
      (by decide : ∀ index : Fin 5, JacobianTriangle.successor index.castSucc = index.succ) index
    exact (sample_directions index.castSucc).symm.trans
      (congrArg (fun entry => ((whole entry).comparisons.get 3).traversal.initial.direction) next)
  have path := PathBoundary.pathEndpoints_ofFn
    (fun index : Fin 6 => ((whole index).comparisons.get 3).traversal.initial.direction)
    (fun index : Fin 6 => ((whole index).comparisons.get 3).traversal.terminal.direction)
    (fun index : Fin 6 => index) adjacent
  have close : ((whole (Fin.last 5)).comparisons.get 3).traversal.terminal.direction =
      ((whole 0).comparisons.get 3).traversal.initial.direction := (sample_directions 5).symm
  exact path.castFinish close

/-- The original independent raw scans have crossing fold one after actual endpoint telescoping.

The separately calibrated reference turn determines the count only after
the complete original sample path is established. This is not an integral
or a source equivalence.
-/
public theorem crossings :
    (JacobianTriangle.word.map
      (fun index => ((whole index).comparisons.get 3).traversal.crossings)).foldl Int.add 0 = 1 := by
  have telescoped := Path.Winding.Comparison.sum_initial_compose_turn
    (fun index : Fin 6 => (whole index).comparisons.get 3)
    (by decide : (0 : Rational) < 1) JacobianTriangle.word sample_path
  have turns := Lifted.compose_left_cancel _ _ _ telescoped
  exact congrArg Lifted.winding (turns.symm.trans Calibration.raw_turn)

/-- The same original polynomial raw indices sum to four with both endpoint cut terms retained before telescoping. -/
private theorem doubledWinding :
    (JacobianTriangle.word.map (fun index => ((whole index).edges 3).doubledWinding)).foldl Int.add 0 = 4 := by
  have actual := Path.Winding.Comparison.closed_sum_raw
    (fun index : Fin 6 => (whole index).comparisons.get 3) JacobianTriangle.word sample_path
  exact actual.trans (congrArg (fun count : Int => 4 * count) crossings)

end Coframe.Triangle.Raw.Readings

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
