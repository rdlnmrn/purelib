module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStrips
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationFilling

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersSeams

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.Data.Rat.Interval.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic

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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation.Strips

open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)

/-- The same original east comparison view retains its complete independently scanned turn. -/
private theorem phase_comparison_turn (index : Fin count) :
    (phaseComparisons.get index).traversal.turn = (BoundaryWord.forward.comparison (entry index)).traversal.turn := by
  dsimp only [phaseComparisons]
  rewrite [DependentVector.ofFn_get, Path.Winding.Comparison.cast_turn]
  rfl

/-- The saved east right-boundary fold retains the same complete original Arc displacement. -/
public theorem east_fold_turn : stripFold 1 1 = phaseTurn := by
  have each := Lifted.sum_congr common.positive (List.ofFn id)
    (fun index => stripTurn 1 index 1)
    (fun index => (BoundaryWord.forward.comparison (entry index)).traversal.turn)
    (fun index _ => (east_readings index 1 (.inl rfl)).2.1.trans (phase_comparison_turn index))
  have mapRow := OfFn.Basic.map_ofFn (function := fun index : Fin count => index)
    (transform := fun index => (BoundaryWord.forward.comparison (entry index)).traversal.turn)
  have reindexed := OfFn.Basic.ofFn_cast BoundaryWord.forwardOriginal.count.property
    (fun index => (BoundaryWord.forward.comparison index).traversal.turn)
  have first := (Lifted.sum_map common.positive id
    (fun index : Fin count => (BoundaryWord.forward.comparison (entry index)).traversal.turn)
      (List.ofFn id)).symm.trans (congrArg (Lifted.sum common.positive id) mapRow)
  have last := Lifted.sum_map common.positive id
    (fun index => (BoundaryWord.forward.comparison index).traversal.turn) BoundaryWord.forward.positions
  have lastMap := OfFn.Basic.map_ofFn (function := fun index : Fin _ => index)
    (transform := fun index => (BoundaryWord.forward.comparison index).traversal.turn)
  rewrite [BoundaryWord.forward.positions_eq] at last
  have original := (congrArg (Lifted.sum common.positive id) lastMap).symm.trans last
  have compared := BoundaryWord.forward.comparison_sum
  rewrite [BoundaryWord.forward.positions_eq] at compared
  exact each.trans (first.trans ((congrArg (Lifted.sum common.positive id) reindexed).trans
    (original.trans (compared.trans (BoundaryWord.forward.chain_turn.symm.trans phase_turns.1)))))

/-- The saved west right-boundary fold retains the same shifted original Arc displacement and cut conventions. -/
private theorem west_fold_turn : stripFold 0 1 = phaseTurn := by
  have each := Lifted.sum_congr common.positive (List.ofFn id)
    (fun index => stripTurn 0 index 1)
    (fun index => (Corners.Seams.forward.comparison (entry index)).traversal.turn)
    (fun index _ => (west_readings index).2.1)
  have mapRow := OfFn.Basic.map_ofFn (function := fun index : Fin count => index)
    (transform := fun index => (Corners.Seams.forward.comparison (entry index)).traversal.turn)
  have reindexed := OfFn.Basic.ofFn_cast BoundaryWord.forwardOriginal.count.property
    (fun index => (Corners.Seams.forward.comparison index).traversal.turn)
  have first := (Lifted.sum_map common.positive id
    (fun index : Fin count => (Corners.Seams.forward.comparison (entry index)).traversal.turn)
      (List.ofFn id)).symm.trans (congrArg (Lifted.sum common.positive id) mapRow)
  have last := Lifted.sum_map common.positive id
    (fun index => (Corners.Seams.forward.comparison index).traversal.turn) Corners.Seams.forward.positions
  have lastMap := OfFn.Basic.map_ofFn (function := fun index : Fin _ => index)
    (transform := fun index => (Corners.Seams.forward.comparison index).traversal.turn)
  rewrite [Corners.Seams.forward.positions_eq] at last
  have original := (congrArg (Lifted.sum common.positive id) lastMap).symm.trans last
  have compared := Corners.Seams.forward.comparison_sum
  rewrite [Corners.Seams.forward.positions_eq] at compared
  exact each.trans (first.trans ((congrArg (Lifted.sum common.positive id) reindexed).trans
    (original.trans (compared.trans (Corners.Seams.forward.chain_turn.symm.trans phase_turns.2)))))

end Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation.Strips

namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation

open Purelib.Geometry.Rational.Plane.Turn

/-- The original native eight-scan displacement retains the full oriented strip/raw correction.

The two shifted strip right folds are identified through their actual
original Arc scanners. Their isolated crossing counts can differ by the
included-cut carry; the raw west and east reference folds stay distinct.
-/
public theorem original_eight_residual : Lifted.sum common.positive originalTurn Connectors.word =
    Lifted.compose (nativeFold 3) (Lifted.compose (stripFold 0 3).inverse (stripFold 1 3)) := by
  have actual := native_filled_residual
  rewrite [Strips.west_fold_turn, Strips.east_fold_turn, Lifted.inverse_compose, Lifted.compose_zero] at actual
  exact original_eight.symm.trans actual

end Jacobian.Boundary.SurfaceReference.NativeFrame.Interpolation


end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
