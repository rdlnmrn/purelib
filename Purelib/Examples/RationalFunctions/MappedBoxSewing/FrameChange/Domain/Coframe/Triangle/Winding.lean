module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Calibration

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Surfaces.Triangulation.Face.Coframe
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Data.Rat.Interval.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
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

namespace Coframe.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Chain

/-- The six original physical comparisons form an exact closed sample-direction path in their original order. -/
private theorem physical_sample_path :
    PathBoundary.PathEndpoints
      (fun index : Fin 6 => ((whole index).comparisons.get 1).traversal.initial.direction)
      (fun index : Fin 6 => ((whole index).comparisons.get 1).traversal.terminal.direction)
      JacobianTriangle.word
      ((whole 0).comparisons.get 1).traversal.initial.direction
      ((whole 0).comparisons.get 1).traversal.initial.direction :=
  (original.coframe_readings (⟨0, 0⟩ : Canonical) pointMaps (fun selected => pointMaps_original selected)
    Coframe.retained.2 matrices rays coordinates realized
    (fun selected parameters => (matrix_value selected parameters).2.trans
      (Coframe.matrix_value ((pointMaps selected).eval
        (⟨parameters.re, parameters.im⟩ : Point Rational))).2.symm)
    rays_original horizontal vertical floor (fun index => (entries.get index).1.val)
    North.Mesh.proper (fun index => (entries.get index).1.property)
    (fun index => (entries.get index).2) whole (fun _ => rfl)
    Calibration.euclideanTriangle Calibration.referenceFrame (by decide) Calibration.reference_matrix).1

/-- The same six independently scanned physical comparisons have signed crossing fold one.

Their actual initial lift cancels only after the original endpoint path
has telescoped. The complete lifted boundary theorem supplies the count;
no scan, normalization sample or proposed crossing count is introduced.
-/
private theorem terminal_crossings :
    (JacobianTriangle.word.map
      (fun index => ((whole index).comparisons.get 1).traversal.crossings)).foldl Int.add 0 = 1 :=
  (original.coframe_readings (⟨0, 0⟩ : Canonical) pointMaps (fun selected => pointMaps_original selected)
    Coframe.retained.2 matrices rays coordinates realized
    (fun selected parameters => (matrix_value selected parameters).2.trans
      (Coframe.matrix_value ((pointMaps selected).eval
        (⟨parameters.re, parameters.im⟩ : Point Rational))).2.symm)
    rays_original horizontal vertical floor (fun index => (entries.get index).1.val)
    North.Mesh.proper (fun index => (entries.get index).1.property)
    (fun index => (entries.get index).2) whole (fun _ => rfl)
    Calibration.euclideanTriangle Calibration.referenceFrame (by decide) Calibration.reference_matrix).2.1

/-- The original six polynomial doubled-winding indices sum to four with their true endpoint cut convention.

Each original raw index is its terminal minus initial quarter phase plus
four times its independently scanned crossing count. Actual endpoint
sample incidence telescopes those phases, retaining the repository's
factor-four normalization rather than replacing it by a projected turn.
-/
private theorem terminal_doubledWinding :
    (JacobianTriangle.word.map (fun index => ((whole index).edges 1).doubledWinding)).foldl Int.add 0 = 4 :=
  (original.coframe_readings (⟨0, 0⟩ : Canonical) pointMaps (fun selected => pointMaps_original selected)
    Coframe.retained.2 matrices rays coordinates realized
    (fun selected parameters => (matrix_value selected parameters).2.trans
      (Coframe.matrix_value ((pointMaps selected).eval
        (⟨parameters.re, parameters.im⟩ : Point Rational))).2.symm)
    rays_original horizontal vertical floor (fun index => (entries.get index).1.val)
    North.Mesh.proper (fun index => (entries.get index).1.property)
    (fun index => (entries.get index).2) whole (fun _ => rfl)
    Calibration.euclideanTriangle Calibration.referenceFrame (by decide) Calibration.reference_matrix).2.2

end Coframe.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
