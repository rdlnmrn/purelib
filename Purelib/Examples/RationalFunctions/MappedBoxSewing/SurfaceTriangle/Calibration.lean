module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Algebra.Quadratic.Pair.Parameter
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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Calibration

open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Geometry.Rational.Plane.Turn

/-- The same original face frame is the actual cached Jacobian at the retained triangle's contraction base. -/
private theorem frame_original : (frames.get 1).map.matrix = Matrix.RationalFunctions.eval
    (Point.environment (⟨0, 0⟩ : Point Rational)) slopeExpressions.jacobian :=
  frame_matrix 1

/-- Its genuine positive diagonal is read from the original Jacobian identity, without replacing the matrix cache. -/
private theorem diagonal_original : (frames.get 1).map.matrix = (⟨1, 0, 0, 2⟩ : Matrix Rational) :=
  (frame_matrix 1).trans base_matrix_value

/-- The six original raw comparisons have the full base-reference turn from actual frame/ray geometry. -/
public theorem reference_turn :
    Lifted.sum common.positive (fun index => ((compared.get index).get 3).traversal.turn)
      JacobianTriangle.word = Lifted.fullTurn common.positive :=
  JacobianTriangle.base_reference_turn common 1 slopeExpressions (⟨0, 0⟩ : Canonical)
    sides corners whole compared (frames.get 1) frame_original (slope_defined ⟨0, 0⟩)

/-- The actual base word reads the independent reference path with its original two-face incidence. -/
private theorem reference_euler_path :
    Lifted.sum common.positive (fun index => ((compared.get index).get 3).traversal.turn)
      JacobianTriangle.word = eulerPath.original.turn :=
  reference_turn.trans euler_turn.symm

/-- Actual six-item connector sewing identifies the same physical Jacobian word with the independent reference scan. -/
private theorem physical_reference_path :
    Lifted.sum common.positive (fun index => ((compared.get index).get 1).traversal.turn)
      JacobianTriangle.word = eulerPath.original.turn :=
  boundary_turns.1.trans reference_euler_path

/-- The original independent Euler count reads the same actual six-item physical turn after genuine filled geometry. -/
public theorem physical_euler_turn :
    Lifted.sum common.positive (fun index => ((compared.get index).get 1).traversal.turn)
      JacobianTriangle.word = Lifted.integerTurns common.positive Quadrilateral.disk.eulerCharacteristic :=
  physical_reference_path.trans (euler_turn.trans
    (congrArg (Lifted.integerTurns common.positive) Quadrilateral.euler.symm))

end Jacobian.Boundary.SurfaceReference.Triangle.Calibration

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
