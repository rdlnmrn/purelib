module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundaryWord

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Calibration

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Triangles.Metric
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

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (translationPoint)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

attribute [local irreducible] reference baseMatrix sides corners whole compared

/-- The retained contraction-base Jacobian has its independently computed positive determinant. -/
private theorem image_matrix_positive : 0 < baseMatrix.determinant := by
  rewrite [base_matrix_value]
  decide

/-- The local image reference is indexed by the actual three affine Jacobian images of the original face points. -/
private def ImageTriangle : Type := Dissection Gram.euclidean
  (translationPoint 0 0 (transform baseMatrix ((reference.inputs 1).points 0)))
  (translationPoint 0 0 (transform baseMatrix ((reference.inputs 1).points 1)))
  (translationPoint 0 0 (transform baseMatrix ((reference.inputs 1).points 2)))

/-- Construct only the missing local image corners, keeping the original face and its source metric intact. -/
private def imageTriangle : ImageTriangle :=
  Dissection.affineImage (reference.realization.face 1).triangle Gram.euclidean Gram.euclidean_positive
    baseMatrix ⟨0, 0⟩ image_matrix_positive none

/-- The local image cache retains the original face dissection and the exact absent-cache branch. -/
private theorem imageTriangle_original : imageTriangle =
    Dissection.affineImage (reference.realization.face 1).triangle Gram.euclidean Gram.euclidean_positive
      baseMatrix ⟨0, 0⟩ image_matrix_positive none := by rfl

/-- A saved local image dissection is adopted whole by the shared constructor. -/
private theorem imageTriangle_adopted :
    Dissection.affineImage (reference.realization.face 1).triangle Gram.euclidean Gram.euclidean_positive
      baseMatrix ⟨0, 0⟩ image_matrix_positive (some imageTriangle) = imageTriangle :=
  Dissection.affineImage_some _ _ _ _ _ _ _

/-- The original six base scans have one full lift from the actual local affine-image triangle.

The image uses its own Euclidean Gram and the already retained identity
frame. Its corners are the actual Jacobian images of the original rays;
no global metric realization or prescribed turn is assumed.
-/
private theorem image_reference_turn :
    Lifted.sum common.positive (fun index => ((compared.get index).get 3).traversal.turn)
      JacobianTriangle.word = Lifted.fullTurn common.positive := by
  have factorPositive : 0 < Coframe.Triangle.Calibration.referenceMap.factor := by
    rewrite [Coframe.Triangle.Calibration.referenceMap_original]
    decide
  exact JacobianTriangle.base_reference_turn_of_affineImage common.positive 1 slopeExpressions
    (⟨0, 0⟩ : Canonical) sides corners whole compared baseMatrix image_matrix_positive
    (base_matrix_value.trans
      ((Jacobian.jacobian_value ⟨0, 0⟩).trans (by apply Matrix2.ext <;> decide)).symm)
    (slope_defined ⟨0, 0⟩) ⟨0, 0⟩ Gram.euclidean_positive imageTriangle
    Coframe.Triangle.Calibration.referenceFrame factorPositive Coframe.Triangle.Calibration.reference_matrix

/-- The genuine filled side/corner contractions carry that local reference lift to the same original physical scans. -/
public theorem image_physical_turn :
    Lifted.sum common.positive (fun index => ((compared.get index).get 1).traversal.turn)
      JacobianTriangle.word = Lifted.fullTurn common.positive :=
  boundary_turns.1.trans image_reference_turn

/-- The original closed physical endpoint path reads one crossing from the newly derived local image calibration. -/
public theorem image_crossings_one :
    (JacobianTriangle.word.map
      (fun index => ((compared.get index).get 1).traversal.crossings)).foldl Int.add 0 = 1 := by
  have actual := Comparison.sum_initial_compose_turn
    (fun index : Fin 6 => (compared.get index).get 1) common.positive JacobianTriangle.word
    Curves.Perimeter.Word.closed_path
  have integer := Lifted.compose_left_cancel _ _ _ actual
  exact (congrArg Lifted.winding (image_physical_turn.symm.trans integer)).symm

/-- Both original endpoint phases telescope before the same six physical scans acquire raw index four. -/
private theorem image_raw_four :
    (JacobianTriangle.word.map (fun index => ((whole.get index).edges 1).doubledWinding)).foldl Int.add 0 = 4 := by
  have actual := Comparison.closed_sum_raw (fun index : Fin 6 => (compared.get index).get 1)
    JacobianTriangle.word Curves.Perimeter.Word.closed_path
  exact actual.trans ((congrArg (fun count : Int => 4 * count) image_crossings_one).trans (by decide))

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
