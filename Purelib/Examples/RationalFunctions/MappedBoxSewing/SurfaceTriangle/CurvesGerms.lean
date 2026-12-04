module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.VertexMetric

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners
public import Purelib.RationalFunctions.Curve.Differential

import Purelib.Geometry.Plane.Point.RationalMap.Contraction
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Plane.Metric.Pullback
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Gaussian.Cast
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Geometry.Plane.Metric.Field.Constant
public import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Multivariate.Composition.Guarded
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Affine
public import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
public import Purelib.Geometry.Triangles.Metric
import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Geometry.Triangles.Metric.Sector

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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.Germs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Point.Vector (scale scale_one transform displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Metric.Field
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Topology.Surface.Triangulation
open Jacobian.Boundary.PhysicalSources.Relative

/-- The actual lower-face corner keeps its original nominal occurrence. -/
@[expose] public def occurrence : Corner Quadrilateral.disk := ⟨1, 0⟩

/-- Adopt the already-retained source corner at its actual pointwise metric. -/
@[expose] public def source := Sector.ofCorner Coframe.Triangle.VertexMetric.corners.2.2

/-- The source view retains the same nominal face and corner indices at its original native point. -/
public theorem source_owner : occurrence.face = 1 ∧ occurrence.position = 0 ∧
    source.1 = (reference.inputs occurrence.face).points occurrence.position := ⟨rfl, rfl, rfl⟩

/-- The actual chart differential remains indexed by the same retained source vertex and admission. -/
public abbrev ChartData := RationalMap.Differential slopeExpressions (Corners.vertex 3)
  (unitMapAdmitted 3 1 (by decide) (by decide))

/-- The image datum retains the original target metric at the same original chart image. -/
public abbrev ImageData (actual : ChartData) := Field.Differential flatMetric actual.image
  (Field.constant_admitted _ Gram.euclidean_positive _)

/-- Retain only the missing original chart and image-metric caches together at the actual source vertex. -/
@[expose] public def data : (actual : ChartData) × ImageData actual :=
  let actual := unitMapData 3 1 (by decide) (by decide)
  ⟨actual, Field.Differential.ofPoint flatPartials actual.image
    (Field.constant_admitted _ Gram.euclidean_positive _)⟩

/-- The complete tuple agrees with the original chart and target-data factories at this same vertex. -/
private theorem data_original : HEq data
    (⟨unitMapData 3 1 (by decide) (by decide),
      unitTargetData 3 1 (by decide) (by decide)⟩ :
        (actual : ChartData) × ImageData actual) := by rfl

/-- The existing pointwise source corner and nominal occurrence have the same actual retained native base. -/
public theorem source_base : source.1 = Corners.vertex 3 := by
  change (reference.inputs 1).points 0 = Corners.vertex 3
  have native := congrArg (fun data => data.points (0 : Fin 3)) (reference.inputs_eq 1)
  rewrite [native, FaceData.ofPlanar_points]
  dsimp only [Corners.vertex]
  rewrite [source_point]
  decide

/-- The source base is the genuine chart origin, while the same outer map sends it to its actual distinct image. -/
public theorem bases_original : Corners.vertex 3 = (⟨0, 0⟩ : Point Rational) ∧
    data.1.image = (⟨1, 0⟩ : Point Rational) := by
  have native : Corners.vertex 3 = (⟨0, 0⟩ : Point Rational) := by
    dsimp only [Corners.vertex]
    rewrite [source_point]
    decide
  refine ⟨native, ?_⟩
  rewrite [data.1.image_eq, native]
  decide

/-- The original endpoint pointer views read the same retained source point arrays. -/
public theorem endpoints : Jacobian.starts.get 0 = (⟨0, 0⟩ : Canonical) ∧
    Jacobian.finishes.get 1 = (⟨1, 1⟩ : Canonical) := by
  constructor
  · dsimp only [Jacobian.starts]
    rewrite [vectorOfFn_apply]
    decide
  · dsimp only [Jacobian.finishes]
    rewrite [vectorOfFn_apply]
    decide

/-- The original first side and the retained diagonal terminate at that same native vertex. -/
private theorem germ_points : (Perimeter.maps.get 0).eval (⟨0, 0⟩ : Point Rational) = Corners.vertex 3 ∧
    (Perimeter.maps.get 2).eval (⟨1, 0⟩ : Point Rational) = Corners.vertex 3 := by
  constructor
  · change (parameterMaps.get 0).eval (⟨0, 0⟩ : Point Rational) = Corners.vertex 3
    rewrite [parameter_value, bases_original.1]
    decide
  · change Perimeter.diagonalMap.eval (⟨1, 0⟩ : Point Rational) = Corners.vertex 3
    dsimp only [Perimeter.diagonalMap]
    rewrite [point_two, point_zero, endpoints.1, endpoints.2]
    have reading := RationalMap.Contraction.eval (⟨1, 1⟩ : Canonical) (⟨0, 0⟩ : Canonical)
      (⟨0, 0⟩ : Canonical) (⟨1, 0⟩ : Canonical)
    change (RationalMap.Contraction.map (⟨1, 1⟩ : Canonical) (⟨0, 0⟩ : Canonical)
      (⟨0, 0⟩ : Canonical)).eval (⟨1, 0⟩ : Point Rational) = Corners.vertex 3
    have finish : RationalMap.Contraction.point (⟨1, 1⟩ : Canonical) (⟨0, 0⟩ : Canonical)
        (⟨0, 0⟩ : Canonical) (⟨1, 0⟩ : Canonical) = 0 := by
      rewrite [RationalMap.Contraction.point_same]
      apply Canonical.ext <;> dsimp only [Affine.line] <;> decide
    exact reading.trans ((congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) finish).trans
      bases_original.1.symm)

/-- Genuine original first tables identify the same diagonal source velocity with its original signed displacement. -/
public theorem diagonal_first (coordinate : Fin 2) :
    ((Perimeter.diagonalSourceFirst.get 0).get coordinate).Identity (RationalFunction.constant (-1)) := by
  dsimp only [Perimeter.diagonalSourceFirst, Perimeter.diagonalMap]
  rewrite [point_two, point_zero, endpoints.1, endpoints.2, FirstDerivatives.ofMap_equations]
  rewrite [RationalMap.Contraction.map_coordinate]
  rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) coordinate with rfl | rfl <;> decide

/-- The retained original diagonal quotient Differential reads those same formal first tables. -/
private theorem diagonal_tangent :
    (⟨(Perimeter.diagonalSourceDifferential.tangent 1).re,
      (Perimeter.diagonalSourceDifferential.tangent 1).im⟩ : Point Rational) = ⟨-1, -1⟩ := by
  have actual := Perimeter.diagonalSource.tangent_of_partials Perimeter.diagonalSourceDifferential
    Perimeter.diagonalSourceFirst (Perimeter.source_first_equations 2) 1 (Perimeter.source_defined 2 1)
  have domain (coordinate : Fin 2) :
      ((Perimeter.diagonalSourceFirst.get 0).get coordinate).Defined
        (Point.environment (⟨1, 0⟩ : Point Rational)) := by
    change ((Perimeter.sourceFirsts.get 2).get 0 |>.get coordinate).Defined _
    rewrite [Perimeter.source_first_equations 2 0 coordinate]
    exact RationalFunction.defined_derivative 0 _ _
      ((Perimeter.maps.get 2).coordinate_defined _ (Perimeter.source_defined 2 1) coordinate)
  apply Point.ext
  · exact (congrArg Canonical.re actual).trans
      (((diagonal_first 0).eval _ (domain 0) (RationalFunction.defined_constant _ _)).trans
        (RationalFunction.eval_constant _ _))
  · exact (congrArg Canonical.im actual).trans
      (((diagonal_first 1).eval _ (domain 1) (RationalFunction.defined_constant _ _)).trans
        (RationalFunction.eval_constant _ _))

/-- The source corner's actual two rays read the retained outgoing and signed incoming source jets. -/
public theorem source_rays :
    source.corner.left = scale 1
      (⟨((Perimeter.sourceDifferentials.get 0).tangent 0).re,
        ((Perimeter.sourceDifferentials.get 0).tangent 0).im⟩ : Point Rational) ∧
    source.corner.right = scale (-1)
      (⟨((Perimeter.sourceDifferentials.get 2).tangent 1).re,
        ((Perimeter.sourceDifferentials.get 2).tangent 1).im⟩ : Point Rational) := by
  have first := source_tangent 0 0
  change (⟨((Perimeter.sourceDifferentials.get 0).tangent 0).re,
    ((Perimeter.sourceDifferentials.get 0).tangent 0).im⟩ : Point Rational) = sourceVelocities.get 0 at first
  constructor
  · rewrite [scale_one, first]
    change Coframe.Triangle.VertexMetric.corners.2.2.left = sourceVelocities.get 0
    have retained := (Triangles.Metric.Corner.reform_fields (Corners.data.get 3).form
      Coframe.Triangle.original.triangle.first).1
    apply retained.trans
    rewrite [Coframe.Triangle.original.triangle.first.left_eq, reference.inputs_eq,
      FaceData.ofPlanar_points,
      FaceData.ofPlanar_points]
    decide
  · change source.corner.right = scale (-1)
      (⟨(Perimeter.diagonalSourceDifferential.tangent 1).re,
        (Perimeter.diagonalSourceDifferential.tangent 1).im⟩ : Point Rational)
    rewrite [diagonal_tangent]
    change Coframe.Triangle.VertexMetric.corners.2.2.right = _
    have retained := (Triangles.Metric.Corner.reform_fields (Corners.data.get 3).form
      Coframe.Triangle.original.triangle.first).2.1
    apply retained.trans
    rewrite [Coframe.Triangle.original.triangle.first.right_eq, reference.inputs_eq,
      FaceData.ofPlanar_points,
      FaceData.ofPlanar_points]
    decide

/-- The original outgoing nonlinear image jet is the first actual target germ ray. -/
@[expose] public def left : Point Rational :=
  ⟨((Perimeter.differentials.get 0).tangent 0).re, ((Perimeter.differentials.get 0).tangent 0).im⟩

/-- The negative terminal diagonal jet is the second actual target germ ray. -/
@[expose] public def right : Point Rational := scale (-1)
  ⟨((Perimeter.differentials.get 2).tangent 1).re, ((Perimeter.differentials.get 2).tangent 1).im⟩

/-- The original signed first-jet chains derive both actual image rays, including the source-origin endpoint. -/
private theorem rays_image : left = transform data.1.jacobian source.corner.left ∧
    right = transform data.1.jacobian source.corner.right := by
  constructor
  · exact (Horizontal.ray_of_realization (Perimeter.positions.get 0).2 (Perimeter.sources.get 0)
      (Perimeter.curves.get 0) (Perimeter.sourceDifferentials.get 0) (Perimeter.differentials.get 0)
      slopeExpressions data.1 (Perimeter.sourceFirsts.get 0) (Perimeter.source_first_equations 0)
      (Perimeter.firsts.get 0) (Perimeter.first_equations 0) 0 (Perimeter.source_defined 0 0)
      germ_points.1 source.corner.left left 1 1 1 source_rays.1
      (scale_one _).symm (by decide)).trans (scale_one _)
  · exact (Horizontal.ray_of_realization (Perimeter.positions.get 2).2 (Perimeter.sources.get 2)
      (Perimeter.curves.get 2) (Perimeter.sourceDifferentials.get 2) (Perimeter.differentials.get 2)
      slopeExpressions data.1 (Perimeter.sourceFirsts.get 2) (Perimeter.source_first_equations 2)
      (Perimeter.firsts.get 2) (Perimeter.first_equations 2) 1 (Perimeter.source_defined 2 1)
      germ_points.2 source.corner.right right (-1) (-1) 1 source_rays.2 rfl (by decide)).trans (scale_one _)

/-- The same actual chart determinant has its original positive local-density reading at this vertex. -/
private theorem factor_positive : 0 < data.1.factor := by
  rewrite [data.1.factor_original]
  exact localFactor.density_positive (Corners.vertex 3)
    (unitSourceAdmitted 3 1 (by decide) (by decide)) (source_domain 3 1 (by decide) (by decide))

/-- The original true Jacobian and positive source corner orient both target jets. -/
public theorem oriented : 0 < positionDeterminant left right := by
  rewrite [rays_image.1, rays_image.2, Point.Vector.transform_determinant, ← data.1.factor_eq]
  have original := source.corner.oriented
  rewrite [source.corner.turn_eq] at original
  change 0 < positionDeterminant source.corner.left source.corner.right at original
  exact Fraction.Order.Arithmetic.mul_pos_direct factor_positive original

/-- Construct only the missing target germ corner at its actual physical base and tangent endpoints. -/
@[expose]
public def target := Sector.ofCorner (Triangles.Metric.Corner.ofRays data.2.form data.1.image left right oriented)

/-- The complete target factory uses only the retained image point and those same two actual target jets. -/
public theorem target_factory : target =
    Sector.ofCorner (Triangles.Metric.Corner.ofRays data.2.form data.1.image left right oriented) := by rfl

/-- Genuine original metric caches derive the chart isometry, with the same retained determinant factor. -/
private def change : Gram.Isometry (Corners.data.get 3).form data.2.form data.1.invertible :=
  Gram.Isometry.ofPullback data.1.factor data.1.factor_eq factor_positive
    (data.2.form.pullback data.1.jacobian) rfl
    (congrArg Gram.matrix (physicalPullback.source_cache data.1 data.2 (Corners.data.get 3)))

/-- The newly retained target corner has its actual image base and the same two source-jet parents. -/
public theorem target_original :
    target.1 = data.1.image ∧ target.corner.left = left ∧ target.corner.right = right :=
  ⟨rfl, (Triangles.Metric.Corner.ofRays_fields data.2.form data.1.image left right oriented).1,
    (Triangles.Metric.Corner.ofRays_fields data.2.form data.1.image left right oriented).2.1⟩

/-- The sector correspondence consumes the same actual two ray images and original pointwise metric isometry. -/
private def compared : Sector.Isometry source target :=
  Sector.Isometry.ofRays data.1.invertible change 1 1 (by decide) (by decide)
    (target_original.2.1.trans (rays_image.1.trans (scale_one _).symm))
    (target_original.2.2.trans (rays_image.2.trans (scale_one _).symm))

/-- The complete comparison factory retains both original views, the same chart cache and unit relative factors. -/
private theorem compared_factory : compared =
    Sector.Isometry.ofRays data.1.invertible change 1 1 (by decide) (by decide)
      (target_original.2.1.trans (rays_image.1.trans (scale_one _).symm))
      (target_original.2.2.trans (rays_image.2.trans (scale_one _).symm)) := by rfl

/-- The actual corner lift is transported by the original chart's genuine retained determinant parameter. -/
private theorem lifted : target.lifted data.2.positive =
    Lifted.transport change.parameterMap change.positive data.2.positive.2
      (source.lifted (Corners.data.get 3).positive) :=
  compared.lifted (Corners.data.get 3).positive data.2.positive

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.Germs

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
