module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundaryCompletion

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesGerms

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.VertexMetric

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners
import Purelib.RationalFunctions.Curve.Differential

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Triangles.Metric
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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.Germs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.Geometry.Triangles.Metric (Sector)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The original origin-corner assignment selects the same outgoing and negative incoming side caches.

The endpoint certificate uses only the original source position curves.
Their derivative spine, nominal corner and pointwise source germ remain
unchanged. The nonlinear target keeps its distinct actual image base and
original full germ factory; no target endpoint is relabelled as native.
-/
private theorem side_germ_assignment :
    let curves := Perimeter.sources
    let derivatives := Perimeter.sourceDifferentials
    source = Sector.ofCorner Coframe.Triangle.VertexMetric.corners.2.2 ∧
      (curves.get occurrence.position).curve.denominatorAt 0 ≠ 0 ∧
      (curves.get (Corner.previousPosition occurrence.position)).curve.denominatorAt 1 ≠ 0 ∧
      (curves.get occurrence.position).curve.point 0 = ⟨source.1.x, source.1.y⟩ ∧
      (curves.get (Corner.previousPosition occurrence.position)).curve.point 1 = ⟨source.1.x, source.1.y⟩ ∧
      source.corner.left = scale 1
        (⟨((derivatives.get occurrence.position).tangent 0).re,
          ((derivatives.get occurrence.position).tangent 0).im⟩ : Point Rational) ∧
      source.corner.right = scale (-1)
        (⟨((derivatives.get (Corner.previousPosition occurrence.position)).tangent 1).re,
          ((derivatives.get (Corner.previousPosition occurrence.position)).tangent 1).im⟩ : Point Rational) ∧
      source.1 = (⟨0, 0⟩ : Point Rational) ∧ target.1 = (⟨1, 0⟩ : Point Rational) ∧
      target = Sector.ofCorner
        (Purelib.Geometry.Triangles.Metric.Corner.ofRays data.2.form data.1.image left right oriented) := by
  intro curves derivatives
  have first := Perimeter.side_endpoints.outgoing occurrence.position
  have last := Perimeter.side_endpoints.incoming occurrence.position
  have point := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) source_owner.2.2.symm
  exact ⟨rfl, first.2.1, last.2.1, first.2.2.trans point, last.2.2.trans point,
    source_rays.1, source_rays.2, source_base.trans bases_original.1,
    target_original.1.trans bases_original.2, target_factory⟩

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.Germs

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
