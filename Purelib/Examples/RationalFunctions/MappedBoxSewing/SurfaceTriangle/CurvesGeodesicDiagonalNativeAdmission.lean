module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesGeodesicDiagonalNative

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesGeodesicDiagonal

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.CurvatureSource

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.RationalFunctions.Curve.Differential

import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Plane.Point.RationalMap.Composition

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

namespace Jacobian.Boundary.SurfaceReference.Triangle.Curves.GeodesicDiagonal.Native

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Metric
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Genuine positive local density gives the same retained chart its positive orientation on the source diagonal. -/
private theorem orientation (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    {mapAdmitted : slopeExpressions.Admitted (sourcePoint time)}
    (data : RationalMap.Differential slopeExpressions (sourcePoint time) mapAdmitted)
    (sourceAdmitted : sourceMetric.Admitted (sourcePoint time)) : 0 < (1 : Rational) * data.factor := by
  rewrite [Fraction.Field.one_mul, data.factor_original]
  exact localFactor.density_positive _ sourceAdmitted (inside time lower upper)

/-- The old physical diagonal coefficient is the intrinsic coefficient of its same original native source curve.

Both original metric and connection caches, their genuine local density
witnesses and the exact signed chart jets give this equality. The supplied
source acceleration retains its original curve parent; the target uses its
same separately cached acceleration. No coefficient, programme-output,
winding or curvature balance is supplied as an assumption.
-/
private theorem coefficient
    (original : Perimeter.diagonalSourceDifferential.tangentCurve.Differential)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    {mapAdmitted : slopeExpressions.Admitted (sourcePoint time)}
    (data : RationalMap.Differential slopeExpressions (sourcePoint time) mapAdmitted)
    {targetAdmitted : flatMetric.Admitted data.image}
    (target : Curvature.Values flatConnection data.image targetAdmitted)
    {sourceAdmitted : sourceMetric.Admitted (sourcePoint time)}
    (source : Curvature.Values sourceConnection (sourcePoint time) sourceAdmitted) :
    GeodesicDiagonal.coefficient time =
      (⟨Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
        ⟨(Perimeter.diagonalSource.curve.point time).re, (Perimeter.diagonalSource.curve.point time).im⟩
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩
        ⟨(original.tangent time).re, (original.tangent time).im⟩, 0⟩ : Canonical) := by
  have first :
      (⟨(Perimeter.diagonalDifferential.tangent time).re,
        (Perimeter.diagonalDifferential.tangent time).im⟩ : Point Rational) =
      transform data.jacobian
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩ := by
    rewrite [data.jacobian_eq]
    exact velocity time
  have point :
      (⟨(Perimeter.diagonalCurve.curve.point time).re,
        (Perimeter.diagonalCurve.curve.point time).im⟩ : Point Rational) = data.image :=
    (target_position time).trans data.image_eq.symm
  have actual := Connection.Geodesic.curveCoefficient_pullback
    (pullback := physicalPullback) (mapData := data) (target := target.connection) (source := source.connection)
    (orientation := 1) (orientationSquare := by decide)
    (orientationPositive := orientation time lower upper data sourceAdmitted)
    (targetExpressions := flatConnection) (sourceExpressions := sourceConnection)
    (targetRetained := target.retained) (sourceRetained := source.retained)
    flatFactor.factorization localFactor.factorization
    (flatFactor.density_defined _ targetAdmitted)
    (localFactor.density_defined _ sourceAdmitted (inside time lower upper))
    (flatFactor.density_positive _ targetAdmitted)
    (localFactor.density_positive _ sourceAdmitted (inside time lower upper))
    Perimeter.diagonalSourceDifferential Perimeter.diagonalDifferential
    original GeodesicDiagonal.acceleration rfl rfl time (source_position time) point first
    (acceleration original time data)
  have retained : GeodesicDiagonal.coefficient time =
      (⟨Connection.Geodesic.expressionValue flatFactor.factorization flatConnection
        ⟨(Perimeter.diagonalCurve.curve.point time).re, (Perimeter.diagonalCurve.curve.point time).im⟩
        ⟨(Perimeter.diagonalDifferential.tangent time).re, (Perimeter.diagonalDifferential.tangent time).im⟩
        ⟨(Perimeter.diagonalDifferential.tangent time).re, (Perimeter.diagonalDifferential.tangent time).im⟩
        ⟨(GeodesicDiagonal.acceleration.tangent time).re,
          (GeodesicDiagonal.acceleration.tangent time).im⟩, 0⟩ : Canonical) := by
    dsimp only [GeodesicDiagonal.coefficient, Connection.Geodesic.curveCoefficient]
    rewrite [GeodesicDiagonal.prepared_acceleration]
    rfl
  rewrite [show (⟨1, 0⟩ : Canonical) = 1 by rfl, Basic.one_mul] at actual
  exact retained.trans actual

/-- The original physical programme admits intrinsic curvature on the genuine native descending diagonal.

The existing all-unit target admission is transported through actual local
metric pullback. The original map and curvature-value families provide the
pointwise witnesses; no programme, model, complete observation or controller
is rebuilt. Only the supplied original source acceleration is adopted.
-/
private theorem admitted (original : Perimeter.diagonalSourceDifferential.tangentCurve.Differential) :
    (Physical.Missing.sources.get 1).program.Admits (fun time =>
      (⟨Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
        ⟨(Perimeter.diagonalSource.curve.point time).re, (Perimeter.diagonalSource.curve.point time).im⟩
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩
        ⟨(original.tangent time).re, (original.tangent time).im⟩, 0⟩ : Canonical)) := by
  apply GeodesicDiagonal.admitted.congr
  intro time lower upper
  let parameter : Canonical := ⟨(sourcePoint time).x, (sourcePoint time).y⟩
  let data := chartMapData 2 parameter (inside time lower upper)
  let values := CurvatureSource.values parameter (inside time lower upper)
  exact coefficient original time lower upper data values.1 values.2.1

/-- The same old diagonal programme uses only the one retained missing native acceleration in its actual admission. -/
private theorem actual_admitted :
    (Physical.Missing.sources.get 1).program.Admits (fun time =>
      (⟨Connection.Geodesic.expressionValue localFactor.factorization sourceConnection
        ⟨(Perimeter.diagonalSource.curve.point time).re, (Perimeter.diagonalSource.curve.point time).im⟩
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩
        ⟨(Perimeter.diagonalSourceDifferential.tangent time).re,
          (Perimeter.diagonalSourceDifferential.tangent time).im⟩
        ⟨(sourceAcceleration.tangent time).re, (sourceAcceleration.tangent time).im⟩, 0⟩ : Canonical)) :=
  admitted sourceAcceleration

end Jacobian.Boundary.SurfaceReference.Triangle.Curves.GeodesicDiagonal.Native

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
