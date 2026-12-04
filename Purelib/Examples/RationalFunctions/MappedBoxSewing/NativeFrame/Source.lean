module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.RationalFunctions.Curve.Differential

import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.RationalFunctions.Curve.Turning.Scale
public import Purelib.RationalFunctions.Curve.Scale
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Topology.Surface.Triangulation.Edge
public import Purelib.Algebra.Quadratic.Pair.Basic
public import Purelib.Data.Gaussian.Basic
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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Source

open Jacobian.Boundary.PhysicalSources
open Purelib.Data.Gaussian
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared

/-- Retain the two canonical scalar views of the same nonzero original face-reference phases once. -/
@[expose] public def factors : VectorData Canonical 2 := vectorOfFn fun face =>
  let original := phaseFactors.get face
  ⟨original.re, original.im⟩

/-- Each canonical factor reads the same complete stored unit-parameter phase pair. -/
public theorem factor_original (face : Fin 2) :
    (⟨(factors.get face).re, (factors.get face).im⟩ : Pair Rational 1) = phaseFactors.get face := by
  dsimp only [factors]
  rewrite [vectorOfFn_apply]
  rfl

/-- Every true side reads the face of its actual retained original boundary incidence. -/
public abbrev face (side : Fin 4) : Fin 2 :=
  (Quadrilateral.surface.incidence.corner (.boundary (boundaryCells.get side))).face

/-- The original source-side curve and preparation remain the already cached physical Jacobian-ray parents. -/
public abbrev original (side : Fin 4) := Side.preparations.get side

/-- Construct only the missing four face-relative curves from those same cached physical line curves. -/
@[expose] public def curves : VectorData RationalCurve 4 := vectorOfFn fun side =>
  (Side.curves.get side).scale (factors.get (face side))

/-- Every new curve has its exact whole original constant-phase constructor equation. -/
public theorem curve_original (side : Fin 4) : curves.get side =
    (Side.curves.get side).scale (factors.get (face side)) := vectorOfFn_apply _ side

/-- Compute the four missing numerator derivatives once and retain the old physical denominator derivatives. -/
public def differentials : DependentVector fun side : Fin 4 => RationalCurve.Differential (curves.get side) :=
  .ofFn fun side => (original side).differential.scale (factors.get (face side))
    (curves.get side) (curve_original side)

/-- The complete differential tuple is the same supplied-target scale constructor on the actual source cache. -/
private theorem differential_original (side : Fin 4) : differentials.get side =
    (original side).differential.scale (factors.get (face side)) (curves.get side) (curve_original side) :=
  DependentVector.ofFn_get _ side

/-- The old complete denominator derivative table is retained literally by the new curve differential. -/
private theorem denominator_derivative (side : Fin 4) :
    (differentials.get side).denominatorDerivative = (original side).differential.denominatorDerivative :=
  (congrArg RationalCurve.Differential.denominatorDerivative (differential_original side)).trans
    ((original side).differential.scale_denominatorDerivative _ _ _)

/-- Prepare only the four missing cleared paths using those same retained differential tuples. -/
@[expose] public def preparations : DependentVector fun side : Fin 4 => CurvePrepared (curves.get side) 0 1 :=
  .ofFn fun side => CurvePrepared.ofDifferential (differentials.get side) 0 1

/-- The original preparation constructor adopts the complete supplied new differential. -/
private theorem preparation_differential (side : Fin 4) :
    (preparations.get side).differential = differentials.get side :=
  (congrArg CurvePrepared.differential (DependentVector.ofFn_get _ side)).trans
    (CurvePrepared.ofDifferential_differential _ _ _)

/-- The same physical source-line curve reads the actual entire Jacobian times physical side tangent. -/
public theorem original_position (side : Fin 4) (time : Rational) :
    let image := Point.Vector.transform
      (Matrix.RationalFunctions.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
        slopeExpressions.jacobian) ((sourcePreparations.get side).chartTangent time)
    (Side.curves.get side).point time = (⟨image.x, image.y⟩ : Canonical) := by
  have retained := ((original side).cast_position (Side.curve_original side) 1 time).symm
  have coordinate := retained.trans ((Side.position side time).trans
    ((Side.edge_value side time).trans (Side.tangent_affine side time).symm))
  exact Basic.ext (congrArg Pair.re coordinate) (congrArg Pair.im coordinate)

/-- The whole new curve is the retained face phase times the same moving Jacobian-vector field. -/
public theorem point_value (side : Fin 4) (time : Rational) :
    let image := Point.Vector.transform
      (Matrix.RationalFunctions.eval (Point.environment ((sourcePreparations.get side).chartPoint time))
        slopeExpressions.jacobian) ((sourcePreparations.get side).chartTangent time)
    (curves.get side).point time = factors.get (face side) * (⟨image.x, image.y⟩ : Canonical) :=
  ((congrArg (fun curve : RationalCurve => curve.point time) (curve_original side)).trans
    ((Side.curves.get side).scale_point _ time)).trans
      (congrArg (fun point : Canonical => factors.get (face side) * point) (original_position side time))

/-- Both actual formal derivative banks give the full constant-phase tangent rule without pointwise differentiation. -/
private theorem tangent_value (side : Fin 4) (time : Rational) :
    (preparations.get side).differential.tangent time =
      factors.get (face side) * (original side).differential.tangent time :=
  ((preparations.get side).differential.cast_tangent (curve_original side) time).symm.trans
    ((original side).differential.tangent_scale _
      ((preparations.get side).differential.cast (curve_original side)) time)

/-- The original retained physical scan excludes zero on the same actual whole source interval. -/
private theorem original_nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (original side).position 1 time ≠ 0 := by
  intro zero
  apply Side.nonzero side time lower upper
  exact ((Side.position side time).symm.trans
    ((original side).cast_position (Side.curve_original side) 1 time)).trans zero

/-- The same signed physical source-line coefficient is unchanged by the genuine nonzero face phase. -/
public theorem coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (preparations.get side).turningCoefficient 1 time = (original side).turningCoefficient 1 time := by
  have nonzero : (⟨(factors.get (face side)).re, (factors.get (face side)).im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    exact phase_nonzero (face side) ((factor_original (face side)).symm.trans zero)
  have actual := (original side).turningCoefficient_scale (factors.get (face side))
    (preparations.get side) (curve_original side) time nonzero
  have parameter : (0 : Rational) + (1 - 0) * time = time := by ring1
  apply actual
  rewrite [parameter]
  exact original_nonzero side time lower upper

/-- The genuine source-curve index transport retains the complete original physical preparation and its coefficient. -/
public theorem original_coefficient (side : Fin 4) (time : Rational) :
    (original side).turningCoefficient 1 time = (Side.prepared side).turningCoefficient 1 time :=
  CurvePrepared.turningCoefficient_heq (Side.curve_original side) (original side) (Side.prepared side)
    ((original side).cast_original _).symm 1 time

/-- The SAME original physical side programme now admits the actual whole moving face-relative curve coefficient. -/
public theorem admitted (side : Fin 4) :
    (PhysicalSources.source false side).program.Admits ((preparations.get side).turningCoefficient 1) :=
  (Side.admitted side).congr fun time lower upper =>
    (original_coefficient side time).symm.trans (coefficient side time lower upper).symm

end Jacobian.Boundary.SurfaceReference.NativeFrame.Source

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
