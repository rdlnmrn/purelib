module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Affine
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Normalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersOutput
public import Purelib.RationalFunctions.Curve.Differential

import Purelib.RationalFunctions.Curve.Turning.Scale
public import Purelib.RationalFunctions.Curve.Scale
public import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Polynomial.Bounds.Horner
public import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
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
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Corners

open Purelib.Geometry.Rational.Plane.Turn

open Jacobian.Boundary.PhysicalSources
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared

/-- Read the original complete physical corner preparation at its actual retained curve index. -/
public abbrev original (side : Fin 4) := PhysicalSources.Affine.preparations.get side

/-- Reuse the two unchanged physical corners and construct only the two genuinely phase-scaled curves. -/
@[expose] public def curves : VectorData RationalCurve 4 :=
  .cons (PhysicalSources.Affine.curves.get 0) (.cons (PhysicalSources.Affine.curves.get 1)
    (.cons ((PhysicalSources.Affine.curves.get 2).scale (Source.factors.get 0))
      (.cons ((PhysicalSources.Affine.curves.get 3).scale (Source.factors.get 0)) .nil)))

/-- Retain both old differential tuples and compute only the two missing scaled numerator derivatives. -/
public def differentials : DependentVector fun side : Fin 4 => RationalCurve.Differential (curves.get side) :=
  .cons (original 0).differential (.cons (original 1).differential
    (.cons ((original 2).differential.scale (Source.factors.get 0) (curves.get 2) rfl)
      (.cons ((original 3).differential.scale (Source.factors.get 0) (curves.get 3) rfl) .nil)))

/-- Reuse both complete unchanged preparations and adopt the two missing retained differential caches. -/
@[expose] public def preparations : DependentVector fun side : Fin 4 => CurvePrepared (curves.get side) 0 1 :=
  .cons (original 0) (.cons (original 1)
    (.cons (CurvePrepared.ofDifferential (differentials.get 2) 0 1)
      (.cons (CurvePrepared.ofDifferential (differentials.get 3) 0 1) .nil)))

/-- Every native corner retains the exact original denominator derivative table. -/
private theorem denominator_derivative (side : Fin 4) :
    (preparations.get side).differential.denominatorDerivative =
      (original side).differential.denominatorDerivative := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact (original 2).differential.scale_denominatorDerivative _ _ _
  · exact (original 3).differential.scale_denominatorDerivative _ _ _

/-- The retained phase-scaled curve has the actual original whole physical corner point at every parameter. -/
public theorem point_scaled (side : Fin 4) (time : Rational) : (curves.get side).point time =
    Source.factors.get (Source.face side) * (PhysicalSources.Affine.curves.get side).point time := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change (PhysicalSources.Affine.curves.get 0).point time = _
    rewrite [Endpoints.face_value, Endpoints.factor_value]
    apply Canonical.ext
    all_goals dsimp only [VectorData.get, Canonical.mul_re, Canonical.mul_im]
    all_goals ring1
  · change (PhysicalSources.Affine.curves.get 1).point time = _
    rewrite [Endpoints.face_value, Endpoints.factor_value]
    apply Canonical.ext
    all_goals dsimp only [VectorData.get, Canonical.mul_re, Canonical.mul_im]
    all_goals ring1
  · rewrite [Endpoints.face_value]
    exact (PhysicalSources.Affine.curves.get 2).scale_point _ time
  · rewrite [Endpoints.face_value]
    exact (PhysicalSources.Affine.curves.get 3).scale_point _ time

/-- Both actual formal differential banks retain the same constant phase product on the entire parameter line. -/
private theorem tangent_scaled (side : Fin 4) (time : Rational) :
    (preparations.get side).differential.tangent time =
      Source.factors.get (Source.face side) * (original side).differential.tangent time := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · change (original 0).differential.tangent time = _
    rewrite [Endpoints.face_value, Endpoints.factor_value]
    apply Canonical.ext
    all_goals dsimp only [VectorData.get, Canonical.mul_re, Canonical.mul_im]
    all_goals ring1
  · change (original 1).differential.tangent time = _
    rewrite [Endpoints.face_value, Endpoints.factor_value]
    apply Canonical.ext
    all_goals dsimp only [VectorData.get, Canonical.mul_re, Canonical.mul_im]
    all_goals ring1
  · rewrite [Endpoints.face_value]
    exact (original 2).differential.tangent_scale _ (preparations.get 2).differential time
  · rewrite [Endpoints.face_value]
    exact (original 3).differential.tangent_scale _ (preparations.get 3).differential time

/-- The retained original winding comparison excludes zero in the displayed prepared coordinates. -/
public theorem prepared_nonzero {curve : RationalCurve} (prepared : CurvePrepared curve 0 1)
    (comparison : Path.Winding.Comparison prepared.edge 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (defined : curve.denominatorAt time ≠ 0) :
    prepared.position 1 time ≠ 0 := by
  have inside : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop :=
    ⟨prepared.edge_start.trans_le lower, upper.trans_eq prepared.edge_stop.symm⟩
  have point := prepared.point_nonzero_of_comparison 1 comparison time inside defined
  intro zero
  exact point (Canonical.ext (congrArg (fun value : Pair Rational 1 => value.re) zero)
    (congrArg (fun value : Pair Rational 1 => value.im) zero))

/-- The original corner comparison supplies genuine whole-interval zero exclusion for its same preparation. -/
private theorem original_nonzero (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (original side).position 1 time ≠ 0 := by
  let current := PhysicalSources.Affine.prepared side
  have defined := Line.segment_defined (PhysicalSources.Affine.endpoints.get side).1
    (PhysicalSources.Affine.endpoints.get side).2 time
  have nonzero := prepared_nonzero current (PhysicalSources.Normalized.corners.get side) time lower upper defined
  have originalPosition := CurvePrepared.cast_position (original side)
    (PhysicalSources.Affine.curve_original side) 1 time
  exact fun zero => nonzero (originalPosition.trans zero)

/-- Genuine constant-phase construction and both actual differential banks preserve the original angular coefficient. -/
private theorem scaled_coefficient (side : Fin 4)
    (same : curves.get side =
      (PhysicalSources.Affine.curves.get side).scale (Source.factors.get (Source.face side)))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (preparations.get side).turningCoefficient 1 time = (original side).turningCoefficient 1 time := by
  have nonzero : (⟨(Source.factors.get (Source.face side)).re,
      (Source.factors.get (Source.face side)).im⟩ : Pair Rational 1) ≠ 0 := by
    intro zero
    exact phase_nonzero (Source.face side) ((Source.factor_original _).symm.trans zero)
  apply (original side).turningCoefficient_scale (Source.factors.get (Source.face side))
    (preparations.get side) same time nonzero
  rewrite [show (0 : Rational) + (1 - 0) * time = time by ring1]
  exact original_nonzero side time lower upper

/-- The same original physical angular coefficient applies to all four native-face corner preparations. -/
private theorem coefficient (side : Fin 4) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (preparations.get side).turningCoefficient 1 time = (original side).turningCoefficient 1 time := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · exact scaled_coefficient 2 (by rewrite [Endpoints.face_value]; rfl) time lower upper
  · exact scaled_coefficient 3 (by rewrite [Endpoints.face_value]; rfl) time lower upper

/-- Original curve-index adoption retains the complete physical preparation and its programme coefficient. -/
private theorem original_coefficient (side : Fin 4) (time : Rational) :
    (original side).turningCoefficient 1 time =
      (PhysicalSources.Affine.prepared side).turningCoefficient 1 time :=
  CurvePrepared.turningCoefficient_heq (PhysicalSources.Affine.curve_original side) (original side)
    (PhysicalSources.Affine.prepared side) ((original side).cast_original _).symm 1 time

/-- The same original physical corner programme admits its genuine whole-interval native-face angular coefficient. -/
public theorem admitted (side : Fin 4) : (PhysicalSources.source true side).program.Admits
    ((preparations.get side).turningCoefficient 1) :=
  (PhysicalSources.Affine.line_admitted side).congr fun time lower upper =>
    (original_coefficient side time).symm.trans (coefficient side time lower upper).symm

/-- Original endpoint caches and actual constant phases give the complete native corner coordinates. -/
public theorem point_value (side : Fin 4) (time : Rational) : (curves.get side).point time =
    (VectorData.cons (⟨1 - time, 4 * time⟩ : Canonical)
      (.cons ⟨-4 + 4 * time, 4 - 6 * time⟩ (.cons ⟨-4 + 2 * time, -2 - 4 * time⟩
        (.cons ⟨5 * time - 4, -2⟩ .nil)))).get side := by
  rewrite [point_scaled]
  have actual := (congrArg (fun curve : RationalCurve => curve.point time)
    (PhysicalSources.Affine.curve_original side)).trans (Line.segment_point _ _ time)
  rewrite [actual, PhysicalSources.Normalized.corner_points, Endpoints.face_value, Endpoints.factor_value]
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals apply Canonical.ext
  all_goals dsimp only [VectorData.get, Canonical.mul_re, Canonical.mul_im]
  all_goals ring1

/-- The whole native corner is the actual face phase times its retained physical Jacobian and ray path. -/
private theorem jacobian_point (side : Fin 4) (time : Rational) :
    (curves.get side).point time = Source.factors.get (Source.face side) *
      (let actual := Point.Vector.transform (Relative.Corners.Output.jacobian side)
        (Relative.Corners.Output.ray side time)
       (⟨actual.x, actual.y⟩ : Canonical)) := by
  apply (point_scaled side time).trans
  have source := ((original side).cast_position (PhysicalSources.Affine.curve_original side) 1 time).symm
  have actual := source.trans (Relative.Corners.Output.physical_position side time)
  exact congrArg (fun value : Canonical => Source.factors.get (Source.face side) * value)
    (Canonical.ext (congrArg Pair.re actual) (congrArg Pair.im actual))

end Jacobian.Boundary.SurfaceReference.NativeFrame.Corners

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
