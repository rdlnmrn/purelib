module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Slope
-- The affine tangent calculation reads the actual scalar exterior definition.
public import Purelib.Geometry.Plane.Point.RationalMap.OneForm
public import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # Rational pullbacks of the first-axis slope form and their original graph tangent derivatives -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.RationalForm.Green (curlAt)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The two original graph slope derivatives are the ambient Hessian pairings in graph coordinates. -/
@[expose] public def slopeDerivative (gradient : Vector3 Rational) (ambient : Matrix3 Rational) : Matrix Rational :=
  (hessian gradient.s ambient (slope gradient)).transpose

/-- The signed slope area factor is the original graph Hessian determinant. -/
public theorem slopeDerivative_determinant (gradient : Vector3 Rational) (ambient : Matrix3 Rational) :
    (slopeDerivative gradient ambient).determinant = (hessian gradient.s ambient (slope gradient)).determinant := by
  dsimp only [slopeDerivative, Matrix.transpose, Matrix.determinant]
  ring1

/-- For the symmetric original polynomial jet the slope differential is the same graph Hessian. -/
public theorem slopeDerivative_eq_hessian (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (symmetric : ambient.IsSymmetric) :
    slopeDerivative gradient ambient = hessian gradient.s ambient (slope gradient) := by
  have mixed₁ : ambient.rt = ambient.tr := congrArg Matrix3.tr symmetric
  have mixed₂ : ambient.st = ambient.ts := congrArg Matrix3.ts symmetric
  have mixed₃ : ambient.sr = ambient.rs := congrArg Matrix3.rs symmetric
  have commute (left right : Vector3 Rational) : pairing ambient left right = pairing ambient right left := by
    dsimp only [pairing, Matrix3.rowMul, Vector3.dot]
    rw [mixed₁, mixed₂, mixed₃]
    ring1
  apply Matrix.ext
  · rfl
  · dsimp only [slopeDerivative, Matrix.transpose, hessian]
    rw [commute (tangentY (slope gradient)) (tangentX (slope gradient))]
  · dsimp only [slopeDerivative, Matrix.transpose, hessian]
    rw [commute (tangentX (slope gradient)) (tangentY (slope gradient))]
  · rfl

/-- Any rational slope map carries the exact original slope exterior times its signed Jacobian. -/
public theorem pullback_curl_eq {map : RationalMap} (chart : RationalMap.Expressions map) (time : Rational)
    (tag : Canonical) (defined : map.Defined ⟨tag.re, tag.im⟩) :
    let point : Point Rational := ⟨tag.re, tag.im⟩
    let forms := RationalMap.pullbackForm chart (RationalMap.composeForm map (slice time))
    curlAt forms tag = sliceCurl (map.eval point) time * chart.determinant.eval point.environment := by
  let point : Point Rational := ⟨tag.re, tag.im⟩
  let forms := slice time
  let derivatives : RationalMap.FirstDerivatives :=
    vectorOfFn fun direction => vectorOfFn fun component => (forms.get component).derivative direction
  have retained (direction component : Fin 2) : (derivatives.get direction).get component =
      (forms.get component).derivative direction := by
    dsimp only [derivatives]
    rw [vectorOfFn_apply, vectorOfFn_apply]
  have exactPullback := RationalMap.pullbackForm_exterior_eval chart
    (RationalMap.composeForm_original map forms) point defined (slice_defined time (map.eval point))
    derivatives retained
  rw [retained 0 1, retained 1 0] at exactPullback
  have target := sliceCurl_eq (map.eval point) time
  change curlAt forms ⟨(map.eval point).x, (map.eval point).y⟩ = _ at target
  change curlAt (RationalMap.pullbackForm chart (RationalMap.composeForm map forms)) tag =
    sliceCurl (map.eval point) time * chart.determinant.eval point.environment
  rw [← target]
  exact exactPullback

/-- The actual implicit slope jet gives the exact curl of its affine tangent map at the anchor.

The affine map represents only the slope value and derivative at that
point. Both come from the original ambient polynomial jet. The source
surface itself need not have a rational height function.
-/
public theorem tangent_pullback_curl_eq (gradient : Vector3 Rational) (ambient : Matrix3 Rational)
    (time : Rational) :
    let map := RationalMap.Affine.ofMatrix (slopeDerivative gradient ambient) (slope gradient)
    let chart := RationalMap.Expressions.ofMap map
    curlAt (RationalMap.pullbackForm chart (RationalMap.composeForm map (slice time))) ⟨0, 0⟩ =
      pulledExterior gradient ambient time := by
  let matrix := slopeDerivative gradient ambient
  let offset := slope gradient
  let map := RationalMap.Affine.ofMatrix matrix offset
  let chart := RationalMap.Expressions.ofMap map
  have defined : map.Defined ⟨0, 0⟩ := RationalMap.Affine.defined matrix offset ⟨0, 0⟩
  have atOrigin : map.eval ⟨0, 0⟩ = offset := by
    unfold map
    rw [RationalMap.Affine.eval]
    apply Point.ext <;>
      dsimp only [Point.Affine.translationPoint, Point.Vector.transform] <;> ring1
  have determinant := RationalMap.Affine.determinant matrix offset rfl chart ⟨0, 0⟩
  change curlAt (RationalMap.pullbackForm chart (RationalMap.composeForm map (slice time))) ⟨0, 0⟩ = _
  have pullback := pullback_curl_eq chart time ⟨0, 0⟩ defined
  have slopeArea : matrix.determinant = (hessian gradient.s ambient offset).determinant :=
    slopeDerivative_determinant gradient ambient
  calc
    _ = sliceCurl (map.eval ⟨0, 0⟩) time * chart.determinant.eval (environment ⟨0, 0⟩) := pullback
    _ = _ := by rw [atOrigin, determinant, slopeArea]; rfl

end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
