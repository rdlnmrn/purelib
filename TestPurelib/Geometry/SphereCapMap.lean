module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Pullback
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Pullback.Differential
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Dissection
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Geometry.Space.Sphere.Stereographic.Primitive.Restriction
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Gaussian.Components.Differential
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Cast

/-!
# Actual cached original chord-map coefficients and domains

The same retained boundary/preparation bank supplies the actual converted
rational-map bank. The existing map-expression owner stores each actual
first/second derivative bank. Original cap coverage/inverse and sphere
coefficient domains consume those same original map entries. The actual
arc-map partials read the same supplied tangent, and its retained Jacobian
bank reads the original ordered cap partials. No region integral is assigned here.
-/

namespace TestPurelib.Geometry.SphereCapMap

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (fromInt natCast_eq_fromInt)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector

/-- The original twelve-entry line/circle coefficient bank remains the original common parent. -/
private def boundaries : Boundaries := Boundaries.ofQuadrants

/-- The original derivative bank is computed once before any preparation or coefficient conversion. -/
private def differentials := Boundaries.Differentials.ofCurves boundaries

/-- The same original preparations retain those exact original derivative entries and cleared paths. -/
private def preparations := Boundaries.Preparations.ofDifferentials differentials

/-- Each original preparation still retains its same stored supplied differential cache. -/
private theorem preparations_differential (index : Quadrant) :
    (preparations.get index).differential = differentials.get index :=
  Boundaries.Preparations.ofDifferentials_differential differentials index

/-- Four actual converted rational maps retain the same original preparation occurrences. -/
private def maps := Cap.Map.ofPreparations preparations

/-- Each stored map occurrence reads the same original supplied preparation conversion. -/
private theorem maps_readback (index : Quadrant) :
    maps.get index = Cap.Map.ofPrepared (preparations.get index) := Cap.Map.ofPreparations_get preparations index

/-- The existing expression owner stores actual partial banks from each same retained original map. -/
private def expressions : DependentVector (fun index : Quadrant => RationalMap.Expressions (maps.get index)) :=
  DependentVector.ofFn (fun index => RationalMap.Expressions.ofMap (maps.get index))

/-- Both exact sphere coefficients consume each same retained map and first-partial bank once. -/
private def pullbacks := vectorOfFn
  (fun index : Quadrant => Primitive.Pullback.coefficients (expressions.get index))

/-- Each original retained pullback occurrence is the same bank built from its original expression occurrence. -/
private theorem pullbacks_get (index : Quadrant) :
    pullbacks.get index = Primitive.Pullback.coefficients (expressions.get index) := by
  dsimp only [pullbacks]
  rewrite [vectorOfFn_apply]
  rfl

/-- Both actual converted coordinate quotients retain the same original converted denominator cache. -/
example (index : Quadrant) :
    (maps.get index).x.denominator = (maps.get index).y.denominator := by
  rewrite [maps_readback]
  exact (Cap.Map.denominator_eq (preparations.get index)).1.trans
    (Cap.Map.denominator_eq (preparations.get index)).2.symm

/-- Every same actual stored map is defined throughout the original parameter plane. -/
example (index : Quadrant) (point : Point Rational) : (maps.get index).Defined point := by
  rewrite [maps_readback]
  exact Cap.Map.defined _ point

/-- The same actual stored map reads the original supplied chord-cap point. -/
example (index : Quadrant) (point : Point Rational) :
    (maps.get index).eval point = Cap.parameterize boundaries index point.x point.y := by
  rewrite [maps_readback]
  exact Cap.Map.eval _ point

/-- Actual converted map entries retain the original cap coverage at the same original computed inverse. -/
example (index : Quadrant) (point : Point Rational) (inside : Cap.Contains index point) :
    (maps.get index).eval (Cap.coordinates index point) = point := by
  rewrite [maps_readback]
  exact Cap.Map.covers _ point inside

/-- The same original actual map entry has its actual positive-parameter coordinate inverse. -/
example (index : Quadrant) (point : Point Rational)
    (scalePositive : 0 < point.x) (scaleUpper : point.x ≤ 1) (timePositive : 0 < point.y) (timeUpper : point.y ≤ 1) :
    Cap.coordinates index ((maps.get index).eval point) = point := by
  rewrite [maps_readback]
  exact Cap.Map.coordinates_eval _ point scalePositive scaleUpper timePositive timeUpper

/-- The same original source point and stored map image retain the actual nonsingular sphere primitive domains. -/
example (index : Quadrant) (point : Point Rational) (component : Fin 2) :
    (Primitive.coefficients component).Defined (Point.environment ((maps.get index).eval point)) :=
  Primitive.coefficients_defined _ component

/-- The actual stored first-partial bank belongs to that same original converted coordinate expression. -/
example (index : Quadrant) (direction component : Fin 2) :
    ((expressions.get index).first.get direction).get component =
      (Point.environment (maps.get index) component).derivative direction :=
  (expressions.get index).first_eq direction component

/-- The same stored cleared-edge coefficients have the genuine partial of their actual sparse conversion. -/
example (index : Quadrant) (point : Point Rational) :
    (Sparse.derivative 1 (Sparse.ofDense 1 (preparations.get index).edge.realPart)).eval (Point.environment point) =
      (Dense.Derivative.derivative (preparations.get index).edge.realPart).eval point.y := by
  rewrite [Sparse.ofDense_partial, ite_eq_left rfl]
  rfl

/-- The other original coordinate direction has zero partial through the same actual converted coefficient table. -/
example (index : Quadrant) (point : Point Rational) :
    (Sparse.derivative 0 (Sparse.ofDense 1 (preparations.get index).edge.imagPart)).eval
      (Point.environment point) = 0 := by
  rewrite [Sparse.ofDense_partial, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  rfl

/-- The same original curve denominator's real coefficient projection has its actual original Gaussian derivative. -/
example (index : Quadrant) (time : Rational) :
    (Dense.Derivative.derivative
      (Dense.Gaussian.Components.realPart (boundaries.curve index 1).denominator)).eval time =
      ((Dense.Gaussian.Derivative.derivative (boundaries.curve index 1).denominator).eval
        (⟨time, 0⟩ : Canonical)).re :=
  Dense.Gaussian.Components.realPart_derivative_eval _ time

/-- The actual original affine-path coordinate table retains its original source-curve chain derivative. -/
example (index : Quadrant) (time : Rational) :
    (Dense.Derivative.derivative (Dense.Gaussian.Path.Components.pathImag
      (boundaries.curve index 1).numerator 0 1)).eval time =
      ((Dense.Derivative.derivative (boundaries.curve index 1).numerator).eval
        (Affine.line 0 1 time) * 1).im :=
  Dense.Gaussian.Path.Components.pathImag_derivative_eval _ 0 1 time

/-- The actual converted first arc coordinate differentiates to the same original stored tangent. -/
example (index : Quadrant) (point : Point Rational) :
    (((preparations.get index).rationalMap 1).x.derivative 1).eval (Point.environment point) =
      ((differentials.get index).tangent point.y).re := by
  rewrite [(preparations.get index).rationalMap_partial_x 1 1 point (boundaries.defined index 1 point.y),
    ite_eq_left rfl]
  rewrite [preparations_differential]
  rfl

/-- The actual converted second arc coordinate differentiates to the same original stored tangent. -/
example (index : Quadrant) (point : Point Rational) :
    (((preparations.get index).rationalMap 1).y.derivative 1).eval (Point.environment point) =
      ((differentials.get index).tangent point.y).im := by
  rewrite [(preparations.get index).rationalMap_partial_y 1 1 point (boundaries.defined index 1 point.y),
    ite_eq_left rfl]
  rewrite [preparations_differential]
  rfl

/-- The same converted original arc has actual zero scale-direction partials. -/
example (index : Quadrant) (point : Point Rational) :
    (((preparations.get index).rationalMap 1).x.derivative 0).eval (Point.environment point) = 0 ∧
      (((preparations.get index).rationalMap 1).y.derivative 0).eval (Point.environment point) = 0 := by
  constructor
  · rewrite [(preparations.get index).rationalMap_partial_x 1 0 point (boundaries.defined index 1 point.y),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  · rewrite [(preparations.get index).rationalMap_partial_y 1 0 point (boundaries.defined index 1 point.y),
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rfl

/-- The original stored map and expression occurrence read the same supplied geometric cap Jacobian. -/
private theorem maps_jacobian (index : Quadrant) (point : Point Rational) :
    Matrix.RationalFunctions.eval (Point.environment point) (expressions.get index).jacobian =
      Cap.Differential.jacobian (preparations.get index) point.x point.y := by
  have adopt (original : RationalMap) (same : original = Cap.Map.ofPrepared (preparations.get index))
      (bank : RationalMap.Expressions original) :
      Matrix.RationalFunctions.eval (Point.environment point) bank.jacobian =
        Cap.Differential.jacobian (preparations.get index) point.x point.y := by
    cases same
    exact Cap.Map.jacobian_eval _ bank point
  exact adopt (maps.get index) (maps_readback index) (expressions.get index)

/-- Actual positive source parameters admit that same retained original map-expression bank. -/
private theorem maps_admitted (index : Quadrant) (point : Point Rational)
    (scalePositive : 0 < point.x) (timePositive : 0 < point.y) : (expressions.get index).Admitted point := by
  have adopt (original : RationalMap) (same : original = Cap.Map.ofPrepared (preparations.get index))
      (bank : RationalMap.Expressions original) : bank.Admitted point := by
    cases same
    exact Cap.Map.admitted _ bank point scalePositive timePositive
  exact adopt (maps.get index) (maps_readback index) (expressions.get index)

/-- The actual original numeric map differential consumes this same stored expression bank and source point. -/
private def mapDifferential (index : Quadrant) (point : Point Rational)
    (scalePositive : 0 < point.x) (timePositive : 0 < point.y) :=
  RationalMap.Differential.ofPoint (expressions.get index) point (maps_admitted index point scalePositive timePositive)

/-- The retained original numeric Jacobian reads the genuine ordered cap displacement and original arc tangent. -/
example (index : Quadrant) (point : Point Rational) (scalePositive : 0 < point.x) (timePositive : 0 < point.y) :
    (mapDifferential index point scalePositive timePositive).jacobian =
      Cap.Differential.jacobian (preparations.get index) point.x point.y :=
  (mapDifferential index point scalePositive timePositive).jacobian_eq.trans (maps_jacobian index point)

/-- The same actual numeric differential retains its original cap image without constructing another map. -/
example (index : Quadrant) (point : Point Rational) (scalePositive : 0 < point.x) (timePositive : 0 < point.y) :
    (mapDifferential index point scalePositive timePositive).image =
      Cap.parameterize boundaries index point.x point.y := by
  rewrite [(mapDifferential index point scalePositive timePositive).image_eq, maps_readback, Cap.Map.eval]
  rfl

/-- The true retained cap-map Jacobian collapses at the original scale-zero edge. -/
example (index : Quadrant) (time : Rational) :
    (Matrix.RationalFunctions.eval (Point.environment (⟨0, time⟩ : Point Rational))
      (expressions.get index).jacobian).determinant = 0 := by
  rewrite [maps_jacobian]
  exact Cap.Differential.jacobian_zero _ time

/-- Every retained exact pullback is defined even at the original collapsed parameter boundaries. -/
example (index : Quadrant) (point : Point Rational) (direction : Fin 2) :
    ((pullbacks.get index) direction).Defined (Point.environment point) := by
  have domain : (maps.get index).Defined point := by
    rewrite [maps_readback]
    exact Cap.Map.defined _ point
  rewrite [pullbacks_get]
  exact Primitive.Pullback.coefficients_defined (expressions.get index) point domain direction

/-- The same original coefficient bank reads its genuine nonconstant cap scale kernel at an interior point. -/
example (index : Quadrant) :
    ((pullbacks.get index) 0).eval (Point.environment (⟨1 / 2, 1 / 2⟩ : Point Rational)) = 8 / 9 := by
  rewrite [pullbacks_get, Cap.Pullback.scale_kernel (preparations.get index) (maps_readback index)]
  change (2 * (1 / 2 : Rational)) /
    (1 + (1 - 2 * (1 / 2) + 2 * (1 / 2) ^ 2) * (1 / 2) ^ 2) = 8 / 9
  decide

/-- The true retained time coefficient consumes the supplied quotient tangent at the same original interior point. -/
example (index : Quadrant) :
    ((pullbacks.get index) 1).eval (Point.environment (⟨1 / 2, 1 / 2⟩ : Point Rational)) = 32 / 45 := by
  rewrite [pullbacks_get, Cap.Pullback.time_kernel (preparations.get index) (maps_readback index)]
  have numerator : (32 : Rational) = fromInt 32 :=
    natCast_eq_fromInt 32
  have denominator : (45 : Rational) = fromInt 45 :=
    natCast_eq_fromInt 45
  rewrite [numerator, denominator]
  change (2 * (1 / 2 : Rational) * (1 + (2 * (1 / 2) - 1) * (1 / 2) ^ 2)) /
    (((1 / 2) ^ 2 + 1) * (1 + (1 - 2 * (1 / 2) + 2 * (1 / 2) ^ 2) * (1 / 2) ^ 2)) =
      fromInt 32 / fromInt 45
  decide

/-- The original density and same retained signed Jacobian read the actual curved interior density kernel. -/
example (index : Quadrant) :
    density.eval (Point.environment ((maps.get index).eval ⟨1 / 2, 1 / 2⟩)) *
      (expressions.get index).determinant.eval (Point.environment (⟨1 / 2, 1 / 2⟩ : Point Rational)) = 32 / 81 := by
  rewrite [Cap.Pullback.density_kernel (preparations.get index) (maps_readback index)]
  have numerator : (32 : Rational) = fromInt 32 :=
    natCast_eq_fromInt 32
  have denominator : (81 : Rational) = fromInt 81 :=
    natCast_eq_fromInt 81
  rewrite [numerator, denominator]
  change (4 * (1 / 2 : Rational) * (1 / 2) ^ 2) /
    ((1 + (1 - 2 * (1 / 2) + 2 * (1 / 2) ^ 2) * (1 / 2) ^ 2) *
      (1 + (1 - 2 * (1 / 2) + 2 * (1 / 2) ^ 2) * (1 / 2) ^ 2)) =
      fromInt 32 / fromInt 81
  decide

/-- The original stored outer arc reads eta from the same retained preparation and tangent caches. -/
example (index : Quadrant) (time : Rational) :
    ((pullbacks.get index) 1).eval (Point.environment (⟨1, time⟩ : Point Rational)) =
      Purelib.Geometry.Rational.Plane.Turn.Differential.eta
        ((preparations.get index).position 1 time) ((preparations.get index).tangent 1 time) := by
  rewrite [pullbacks_get]
  exact Cap.Pullback.time_outer _ (maps_readback index) _ time

/-- The actual cap chord keeps the original triangle point and the original ordered axis displacement. -/
example (index : Quadrant) (scale : Rational) :
    ((pullbacks.get index) 0).eval (Point.environment (⟨scale, 1⟩ : Point Rational)) =
      Primitive.value (Triangle.parameterize index (1 - scale) scale)
        (Point.Vector.displacement (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))) := by
  rewrite [pullbacks_get]
  exact Cap.Pullback.scale_chord _ (maps_readback index) _ scale

/-- Genuine differentiation of the same stored coefficient bank reads its original density and signed Jacobian. -/
example (index : Quadrant) (point : Point Rational) :
    (Primitive.Pullback.exterior (pullbacks.get index)).eval (Point.environment point) =
      (expressions.get index).determinant.eval (Point.environment point) *
        density.eval (Point.environment ((maps.get index).eval point)) := by
  have domain : (maps.get index).Defined point := by
    rewrite [maps_readback]
    exact Cap.Map.defined _ point
  exact Primitive.Pullback.exterior_eval (expressions.get index) _ (pullbacks_get index) point domain

section Dissection

/-- Retain the original four triangle maps alongside the same original prepared cap maps. -/
private def triangleMaps := Triangle.Radial.Map.ofQuadrants

/-- Each actual retained triangle map has its original same-quadrant construction equation. -/
private theorem triangleMaps_get (index : Quadrant) :
    triangleMaps.get index = Triangle.Radial.Map.ofQuadrant index := Triangle.Radial.Map.ofQuadrants_get index

/-- Retain each original triangle map's genuine derivative and determinant caches once. -/
private def triangleExpressions :
    DependentVector (fun index : Quadrant => RationalMap.Expressions (triangleMaps.get index)) :=
  DependentVector.ofFn (fun index => RationalMap.Expressions.ofMap (triangleMaps.get index))

/-- Both actual triangle primitive coefficients consume the same original map and derivative bank. -/
private def trianglePullbacks := vectorOfFn
  (fun index : Quadrant => Primitive.Pullback.coefficients (triangleExpressions.get index))

/-- Reading the original triangle coefficient bank retains its actual supplied expression occurrence. -/
private theorem trianglePullbacks_get (index : Quadrant) :
    trianglePullbacks.get index = Primitive.Pullback.coefficients (triangleExpressions.get index) := by
  dsimp only [trianglePullbacks]
  rewrite [vectorOfFn_apply]
  rfl

/-- The computed region choice preserves the original sector point through the same supplied triangle or cap map. -/
example (index : Quadrant) (original : Point Rational) (inside : Sector.Contains index original) :
    (Dissection.Parameters.ofPoint boundaries index original inside).mapPoint
      (triangleMaps.get index) (maps.get index) = original :=
  Dissection.Parameters.mapPoint_eq (preparations.get index) (triangleMaps_get index) (maps_readback index) _

/-- The actual same original inverse retains both closed-unit-square coordinate bounds. -/
example (index : Quadrant) (original : Point Rational) (inside : Sector.Contains index original) :
    let retained := Dissection.Parameters.ofPoint boundaries index original inside
    0 ≤ retained.point.x ∧ retained.point.x ≤ 1 ∧ 0 ≤ retained.point.y ∧ retained.point.y ≤ 1 :=
  (Dissection.Parameters.ofPoint boundaries index original inside).bounds

/-- The collapsed original chart center receives its exact original triangle inverse. -/
theorem center_parameters :
    (Dissection.Parameters.ofPoint boundaries 0 (⟨0, 0⟩ : Point Rational) (by decide)).point = ⟨0, 0⟩ := by decide

/-- An original cap point outside the axis triangle receives its actual rational cap inverse. -/
theorem cap_parameters :
    (Dissection.Parameters.ofPoint boundaries 0 (⟨3 / 5, 3 / 5⟩ : Point Rational) (by decide)).point =
      ⟨13 / 20, 2 / 3⟩ := by decide

/-- Both same original supplied maps identify every actual shared chord point, including both endpoints. -/
example (index : Quadrant) (time : Rational) :
    (triangleMaps.get index).eval ⟨1, time⟩ = (maps.get index).eval ⟨time, 1⟩ :=
  Dissection.chord_points (preparations.get index) (triangleMaps_get index) (maps_readback index) time

/-- The two retained original primitive banks have their actual domains at the same shared chord occurrence. -/
example (index : Quadrant) (time : Rational) :
    ((trianglePullbacks.get index) 1).Defined (Point.environment ⟨1, time⟩) ∧
      ((pullbacks.get index) 0).Defined (Point.environment ⟨time, 1⟩) :=
  Dissection.chord_domains (preparations.get index) (triangleMaps_get index) (maps_readback index)
    (triangleExpressions.get index) (expressions.get index) _ _ (trianglePullbacks_get index) (pullbacks_get index) time

/-- The actual original tangent and map seam derives the same directed primitive coefficient in both retained banks. -/
example (index : Quadrant) (time : Rational) :
    ((trianglePullbacks.get index) 1).eval (Point.environment ⟨1, time⟩) =
      ((pullbacks.get index) 0).eval (Point.environment ⟨time, 1⟩) :=
  Dissection.chord_coefficients (preparations.get index) (triangleMaps_get index) (maps_readback index)
    (triangleExpressions.get index) (expressions.get index) _ _ (trianglePullbacks_get index) (pullbacks_get index) time

/-- The original triangle primitive bank differentiates to the same retained Jacobian times actual sphere density. -/
example (index : Quadrant) (point : Point Rational) :
    (Primitive.Pullback.exterior (trianglePullbacks.get index)).eval (Point.environment point) =
      (triangleExpressions.get index).determinant.eval (Point.environment point) *
        density.eval (Point.environment ((triangleMaps.get index).eval point)) := by
  have domain : (triangleMaps.get index).Defined point := by
    rewrite [triangleMaps_get]
    exact Triangle.Radial.Map.defined index point
  exact Primitive.Pullback.exterior_eval (triangleExpressions.get index) _ (trianglePullbacks_get index) point domain

end Dissection

end TestPurelib.Geometry.SphereCapMap
