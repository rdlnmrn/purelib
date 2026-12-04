module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Differential
import Purelib.RationalFunctions.Curve.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.Data.Rat.Fraction.Cast

/-!
# Genuine original chord-cap partials and orientation

The original stored arc preparation supplies its exact differential cache
to actual segment and affine-image coordinate curves. The original cap
coverage and genuine Jacobian are consumed together, without identifying
this derivative evidence with an integration/source admission.
-/

namespace TestPurelib.Geometry.SphereCapDifferential

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector
open Purelib.RationalFunctions.Curve.RationalCurve

/-- The same original four-by-three coefficient bank is retained by all preparations and cap maps. -/
private def boundaries : Boundaries := Boundaries.ofQuadrants

/-- The original actual differential entries are constructed once and adopted into retained preparations. -/
private def differentials : Boundaries.Differentials boundaries := Boundaries.Differentials.ofCurves boundaries

/-- These preparations retain those same original arc derivative caches and cleared paths. -/
private def preparations : Boundaries.Preparations boundaries := Boundaries.Preparations.ofDifferentials differentials

/-- The actual retained derivative of the original scale-coordinate segment. -/
private def scaleDifferential (index : Quadrant) (time : Rational) :=
  Differential.ofCurve (Cap.Differential.scaleCurve (preparations.get index) time)

/-- The actual retained derivative of the same original arc's affine-image coordinate curve. -/
private def timeDifferential (index : Quadrant) (scale : Rational) :=
  Differential.ofCurve (Cap.Differential.timeCurve (preparations.get index) scale)

/-- The actual original scale-coordinate curve reads the same retained cap parameterization. -/
example (index : Quadrant) (scale time : Rational) :
    (⟨((Cap.Differential.scaleCurve (preparations.get index) time).point scale).re,
      ((Cap.Differential.scaleCurve (preparations.get index) time).point scale).im⟩ : Point Rational) =
        Cap.parameterize boundaries index scale time :=
  Cap.Differential.scaleCurve_point _ scale time

/-- The actual original angular-coordinate curve reads that same cap parameterization and original arc denominator. -/
example (index : Quadrant) (scale time : Rational) :
    (⟨((Cap.Differential.timeCurve (preparations.get index) scale).point time).re,
      ((Cap.Differential.timeCurve (preparations.get index) scale).point time).im⟩ : Point Rational) =
        Cap.parameterize boundaries index scale time :=
  Cap.Differential.timeCurve_point _ scale time

/-- Both actual stored derivative caches read the same genuine ordered cap Jacobian. -/
example (index : Quadrant) (scale time : Rational) :
    Cap.Differential.jacobian (preparations.get index) scale time =
      ⟨((scaleDifferential index time).tangent scale).re, ((timeDifferential index scale).tangent time).re,
        ((scaleDifferential index time).tangent scale).im, ((timeDifferential index scale).tangent time).im⟩ :=
  Cap.Differential.jacobian_readback _ scale time (scaleDifferential index time) (timeDifferential index scale)

/-- The genuine original chord-cap Jacobian has its actual rational positive-orientation kernel. -/
example (index : Quadrant) (scale time : Rational) :
    (Cap.Differential.jacobian (preparations.get index) scale time).determinant =
      (scale * (4 * time ^ 2)) / ((time ^ 2 + 1) * (time ^ 2 + 1)) :=
  Cap.Differential.jacobian_kernel _ scale time

/-- The same genuine Jacobian is strictly positive in the original nondegenerate parameter directions. -/
example (index : Quadrant) (scale time : Rational) (scalePositive : 0 < scale) (timePositive : 0 < time) :
    0 < (Cap.Differential.jacobian (preparations.get index) scale time).determinant :=
  Cap.Differential.jacobian_positive _ scale time scalePositive timePositive

/-- At the actual fixed-axis boundary the original two-dimensional parameter map degenerates. -/
example (index : Quadrant) (scale : Rational) :
    (Cap.Differential.jacobian (preparations.get index) scale 0).determinant = 0 :=
  Cap.Differential.jacobian_initial _ scale

/-- At zero chord scale the actual same original Jacobian also vanishes. -/
example (index : Quadrant) (time : Rational) :
    (Cap.Differential.jacobian (preparations.get index) 0 time).determinant = 0 :=
  Cap.Differential.jacobian_zero _ time

/-- The actual original Jacobian at half chord scale and the terminal arc point reads one half. -/
example (index : Quadrant) :
    (Cap.Differential.jacobian (preparations.get index) (1 / 2) 1).determinant = 1 / 2 := by
  rewrite [Cap.Differential.jacobian_kernel]
  decide

/-- The same genuine Jacobian reads eight twenty-fifths at half chord scale and half arc parameter. -/
example (index : Quadrant) :
    (Cap.Differential.jacobian (preparations.get index) (1 / 2) (1 / 2)).determinant =
      Cast.fromInt 8 / Cast.fromInt 25 := by
  rewrite [Cap.Differential.jacobian_kernel]
  decide

/-- The original sphere density retains its own actual domain at every original cap-map point. -/
example (index : Quadrant) (scale time : Rational) :
    density.Defined (Point.environment (Cap.parameterize boundaries index scale time)) := density_defined _

/-- Actual region coverage remains the same original cap certificate, independently of the derivative caches. -/
example (index : Quadrant) (original : Point Rational) (inside : Cap.Contains index original) :
    Cap.Parameters boundaries index original := Cap.Parameters.ofPoint boundaries index original inside

end TestPurelib.Geometry.SphereCapDifferential
