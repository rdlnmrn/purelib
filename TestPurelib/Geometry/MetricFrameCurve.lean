module

import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Space.Sphere.Stereographic.Atlas
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Connection
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Source

/-!
# Generic frame turning on original sphere source curves

The same original sphere preparation supplies its physical point and
quotient tangent to the generic frame-change contraction. Its actual metric
and frame caches retain the original atlas owners. The generic eta identity
is compared with the existing independently prepared polynomial frame trace.
-/

namespace TestPurelib.Geometry.MetricFrameCurve

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Rational.Plane

/-- The actual original curve point retains its same supplied hemisphere preparation. -/
private def point (index : Quadrant) (time : Rational) :=
  (Cells.Integral.preparations.get index).chartPoint time

/-- The original chart transition's genuine differential is admitted at the same retained unit-circle point. -/
private def mapData (index : Quadrant) (time : Rational) :=
  Transition.differential (point index time) (Cells.Integral.boundaries.arc_overlap index time)

/-- The target metric cache consumes the actual original atlas partial bank and actual transition image. -/
private def targetData (index : Quadrant) (time : Rational) :=
  Field.Differential.ofPoint Atlas.metricPartials (mapData index time).image (metric_admitted _)

/-- The actual target metric frame uses the same original determinant-factor certificate. -/
private def frame (index : Quadrant) (time : Rational) := densityFactor.frame (targetData index time)

/-- The actual original sphere frame is nonzero at every supplied retained boundary parameter. -/
example (index : Quadrant) (time : Rational) :
    (⟨(Atlas.frameChange.coordinates.eval (point index time)).x,
      (Atlas.frameChange.coordinates.eval (point index time)).y⟩ : Pair Rational 1) ≠ 0 :=
  Atlas.frameChange.coordinates_nonzero (mapData index time) (frame index time)

/-- The generic path law contracts the actual original frame forms with the same supplied quotient tangent. -/
example (index : Quadrant) (time : Rational) :
    Atlas.frameChange.alongCurve (Cells.Integral.preparations.get index) time =
      Turn.Differential.eta
        (⟨(Atlas.frameChange.coordinates.eval (point index time)).x,
          (Atlas.frameChange.coordinates.eval (point index time)).y⟩ : Pair Rational 1)
        ⟨(Atlas.frameChange.coordinateTangent (point index time)
            ((Cells.Integral.preparations.get index).chartTangent time)).x,
          (Atlas.frameChange.coordinateTangent (point index time)
            ((Cells.Integral.preparations.get index).chartTangent time)).y⟩ :=
  Atlas.frameChange.alongCurve_eq_eta (Cells.Integral.preparations.get index) time
    (mapData index time) (frame index time)

/-- The generic original-curve reader agrees with the independently retained polynomial frame trace's rate. -/
example (index : Quadrant) (time : Rational) :
    Atlas.frameChange.alongCurve (Cells.Integral.preparations.get index) time =
      Turn.Path.turning (Atlas.frameEdges.get index).val (Atlas.framePartials.get index).val 1 time :=
  FramePath.frame_turning Atlas.frameEdges Atlas.framePartials index time (mapData index time)
    (frame index time) (Connection.ofDifferential (targetData index time)) Atlas.frameChange

end TestPurelib.Geometry.MetricFrameCurve
