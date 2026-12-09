module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift.Endpoints
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Transport.Lift
import Purelib.RootIsolation.Power.Frame.SegmentLift.Winding
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Reverse
import Purelib.Polynomial.Dense.Gaussian.Path.Segment

/-! The same retained signed base sample word has exactly the polynomial
winding of its original requested grid edge. Reversal reads the saved
word and negates its original finite Cauchy-index sum.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank.Connection.Lift

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Winding.Polygon
open Frame.Preparation.Segment

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}

/-- The retained forward transport's original base samples have the full unsplit edge's winding. -/
private theorem forward_base_winding (entry : Entry frames) {sheet : Fin degree.value}
    (raw : Budget.Transport.Lift entry.transport.transport sheet) :
    Basic.chainRaw polynomial (entry.edge.segment.pointAt Budget.startParameter.parameter)
      (raw.samples.parameters.map fun endpoint => entry.edge.segment.pointAt endpoint.parameter) =
        (Dense.Gaussian.Path.Segment.segment polynomial entry.start entry.finish).doubledWinding := by
  have value := raw.samples.parameter_winding entry.transport.budget
  rewrite [entry.transport.transport.endpoint] at value
  exact value

variable {start finish : Gaussian.Basic.Canonical} {connection : Connection frames start finish}
  {sheet : Fin degree.value}

/-- The actual cached signed base polygon has the same raw winding as its original unsplit grid edge.

Both orientations consume the original saved parameter samples. The
retained endpoint key identifies the requested coordinates; the reverse
case reverses the same word without preparing or sampling it again.
-/
theorem base_winding (lifted : Lift connection sheet) :
    Basic.chainRaw polynomial lifted.basePoint lifted.baseVertices =
      (Dense.Gaussian.Path.Segment.segment polynomial start finish).doubledWinding := by
  rcases lifted with ⟨⟨forward, sameForward⟩, raw, readings, sameReadings⟩
  cases sameReadings
  cases connection with
  | forward entry same =>
      exact (forward_base_winding entry raw).trans
        (congrArg₂ (fun first last =>
          (Dense.Gaussian.Path.Segment.segment polynomial first last).doubledWinding)
            (congrArg Prod.fst same) (congrArg Prod.snd same))
  | backward entry same =>
      have reverse := Basic.chainRaw_reverse polynomial
        (entry.edge.segment.pointAt Budget.startParameter.parameter)
        (raw.samples.parameters.map fun endpoint => entry.edge.segment.pointAt endpoint.parameter)
      have opposite := (forward_base_winding entry raw).trans
        (congrArg₂ (fun first last =>
          (Dense.Gaussian.Path.Segment.segment polynomial first last).doubledWinding)
            (congrArg Prod.fst same) (congrArg Prod.snd same))
      exact reverse.trans ((congrArg Neg.neg opposite).trans
        (Basic.segmentRaw_reverse polynomial finish start).symm)

end Purelib.RootIsolation.Power.Grid.EdgeBank.Connection.Lift
