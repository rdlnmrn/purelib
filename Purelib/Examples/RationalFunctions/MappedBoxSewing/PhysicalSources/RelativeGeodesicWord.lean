module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeGeodesic

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative

import Purelib.RationalFunctions.Curve.Turning
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve.Geodesic
import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Approximation.Gaussian.Name.Coherent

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

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.PhysicalSources.Relative.Geodesic

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The original four side occurrences retain their intrinsic, relative-frame and connection source folds.

The actual curve, acceleration and pointwise metric/frame banks derive
each local addition from the three saved complete observations. The old
geodesic comparison bank remains unchanged. The existing ordered source
constructor computes only the missing whole folds, retaining the entire
connection correction rather than assigning it zero.
-/
private def word_addition : RefinementProgram.OutputSumAddition
    (fun side => (PhysicalSources.source false side).program) programs.get angularPrograms.get
    Jacobian.Cycle.word :=
  RefinementProgram.outputSum_add_ofObservations
    (fun side => (PhysicalSources.source false side).program) programs.get angularPrograms.get
    (fun side => (physicalObservations.get side).output)
    (fun side => (observations.get side).output) (fun side => (frameObservations.get side).output)
    (fun side => (physicalObservations.get side).output_original)
    (fun side => (observations.get side).output_original)
    (fun side => (frameObservations.get side).output_original)
    Jacobian.Cycle.word (fun side _ =>
      (retained.get side).geodesic_addition_ofObservations (parameter := 1) localFactor.factorization sourceScaled
        (unitSourceAdmitted side) (unitSourceData side) (fun _ _ _ => rfl)
        (unitSourceConnection side) (unitSourceDifferential side)
        (fun time lower upper => localFactor.parameterMap
          (unitSourceData side time lower upper) (source_domain side time lower upper))
        (fun time lower upper => localFactor.frame
          (unitSourceData side time lower upper) (source_domain side time lower upper))
        (fun time lower upper => localFactor.density_defined _
          (unitSourceAdmitted side time lower upper) (source_domain side time lower upper))
        (fun time lower upper => localFactor.parameterMap_factor
          (unitSourceData side time lower upper) (source_domain side time lower upper))
        (source_defined side) (fun time _ _ => nonzero side time)
        (PhysicalSources.source false side).program (programs.get side) (angularPrograms.get side)
        (admitted side) (program_admitted side) (unit_source_admitted side)
        (physicalObservations.get side) (observations.get side) (frameObservations.get side))

/-- All three whole heads retain their exact original ordered programme words. -/
private theorem word_outputs :
    word_addition.first = RefinementProgram.outputSum
      (Jacobian.Cycle.word.map (fun side => (PhysicalSources.source false side).program)) ∧
    word_addition.second = RefinementProgram.outputSum (Jacobian.Cycle.word.map programs.get) ∧
    word_addition.third = RefinementProgram.outputSum (Jacobian.Cycle.word.map angularPrograms.get) :=
  ⟨word_addition.first_eq, word_addition.second_eq, word_addition.third_eq⟩

end Jacobian.Boundary.PhysicalSources.Relative.Geodesic

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
