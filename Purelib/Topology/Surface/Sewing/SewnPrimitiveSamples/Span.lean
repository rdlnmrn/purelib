module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing.Span

/-! # Closed-cut primitive magnitude from fixed local span budgets -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingTree (SewnPatch)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing.CutPatch.Assembly (sample_normSq_sub_le)

variable {vertexCount faceCount : Nat} {faces : Fin faceCount → OrientedTriangle vertexCount}
  {patch : SewnPatch faces} {localValues : Fin faceCount → PrimitiveValues 3}

set_option cleanup.letToHave false in
/-- The original cached sample can be bounded by the actual face count and a preselected local span.

Values are read relative to the cut's own anchor. The bound depends on the
source increments of the original triangles and the exact assembly, so
choosing it does not require reading the constructed sewn sample.
-/
public theorem build_relative_normSq_le {localSpan : Rational}
    (paid : ∀ face first last, coordinateLength (localValues face last - localValues face first) ≤ localSpan)
    (vertex : Fin patch.cut.count) :
    let sample := CachedSample.build patch localValues
    normSq (sample.sewn.values vertex - sample.sewn.values patch.cut.anchor) ≤
      ((patch.faceIndices.length : Rational) * localSpan) ^ 2 :=
  sample_normSq_sub_le patch.assembly paid patch.cut.anchor vertex

end Purelib.Topology.Surface.Sewing.SewnPrimitiveSamples.CachedSample
