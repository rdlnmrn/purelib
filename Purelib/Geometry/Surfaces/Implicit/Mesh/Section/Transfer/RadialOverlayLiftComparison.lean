module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLift
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.AffineOffset.Comparison
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.TangentComparisonBounds
import Purelib.Tactic.Ring

/-! # Paired native jet allowances at an original common-overlay tag -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.Arithmetic (addConstant sub)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.AffineCut (centralPoint centralStep trianglePosition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights)
open FaceLift.CrossingSample (AffinePair affinePair_displacement coordinate_add coordinate_scale)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation}
  {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {beforeTarget : OverlapBoundary.Face first center} {afterTarget : OverlapBoundary.Face last center}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat}
  {firstQuarter lastQuarter : QuarterPeriod.Quadrature}

/-- Compute the original ambient enclosure and signed jet-comparison geometry from both native overlay lifts.

Both parameter rows are the original retained placements of the same
overlay triangle. Each crossing keeps its own physical fiber, original
derivative bank and finite depth.
-/
public def affinePairAt (before : Placed beforeTarget points) (after : Placed afterTarget points)
    (firstRows : TargetFaceRows first firstIndex before.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex after.2.targetImage.corner)
    (firstReading : CurvatureReading first firstSpatial firstExtra firstQuarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra lastQuarter) (tag : ConvexWeights) :
    let a := before.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra
    let b := after.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra
    AffinePair a b :=
  let a := before.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra
  let b := after.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra
  a.affinePair b

/-- The common ray shifts the two original signed native displacement intervals by its exact step gap.

Each interval describes the actual displacement of one native lift from
its affine seed. For two placements of a common convex tag, the
difference of those affine seeds is along the exact same source ray.
-/
public theorem affinePairAt_displacement (before : Placed beforeTarget points)
    (after : Placed afterTarget points) (firstRows : TargetFaceRows first firstIndex before.2.targetImage.corner)
    (lastRows : TargetFaceRows last lastIndex after.2.targetImage.corner)
    (firstReading : CurvatureReading first firstSpatial firstExtra firstQuarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra lastQuarter) (tag : ConvexWeights) (axis : Fin 3) :
    let a := before.nativeCrossingAt firstRows (firstReading.faceJet firstIndex).1 tag firstExtra
    let b := after.nativeCrossingAt lastRows (lastReading.faceJet lastIndex).1 tag lastExtra
    let source := trianglePosition points tag.val
    let firstStep := centralStep before.1.original.plane center source
    let lastStep := centralStep after.1.original.plane center source
    (before.affinePairAt after firstRows lastRows firstReading lastReading tag).displacement axis =
      addConstant (sub (b.affinePointOffsets axis) (a.affinePointOffsets axis))
        ((lastStep - firstStep) * spatialCoordinate (Vector3.displacement center source) axis) := by
  intro a b source firstStep lastStep
  unfold affinePairAt
  rw [affinePair_displacement]
  have firstRay := (before.liftAt_linearPosition firstRows tag).2
  have lastRay := (after.liftAt_linearPosition lastRows tag).2
  rw [firstRay, lastRay]
  apply congrArg (addConstant _)
  unfold centralPoint
  rw [coordinate_add, coordinate_add, coordinate_scale, coordinate_scale]
  unfold lastStep firstStep source
  ring1

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.Projection.Placed
