module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlay
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Stability
import Purelib.Integration.Partition.Interval.Reading

/-! # Native curvature tags of the paired original overlay triangles -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.Geometry.Surfaces.Triangulation.AffineCut
  (Stage centralPoint centralStep trianglePosition)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {center : Vector3 Rational} {points : Fin 3 → Vector3 Rational}
  {target : OverlapBoundary.Face mesh center} {index : Fin mesh.flat.faceCount}

namespace Projection.Placed

/-- Reweight the already retained original chart at this convex point of its paired overlay triangle.

The original selected face rows are the exact barycentric coordinates
of the placed triangle's corners. Composition with the centered image
keeps this face and its original crossing fiber construction.
-/
@[expose] public def liftAt (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) {weights : Fin 3 → Rational}
    (seed : FaceLift mesh index weights) (source : ConvexWeights) :
    FaceLift mesh index (placed.2.faceCoordinates rows source.val source.property.1 source.property.2).val.val :=
  seed.withWeights (placed.2.faceCoordinates rows source.val source.property.1 source.property.2).val

/-- The new lift uses the same original indexed tetrahedral cell as the retained original chart. -/
public theorem liftAt_cell (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) {weights : Fin 3 → Rational}
    (seed : FaceLift mesh index weights) (source : ConvexWeights) :
    (placed.liftAt rows seed source).cell = seed.cell := (rfl)

/-- Read the original planar seed of the new lift on the exact positive ray of the common overlay point. -/
public theorem liftAt_linearPosition (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) (source : ConvexWeights) :
    let coordinates := placed.2.faceCoordinates rows source.val source.property.1 source.property.2
    0 < centralStep placed.1.original.plane center (trianglePosition points source.val) ∧
      mesh.linearPosition index coordinates.val.val =
        centralPoint placed.1.original.plane center (trianglePosition points source.val) := by
  let coordinates := placed.2.faceCoordinates rows source.val source.property.1 source.property.2
  refine ⟨placed.2.coordinates_step_pos source.val source.property.1 source.property.2, ?_⟩
  rw [mesh.linearPosition_coordinates]
  exact coordinates.property

/-- Retain the original lifted crossing at one convex tag of this common overlay triangle. -/
@[expose] public def nativeCrossingAt (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) {weights : Fin 3 → Rational}
    (seed : FaceLift mesh index weights) (source : ConvexWeights) (extra : Nat) :
    let lift := placed.liftAt rows seed source
    lift.CrossingSample (lift.interiorDepth + extra) :=
  let lift := placed.liftAt rows seed source
  lift.crossingSample (lift.interiorDepth + extra)

/-- The native crossing point is the original seed reweighted by the same placed convex coordinates. -/
public theorem nativeCrossingAt_point (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) {weights : Fin 3 → Rational}
    (seed : FaceLift mesh index weights) (source : ConvexWeights) (extra : Nat) (axis : Fin 3) :
    let native := seed.withWeights (placed.2.faceCoordinates rows source.val source.property.1 source.property.2).val
    (placed.nativeCrossingAt rows seed source extra).point axis =
      (native.crossingSample (native.interiorDepth + extra)).point axis := (rfl)

/-- Evaluate the original curvature density at a common-overlay tag using this original mesh's retained jet.

The local crossing keeps the same original face and cell. The curvature
reader uses that face's saved polynomial gradient and Hessian and the
same original positive auxiliary grid.
-/
@[expose] public def quarterAt (placed : Placed target points)
    (rows : TargetFaceRows mesh index placed.2.targetImage.corner) {spatial extra : Nat}
    {quarter : QuarterPeriod.Quadrature} (original : CurvatureReading mesh spatial extra quarter)
    (source : ConvexWeights) : Rational :=
  let native := original.faceJet index
  let crossing := placed.nativeCrossingAt rows native.1 source extra
  let period := crossing.preparePeriodDensity native.2.2 (Nat.le_add_right _ _)
  Cell.taggedReading quarter.cells period.val

/-- Read a retagged native curvature value using the actual checked rows of the original paired image bank.

The image equation identifies this placement with the exact common-stage
child. The retained rows select the original face and its jet, including
the case of a tag on the boundary of the child triangle.
-/
public def quarterAt_bank {vertices faces : Nat} {owner : Triangulation vertices faces}
    {positions : Fin vertices → Vector3 Rational} {stage : Stage owner positions} {images : TargetImages stage mesh}
    (placed : Placed target points) (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (child : Fin stage.faceCount) (same : images.get child = placed.2.targetImage) {spatial extra : Nat}
    {quarter : QuarterPeriod.Quadrature} (original : CurvatureReading mesh spatial extra quarter)
    (source : ConvexWeights) : Rational :=
  let rows : TargetFaceRows mesh (bank.get child).1.index placed.2.targetImage.corner := fun slot =>
    (congrArg (fun image => image.corner slot) same) ▸ bank.cornerRow ready ⟨child, slot⟩
  placed.quarterAt rows original source

end Projection.Placed

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
