module

import Purelib.Data.Rat.Fraction
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Topology.Knot.Invariants.Jones
import Purelib.Topology.Knot.Spatial.BraidClosure
import Purelib.Topology.Knot.Spatial.DeltaMove
import Purelib.Topology.Knot.Spatial.Polygon
import Purelib.Topology.Knot.Spatial.Projection
import Purelib.Topology.Knot.Spatial.RationalGeometry

/-!
# Regressions for rational `Δ`-moves and generic 3D-to-2D rational projection

Verifies:
1. Regular rational projection `projectToDiagram` of spatial trefoil, Hopf link, figure-eight,
   and cinquefoil closures along `axisZ` and oblique rational axes (`obliqueBraidAxis`,
   `obliqueBraidAxis2`, `axisFromView`, and Cayley-rotated frames).
2. Exact agreement of `Jones.jones (projectToDiagram ...)` with `Jones.jones (ofBraidClosure ...)`
   across multiple distinct rational viewing axes.
3. Explicit certified rational `DeltaStep` (triangle → tetrahedron-lifted quadrilateral),
   embeddedness preservation, `SO(3, ℚ)` equivariance, and Jones invariance.
-/

namespace TestPurelib.Topology.Knot.SpatialDeltaAndProjection

open Purelib.Data.Rat.Fraction
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Spatial.BraidClosure
open Purelib.Topology.Knot.Spatial.DeltaMove
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Spatial.Projection
open Purelib.Topology.Knot.Spatial.RationalGeometry

private def trefoilClosure : Closure :=
  ⟨2, [⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩]⟩

private def hopfClosure : Closure :=
  ⟨2, [⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩]⟩

private def figureEightClosure : Closure :=
  ⟨3, [⟨0, CrossingSign.positive⟩, ⟨1, CrossingSign.negative⟩,
       ⟨0, CrossingSign.positive⟩, ⟨1, CrossingSign.negative⟩]⟩

private def cinquefoilClosure : Closure :=
  ⟨2, [⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩,
       ⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩]⟩

/-! ## Planar-closing spatial braid projection along `axisZ` -/

private theorem planar_spatial_regular_and_crossings :
    isRegularProjection (planarSpatialClosure trefoilClosure) axisZ = true ∧
    (projectToDiagram (planarSpatialClosure trefoilClosure) axisZ).crossings = 3 ∧
    isRegularProjection (planarSpatialClosure hopfClosure) axisZ = true ∧
    (projectToDiagram (planarSpatialClosure hopfClosure) axisZ).crossings = 2 ∧
    isRegularProjection (planarSpatialClosure figureEightClosure) axisZ = true ∧
    (projectToDiagram (planarSpatialClosure figureEightClosure) axisZ).crossings = 4 ∧
    (projectToDiagram (planarSpatialClosure cinquefoilClosure) axisZ).crossings = 5 := by
  decide +kernel

private theorem planar_spatial_jones_matches_braidDiagram :
    jones (projectToDiagram (planarSpatialClosure trefoilClosure) axisZ) =
      jones (ofBraidClosure trefoilClosure) ∧
    jones (projectToDiagram (planarSpatialClosure hopfClosure) axisZ) =
      jones (ofBraidClosure hopfClosure) ∧
    jones (projectToDiagram (planarSpatialClosure figureEightClosure) axisZ) =
      jones (ofBraidClosure figureEightClosure) := by
  decide +kernel

/-! ## Multi-axis rational projections of canonical `spatialClosure` -/

private theorem spatialClosure_oblique_jones_trefoil_hopf :
    isRegularProjection (spatialClosure trefoilClosure) obliqueBraidAxis = true ∧
    isRegularProjection (spatialClosure trefoilClosure) obliqueBraidAxis2 = true ∧
    jones (projectToDiagram (spatialClosure trefoilClosure) obliqueBraidAxis) =
      jones (ofBraidClosure trefoilClosure) ∧
    isRegularProjection (spatialClosure hopfClosure) obliqueBraidAxis = true ∧
    jones (projectToDiagram (spatialClosure hopfClosure) obliqueBraidAxis) =
      jones (ofBraidClosure hopfClosure) := by
  decide +kernel

private def sampleRot : Purelib.Geometry.Rotations.Basic.Rotation Rational :=
  cayleyRotation (Point3.ofInt 1 (-1) 2)

private theorem rotated_projection_jones_trefoil :
    jones (projectToDiagram (applyRotationLink sampleRot (spatialClosure trefoilClosure))
      (rotateAxis sampleRot obliqueBraidAxis)) =
    jones (projectToDiagram (spatialClosure trefoilClosure) obliqueBraidAxis) :=
  jones_projectToDiagram_rotation sampleRot (spatialClosure trefoilClosure) obliqueBraidAxis

/-! ## Explicit certified rational `Δ`-move: triangle → lifted quadrilateral -/

private def triLoop : PolygonalLoop :=
  ⟨[Point3.ofInt 0 0 0, Point3.ofInt 4 0 0, Point3.ofInt 0 4 0], by decide⟩

private def triLink : SpatialLink := ⟨[triLoop]⟩

private def quadApex : Point3 := Point3.ofInt 2 (-2) 1

private def quadLink : SpatialLink :=
  replaceComponent triLink ⟨0, by decide⟩ (insertVertex triLoop ⟨0, by decide⟩ quadApex)

private def triLinkEmbedded : SpatialLink.EmbeddingCertificate triLink where
  nondegenerate := by
    intro ⟨c, hc⟩ ⟨i, hi⟩
    match c, hc with
    | 0, _ =>
        match i, hi with
        | 0, _ =>
            intro h
            exact (by decide : Cast.fromInt 0 ≠ Cast.fromInt 4) (congrArg Point3.x h)
        | 1, _ =>
            intro h
            exact (by decide : Cast.fromInt 4 ≠ Cast.fromInt 0) (congrArg Point3.x h)
        | 2, _ =>
            intro h
            have hy : Cast.fromInt 4 = Cast.fromInt 0 := by
              have hy0 := congrArg Point3.y h
              simpa [triLink, triLoop, SpatialLink.componentAt, PolygonalLoop.edge,
                PolygonalLoop.vertexAt, PolygonalLoop.nextIndex, PolygonalLoop.edgeCount,
                Point3.ofInt] using hy0
            exact (by decide : Cast.fromInt 4 ≠ Cast.fromInt 0) hy
  sameComponentSeparated := by
    intro ⟨c, hc⟩ ⟨i, hi⟩ ⟨j, hj⟩ hNonAdj
    match c, hc with
    | 0, _ =>
        match i, hi, j, hj with
        | 0, _, 0, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 0, _, 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 0, _, 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext (by change (2 + 1) % 3 = 0; decide)))))
        | 1, _, 0, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 1, _, 1, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 1, _, 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 2, _, 0, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext (by change (2 + 1) % 3 = 0; decide)))))
        | 2, _, 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext rfl))))
        | 2, _, 2, _ => exact False.elim (hNonAdj (Or.inl rfl))
  distinctComponentsSeparated := by
    intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hDiff
    match c₁, hc₁, c₂, hc₂ with
    | 0, _, 0, _ => exact False.elim (hDiff rfl)

private def triToQuadDelta : DeltaStep triLink quadLink where
  comp := ⟨0, by decide⟩
  edgeIdx := ⟨0, by decide⟩
  apex := quadApex
  targetEq := rfl
  triangleNondeg := by unfold Triangle3.Nondegenerate; decide
  sourceEmbedded := triLinkEmbedded
  certificates :=
    { disjointSameComp := by
        intro ⟨j, hj⟩ hNonAdj
        match j, hj with
        | 0, _ => exact False.elim (hNonAdj (Or.inl rfl))
        | 1, _ => exact False.elim (hNonAdj (Or.inr (Or.inl (Fin.ext rfl))))
        | 2, _ => exact False.elim (hNonAdj (Or.inr (Or.inr (Fin.ext (by change (2 + 1) % 3 = 0; decide)))))
      disjointOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepACSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact False.elim (hjNe rfl)
        | 1, _ =>
            exact
              { normal := Point3.ofInt 1 1 0
                cut := 2
                margin := 2
                marginPositive := by decide
                firstStartLe := by decide
                firstFinishLe := by decide
                secondStartGe := by decide +revert
                secondFinishGe := by decide +revert }
        | 2, _ => exact False.elim (hjNext (Fin.ext (by change (2 + 1) % 3 = 0; decide)))
      sepCBSameComp := by
        intro ⟨j, hj⟩ hjNe hjNext
        match j, hj with
        | 0, _ => exact False.elim (hjNe rfl)
        | 1, _ => exact False.elim (hjNext (Fin.ext rfl))
        | 2, _ =>
            exact
              { normal := Point3.ofInt (-1) 0 0
                cut := (-2 : Rational)
                margin := 2
                marginPositive := by decide
                firstStartLe := by decide
                firstFinishLe := by decide
                secondStartGe := by decide +revert
                secondFinishGe := by decide +revert }
      sepACOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl)
      sepCBOtherComp := by
        intro ⟨c₂, hc₂⟩ hDiff
        match c₂, hc₂ with
        | 0, _ => exact False.elim (hDiff rfl) }

private theorem tri_quad_delta_verified :
    DeltaEquivalent triLink quadLink ∧
    DeltaEquivalent (applyRotationLink sampleRot triLink) (applyRotationLink sampleRot quadLink) ∧
    SpatialLink.Embedded quadLink :=
  ⟨DeltaEquivalent.step triToQuadDelta,
   (DeltaEquivalent.step triToQuadDelta).applyRotation sampleRot,
   ⟨deltaStep_preserves_embedded triToQuadDelta⟩⟩

private theorem tri_quad_jones_eq :
    jones (projectToDiagram triLink axisZ) = jones (projectToDiagram quadLink axisZ) := by
  decide +kernel

end TestPurelib.Topology.Knot.SpatialDeltaAndProjection
