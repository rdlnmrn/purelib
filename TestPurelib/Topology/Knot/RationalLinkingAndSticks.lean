module

import Purelib.Data.Rat.Fraction
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Topology.Knot.Closure.Linking.Scan
import Purelib.Topology.Knot.Diagram.Basic
import Purelib.Topology.Knot.Invariants.Jones
import Purelib.Topology.Knot.Spatial.DeltaMove
import Purelib.Topology.Knot.Spatial.Polygon
import Purelib.Topology.Knot.Spatial.ProjectedLinking
import Purelib.Topology.Knot.Spatial.Projection
import Purelib.Topology.Knot.Spatial.RationalGeometry
import Purelib.Topology.Knot.Spatial.RationalLinking
import Purelib.Topology.Knot.Spatial.StickNumber

/-!
# Regressions for rational 3D cone linking and `≤ 5`-stick / 6-stick trefoil

Verifies:
1. Exact 3D rational `coneLinkingNumber` on linked Hopf squares (`±1`), double-linked loop (`2`),
   unlinked squares (`0`), and zero-linking Whitehead-style loop (`0`), including apex independence
   across 4 distinct rational apexes, symmetry `lk(L₁, L₂) = lk(L₂, L₁)`, agreement with
   `projectedInterLinking` and `Closure.Linking.Scan.signedCrossingSum`, and `SO(3, ℚ)` invariance.
2. Constructive 4-stick and 5-stick `DeltaEquivalent` contractions to rational triangles via
   `fourStick_deltaEquivalent_triangle` and `fiveStick_deltaEquivalent_triangle`.
3. Certified 6-stick integer trefoil (`sixStickTrefoilLink`), embeddedness, minimal 3-crossing
   regular `axisZ` projection, exact Jones polynomial agreement with `3_1`, `countLocalMaxima`,
   and `totalSpreadTurning` values and `SO(3, ℚ)` invariance.
-/

namespace TestPurelib.Topology.Knot.RationalLinkingAndSticks

open Purelib.Data.Rat.Fraction
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Closure.Linking.Scan
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Spatial.DeltaMove
open Purelib.Topology.Knot.Spatial.Polygon
open Purelib.Topology.Knot.Spatial.ProjectedLinking
open Purelib.Topology.Knot.Spatial.Projection
open Purelib.Topology.Knot.Spatial.RationalGeometry
open Purelib.Topology.Knot.Spatial.RationalLinking
open Purelib.Topology.Knot.Spatial.StickNumber

/-! ## Rational 3D cone linking regressions -/

private def hopf1 : PolygonalLoop :=
  ⟨[Point3.ofInt 0 0 0, Point3.ofInt 4 0 0, Point3.ofInt 4 4 0, Point3.ofInt 0 4 0], by decide⟩

private def hopf2 : PolygonalLoop :=
  ⟨[Point3.ofInt 2 2 (-2), Point3.ofInt 2 2 2, Point3.ofInt 6 2 2, Point3.ofInt 6 2 (-2)], by decide⟩

private def hopf2Rev : PolygonalLoop :=
  ⟨[Point3.ofInt 6 2 (-2), Point3.ofInt 6 2 2, Point3.ofInt 2 2 2, Point3.ofInt 2 2 (-2)], by decide⟩

private def unlink2 : PolygonalLoop :=
  ⟨[Point3.ofInt 10 0 0, Point3.ofInt 14 0 0, Point3.ofInt 14 4 0, Point3.ofInt 10 4 0], by decide⟩

private def doubleLoop : PolygonalLoop :=
  ⟨[Point3.ofInt 2 2 (-2), Point3.ofInt 2 2 2, Point3.ofInt 6 2 2, Point3.ofInt 6 2 (-2),
    Point3.ofInt 2 3 (-2), Point3.ofInt 2 3 2, Point3.ofInt 6 3 2, Point3.ofInt 6 3 (-2)], by decide⟩

private def zeroLinkLoop : PolygonalLoop :=
  ⟨[Point3.ofInt 2 1 (-2), Point3.ofInt 2 1 2, Point3.ofInt 2 3 2, Point3.ofInt 2 3 (-2)], by decide⟩

private def apex1 : Point3 := Point3.ofInt 1 1 5
private def apex2 : Point3 := Point3.ofInt (-3) 7 11
private def apex3 : Point3 := Point3.ofInt 5 (-2) (-7)
private def apex4 : Point3 := Point3.ofInt 3 13 2

private theorem cone_linking_apex_and_symmetry :
    coneLinkingNumber apex1 hopf1 hopf2 = 1 ∧
    coneLinkingNumber apex2 hopf1 hopf2 = 1 ∧
    coneLinkingNumber apex3 hopf1 hopf2 = 1 ∧
    coneLinkingNumber apex4 hopf1 hopf2 = 1 ∧
    coneLinkingNumber apex1 hopf2 hopf1 = 1 ∧
    coneLinkingNumber apex2 hopf2 hopf1 = 1 ∧
    coneLinkingNumber apex1 hopf1 hopf2Rev = -1 ∧
    coneLinkingNumber apex2 hopf1 hopf2Rev = -1 ∧
    coneLinkingNumber apex1 hopf1 unlink2 = 0 ∧
    coneLinkingNumber apex1 hopf1 doubleLoop = 2 ∧
    coneLinkingNumber apex2 hopf1 doubleLoop = 2 ∧
    coneLinkingNumber apex1 doubleLoop hopf1 = 2 ∧
    coneLinkingNumber apex1 hopf1 zeroLinkLoop = 0 ∧
    coneLinkingNumber apex2 hopf1 zeroLinkLoop = 0 := by
  decide +kernel

private def hopfClosure : Closure :=
  ⟨2, [⟨0, CrossingSign.positive⟩, ⟨0, CrossingSign.positive⟩]⟩

private theorem cone_linking_matches_projection_and_braid :
    projectedInterLinking hopf1 hopf2 obliqueBraidAxis = -1 ∧
    projectedInterLinking hopf1 hopf2Rev obliqueBraidAxis = 1 ∧
    signedCrossingSum hopfClosure.word (fun i => i) ⟨0, by decide⟩ ⟨1, by decide⟩ = 2 ∧
    coneLinkingNumber apex1 hopf1 hopf2 * 2 =
      signedCrossingSum hopfClosure.word (fun i => i) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  decide +kernel

private def sampleRot : Purelib.Geometry.Rotations.Basic.Rotation Rational :=
  cayleyRotation (Point3.ofInt 1 2 (-1))

private theorem cone_linking_rotation_inv :
    coneLinkingNumber (applyRotation sampleRot apex1)
        (applyRotationLoop sampleRot hopf1) (applyRotationLoop sampleRot hopf2) =
      coneLinkingNumber apex1 hopf1 hopf2 :=
  coneLinkingNumber_rotation sampleRot apex1 hopf1 hopf2

/-! ## Constructive 4-stick and 5-stick `Δ`-contractions and 6-stick trefoil -/

private def q0 : Point3 := Point3.ofInt 0 0 0
private def q1 : Point3 := Point3.ofInt 3 0 0
private def q2 : Point3 := Point3.ofInt 0 3 0
private def q3 : Point3 := Point3.ofInt 0 0 3
private def q4 : Point3 := Point3.ofInt 2 2 (-2)

private theorem sample_fourStick_unknotted :
    DeltaEquivalent (quadLink q0 q1 q2 q3) (triangleLink q0 q2 q3) ∧
      SpatialLink.Embedded (quadLink q0 q1 q2 q3) :=
  fourStick_deltaEquivalent_triangle (by decide)

private theorem sample_fiveStick_generic : FiveStickGeneric q0 q1 q2 q3 q4 where
  w0Ne := by decide
  w1Ne := by decide
  w2Ne := by decide
  w3Ne := by decide
  w4Ne := by decide

private theorem sample_fiveStick_unknotted :
    ∃ (a b c : Point3), Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
      DeltaEquivalent (pentLink q0 q1 q2 q3 q4) (triangleLink a b c) ∧
      SpatialLink.Embedded (pentLink q0 q1 q2 q3 q4) :=
  fiveStick_deltaEquivalent_triangle sample_fiveStick_generic

private theorem sixStickTrefoil_full_check :
    SpatialLink.Embedded sixStickTrefoilLink ∧
    isRegularProjection sixStickTrefoilLink axisZ = true ∧
    (projectToDiagram sixStickTrefoilLink axisZ).crossings = 3 ∧
    jones (projectToDiagram sixStickTrefoilLink axisZ) = jones (ofBraidClosure trefoilClosure) ∧
    jones (projectToDiagram sixStickTrefoilLink axisZ) ≠ 1 :=
  ⟨⟨sixStickTrefoilEmbedded⟩, sixStickTrefoil_certified⟩

private theorem spread_turning_and_local_maxima_check :
    totalSpreadTurning (⟨[q0, q1, q2], by decide⟩) = 2 ∧
    totalSpreadTurning sixStickTrefoilLoop = Cast.fromInt 171663 / Cast.fromInt 48503 ∧
    countLocalMaxima sixStickTrefoilLoop (Point3.ofInt 0 0 1) = 3 ∧
    countLocalMaxima (⟨[q0, q1, q2, q3], by decide⟩) (Point3.ofInt 1 2 5) = 1 := by
  decide +kernel

private theorem spread_turning_rotation_check :
    totalSpreadTurning (applyRotationLoop sampleRot sixStickTrefoilLoop) =
      totalSpreadTurning sixStickTrefoilLoop :=
  totalSpreadTurning_rotation sampleRot sixStickTrefoilLoop

private theorem planarQuad_edge3 {hc hi} :
    ((quadLink (Point3.ofInt 0 0 0) (Point3.ofInt 2 0 0)
      (Point3.ofInt 2 2 0) (Point3.ofInt 0 2 0)).componentAt ⟨0, hc⟩).edge ⟨3, hi⟩ =
    ⟨Point3.ofInt 0 2 0, Point3.ofInt 0 0 0⟩ := by
  have hNext :
      ((quadLink (Point3.ofInt 0 0 0) (Point3.ofInt 2 0 0)
        (Point3.ofInt 2 2 0) (Point3.ofInt 0 2 0)).componentAt ⟨0, hc⟩).nextIndex ⟨3, hi⟩ =
      ⟨0, by change 0 < 4; decide⟩ :=
    Fin.ext (by change (3 + 1) % 4 = 0; decide)
  unfold PolygonalLoop.edge
  rw [hNext]
  rfl

/-- Planar square (completely coplanar, `orient3 = 0`) is still `DeltaEquivalent` to a triangle
via the unconditional `EmbeddingCertificate`-only theorem `fourStick_embedded_deltaEquivalent_triangle`. -/
private def planarQuadCert :
    SpatialLink.EmbeddingCertificate (quadLink (Point3.ofInt 0 0 0) (Point3.ofInt 2 0 0)
      (Point3.ofInt 2 2 0) (Point3.ofInt 0 2 0)) where
  nondegenerate := by
    intro ⟨c, hc⟩ ⟨i, hi⟩
    match c, hc with
    | 0, _ =>
        match i, hi with
        | 0, _ => intro h; exact (by decide : Cast.fromInt 0 ≠ Cast.fromInt 2) (congrArg Point3.x h)
        | 1, _ => intro h; exact (by decide : Cast.fromInt 0 ≠ Cast.fromInt 2) (congrArg Point3.y h)
        | 2, _ => intro h; exact (by decide : Cast.fromInt 2 ≠ Cast.fromInt 0) (congrArg Point3.x h)
        | 3, _ =>
            rw [planarQuad_edge3]
            intro h; exact (by decide : Cast.fromInt 2 ≠ Cast.fromInt 0) (congrArg Point3.y h)
  sameComponentSeparated := by
    intro ⟨c, hc⟩ ⟨i, hi⟩ ⟨j, hj⟩ hNA
    match c, hc with
    | 0, _ =>
        match i, hi, j, hj with
        | 0, _, 0, _ => exact False.elim (hNA (Or.inl rfl))
        | 0, _, 1, _ => exact False.elim (hNA (Or.inr (Or.inl (Fin.ext rfl))))
        | 0, _, 3, _ => exact False.elim (hNA (Or.inr (Or.inr (Fin.ext (by change (3 + 1) % 4 = 0; decide)))))
        | 1, _, 0, _ => exact False.elim (hNA (Or.inr (Or.inr (Fin.ext rfl))))
        | 1, _, 1, _ => exact False.elim (hNA (Or.inl rfl))
        | 1, _, 2, _ => exact False.elim (hNA (Or.inr (Or.inl (Fin.ext rfl))))
        | 2, _, 1, _ => exact False.elim (hNA (Or.inr (Or.inr (Fin.ext rfl))))
        | 2, _, 2, _ => exact False.elim (hNA (Or.inl rfl))
        | 2, _, 3, _ => exact False.elim (hNA (Or.inr (Or.inl (Fin.ext rfl))))
        | 3, _, 0, _ => exact False.elim (hNA (Or.inr (Or.inl (Fin.ext (by change (3 + 1) % 4 = 0; decide)))))
        | 3, _, 2, _ => exact False.elim (hNA (Or.inr (Or.inr (Fin.ext rfl))))
        | 3, _, 3, _ => exact False.elim (hNA (Or.inl rfl))
        | 0, _, 2, _ =>
            exact (⟨Point3.ofInt 0 1 0, Cast.fromInt 0, Cast.fromInt 2, by decide,
              by decide, by decide, by decide, by decide⟩ :
              PlaneSeparation ⟨Point3.ofInt 0 0 0, Point3.ofInt 2 0 0⟩
                ⟨Point3.ofInt 2 2 0, Point3.ofInt 0 2 0⟩)
        | 2, _, 0, _ =>
            exact (⟨Point3.ofInt 0 1 0, Cast.fromInt 0, Cast.fromInt 2, by decide,
              by decide, by decide, by decide, by decide⟩ :
              PlaneSeparation ⟨Point3.ofInt 0 0 0, Point3.ofInt 2 0 0⟩
                ⟨Point3.ofInt 2 2 0, Point3.ofInt 0 2 0⟩).symm
        | 1, _, 3, _ =>
            rw [planarQuad_edge3]
            exact (⟨Point3.ofInt (-1) 0 0, Cast.fromInt (-2), Cast.fromInt 2, by decide,
              by decide, by decide, by decide, by decide⟩ :
              PlaneSeparation ⟨Point3.ofInt 2 0 0, Point3.ofInt 2 2 0⟩
                ⟨Point3.ofInt 0 2 0, Point3.ofInt 0 0 0⟩)
        | 3, _, 1, _ =>
            rw [planarQuad_edge3]
            exact (⟨Point3.ofInt (-1) 0 0, Cast.fromInt (-2), Cast.fromInt 2, by decide,
              by decide, by decide, by decide, by decide⟩ :
              PlaneSeparation ⟨Point3.ofInt 2 0 0, Point3.ofInt 2 2 0⟩
                ⟨Point3.ofInt 0 2 0, Point3.ofInt 0 0 0⟩).symm
  distinctComponentsSeparated := by
    intro ⟨c1, hc1⟩ ⟨c2, hc2⟩ hDiff
    match c1, hc1, c2, hc2 with
    | 0, _, 0, _ => exact False.elim (hDiff rfl)

private theorem planar_fourStick_unknotted_and_bounds :
    (∃ a b c, Triangle3.Nondegenerate ⟨a, b, c⟩ ∧
      DeltaEquivalent (quadLink (Point3.ofInt 0 0 0) (Point3.ofInt 2 0 0)
        (Point3.ofInt 2 2 0) (Point3.ofInt 0 2 0)) (triangleLink a b c)) ∧
    coneLinkingNumber apex1 (reverseLoop hopf1) hopf2 = -coneLinkingNumber apex1 hopf1 hopf2 ∧
    coneLinkingNumber apex1 hopf1 (reverseLoop hopf2) = -coneLinkingNumber apex1 hopf1 hopf2 ∧
    2 * countLocalMaxima sixStickTrefoilLoop (Point3.ofInt 0 0 1) ≤ sixStickTrefoilLoop.edgeCount ∧
    0 ≤ totalSpreadTurning sixStickTrefoilLoop :=
  ⟨fourStick_embedded_deltaEquivalent_triangle planarQuadCert,
   coneLinkingNumber_reverse_left apex1 hopf1 hopf2,
   coneLinkingNumber_reverse_right apex1 hopf1 hopf2,
   countLocalMaxima_le_half sixStickTrefoilLoop (Point3.ofInt 0 0 1),
   totalSpreadTurning_nonneg sixStickTrefoilLoop⟩

end TestPurelib.Topology.Knot.RationalLinkingAndSticks
