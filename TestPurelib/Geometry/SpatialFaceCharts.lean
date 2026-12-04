module

import Purelib.Geometry.Space.Face.Chart
import Purelib.Geometry.Surfaces.Triangulation.Spatial
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Geometry.Triangles.Metric.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Mathlib.Data.Nat.Cast.Defs

/-!
# Intrinsic charts of actual rational spatial faces

The mixed-parameter tetrahedron retains its distinct determinants `2` and `5`.
The regular spatial tetrahedron has determinant `48`, without an orthonormal
chart or a chosen root. Degenerate spatial inputs identify the failed face.
-/

namespace TestPurelib.Geometry.SpatialFaceCharts

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast (natCast_eq_fromInt fromInt)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Geometry.Space.Face (Chart)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Algebra.Quadratic
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)

/-- The first rational tetrahedron edge at its origin. -/
private def a : Vector3 Rational := ⟨1, 0, 0⟩

/-- The second rational tetrahedron edge at its origin. -/
private def b : Vector3 Rational := ⟨1, 1, 1⟩

/-- The third rational tetrahedron edge at its origin. -/
private def c : Vector3 Rational := ⟨1, 1, 2⟩

/-- The first original pair has a nonzero cross product. -/
private theorem ab_noncollinear : Vector3.cross a b ≠ ⟨0, 0, 0⟩ := by
  intro zero
  have component := congrArg Vector3.r zero
  change (0 : Rational) * 1 - 1 * 1 = 0 at component
  exact (by decide : (0 : Rational) * 1 - 1 * 1 ≠ 0) component

/-- The second original pair has a nonzero cross product. -/
private theorem ca_noncollinear : Vector3.cross c a ≠ ⟨0, 0, 0⟩ := by
  intro zero
  have component := congrArg Vector3.r zero
  change (2 : Rational) * 1 - 1 * 0 = 0 at component
  exact (by decide : (2 : Rational) * 1 - 1 * 0 ≠ 0) component

/-- Retain the intrinsic chart of the first actual spatial face. -/
private def ab : Chart a b := Chart.ofEdges a b ab_noncollinear

/-- Retain the intrinsic chart of the other actual spatial face. -/
private def ca : Chart c a := Chart.ofEdges c a ca_noncollinear

/-- The first face retains parameter two in its exact Gram cache. -/
theorem ab_determinant : ab.form.determinant = 2 := by
  rewrite [ab.form_eq, Chart.gram_determinant]
  change (0 * 1 - 0 * 1 : Rational) * (0 * 1 - 0 * 1) +
    (0 * 1 - 1 * 1) * (0 * 1 - 1 * 1) + (1 * 1 - 0 * 1) * (1 * 1 - 0 * 1) = 2
  decide

/-- The second face retains parameter five in its exact Gram cache. -/
theorem ca_determinant : ca.form.determinant = 5 := by
  rewrite [ca.form_eq, Chart.gram_determinant]
  change (1 * 0 - 2 * 0 : Rational) * (1 * 0 - 2 * 0) +
    (2 * 1 - 1 * 0) * (2 * 1 - 1 * 0) + (1 * 0 - 1 * 1) * (1 * 0 - 1 * 1) = 5
  decide

/-- Both differently parametrized faces construct their own actual metric corner dissections. -/
theorem mixed_parameter_corners : ab.dissection.first.turn.im = 1 ∧ ca.dissection.first.turn.im = 1 := by
  constructor
  · change (1 - 0 : Rational) * (1 - 0) - (0 - 0) * (0 - 0) = 1
    decide
  · change (1 - 0 : Rational) * (1 - 0) - (0 - 0) * (0 - 0) = 1
    decide

/-- Each actual spatial face has its own lifted half-turn identity in its retained original parameter. -/
theorem mixed_parameter_lifted_sums :
    ab.dissection.liftedSum ab.positive = Lifted.halfTurn ab.positive.2 ∧
      ca.dissection.liftedSum ca.positive = Lifted.halfTurn ca.positive.2 := by
  constructor
  · exact ab.dissection.liftedSum_eq_halfTurn ab.positive
  · exact ca.dissection.liftedSum_eq_halfTurn ca.positive

/-- Every local vector reads its actual spatial quadrance through the retained chart. -/
theorem spatial_quadrance (point : Point Rational) :
    ab.form.quadrance point = (Chart.coordinates a b point).quadrance :=
  ab.quadrance_readback point

/-- The regular rational tetrahedron's original face Gram determinant is forty-eight. -/
theorem regular_tetrahedron_determinant :
    (Chart.gram (⟨0, -2, -2⟩ : Vector3 Rational) ⟨-2, 0, -2⟩).determinant = 48 := by
  rewrite [Chart.gram_determinant]
  change ((-2 * -2 - -2 * 0 : Rational) * (-2 * -2 - -2 * 0) +
    (-2 * -2 - 0 * -2) * (-2 * -2 - 0 * -2) +
      (0 * 0 - -2 * -2) * (0 * 0 - -2 * -2)) = 48
  have cast48 : (48 : Rational) = fromInt 48 := by
    simpa only [Nat.cast_ofNat] using natCast_eq_fromInt 48
  rewrite [cast48]
  decide

/-- The original regular tetrahedron face edges have nonzero cross product. -/
private theorem regular_noncollinear :
    Vector3.cross (⟨0, -2, -2⟩ : Vector3 Rational) ⟨-2, 0, -2⟩ ≠ ⟨0, 0, 0⟩ := by
  intro zero
  have component := congrArg Vector3.r zero
  change (-2 * -2 - 0 * -2 : Rational) = 0 at component
  exact (by decide : (-2 * -2 - 0 * -2 : Rational) ≠ 0) component

/-- Retain the actual intrinsic chart of the original regular spatial tetrahedron face. -/
private def regular : Chart (⟨0, -2, -2⟩ : Vector3 Rational) ⟨-2, 0, -2⟩ :=
  Chart.ofEdges _ _ regular_noncollinear

/-- The retained regular face parameter has the supplied exact factor-four relation to parameter three. -/
private theorem regular_parameter : regular.form.determinant = 4 * 4 * 3 := by
  rewrite [regular.form_eq, Chart.gram_determinant]
  change ((-2 * -2 - -2 * 0 : Rational) * (-2 * -2 - -2 * 0) +
    (-2 * -2 - 0 * -2) * (-2 * -2 - 0 * -2) +
      (0 * 0 - -2 * -2) * (0 * 0 - -2 * -2)) = 4 * 4 * 3
  decide

/-- The exact common-parameter map keeps its actual original regular-face Gram determinant as source index. -/
private def regularMap : Pair.ParameterMap Rational regular.form.determinant 3 :=
  Pair.ParameterMap.ofFactor 4 (by decide) regular_parameter

/-- The actual regular spatial face corner sum evaluates to the lifted half turn in common parameter three. -/
theorem regular_face_common_turn :
    Lifted.transport regularMap (by decide) (by decide) (regular.dissection.liftedSum regular.positive) =
      Lifted.halfTurn (by decide) := by
  rewrite [regular.dissection.liftedSum_eq_halfTurn regular.positive]
  exact Lifted.transport_halfTurn regularMap (by decide) regular.positive.2 (by decide)

/-- Collinear original spatial edges produce a certified degenerate-face outcome. -/
theorem reject_collinear :
    (match Chart.prepare (⟨1, 2, 3⟩ : Vector3 Rational) ⟨2, 4, 6⟩ with
    | .degenerate _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- An original zero edge produces a certified degenerate-face outcome. -/
theorem reject_zero :
    (match Chart.prepare (⟨0, 0, 0⟩ : Vector3 Rational) ⟨1, 2, 3⟩ with
    | .degenerate _ => True
    | _ => False) := by
  change True
  exact True.intro

/-- A position bank for which both original quadrilateral faces are regular. -/
private def validPositions : VectorData (Vector3 Rational) 4 := vectorOfFn fun index =>
  if index.val = 0 then ⟨0, 0, 0⟩ else if index.val = 1 then ⟨1, 0, 0⟩
  else if index.val = 2 then ⟨0, 1, 0⟩ else ⟨0, -1, 0⟩

/-- The same first face is regular, while the second original face is collinear. -/
private def invalidPositions : VectorData (Vector3 Rational) 4 := vectorOfFn fun index =>
  if index.val = 0 then ⟨0, 0, 0⟩ else if index.val = 1 then ⟨1, 0, 0⟩
  else if index.val = 2 then ⟨0, 1, 0⟩ else ⟨2, 0, 0⟩

/-- Both actual faces produce a retained chart bank usable by the original realization. -/
theorem prepare_valid :
    (match Spatial.prepare Quadrilateral.disk validPositions with
    | .charts charts =>
      ((Realization.ofSpatial Quadrilateral.surface validPositions charts).face 0).quadrances 0 =
        (Spatial.edge validPositions (⟨0, 0⟩ : Corner Quadrilateral.disk)).quadrance
    | .degenerate _ _ => False) := by
  exact Realization.ofSpatial_quadrance Quadrilateral.surface validPositions _ 0 0

/-- The first invalid original face is the second face, after the successful first check. -/
theorem prepare_invalid :
    (match Spatial.prepare Quadrilateral.disk invalidPositions with
    | .charts _ => False
    | .degenerate index _ => index.val = 1) := by
  change (1 : Nat) = 1
  rfl

/-- An original triangulation with no faces produces an empty chart bank. -/
theorem prepare_empty :
    (match Spatial.prepare (EdgeCancellation.triangulateFaces (Fin.elim0 : Fin 0 → Stokes.OrientedTriangle 0))
      (VectorData.nil : VectorData (Vector3 Rational) 0) with
    | .charts .nil => True
    | .degenerate index _ => Fin.elim0 index) := by
  change True
  exact True.intro

end TestPurelib.Geometry.SpatialFaceCharts
