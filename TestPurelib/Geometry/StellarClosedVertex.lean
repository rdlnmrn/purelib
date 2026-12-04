module

import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Request
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Request
import Purelib.Geometry.Plane.Metric.Field.Constant
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Data.Rat.Fraction.Literal
meta import Purelib.Data.Rat.Fraction.Literal
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-! # An actual centroid insertion with its original closed vertex defect -/

namespace TestPurelib.Geometry.StellarClosedVertex

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Literal (rationalLiteral)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- The original chart's Euclidean metric. -/
private def metric : Field := Field.constant Gram.euclidean

/-- The original single positively oriented parameter triangle. -/
private def triangle : Triangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, by decide +kernel⟩

/-- The original physical chart uses the same exact coordinates. -/
private def charts : Charts 1 (Point Rational) (fun _ => Field) :=
  ⟨fun _ => triangle, fun _ point => point, fun _ point => point, fun _ => triangle.Contains,
    fun _ => ⟨fun _ inside => inside, fun _ inside => inside, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ => metric⟩

/-- The original three distinct corner indices in positive cyclic order. -/
private def face : Stokes.OrientedTriangle 3 := ⟨0, 1, 2⟩

/-- The original disk has three boundary edges and no internal edges. -/
private def disk : Stokes.Triangulation 3 1 where
  faces := fun _ => face
  boundary := face.boundary
  internalEdges := []
  incidence := .cons _ (.cons _ (.cons _ .nil))

/-- Each corner corresponds to its actual original exterior edge. -/
private def gluing : Gluing disk := Gluing.ofMaps id id

/-- Each original vertex has its singleton boundary path. -/
private def orders : Purelib.Data.Vector (LinkOrder disk) 3 :=
  vectorOfFn fun vertex => LinkOrder.path [Corner.ofCode disk vertex]

/-- The original triangle passes the ordinary checked manifold preparation. -/
private theorem accepted : (Manifold.prepare gluing orders).Accepted := by
  change True
  exact True.intro

/-- The actual checked topology of the original disk. -/
private theorem surface : Manifold gluing orders :=
  Manifold.Preparation.value _ accepted

/-- There is no paired side in the original single triangle. -/
private theorem noMate (first last : Corner disk) (paired : surface.incidence.mate first = some last) : False := by
  have noneAt : ∀ code : Fin 3, surface.incidence.mate (Corner.ofCode disk code) = none := by decide +kernel
  rw [← Corner.ofCode_code first, noneAt] at paired
  cases paired

/-- Start with the actual original disk and its vacuous pairing clocks. -/
private def initial : Mesh disk charts 3 1 :=
  Mesh.initial surface (fun _ _ => 0)
    (fun first last paired => (noMate first last paired).elim)
    (fun first last paired => (noMate first last paired).elim)
    (fun first last paired => (noMate first last paired).elim)

/-- Insert the certified strictly interior centroid into the original face. -/
private def mesh : Mesh disk charts 4 3 :=
  initial.insert 0 (initial.triangles 0).centroid

/-- The unit matrix as an actual invertible rational Jacobian. -/
private def unitMatrix : Matrix2.Invertible Rational := .identity (by decide +kernel)

/-- The original identity map retained as an affine rational program. -/
private def identityMap : RationalMap := RationalMap.Affine.ofMatrix unitMatrix.matrix ⟨0, 0⟩

/-- The actual affine program evaluates to the identity at every rational point. -/
private theorem identity_eval (point : Point Rational) : identityMap.eval point = point := by
  change (RationalMap.Affine.ofMatrix unitMatrix.matrix ⟨0, 0⟩).eval point = point
  rw [RationalMap.Affine.eval]
  apply Point.ext <;>
    dsimp only [unitMatrix, Matrix2.Invertible.identity, Matrix2.identity, transform,
      Purelib.Geometry.Plane.Point.Affine.translationPoint] <;> ring1

/-- Both chart directions of every radial pair carry the genuine identity program. -/
private def seam (reverse : Bool) (edge : Fin mesh.owner.internalEdges.length) : mesh.SeamChange edge reverse :=
  ⟨identityMap, fun point _ _ => ⟨RationalMap.Affine.defined _ _ point, identity_eval point⟩⟩

/-- Every original vertex uses the common Euclidean plane chart. -/
private def common (vertex : Fin 4) : Mesh.VertexChart mesh vertex where
  domain := fun _ => True
  region := fun _ => True
  position := id
  coordinates := id
  chart := ⟨fun _ inside => inside, fun _ inside => inside, fun _ _ => rfl, fun _ _ => rfl⟩
  inside := True.intro
  metric := metric
  expressions := Field.Expressions.ofMetric metric
  admitted := Field.constant_admitted _ Gram.euclidean_positive _

/-- The actual identity Jacobian preserves the Euclidean metric at the original corner. -/
private def cornerTransition (expressions : RationalMap.Expressions identityMap) (corner : Corner mesh.owner) :
    Mesh.CornerTransition corner (common corner.vertex) := by
  let point := mesh.cornerPoint corner
  let allowed := RationalMap.Affine.admitted unitMatrix ⟨0, 0⟩ rfl expressions point
  let datum := RationalMap.Differential.ofPoint expressions point allowed
  have identity := RationalMap.Affine.differential_jacobian unitMatrix.matrix ⟨0, 0⟩ point rfl datum
  refine ⟨identityMap, fun original _ _ => ⟨RationalMap.Affine.defined _ _ original, identity_eval original⟩,
    expressions, allowed, datum, ?_, ?_⟩
  · rw [datum.factor_eq, identity]
    decide +kernel
  · change metric.formAt point = (metric.formAt (common corner.vertex).point).pullback datum.jacobian
    rw [identity]
    change (Field.constant Gram.euclidean).formAt point =
      ((Field.constant Gram.euclidean).formAt (common corner.vertex).point).pullback unitMatrix.matrix
    rw [Field.constant_formAt, Field.constant_formAt]
    apply Gram.eq_of_matrix_eq
    apply Matrix2.ext <;> decide +kernel

/-- One retained identity derivative bank supplies all original vertex transitions. -/
private def program : Mesh.VertexChartProgram mesh :=
  let expressions := RationalMap.Expressions.ofMap identityMap
  ⟨common, cornerTransition expressions⟩

/-- Read the original stellar disk at the requested accuracy, including the actual interior vertex. -/
private def requested (target : Request) : Bool :=
  let saved := mesh.prepareAtlasPeriod 0 (seam false)
  match saved.readRequested (seam true) (some program) target with
  | .paid result =>
    let samples := result.reading.samples
    decide (mesh.surface.interiorVertices = [3] ∧ mesh.owner.internalEdges.length = 3 ∧
      samples.area = 0 ∧ samples.smooth = 0 ∧ (samples.total - 1) ^ 2 < target.targetSq)
  | _ => false

#guard requested (Request.ofPositive 1 (by decide +kernel))
#guard requested (Request.ofPositive (rationalLiteral 1 10000 (Nat.zero_lt_succ 9999)) (by decide +kernel))

end TestPurelib.Geometry.StellarClosedVertex
