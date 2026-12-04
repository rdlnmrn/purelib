module

import Purelib.Geometry.Surfaces.Triangulation.Spatial.Preparation
import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Spatial
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Vector.Basic
import TestPurelib.Topology.Surface.LoopTorus

/-! Original topology and spatial positions through the whole preparation. -/

namespace TestPurelib.Geometry.SpatialSurfacePreparation

open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Rat.Fraction (Rational)

/-- The original disk's two faces have regular spatial edge pairs. -/
private def positions : VectorData (Vector3 Rational) 4 := vectorOfFn fun index =>
  if index.val = 0 then ⟨0, 0, 0⟩ else if index.val = 1 then ⟨1, 0, 0⟩
  else if index.val = 2 then ⟨0, 1, 0⟩ else ⟨0, -1, 0⟩

/-- The second original face is collinear while the first remains regular. -/
private def collinear : VectorData (Vector3 Rational) 4 := vectorOfFn fun index =>
  if index.val = 0 then ⟨0, 0, 0⟩ else if index.val = 1 then ⟨1, 0, 0⟩
  else if index.val = 2 then ⟨0, 1, 0⟩ else ⟨2, 0, 0⟩

/-- Any successful result exposes the spatial edge readback of its retained realization. -/
theorem retainedReadback {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) vertexCount)
    (points : VectorData (Vector3 Rational) vertexCount) :
    (match Spatial.prepareSurface gluing orders points with
    | .realization _ _ value _ => ∀ index position,
      (value.face index).quadrances position = (Spatial.edge points (⟨index, position⟩ : Corner owner)).quadrance
    | _ => True) := by
  cases Spatial.prepareSurface gluing orders points with
  | realization surface charts value same =>
    intro index position
    cases same
    exact Realization.ofSpatial_quadrance surface points charts index position
  | incidence => exact True.intro
  | link => exact True.intro
  | degenerate => exact True.intro

/-- The public projections retain the actual edge readback for any accepted original input. -/
theorem projectedReadback {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) vertexCount)
    (points : VectorData (Vector3 Rational) vertexCount)
    (accepted : (Spatial.prepareSurface gluing orders points).Accepted) (index : Fin faceCount)
    (position : Fin 3) :
    (((Spatial.prepareSurface gluing orders points).value accepted).face index).quadrances position =
      (Spatial.edge points (⟨index, position⟩ : Corner owner)).quadrance := by
  rewrite [(Spatial.prepareSurface gluing orders points).value_eq accepted]
  exact Realization.ofSpatial_quadrance _ _ _ index position

/-- The original disk is accepted by the same spatial preparation. -/
private theorem validAccepted :
    (Spatial.prepareSurface Quadrilateral.gluing Quadrilateral.orders positions).Accepted := by
  apply Spatial.prepareSurface_accepted _ _ _ Quadrilateral.surface
  decide

/-- The public success projections use the original disk's retained spatial data. -/
theorem projectedValid :
    let result := Spatial.prepareSurface Quadrilateral.gluing Quadrilateral.orders positions
    ((result.value validAccepted).face 0).quadrances 0 =
      (Spatial.edge positions (⟨0, 0⟩ : Corner Quadrilateral.disk)).quadrance :=
  projectedReadback _ _ _ validAccepted 0 0

/-- The actual successful result reads the original edge quadrance from its retained realization. -/
theorem valid :
    (match Spatial.prepareSurface Quadrilateral.gluing Quadrilateral.orders positions with
    | .realization _ _ value _ =>
      (value.face 0).quadrances 0 = (Spatial.edge positions (⟨0, 0⟩ : Corner Quadrilateral.disk)).quadrance
    | _ => False) := by
  exact Realization.ofSpatial_quadrance _ _ _ 0 0

/-- The actual original chart bank yields occurrence matching and retains its exact face bank. -/
theorem occurrenceMatching :
    (match Spatial.prepare Quadrilateral.disk positions with
    | .charts charts =>
      let incidence := OccurrenceIncidence.ofIncidence Quadrilateral.surface.incidence
      let matching := Occurrence.ofSpatial incidence charts
      Occurrence.prepare incidence (Spatial.inputs charts) = .matching matching ∧
        matching.bank = Spatial.faceBank charts ∧
        ∀ index position, (matching.bank.get index).quadrances position =
          (Spatial.edge positions (⟨index, position⟩ : Corner Quadrilateral.disk)).quadrance
    | .degenerate _ _ => False) := by
  constructor
  · exact Occurrence.prepare_of_spatial _ _
  constructor
  · exact Occurrence.ofSpatial_bank _ _
  · exact Spatial.faceBank_quadrance _

/-- The repeated global vertex of the original loop torus produces a degenerate spatial face. -/
theorem loopTorusDegenerate :
    (match Spatial.prepare TestPurelib.Topology.Surface.LoopTorus.owner
      (vectorOfFn fun _ => (⟨0, 0, 0⟩ : Vector3 Rational)) with
    | .degenerate index _ => index.val = 0
    | .charts _ => False) := rfl

/-- The first failed spatial pair is the second original face. -/
theorem degenerate :
    (match Spatial.prepareSurface Quadrilateral.gluing Quadrilateral.orders collinear with
    | .degenerate _ index _ => index.val = 1
    | _ => False) := rfl

/-- An invalid original incidence map is reported before spatial preparation. -/
theorem invalidIncidence :
    (match Spatial.prepareSurface
      (Gluing.ofMaps (owner := Quadrilateral.disk) (fun index => index) (fun index => index))
      Quadrilateral.orders positions with
    | .incidence result _ =>
      (match result with | .endpoints _ _ => True | _ => False)
    | _ => False) := by
  exact True.intro

/-- An invalid submitted link order retains its original vertex diagnostic. -/
theorem invalidLink :
    (match Spatial.prepareSurface Quadrilateral.gluing
      (vectorOfFn fun _ => LinkOrder.path []) positions with
    | .link _ vertex result _ => vertex.val = 0 ∧
      (match result with | .empty _ => True | _ => False)
    | _ => False) := ⟨rfl, True.intro⟩

/-- The empty original topology and position bank produces an empty spatial realization. -/
theorem empty :
    (match Spatial.prepareSurface
      (Gluing.ofMaps (owner := EdgeCancellation.triangulateFaces
        (Fin.elim0 : Fin 0 → Stokes.OrientedTriangle 0)) Fin.elim0 Fin.elim0)
      (vectorOfFn Fin.elim0) (VectorData.nil : VectorData (Vector3 Rational) 0) with
    | .realization _ .nil _ _ => True
    | _ => False) := True.intro

end TestPurelib.Geometry.SpatialSurfacePreparation
