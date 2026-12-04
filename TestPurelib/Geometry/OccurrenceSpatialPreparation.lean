module

import Purelib.Geometry.Surfaces.Triangulation.Occurrence.SpatialPreparation
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Vector.Basic

/-! # Original spatial occurrence preparation -/

namespace TestPurelib.Geometry.OccurrenceSpatialPreparation

open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Rat.Fraction (Rational)

/-- The two original faces have regular spatial edge pairs. -/
private def positions : VectorData (Vector3 Rational) 4 := vectorOfFn fun index =>
  if index.val = 0 then ⟨0, 0, 0⟩ else if index.val = 1 then ⟨1, 0, 0⟩
  else if index.val = 2 then ⟨0, 1, 0⟩ else ⟨0, -1, 0⟩

/-- The second original face is degenerate. -/
private def collinear : VectorData (Vector3 Rational) 4 := vectorOfFn fun index =>
  if index.val = 0 then ⟨0, 0, 0⟩ else if index.val = 1 then ⟨1, 0, 0⟩
  else if index.val = 2 then ⟨0, 1, 0⟩ else ⟨2, 0, 0⟩

/-- The original disk succeeds and retains its chart-derived edge quadrances. -/
theorem valid :
    (match Occurrence.prepareSpatial Quadrilateral.gluing Quadrilateral.orders positions with
    | .surface _ surface _ =>
      ∀ index position, (surface.matching.bank.get index).quadrances position =
        (Spatial.edge positions (⟨index, position⟩ : Corner Quadrilateral.disk)).quadrance
    | _ => False) := by
  intro index position
  exact Spatial.faceBank_quadrance _ index position

/-- The refined realization uses the retained original bank and subdivisions. -/
theorem refinedBank :
    (match Occurrence.prepareSpatial Quadrilateral.gluing Quadrilateral.orders positions with
    | .surface _ surface _ => surface.realization.bank =
        Occurrence.Refinement.bank surface.incidence surface.matching.bank surface.locals
    | _ => False) := by
  exact Occurrence.Refinement.realization_bank_eq _ _ _ _ _

/-- Each refined child reads the original face of its parent corner. -/
theorem parentFace :
    (match Occurrence.prepareSpatial Quadrilateral.gluing Quadrilateral.orders positions with
    | .surface _ surface _ => ∀ corner side, surface.parentFace
        (OccurrenceRefinement.child corner side) = corner.face
    | _ => False) := by
  intro corner side
  exact OccurrenceRefinement.parentFace_child corner side

/-- A failed incidence precedes chart preparation. -/
theorem invalidIncidence :
    (match Occurrence.prepareSpatial
      (Gluing.ofMaps (owner := Quadrilateral.disk) (fun index => index) (fun index => index))
      Quadrilateral.orders positions with
    | .incidence (.endpoints _ _) _ => True
    | _ => False) := True.intro

/-- An empty submitted order reports its original vertex. -/
theorem invalidLink :
    (match Occurrence.prepareSpatial Quadrilateral.gluing
      (vectorOfFn fun _ => LinkOrder.path []) positions with
    | .link _ vertex (.empty _) _ => vertex.val = 0
    | _ => False) := rfl

/-- Degeneracy reports the second original face. -/
theorem degenerate :
    (match Occurrence.prepareSpatial Quadrilateral.gluing Quadrilateral.orders collinear with
    | .degenerate _ _ index _ => index.val = 1
    | _ => False) := rfl

/-- Empty original inputs succeed with the empty chart bank. -/
theorem empty :
    (match Occurrence.prepareSpatial
      (Gluing.ofMaps (owner := EdgeCancellation.triangulateFaces
        (Fin.elim0 : Fin 0 → Stokes.OrientedTriangle 0)) Fin.elim0 Fin.elim0)
      (vectorOfFn Fin.elim0) (VectorData.nil : VectorData (Vector3 Rational) 0) with
    | .surface .nil _ _ => True
    | _ => False) := True.intro

end TestPurelib.Geometry.OccurrenceSpatialPreparation
