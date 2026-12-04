module

import Purelib.Geometry.Surfaces.Implicit.Mesh.Proposal
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Proposal
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section
meta import Purelib.Geometry.Surfaces.Implicit.Mesh.Section
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field

/-! # Keyed mesh of the linear unit-sphere samples on four cone tetrahedra -/

namespace TestPurelib.Geometry.ImplicitLinearMesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Tetrahedron (TriangleSection)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

/-- The outer tetrahedron has one original vertex in each sign triple with positive product. -/
private def outerPositions (corner : Fin 4) : Vector3 Rational :=
  if corner.val = 0 then ⟨2, 2, 2⟩
  else if corner.val = 1 then ⟨2, -2, -2⟩
  else if corner.val = 2 then ⟨-2, 2, -2⟩
  else ⟨-2, -2, 2⟩

/-- The original ambient bank puts the cone apex before the four outer vertices. -/
private def positions : Fin 5 → Vector3 Rational :=
  Fin.cases ⟨0, 0, 0⟩ outerPositions

/-- Read the unit-sphere polynomial at each original ambient vertex. -/
private def values (vertex : Fin 5) : Rational :=
  let point := positions vertex
  point.t * point.t + point.r * point.r + point.s * point.s - 1

/-- The apex is strictly inside the round unit sphere. -/
private theorem apex_negative : values 0 < 0 := by decide +kernel

/-- The four outer vertices all have positive original value. -/
private theorem outer_positive : ∀ corner : Fin 4, 0 < values corner.succ := by decide +kernel

/-- Each original face keeps a cyclic ordering consistent with the other three. -/
private def faces (face : Fin 4) : Stokes.OrientedTriangle 4 :=
  if face.val = 0 then ⟨0, 2, 1⟩
  else if face.val = 1 then ⟨0, 1, 3⟩
  else if face.val = 2 then ⟨0, 3, 2⟩
  else ⟨1, 2, 3⟩

/-- Each ambient tetrahedron cones one original face to the same original apex. -/
private def tetrahedron (face : Fin 4) : Fin 4 → Fin 5 :=
  Fin.cases 0 (fun corner => (SewnPrimitiveFaces.corner (faces face) corner).succ)

/-- The actual original tetrahedral section has one negative vertex and three positive vertices. -/
private theorem cut (face : Fin 4) : TriangleSection (fun index => values (tetrahedron face index)) :=
  ⟨apex_negative, fun corner => outer_positive (SewnPrimitiveFaces.corner (faces face) corner)⟩

/-- Each local section triangle maps its original crossing corners to ambient edge keys. -/
private def source (face : Fin 4) : Fin 3 → EdgeRoot values :=
  EdgeRoot.triangleFace (tetrahedron face) (cut face) true

/-- The proposed vertex is the actual edge from the apex to its original outer vertex. -/
private def rootEdge (vertex : Fin 4) : EdgeRoot values :=
  ⟨⟨0, vertex.succ⟩, apex_negative, outer_positive vertex⟩

/-- The proposal shares each ambient edge's original root across its incident faces. -/
private def proposal : MeshProposal source := ⟨4, rootEdge, faces⟩

/-- The actual assembly closes the four-face mesh and independently counts Euler characteristic two. -/
private def checkedEuler : Bool :=
  match proposal.prepare with
  | .ready mesh => decide (mesh.euler = 2 ∧ mesh.owner.internalEdges.length = 6)
  | _ => false

#guard checkedEuler

/-- A second submitted index with the first edge key is rejected as a duplicate. -/
private def duplicateRejected : Bool :=
  let repeated : MeshProposal source := ⟨4, (fun vertex =>
    if vertex.val = 1 then rootEdge 0 else rootEdge vertex), faces⟩
  match repeated.prepare with
  | .duplicate first last _ => decide (first = 0 ∧ last = 1)
  | _ => false

#guard duplicateRejected

/-- The generated proposal retains the first actual occurrences and closes the same four faces. -/
private def automaticClosed : Bool :=
  let generated := MeshProposal.ofSource source
  let finishes := List.ofFn (fun vertex => (generated.keys vertex).val.finish.val)
  match generated.prepare with
  | .ready mesh =>
    decide (finishes = [1, 3, 2, 4] ∧ mesh.euler = 2 ∧ mesh.owner.internalEdges.length = 6 ∧
      (generated.faces 0).first.val = 0 ∧ (generated.faces 0).second.val = 1 ∧
      (generated.faces 0).third.val = 2)
  | _ => false

#guard automaticClosed

/-- The same builder retains the three unpaired occurrences of one original open face. -/
private def automaticOpen : Bool :=
  let openSource (_ : Fin 1) := source 0
  let generated := MeshProposal.ofSource openSource
  match generated.prepare with
  | .boundary owner _ _ => decide (generated.vertexCount = 3 ∧ owner.boundary.length = 3)
  | _ => false

#guard automaticOpen

end TestPurelib.Geometry.ImplicitLinearMesh
