module

public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Data.Fin
import Purelib.Data.Fin.Check
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Recover a finite triangulation of a selected original face region -/

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Data.Fin (Check existsDecidable)
open Purelib.Topology.Mesh (EdgeCancellation)
open Purelib.Topology.Polygon.Stokes (Triangulation OrientedTriangle)
open Purelib.Topology.Surface.Sewing

variable {originalVertices originalFaces vertices faces : Nat}
  {owner : Triangulation originalVertices originalFaces}

set_option genInjectivity false in
/-- A proposed compact renumbering and triangulation of the selected original faces. -/
public structure RegionProposal (owner : Triangulation originalVertices originalFaces) (vertices faces : Nat) where
  /-- Each compact vertex reads an actual original vertex. -/
  vertex : Fin vertices → Fin originalVertices
  /-- Each compact face reads an actual original face. -/
  face : Fin faces → Fin originalFaces
  /-- The same original oriented triangles in compact labels. -/
  triangles : Fin faces → OrientedTriangle vertices

namespace RegionProposal

variable (proposal : RegionProposal owner vertices faces) (member : Fin originalFaces → Prop)

/-- All three compact corners read the original oriented triangle at the selected original face. -/
@[expose] public def Matches (index : Fin faces) : Prop :=
  ∀ position : Fin 3, proposal.vertex (SewnPrimitiveFaces.corner (proposal.triangles index) position) =
    SewnPrimitiveFaces.corner (owner.faces (proposal.face index)) position

/-- Every selected original face occurs in the compact bank. -/
@[expose] public def Covers (index : Fin originalFaces) : Prop :=
  member index → ∃ compact, proposal.face compact = index

/-- A compact vertex is used by an actual compact face corner. -/
@[expose] public def Used (index : Fin vertices) : Prop :=
  ∃ face : Fin faces, ∃ position : Fin 3, SewnPrimitiveFaces.corner (proposal.triangles face) position = index

/-- Decide exact original oriented face readback at the three original positions. -/
public instance (index : Fin faces) : Decidable (proposal.Matches index) := by
  unfold Matches
  infer_instance

/-- Decide complete selected original face coverage at the displayed original index. -/
public instance [DecidablePred member] (index : Fin originalFaces) : Decidable (proposal.Covers member index) := by
  unfold Covers
  letI : Decidable (∃ compact, proposal.face compact = index) := existsDecidable faces _
  infer_instance

/-- Decide whether the original local face bank uses this vertex. -/
public instance (index : Fin vertices) : Decidable (proposal.Used index) := by
  unfold Used
  letI (face : Fin faces) :
      Decidable (∃ position : Fin 3, SewnPrimitiveFaces.corner (proposal.triangles face) position = index) :=
    existsDecidable 3 _
  exact existsDecidable faces _

set_option genInjectivity false in
/-- An actual original face region retains its compact original vertex and face names.

Every selected original face is represented once, every compact vertex
is used, and incidence is computed from the same compact triangle bank.
-/
public structure Accepted where
  /-- Compact vertex names are injective. -/
  verticesUnique : Function.Injective proposal.vertex
  /-- Compact face names are injective. -/
  facesUnique : Function.Injective proposal.face
  /-- All displayed original faces belong to the selected region. -/
  inside : ∀ index, member (proposal.face index)
  /-- Each face has the exact selected original orientation. -/
  faceReadback : ∀ index, proposal.Matches index
  /-- Every selected original face is represented. -/
  covers : ∀ index, proposal.Covers member index
  /-- All compact vertices occur in the original region. -/
  used : ∀ index, proposal.Used index
  /-- The exact incidence is derived by finite cancellation. -/
  triangulation : Triangulation vertices faces
  /-- The derived owner consumes the same displayed triangle bank. -/
  incidence_eq : triangulation = EdgeCancellation.triangulateFaces proposal.triangles

set_option genInjectivity false in
/-- A region check returns the first failed original indexing condition or the exact derived region. -/
public inductive Outcome where
  /-- An original vertex label occurs more than once in the proposal. -/
  | vertex (index : Fin vertices) (failed : ¬ ∀ last, proposal.vertex index = proposal.vertex last → index = last)
  /-- An original face label occurs more than once in the proposal. -/
  | face (index : Fin faces) (failed : ¬ ∀ last, proposal.face index = proposal.face last → index = last)
  /-- An original face of the proposal is outside the selected region. -/
  | outside (index : Fin faces) (failed : ¬ member (proposal.face index))
  /-- The compact face fails exact original oriented readback. -/
  | readback (index : Fin faces) (failed : ¬ proposal.Matches index)
  /-- A selected original face is absent. -/
  | absent (index : Fin originalFaces) (failed : ¬ proposal.Covers member index)
  /-- A compact vertex is unused by all selected original faces. -/
  | unused (index : Fin vertices) (failed : ¬ proposal.Used index)
  /-- The exact compact owner is computed from all the selected original triangles. -/
  | accepted (saved : Accepted proposal member)

/-- Verify the original region and compute its compact triangulation once. -/
public def check [DecidablePred member] : Outcome proposal member :=
  match Check.check (fun index => ∀ last, proposal.vertex index = proposal.vertex last → index = last) with
  | .invalid index failed => .vertex index failed
  | .valid vertexUnique =>
    match Check.check (fun index => ∀ last, proposal.face index = proposal.face last → index = last) with
    | .invalid index failed => .face index failed
    | .valid faceUnique =>
      match Check.check (fun index => member (proposal.face index)) with
      | .invalid index failed => .outside index failed
      | .valid inside =>
        match Check.check proposal.Matches with
        | .invalid index failed => .readback index failed
        | .valid reads =>
          match Check.check (proposal.Covers member) with
          | .invalid index failed => .absent index failed
          | .valid covers =>
            match Check.check proposal.Used with
            | .invalid index failed => .unused index failed
            | .valid used =>
              .accepted ⟨vertexUnique, faceUnique, inside, reads, covers, used,
                EdgeCancellation.triangulateFaces proposal.triangles, rfl⟩

end RegionProposal
end Purelib.Topology.Surface.Triangulation
