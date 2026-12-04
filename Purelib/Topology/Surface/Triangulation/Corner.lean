module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Nat.Division
import Purelib.Data.Fin.Check
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original triangle corner occurrences

A corner retains its bounded face and cyclic position in one original
triangulation. Its vertex uses the existing owned triangle-corner selector.
The row-major code and inverse give an exact enumeration of all occurrences;
equal global vertices do not identify their different original corners.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Data.Nat

variable {vertexCount faceCount : Nat}

set_option genInjectivity false in
/-- A bounded original face and cyclic corner position in the same retained triangulation. -/
structure Corner (owner : Stokes.Triangulation vertexCount faceCount) where
  /-- The original bounded face occurrence. -/
  face : Fin faceCount
  /-- The original cyclic corner position within that face. -/
  position : Fin 3
deriving @[expose] DecidableEq

constructive_injectivity Corner

namespace Corner

variable {owner : Stokes.Triangulation vertexCount faceCount}

/-- The original bounded face and position determine the corner occurrence. -/
@[ext] theorem ext {left right : Corner owner} (face : left.face = right.face)
    (position : left.position = right.position) : left = right := by
  cases left
  cases right
  cases face
  cases position
  rfl

/-- Read the actual global vertex through the original face and existing triangle-corner selector. -/
@[expose] def vertex (corner : Corner owner) : Fin vertexCount :=
  SewnPrimitiveFaces.corner (owner.faces corner.face) corner.position

/-- Advance one cyclic position in the original three-corner face. -/
@[expose] def nextPosition (position : Fin 3) : Fin 3 :=
  if position.val = 0 then 1 else if position.val = 1 then 2 else 0

/-- Retreat one cyclic position in the original three-corner face. -/
@[expose] def previousPosition (position : Fin 3) : Fin 3 :=
  if position.val = 0 then 2 else if position.val = 1 then 0 else 1

/-- Advancing after retreating restores the original cyclic position. -/
theorem next_previous_position : ∀ position : Fin 3, nextPosition (previousPosition position) = position := by decide

/-- Retreating after advancing restores the original cyclic position. -/
theorem previous_next_position : ∀ position : Fin 3, previousPosition (nextPosition position) = position := by decide

/-- Two advances give the exact original preceding cyclic position. -/
theorem next_next_position : ∀ position : Fin 3,
    nextPosition (nextPosition position) = previousPosition position := by decide

/-- Two retreats give the exact original following cyclic position. -/
theorem previous_previous_position : ∀ position : Fin 3,
    previousPosition (previousPosition position) = nextPosition position := by decide

/-- Every original position is the selected cyclic position, its successor or its predecessor. -/
theorem cyclic_positions : ∀ selected position : Fin 3,
    position = selected ∨ position = nextPosition selected ∨ position = previousPosition selected := by decide

/-- Three advances restore the original corner position. -/
theorem next_position_cycle : ∀ position : Fin 3,
    nextPosition (nextPosition (nextPosition position)) = position := by decide

/-- A corner position is distinct from its next position. -/
theorem next_position_ne : ∀ position : Fin 3, nextPosition position ≠ position := by decide

/-- The remaining position differs from both positions of the outgoing edge. -/
theorem previous_position_ne : ∀ position : Fin 3,
    previousPosition position ≠ position ∧ previousPosition position ≠ nextPosition position := by decide

/-- Move to the next corner while retaining the same original face owner. -/
@[expose] def next (corner : Corner owner) : Corner owner := ⟨corner.face, nextPosition corner.position⟩

/-- Move to the previous corner while retaining the same original face owner. -/
@[expose] def previous (corner : Corner owner) : Corner owner := ⟨corner.face, previousPosition corner.position⟩

/-- Advancing after retreating restores the original corner occurrence. -/
theorem next_previous (corner : Corner owner) : corner.previous.next = corner :=
  ext rfl (next_previous_position corner.position)

/-- Retreating after advancing restores the original corner occurrence. -/
theorem previous_next (corner : Corner owner) : corner.next.previous = corner :=
  ext rfl (previous_next_position corner.position)

/-- Advancing twice reaches the same original corner's previous occurrence. -/
theorem next_next (corner : Corner owner) : corner.next.next = corner.previous :=
  ext rfl (next_next_position corner.position)

/-- Retreating twice reaches the same original corner's next occurrence. -/
theorem previous_previous (corner : Corner owner) : corner.previous.previous = corner.next :=
  ext rfl (previous_previous_position corner.position)

/-- Three advances restore the same original face and corner position. -/
theorem next_cycle (corner : Corner owner) : corner.next.next.next = corner :=
  ext rfl (next_position_cycle corner.position)

/-- The outgoing edge reads the original corner and its actual next corner without identifying their occurrences. -/
@[expose] def edge (corner : Corner owner) : Stokes.OrientedEdge vertexCount :=
  ⟨corner.vertex, corner.next.vertex⟩

/-- Encode the original face and corner position in their exact row-major finite occurrence bank. -/
@[expose] def code (corner : Corner owner) : Fin (faceCount * 3) :=
  ⟨corner.face.val * 3 + corner.position.val, by
    have faceBound := corner.face.isLt
    have positionBound := corner.position.isLt
    omega0⟩

/-- Decode a bounded row-major index to its original bounded face and cyclic position. -/
@[expose] def ofCode (owner : Stokes.Triangulation vertexCount faceCount) (index : Fin (faceCount * 3)) :
    Corner owner :=
  { face := ⟨index.val / 3, by
      have balance := Division.mod_add_div index.val 3
      have bound := index.isLt
      omega0⟩
    position := ⟨index.val % 3, Nat.mod_lt index.val (by decide)⟩ }

/-- Decoding the code recovers the original corner occurrence and both retained indices. -/
theorem ofCode_code (corner : Corner owner) : ofCode owner corner.code = corner := by
  apply ext
  · apply Fin.ext
    change (corner.face.val * 3 + corner.position.val) / 3 = corner.face.val
    rewrite [Nat.mul_comm corner.face.val 3, Division.mul_add_div (by decide),
      Division.div_eq_of_lt corner.position.isLt, Nat.add_zero]
    rfl
  · apply Fin.ext
    change (corner.face.val * 3 + corner.position.val) % 3 = corner.position.val
    rewrite [Nat.mul_comm corner.face.val 3, Remainder.mul_add_mod, Remainder.mod_eq_of_lt corner.position.isLt]
    rfl

/-- Encoding the decoded bounded position recovers that same occurrence-bank index. -/
theorem code_ofCode (owner : Stokes.Triangulation vertexCount faceCount) (index : Fin (faceCount * 3)) :
    (ofCode owner index).code = index := by
  apply Fin.ext
  change index.val / 3 * 3 + index.val % 3 = index.val
  rewrite [Nat.mul_comm (index.val / 3) 3, Nat.add_comm]
  exact Division.mod_add_div index.val 3

/-- Distinct original corner occurrences have distinct codes, including corners with equal global vertex labels. -/
theorem code_injective (left right : Corner owner) (same : left.code = right.code) : left = right :=
  left.ofCode_code.symm.trans ((congrArg (ofCode owner) same).trans right.ofCode_code)

/-- Corner coding and decoding form an all-input enumeration of the original face-corner bank. -/
theorem code_bijective (owner : Stokes.Triangulation vertexCount faceCount) :
    (∀ corner : Corner owner, ofCode owner corner.code = corner) ∧
      (∀ index : Fin (faceCount * 3), (ofCode owner index).code = index) :=
  ⟨ofCode_code, code_ofCode owner⟩

/-- The original three vertices of every face have pairwise distinct labels. -/
@[expose] def DistinctFaces (owner : Stokes.Triangulation vertexCount faceCount) : Prop :=
  ∀ face, (owner.faces face).first ≠ (owner.faces face).second ∧
    (owner.faces face).second ≠ (owner.faces face).third ∧ (owner.faces face).third ≠ (owner.faces face).first

/-- An original face with distinct vertex labels has an injective owned corner selector. -/
theorem vertex_injective (distinct : DistinctFaces owner) (face : Fin faceCount)
    (left right : Fin 3) (same : SewnPrimitiveFaces.corner (owner.faces face) left =
      SewnPrimitiveFaces.corner (owner.faces face) right) : left = right := by
  have leftCases : left = 0 ∨ left = 1 ∨ left = 2 := by
    have bound := left.isLt
    by_cases zero : left.val = 0
    · exact .inl (Fin.ext zero)
    · by_cases one : left.val = 1
      · exact .inr (.inl (Fin.ext one))
      · exact .inr (.inr (Fin.ext (by omega0)))
  have rightCases : right = 0 ∨ right = 1 ∨ right = 2 := by
    have bound := right.isLt
    by_cases zero : right.val = 0
    · exact .inl (Fin.ext zero)
    · by_cases one : right.val = 1
      · exact .inr (.inl (Fin.ext one))
      · exact .inr (.inr (Fin.ext (by omega0)))
  rcases leftCases with left | left | left <;> rcases rightCases with right | right | right <;>
    cases left <;> cases right
  · rfl
  · exact False.elim ((distinct face).1 same)
  · exact False.elim ((distinct face).2.2 same.symm)
  · exact False.elim ((distinct face).1 same.symm)
  · rfl
  · exact False.elim ((distinct face).2.1 same)
  · exact False.elim ((distinct face).2.2 same)
  · exact False.elim ((distinct face).2.1 same.symm)
  · rfl

/-- A distinct original face gives a non-loop outgoing edge at every retained corner occurrence. -/
theorem edge_nonloop (distinct : DistinctFaces owner) (corner : Corner owner) : corner.vertex ≠ corner.next.vertex := by
  intro same
  exact next_position_ne corner.position (vertex_injective distinct corner.face corner.position
    (nextPosition corner.position) same).symm

/-- Oppositely oriented non-loop edge occurrences in distinct-vertex faces have different original face parents. -/
theorem edge_reverse_face_ne (distinct : DistinctFaces owner) (first second : Corner owner)
    (reversed : second.edge = first.edge.reverse) : second.face ≠ first.face := by
  intro sameFace
  have start := congrArg Stokes.OrientedEdge.start reversed
  have finish := congrArg Stokes.OrientedEdge.finish reversed
  change second.vertex = first.next.vertex at start
  change second.next.vertex = first.vertex at finish
  have firstPosition : second.position = nextPosition first.position := by
    apply vertex_injective distinct first.face second.position (nextPosition first.position)
    change SewnPrimitiveFaces.corner (owner.faces second.face) second.position = _ at start
    rewrite [sameFace] at start
    exact start
  have secondPosition : nextPosition second.position = first.position := by
    apply vertex_injective distinct first.face (nextPosition second.position) first.position
    change SewnPrimitiveFaces.corner (owner.faces second.face) (nextPosition second.position) = _ at finish
    rewrite [sameFace] at finish
    exact finish
  rewrite [firstPosition, next_next_position] at secondPosition
  exact (previous_position_ne first.position).1 secondPosition

end Corner

end Purelib.Topology.Surface.Triangulation

public section

namespace Purelib.Topology.Surface.Triangulation.Corner

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.Data.Fin (Check)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

/-- An original corner retains its selected face and its actual global vertex. -/
abbrev AtFaceVertex (owner : Stokes.Triangulation vertexCount faceCount)
    (face : Fin faceCount) (vertex : Fin vertexCount) :=
  { corner : Corner owner // corner.face = face ∧ corner.vertex = vertex }

/-- Construct the original corner of an incident face by checking its three retained vertex labels.

The original finite checker supplies the bounded position; genuine face
incidence rules out its all-absent branch. No physical query, chart,
point, curve, link order or inverse-coordinate cache is evaluated.
-/
def ofFaceVertex (face : Fin faceCount) (vertex : Fin vertexCount)
    (incident : ∃ position : Fin 3, (⟨face, position⟩ : Corner owner).vertex = vertex) :
    AtFaceVertex owner face vertex :=
  match Check.check (fun position : Fin 3 => (⟨face, position⟩ : Corner owner).vertex ≠ vertex) with
  | .valid absent => False.elim (by
      rcases incident with ⟨position, same⟩
      exact absent position same)
  | .invalid position notDifferent =>
      ⟨⟨face, position⟩, rfl, by
        by_cases same : (⟨face, position⟩ : Corner owner).vertex = vertex
        · exact same
        · exact False.elim (notDifferent same)⟩

/-- The constructed occurrence retains the same supplied bounded original face. -/
theorem ofFaceVertex_face (face : Fin faceCount) (vertex : Fin vertexCount)
    (incident : ∃ position : Fin 3, (⟨face, position⟩ : Corner owner).vertex = vertex) :
    (ofFaceVertex face vertex incident).val.face = face :=
  (ofFaceVertex face vertex incident).property.1

/-- The constructed occurrence reads the supplied vertex through its original triangle label. -/
theorem ofFaceVertex_vertex (face : Fin faceCount) (vertex : Fin vertexCount)
    (incident : ∃ position : Fin 3, (⟨face, position⟩ : Corner owner).vertex = vertex) :
    (ofFaceVertex face vertex incident).val.vertex = vertex :=
  (ofFaceVertex face vertex incident).property.2

/-- Distinct original face labels identify the complete retained corner returned by incident-face construction.

Any supplied original corner at the same face and vertex is exactly the
constructed value, including its bounded position and ownership proofs.
The equality uses the original vertex-selector injectivity; no second
finite search or physical query is performed.
-/
theorem ofFaceVertex_factory (distinct : DistinctFaces owner)
    (face : Fin faceCount) (vertex : Fin vertexCount)
    (incident : ∃ position : Fin 3, (⟨face, position⟩ : Corner owner).vertex = vertex)
    (retained : AtFaceVertex owner face vertex) :
    ofFaceVertex face vertex incident = retained := by
  let actual := ofFaceVertex face vertex incident
  apply Subtype.ext
  apply Corner.ext (actual.property.1.trans retained.property.1.symm)
  apply vertex_injective distinct face
  have same := actual.property.2.trans retained.property.2.symm
  change SewnPrimitiveFaces.corner (owner.faces actual.val.face) actual.val.position =
    SewnPrimitiveFaces.corner (owner.faces retained.val.face) retained.val.position at same
  rewrite [actual.property.1, retained.property.1] at same
  exact same

end Purelib.Topology.Surface.Triangulation.Corner

end
