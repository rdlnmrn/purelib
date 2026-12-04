module

public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Topology.Surface.Triangulation.Occurrence.Refinement.Edges
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Fin.Cases
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite height indices of the original triangulation

Every original boundary edge, internal edge cell and face contributes at its
highest vertex. The original vertex index breaks height ties, and the original
corner order breaks ties between repetitions of the same vertex in one face.
-/

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_add sumFin_sub sumFin_swap sumFin_ite_eq sumFin_congr)
open Purelib.Topology.Surface.Triangulation (EdgeCell Corner Gluing Incidence LinkOrder VertexLink)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (cellEdge)

variable {vertexCount faceCount : Nat}
variable {owner : Triangulation vertexCount faceCount}

/-- Choose the higher original vertex, using its original index to order equal heights. -/
private def higher {Entry : Type} (vertex : Entry → Fin vertexCount) (height : Fin vertexCount → Rational)
    (first last : Entry) : Entry :=
  if height (vertex first) < height (vertex last) ∨
      (height (vertex first) = height (vertex last) ∧ (vertex first).val < (vertex last).val) then last else first

/-- The height comparison always selects one of its two original entries. -/
private theorem higher_choice {Entry : Type} (vertex : Entry → Fin vertexCount) (height : Fin vertexCount → Rational)
    (first last : Entry) :
    higher vertex height first last = first ∨ higher vertex height first last = last := by
  unfold higher
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Both original heights are bounded by the selected height. -/
private theorem higher_bounds {Entry : Type} (vertex : Entry → Fin vertexCount) (height : Fin vertexCount → Rational)
    (first last : Entry) :
    height (vertex first) ≤ height (vertex (higher vertex height first last)) ∧
      height (vertex last) ≤ height (vertex (higher vertex height first last)) := by
  unfold higher
  split
  · rename_i selected
    refine ⟨?_, le_rfl⟩
    rcases selected with strict | tied
    · exact strict.le
    · exact tied.1.le
  · rename_i notSelected
    exact ⟨le_rfl, Arithmetic.le_of_not_gt_direct (fun strict => notSelected (Or.inl strict))⟩

/-- An ordered pair of distinct rational heights gives a strict comparison. -/
private theorem lt_of_le_ne {first last : Rational} (ordered : first ≤ last) (different : first ≠ last) :
    first < last :=
  Arithmetic.lt_of_not_ge_direct (fun reverse => different (Basic.le_antisymm _ _ ordered reverse))

/-- The highest vertex of this original edge cell, with ties resolved by the original vertex index. -/
public def highestEdgeVertex (height : Fin vertexCount → Rational) (cell : EdgeCell owner) : Fin vertexCount :=
  let edge := (cellEdge cell)
  higher id height edge.start edge.finish

/-- The selected vertex belongs to the actual edge cell. -/
public theorem highestEdgeVertex_incident (height : Fin vertexCount → Rational) (cell : EdgeCell owner) :
    highestEdgeVertex height cell = (cellEdge cell).start ∨
      highestEdgeVertex height cell = (cellEdge cell).finish :=
  higher_choice id height (cellEdge cell).start (cellEdge cell).finish

/-- The selected original corner of this face is a highest vertex of the original face. -/
public def highestFaceCorner (owner : Triangulation vertexCount faceCount) (height : Fin vertexCount → Rational)
    (face : Fin faceCount) : Corner owner :=
  let vertex (position : Fin 3) := (⟨face, position⟩ : Corner owner).vertex
  ⟨face, higher vertex height (higher vertex height 0 1) 2⟩

/-- The selected corner keeps the same original face occurrence. -/
@[simp] public theorem highestFaceCorner_face (owner : Triangulation vertexCount faceCount)
    (height : Fin vertexCount → Rational) (face : Fin faceCount) :
    (owner.highestFaceCorner height face).face = face :=
  (rfl)

/-- Each corner of the same original face has height at most its selected corner's height. -/
public theorem highestFaceCorner_bounds (owner : Triangulation vertexCount faceCount)
    (height : Fin vertexCount → Rational) (face : Fin faceCount) (position : Fin 3) :
    height (⟨face, position⟩ : Corner owner).vertex ≤ height (owner.highestFaceCorner height face).vertex := by
  let vertex (position : Fin 3) := (⟨face, position⟩ : Corner owner).vertex
  have first := higher_bounds vertex height 0 1
  have last := higher_bounds vertex height (higher vertex height 0 1) 2
  change height (vertex position) ≤ height (vertex (higher vertex height (higher vertex height 0 1) 2))
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · exact first.1.trans last.1
  · exact first.2.trans last.1
  · exact last.2

/-- Counts for any bank whose original entries choose one original vertex each. -/
@[expose] public def countAssigned {entries : Nat} (assign : Fin entries → Fin vertexCount)
    (vertex : Fin vertexCount) : Int :=
  sumFin fun entry => if vertex = assign entry then 1 else 0

/-- The boundary and internal edge banks each contribute one per assigned original cell. -/
@[expose] public def heightEdges (owner : Triangulation vertexCount faceCount) (height : Fin vertexCount → Rational)
    (vertex : Fin vertexCount) : Int :=
  countAssigned (fun index : Fin owner.boundary.length => highestEdgeVertex height (.boundary index)) vertex +
  countAssigned (fun index : Fin owner.internalEdges.length => highestEdgeVertex height (.interior index)) vertex

/-- Every original face contributes at the vertex of its own selected corner. -/
@[expose] public def heightFaces (owner : Triangulation vertexCount faceCount) (height : Fin vertexCount → Rational)
    (vertex : Fin vertexCount) : Int :=
  countAssigned (fun face => (owner.highestFaceCorner height face).vertex) vertex

/-- The finite PL index of an original vertex from its assigned edges and faces. -/
@[expose] public def heightIndex (owner : Triangulation vertexCount faceCount) (height : Fin vertexCount → Rational)
    (vertex : Fin vertexCount) : Int :=
  1 - owner.heightEdges height vertex + owner.heightFaces height vertex

/-- Pointwise equal heights retain the same index at every original vertex. -/
public theorem heightIndex_congr (owner : Triangulation vertexCount faceCount) {first last : Fin vertexCount → Rational}
    (same : ∀ vertex, first vertex = last vertex) (vertex : Fin vertexCount) :
    owner.heightIndex first vertex = owner.heightIndex last vertex := by
  have higher_eq {Entry : Type} (location : Entry → Fin vertexCount) (left right : Entry) :
      higher location first left right = higher location last left right := by
    unfold higher
    rw [same (location left), same (location right)]
  have counts_eq {entries : Nat} (left right : Fin entries → Fin vertexCount)
      (readback : ∀ entry, left entry = right entry) : countAssigned left vertex = countAssigned right vertex :=
    sumFin_congr (fun entry => congrArg (fun assigned => if vertex = assigned then (1 : Int) else 0) (readback entry))
  unfold heightIndex heightEdges heightFaces
  have edges (cell : EdgeCell owner) : highestEdgeVertex first cell = highestEdgeVertex last cell :=
    higher_eq id (cellEdge cell).start (cellEdge cell).finish
  have faces (face : Fin faceCount) :
      (owner.highestFaceCorner first face).vertex = (owner.highestFaceCorner last face).vertex := by
    let locate (position : Fin 3) := (⟨face, position⟩ : Corner owner).vertex
    change locate (higher locate first (higher locate first 0 1) 2) =
      locate (higher locate last (higher locate last 0 1) 2)
    rw [higher_eq locate 0 1, higher_eq locate _ 2]
  rw [counts_eq _ _ (fun _ => edges _), counts_eq _ _ (fun _ => edges _), counts_eq _ _ faces]

/-- Summing integer units over the original finite bank reads its exact length. -/
private theorem sumFin_ones : ∀ entries : Nat, (sumFin fun _ : Fin entries => (1 : Int)) = (entries : Int)
  | 0 => rfl
  | entries + 1 => by
    rw [sumFin_succ]
    change 1 + (sumFin fun _ : Fin entries => (1 : Int)) = (entries + 1 : Nat)
    rw [sumFin_ones entries]
    omega0

/-- Each original bank entry contributes at exactly one vertex. -/
private theorem sumFin_countAssigned {entries : Nat} (assign : Fin entries → Fin vertexCount) :
    sumFin (countAssigned assign) = (entries : Int) := by
  unfold countAssigned
  rw [sumFin_swap (fun vertex entry => if vertex = assign entry then (1 : Int) else 0)]
  calc
    _ = (sumFin fun _ : Fin entries => (1 : Int)) :=
      sumFin_congr fun entry => sumFin_ite_eq (assign entry) (fun _ => 1)
    _ = (entries : Int) := sumFin_ones entries

/-- The sum of the finite PL height indices equals the independent original Euler count.

Each original edge cell and triangle pays at its one selected incident vertex.
The finite sum includes every original vertex, also when its assigned banks
are empty. No manifold, nondegeneracy or strict-height assumption is needed.
-/
public theorem heightIndex_sum (owner : Triangulation vertexCount faceCount) (height : Fin vertexCount → Rational) :
    sumFin (owner.heightIndex height) = owner.eulerCharacteristic := by
  unfold heightIndex
  rw [sumFin_add, sumFin_sub, sumFin_ones]
  unfold heightEdges heightFaces
  rw [sumFin_add, sumFin_countAssigned, sumFin_countAssigned, sumFin_countAssigned]
  unfold eulerCharacteristic
  omega0

/-- At unequal endpoint heights, an assigned original edge is exactly a lower-link vertex.

The edge is kept by its original edge-cell occurrence. Its other endpoint
is strictly below the given vertex, regardless of the representative's direction.
-/
public theorem highestEdgeVertex_eq_iff (height : Fin vertexCount → Rational) (cell : EdgeCell owner)
    (vertex : Fin vertexCount) (different : height (cellEdge cell).start ≠ height (cellEdge cell).finish) :
    highestEdgeVertex height cell = vertex ↔
      ((cellEdge cell).start = vertex ∧ height (cellEdge cell).finish < height vertex) ∨
      ((cellEdge cell).finish = vertex ∧ height (cellEdge cell).start < height vertex) := by
  let first := (cellEdge cell).start
  let last := (cellEdge cell).finish
  change higher id height first last = vertex ↔
    (first = vertex ∧ height last < height vertex) ∨ (last = vertex ∧ height first < height vertex)
  by_cases forward : height first < height last
  · have selected : higher id height first last = last := by
      unfold higher
      exact ite_eq_left (Or.inl forward)
    rw [selected]
    constructor
    · intro equal
      exact Or.inr ⟨equal, equal ▸ forward⟩
    · rintro (⟨equal, backward⟩ | ⟨equal, _⟩)
      · exact False.elim (forward.2 (equal.symm ▸ backward.le))
      · exact equal
  · have selected : higher id height first last = first := by
      unfold higher
      exact ite_eq_right (fun selected => selected.elim forward (fun tied => different tied.1))
    rw [selected]
    have backward := lt_of_le_ne (Arithmetic.le_of_not_gt_direct forward) (Ne.symm different)
    constructor
    · intro equal
      exact Or.inl ⟨equal, equal ▸ backward⟩
    · rintro (⟨equal, _⟩ | ⟨equal, ordered⟩)
      · exact equal
      · exact False.elim (forward (equal.symm ▸ ordered))

/-- A strict maximum at an original corner selects exactly that lower-link edge.

The next and previous vertices of the same corner are the two endpoints of
the link edge. Distinct face labels and distinct vertex heights interpret
the assigned face's occurrence as the strict lower-link condition.
-/
public theorem highestFaceCorner_eq_iff (height : Fin vertexCount → Rational)
    (distinct : Corner.DistinctFaces owner) (strict : Function.Injective height) (corner : Corner owner) :
    owner.highestFaceCorner height corner.face = corner ↔
      height corner.next.vertex < height corner.vertex ∧ height corner.previous.vertex < height corner.vertex := by
  let selected := owner.highestFaceCorner height corner.face
  have nextBound := owner.highestFaceCorner_bounds height corner.face (Corner.nextPosition corner.position)
  have previousBound := owner.highestFaceCorner_bounds height corner.face (Corner.previousPosition corner.position)
  change height corner.next.vertex ≤ height selected.vertex at nextBound
  change height corner.previous.vertex ≤ height selected.vertex at previousBound
  have nextDifferent : height corner.next.vertex ≠ height corner.vertex :=
    fun equal => (Corner.edge_nonloop distinct corner) (strict equal).symm
  have previousDifferent : height corner.previous.vertex ≠ height corner.vertex :=
    fun equal => (Corner.edge_nonloop distinct corner.previous)
      ((strict equal).trans (congrArg Corner.vertex corner.next_previous.symm))
  change selected = corner ↔ _
  constructor
  · intro equal
    rw [equal] at nextBound previousBound
    exact ⟨lt_of_le_ne nextBound nextDifferent, lt_of_le_ne previousBound previousDifferent⟩
  · intro lower
    have sameFace : selected.face = corner.face := highestFaceCorner_face _ _ _
    have currentBound := owner.highestFaceCorner_bounds height corner.face corner.position
    change height corner.vertex ≤ height selected.vertex at currentBound
    rcases Corner.cyclic_positions corner.position selected.position with current | next | previous
    · exact Corner.ext sameFace current
    · have equal : selected = corner.next := Corner.ext sameFace next
      exact False.elim (lower.1.2 (equal ▸ currentBound))
    · have equal : selected = corner.previous := Corner.ext sameFace previous
      exact False.elim (lower.2.2 (equal ▸ currentBound))

/-- A face assigned to a vertex appears as an actual lower edge in its checked link.

The original checked link word supplies the same corner occurrence for the
face. Both adjacent original vertices must lie strictly below the given
vertex. Extra link edges incident to higher vertices do not contribute.
-/
public theorem highestFaceVertex_eq_iff_lowerLink (height : Fin vertexCount → Rational)
    (distinct : Corner.DistinctFaces owner) (strict : Function.Injective height)
    {gluing : Gluing owner} {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : VertexLink checked vertex order) (face : Fin faceCount) :
    (owner.highestFaceCorner height face).vertex = vertex ↔
      ∃ corner : Corner owner, corner ∈ order.corners ∧ corner.face = face ∧
        height corner.next.vertex < height vertex ∧ height corner.previous.vertex < height vertex := by
  let selected := owner.highestFaceCorner height face
  have retained : selected.face = face := owner.highestFaceCorner_face height face
  constructor
  · intro incident
    have same : owner.highestFaceCorner height selected.face = selected := by rw [retained]
    have lower := (highestFaceCorner_eq_iff height distinct strict selected).mp same
    have old : selected.vertex = vertex := incident
    rw [old] at lower
    exact ⟨selected, link.member_of_vertex selected old, retained, lower.1, lower.2⟩
  · rintro ⟨corner, member, occurrence, next, previous⟩
    have incident := link.member_vertex corner member
    have own := (highestFaceCorner_eq_iff height distinct strict corner).mpr
      ⟨incident.symm ▸ next, incident.symm ▸ previous⟩
    rw [occurrence] at own
    exact (congrArg Corner.vertex own).trans incident

end Purelib.Topology.Polygon.Stokes.Triangulation
