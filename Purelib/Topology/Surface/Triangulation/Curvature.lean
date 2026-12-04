module

public import Purelib.Topology.Surface.Triangulation.Corners
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.Map
import Purelib.Data.List.Filter
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Tactic.Ring

/-!
# Rational incidence curvature of original triangulated surfaces

Each original corner contributes the reciprocal of its positive original face
degree. The incident edge list uses the retained outgoing corner slots and,
for a boundary path, its actual incoming boundary cell. The resulting rational
weights sum to the original Euler characteristic from exact occurrence counts.
They are topological weights; no metric corner or numerical angle is used.
-/

public section

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra
open Purelib.Algebra.Ring
open Purelib.Data.Rat

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

namespace Corner

/-- Read the degree of an original face from its actual original cyclic corner enumeration. -/
@[expose] def faceDegree (owner : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount) : Nat :=
  (faceEnumeration owner face).length

/-- Every original triangulation face has exactly three retained cyclic corner occurrences. -/
theorem faceDegree_eq (owner : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount) :
    faceDegree owner face = 3 := OfFn.Basic.length_ofFn

/-- Every retained original face degree is strictly positive. -/
theorem faceDegree_positive (owner : Stokes.Triangulation vertexCount faceCount) (face : Fin faceCount) :
    0 < faceDegree owner face := by
  rewrite [faceDegree_eq]
  decide

/-- An original corner receives the exact rational reciprocal share of its same parent face degree. -/
@[expose] def incidenceShare (corner : Corner owner) : Rational := 1 / (faceDegree owner corner.face : Rational)

/-- Every original triangle corner has its exact one-third face share. -/
theorem incidenceShare_eq (corner : Corner owner) : corner.incidenceShare = 1 / 3 := by
  dsimp only [incidenceShare]
  rewrite [faceDegree_eq]
  rfl

end Corner

namespace OccurrenceIncidence

variable {orders : Fin vertexCount → LinkOrder owner}

/-- Enumerate the actual original edge occurrences at a vertex from its same retained link order. -/
@[expose] def vertexEdges (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount) : List (Slot owner) :=
  let outgoing := (orders vertex).corners.map checked.slot
  if boundary : (orders vertex).closed = false then
    .boundary (checked.incomingBoundary links ⟨vertex, boundary⟩) :: outgoing
  else outgoing

/-- Each original corner in the retained link contributes its exact original outgoing slot. -/
theorem vertexEdges_outgoing (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount)
    (corner : Corner owner) (incident : corner.vertex = vertex) :
    checked.slot corner ∈ checked.vertexEdges links vertex := by
  have member := (links vertex).covered corner.code
  unfold LinkOrder.Covered at member
  rewrite [Corner.ofCode_code] at member
  have outgoing := Map.mem_map_of_mem (f := checked.slot) (member incident)
  dsimp only [vertexEdges]
  split
  · exact List.Mem.tail _ outgoing
  · exact outgoing

/-- The missing first incoming cell of an original boundary path is retained in its actual vertex edge list. -/
theorem vertexEdges_incoming (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : checked.BoundaryVertex links) :
    Slot.boundary (checked.incomingBoundary links vertex) ∈ checked.vertexEdges links vertex.val := by
  dsimp only [vertexEdges]
  rewrite [dite_eq_left vertex.property]
  exact List.Mem.head _

/-- Count the retained original oriented incidences at a vertex. -/
@[expose] def degree (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount) : Nat :=
  (checked.vertexEdges links vertex).length

/-- A closed original link has one incident edge occurrence per retained original corner. -/
theorem degree_closed (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    checked.degree links vertex = (orders vertex).corners.length := by
  have notBoundary : (orders vertex).closed ≠ false := by rewrite [closed]; decide
  dsimp only [degree, vertexEdges]
  rewrite [dite_eq_right notBoundary, Map.length_map]
  rfl

/-- An original boundary path has its retained corner count plus its actual first incoming boundary cell. -/
theorem degree_boundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount)
    (boundary : (orders vertex).closed = false) :
    checked.degree links vertex = (orders vertex).corners.length + 1 := by
  dsimp only [degree, vertexEdges]
  rewrite [dite_eq_left boundary, List.length_cons, Map.length_map]
  rfl

/-- The exact rational incidence weight retains every original incident corner and its parent face degree. -/
@[expose] def incidenceCurvature (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount) : Rational :=
  1 - (checked.degree links vertex : Rational) / 2 +
    ((orders vertex).corners.map Corner.incidenceShare).foldr (· + ·) 0

/-- Rational quotient addition preserves the two displayed numerators. -/
private theorem quotient_add (left right denominator : Rational) :
    (left + right) / denominator = left / denominator + right / denominator := by
  rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Multiplication by six clears a displayed rational half. -/
private theorem half_times_six (value : Rational) : value / 2 * 6 = value * 3 := by
  calc
    value / 2 * 6 = (value / 2 * 2) * 3 := by ring1
    _ = value * 3 := congrArg (· * 3) (Fraction.Field.div_mul_cancel_of_ne value 2 (by decide))

/-- Multiplication by six clears a displayed rational third. -/
private theorem third_times_six (value : Rational) : value / 3 * 6 = value * 2 := by
  calc
    value / 3 * 6 = (value / 3 * 3) * 2 := by ring1
    _ = value * 2 := congrArg (· * 2) (Fraction.Field.div_mul_cancel_of_ne value 3 (by decide))

/-- The two original triangular incidence coefficients combine to a negative sixth. -/
private theorem triangle_weight (value : Rational) : 1 - value / 2 + value / 3 = 1 - value / 6 := by
  apply Fraction.Field.mul_right_cancel_of_ne (c := 6) (by decide)
  calc
    (1 - value / 2 + value / 3) * 6 = 6 - (value / 2 * 6) + (value / 3 * 6) := by ring1
    _ = 6 - value * 3 + value * 2 := by rewrite [half_times_six, third_times_six]; rfl
    _ = (1 - value / 6) * 6 := by
      rewrite [sub_mul, Fraction.Field.div_mul_cancel_of_ne value 6 (by decide)]
      ring1

/-- The reciprocal face shares of a displayed original corner list total one third of its exact occurrence count. -/
private theorem shares_sum (corners : List (Corner owner)) :
    (corners.map Corner.incidenceShare).foldr (· + ·) 0 = (corners.length : Rational) / 3 := by
  induction corners with
  | nil =>
    change (0 : Rational) = 0 / 3
    decide
  | cons head tail retained =>
    rewrite [List.map_cons, List.foldr_cons, head.incidenceShare_eq, retained, List.length_cons,
      NatCast.add, Nat.cast_one, quotient_add]
    ring1

/-- A closed original triangular link has rational incidence curvature one minus one sixth of its degree. -/
theorem incidenceCurvature_closed (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    checked.incidenceCurvature links vertex = 1 - (checked.degree links vertex : Rational) / 6 := by
  dsimp only [incidenceCurvature]
  rewrite [shares_sum, checked.degree_closed links vertex closed]
  exact triangle_weight _

/-- A boundary triangular path has rational incidence curvature one half minus one sixth of its corner count. -/
theorem incidenceCurvature_boundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertex : Fin vertexCount)
    (boundary : (orders vertex).closed = false) :
    checked.incidenceCurvature links vertex = 1 / 2 - ((orders vertex).corners.length : Rational) / 6 := by
  dsimp only [incidenceCurvature]
  rewrite [shares_sum, checked.degree_boundary links vertex boundary, NatCast.add, Nat.cast_one, quotient_add]
  have grouped : 1 - (((orders vertex).corners.length : Rational) / 2 + 1 / 2) +
      ((orders vertex).corners.length : Rational) / 3 =
      (1 - ((orders vertex).corners.length : Rational) / 2 +
        ((orders vertex).corners.length : Rational) / 3) - 1 / 2 := by ring1
  rewrite [grouped, triangle_weight]
  have half : (1 : Rational) - 1 / 2 = 1 / 2 := by decide
  calc
    1 - ((orders vertex).corners.length : Rational) / 6 - 1 / 2 =
      (1 - 1 / 2) - ((orders vertex).corners.length : Rational) / 6 := by ring1
    _ = _ := congrArg (· - ((orders vertex).corners.length : Rational) / 6) half

/-- Sum the exact original rational incidence weights in the original bounded vertex order. -/
@[expose] def totalIncidenceCurvature (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) : Rational :=
  ((List.ofFn fun vertex : Fin vertexCount => vertex).map (checked.incidenceCurvature links)).foldr (· + ·) 0

/-- A displayed original vertex list has its exact vertex, original corner and boundary-path curvature counts. -/
private theorem curvature_sum (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) (vertices : List (Fin vertexCount)) :
    (vertices.map (checked.incidenceCurvature links)).foldr (· + ·) 0 =
      (vertices.length : Rational) -
        ((vertices.flatMap fun vertex => (orders vertex).corners).length : Rational) / 6 -
        ((vertices.filter fun vertex => !(orders vertex).closed).length : Rational) / 2 := by
  induction vertices with
  | nil =>
    change (0 : Rational) = 0 - 0 / 6 - 0 / 2
    decide
  | cons vertex remaining retained =>
    rewrite [List.map_cons, List.foldr_cons, retained, List.length_cons,
      Flatten.flatMap_cons, Append.length_append, NatCast.add, NatCast.add, Nat.cast_one, Filter.filter_cons]
    cases closed : (orders vertex).closed with
    | false =>
      rewrite [checked.incidenceCurvature_boundary links vertex closed]
      change 1 / 2 - ((orders vertex).corners.length : Rational) / 6 +
        ((remaining.length : Rational) -
          ((remaining.flatMap fun vertex => (orders vertex).corners).length : Rational) / 6 -
          ((remaining.filter fun vertex => !(orders vertex).closed).length : Rational) / 2) =
        (remaining.length : Rational) + 1 -
          (((orders vertex).corners.length : Rational) +
            ((remaining.flatMap fun vertex => (orders vertex).corners).length : Rational)) / 6 -
          (((remaining.filter fun vertex => !(orders vertex).closed).length + 1 : Nat) : Rational) / 2
      rewrite [NatCast.add, Nat.cast_one, quotient_add, quotient_add]
      have half : (1 : Rational) / 2 = 1 - 1 / 2 := by decide
      calc
        _ = (1 - 1 / 2) - ((orders vertex).corners.length : Rational) / 6 +
          ((remaining.length : Rational) -
            ((remaining.flatMap fun vertex => (orders vertex).corners).length : Rational) / 6 -
            ((remaining.filter fun vertex => !(orders vertex).closed).length : Rational) / 2) :=
          congrArg (fun value : Rational => value - ((orders vertex).corners.length : Rational) / 6 +
            ((remaining.length : Rational) -
              ((remaining.flatMap fun vertex => (orders vertex).corners).length : Rational) / 6 -
              ((remaining.filter fun vertex => !(orders vertex).closed).length : Rational) / 2)) half
        _ = _ := by ring1
    | true =>
      rewrite [checked.incidenceCurvature_closed links vertex closed, checked.degree_closed links vertex closed]
      change 1 - ((orders vertex).corners.length : Rational) / 6 +
        ((remaining.length : Rational) -
          ((remaining.flatMap fun vertex => (orders vertex).corners).length : Rational) / 6 -
          ((remaining.filter fun vertex => !(orders vertex).closed).length : Rational) / 2) =
        (remaining.length : Rational) + 1 -
          (((orders vertex).corners.length : Rational) +
            ((remaining.flatMap fun vertex => (orders vertex).corners).length : Rational)) / 6 -
          ((remaining.filter fun vertex => !(orders vertex).closed).length : Rational) / 2
      rewrite [quotient_add]
      ring1

/-- An occurrence-checked surface with no original boundary cells has curvature `1 - deg(v)/6` at every vertex. -/
theorem incidenceCurvature_of_no_boundary (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex))
    (closed : owner.boundary.length = 0) (vertex : Fin vertexCount) :
    checked.incidenceCurvature links vertex = 1 - (checked.degree links vertex : Rational) / 6 := by
  cases linkClosed : (orders vertex).closed with
  | false =>
      obtain ⟨index, _⟩ := checked.last_slot_boundary links ⟨vertex, linkClosed⟩
      have bound : index.val < 0 := Eq.mp (congrArg (fun size : Nat => index.val < size) closed) index.isLt
      exact False.elim (Nat.not_lt_zero index.val bound)
  | true => exact checked.incidenceCurvature_closed links vertex linkClosed

/-- The exact original incidence weights sum to the independently counted Euler characteristic. -/
theorem incidenceCurvature_euler (checked : OccurrenceIncidence gluing)
    (links : ∀ vertex, checked.VertexLink vertex (orders vertex)) :
    checked.totalIncidenceCurvature links = (owner.eulerCharacteristic : Rational) := by
  have corners := Permutation.length_eq (checked.corner_permutation orders links)
  have faces : (Corner.enumeration owner).length = faceCount * 3 := OfFn.Basic.length_ofFn
  have vertices := congrArg (fun value : Nat => (value : Rational)) (checked.vertex_count links)
  rewrite [NatCast.add] at vertices
  have weighted := congrArg (fun value : Int => (value : Rational)) (checked.weighted_vertex_face_count links)
  rewrite [IntCast.sub, IntCast.add, IntCast.intCast_mul, IntCast.intCast_mul, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast] at weighted
  dsimp only [totalIncidenceCurvature]
  rewrite [curvature_sum, OfFn.Basic.length_ofFn]
  change (vertexCount : Rational) - (vertexCorners orders).length / 6 -
    ((checked.boundaryVertices links).length : Rational) / 2 = _
  rewrite [corners, faces, NatCast.mul]
  apply Fraction.Field.mul_right_cancel_of_ne (c := 6) (by decide)
  rewrite [sub_mul, sub_mul, Fraction.Field.div_mul_cancel_of_ne _ 6 (by decide), half_times_six]
  rw [← vertices]
  have weightedSix : ((2 : Rational) * ((checked.interiorVertices links).length : Rational) +
      ((checked.boundaryVertices links).length : Rational) - (faceCount : Rational)) * 3 =
      (2 * (owner.eulerCharacteristic : Rational)) * 3 := congrArg (· * 3) weighted
  calc
    _ = ((2 : Rational) * ((checked.interiorVertices links).length : Rational) +
      ((checked.boundaryVertices links).length : Rational) - (faceCount : Rational)) * 3 := by ring1
    _ = _ := weightedSix.trans (by ring1)

end OccurrenceIncidence

namespace Manifold

variable {orders : VectorData (LinkOrder owner) vertexCount}

/-- Enumerate the actual original edge occurrences at a vertex from its same retained link order. -/
@[expose] def vertexEdges (surface : Manifold gluing orders) (vertex : Fin vertexCount) : List (Slot owner) :=
  surface.incidence.toOccurrenceIncidence.vertexEdges surface.links vertex

/-- Same-vertex outgoing occurrences with the same original cell retain the same original corner. -/
private theorem outgoing_cell_eq (checked : Incidence gluing) (first last : Corner owner)
    (vertex_eq : first.vertex = last.vertex) (cell_eq : (checked.slot first).cell = (checked.slot last).cell) :
    first = last := by
  have recover (same : checked.slot first = checked.slot last) : first = last :=
    (checked.corner_slot first).symm.trans ((congrArg checked.corner same).trans (checked.corner_slot last))
  cases firstSlot : checked.slot first with
  | boundary firstIndex =>
    cases lastSlot : checked.slot last with
    | boundary lastIndex =>
      rewrite [firstSlot, lastSlot] at cell_eq
      cases EdgeCell.boundary.inj cell_eq
      exact recover (firstSlot.trans lastSlot.symm)
    | interior lastIndex reversed =>
      rewrite [firstSlot, lastSlot] at cell_eq
      cases cell_eq
  | interior firstIndex firstReversed =>
    cases lastSlot : checked.slot last with
    | boundary lastIndex =>
      rewrite [firstSlot, lastSlot] at cell_eq
      cases cell_eq
    | interior lastIndex lastReversed =>
      rewrite [firstSlot, lastSlot] at cell_eq
      cases EdgeCell.interior.inj cell_eq
      by_cases same : firstReversed = lastReversed
      · cases same
        exact recover (firstSlot.trans lastSlot.symm)
      · have different : lastReversed = !firstReversed := by
          cases firstReversed <;> cases lastReversed
          · exact False.elim (same rfl)
          · rfl
          · rfl
          · exact False.elim (same rfl)
        have opposite : last.edge = first.edge.reverse := by
          calc
            last.edge = (Slot.interior firstIndex lastReversed : Slot owner).edge := by
              rewrite [← checked.slot_edge last, lastSlot]
              rfl
            _ = (Slot.interior firstIndex firstReversed : Slot owner).edge.reverse := by
              rewrite [different, Slot.opposite_edge]
              rfl
            _ = first.edge.reverse := by rewrite [← firstSlot, checked.slot_edge]; rfl
        have endpoints := congrArg Stokes.OrientedEdge.start opposite
        change last.vertex = first.next.vertex at endpoints
        exact False.elim (Corner.edge_nonloop checked.distinctFaces first (vertex_eq.trans endpoints))

/-- Each original corner in the retained link contributes its exact original outgoing slot. -/
theorem vertexEdges_outgoing (surface : Manifold gluing orders) (vertex : Fin vertexCount) (corner : Corner owner)
    (incident : corner.vertex = vertex) : surface.incidence.slot corner ∈ surface.vertexEdges vertex :=
  surface.incidence.toOccurrenceIncidence.vertexEdges_outgoing surface.links vertex corner incident

/-- The missing first incoming cell of an original boundary path is retained in its actual vertex edge list. -/
theorem vertexEdges_incoming (surface : Manifold gluing orders) (vertex : surface.BoundaryVertex) :
    Slot.boundary (surface.incomingBoundary vertex) ∈ surface.vertexEdges vertex.val :=
  surface.incidence.toOccurrenceIncidence.vertexEdges_incoming surface.links vertex

/-- Every original internal occurrence keeps its same bounded cell at its original start vertex. -/
theorem vertexEdges_internal (surface : Manifold gluing orders) (index : Fin owner.internalEdges.length)
    (reversed : Bool) :
    EdgeCell.interior index ∈
      (surface.vertexEdges (surface.incidence.corner (.interior index reversed)).vertex).map Slot.cell := by
  have member := surface.vertexEdges_outgoing (surface.incidence.corner (.interior index reversed)).vertex
    (surface.incidence.corner (.interior index reversed)) rfl
  have mapped := Map.mem_map_of_mem (f := Slot.cell) member
  rewrite [surface.incidence.slot_corner] at mapped
  exact mapped

/-- Each actual original boundary cell is retained at its exact original start vertex. -/
theorem vertexEdges_boundaryStart (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    EdgeCell.boundary index ∈ (surface.vertexEdges (surface.boundaryStart index).val).map Slot.cell := by
  have member := surface.vertexEdges_outgoing (surface.incidence.corner (.boundary index)).vertex
    (surface.incidence.corner (.boundary index)) rfl
  have mapped := Map.mem_map_of_mem (f := Slot.cell) member
  rewrite [surface.incidence.slot_corner] at mapped
  exact mapped

/-- Each actual original boundary cell is retained at its exact original finish vertex. -/
theorem vertexEdges_boundaryFinish (surface : Manifold gluing orders) (index : Fin owner.boundary.length) :
    EdgeCell.boundary index ∈ (surface.vertexEdges (surface.boundaryFinish index).val).map Slot.cell := by
  have mapped := Map.mem_map_of_mem (f := Slot.cell) (surface.vertexEdges_incoming (surface.boundaryFinish index))
  rewrite [surface.incoming_boundaryFinish] at mapped
  exact mapped

/-- An actual retained corner list at one original vertex has no repeated outgoing original cell. -/
private theorem outgoing_unique (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (corners : List (Corner owner)) (unique : corners.Nodup)
    (located : ∀ corner ∈ corners, corner.vertex = vertex) :
    (corners.map (fun corner => (surface.incidence.slot corner).cell)).Nodup := by
  induction corners with
  | nil => exact List.Pairwise.nil
  | cons head tail retained =>
    have parts := List.pairwise_cons.mp unique
    apply List.Pairwise.cons
    · intro cell member same
      rcases Map.mem_map.mp member with ⟨corner, member, cell_eq⟩
      apply parts.1 corner member
      exact outgoing_cell_eq surface.incidence head corner
        ((located head (List.Mem.head _)).trans (located corner (List.Mem.tail _ member)).symm)
        (same.trans cell_eq.symm)
    · exact retained parts.2 (fun corner member => located corner (List.Mem.tail _ member))

/-- The actual vertex edge list counts each original cell once, including the incoming boundary cell. -/
theorem vertexEdges_cells_unique (surface : Manifold gluing orders) (vertex : Fin vertexCount) :
    ((surface.vertexEdges vertex).map Slot.cell).Nodup := by
  have outgoing := outgoing_unique surface vertex (orders vertex).corners (surface.links vertex).unique
    (fun corner member => (surface.links vertex).member_vertex corner member)
  dsimp only [vertexEdges, OccurrenceIncidence.vertexEdges]
  split
  · rename_i boundary
    rewrite [List.map_cons, Map.map_map]
    apply List.Pairwise.cons
    · intro cell member same
      rcases Map.mem_map.mp member with ⟨corner, member, cell_eq⟩
      have sameCell : (surface.incidence.slot corner).cell = .boundary (surface.incomingBoundary ⟨vertex, boundary⟩) :=
        cell_eq.trans same.symm
      have sameSlot : surface.incidence.slot corner = .boundary (surface.incomingBoundary ⟨vertex, boundary⟩) := by
        cases slot_eq : surface.incidence.slot corner with
        | boundary index =>
          rewrite [slot_eq] at sameCell
          cases EdgeCell.boundary.inj sameCell
          rfl
        | interior index reversed =>
          rewrite [slot_eq] at sameCell
          cases sameCell
      have edges : corner.edge = (surface.links vertex).first.previous.edge := by
        calc
          corner.edge = (surface.incidence.slot corner).edge := (surface.incidence.slot_edge corner).symm
          _ = (surface.incidence.slot (surface.links vertex).first.previous).edge := by
            rewrite [sameSlot, surface.incomingBoundary_slot ⟨vertex, boundary⟩]
            rfl
          _ = (surface.links vertex).first.previous.edge := surface.incidence.slot_edge _
      have starts := congrArg Stokes.OrientedEdge.start edges
      have sameVertex := (surface.links vertex).member_vertex corner member
      have loop : (surface.links vertex).first.previous.vertex = (surface.links vertex).first.previous.next.vertex := by
        rewrite [Corner.next_previous]
        exact starts.symm.trans (sameVertex.trans (surface.links vertex).first_vertex.symm)
      exact False.elim (Corner.edge_nonloop surface.incidence.distinctFaces _ loop)
    · exact outgoing
  · rewrite [Map.map_map]
    exact outgoing

/-- Every retained vertex edge occurrence has that same original vertex as one of its actual endpoints. -/
theorem vertexEdges_incident (surface : Manifold gluing orders) (vertex : Fin vertexCount) (slot : Slot owner)
    (member : slot ∈ surface.vertexEdges vertex) : slot.edge.start = vertex ∨ slot.edge.finish = vertex := by
  have outgoing (member : slot ∈ (orders vertex).corners.map surface.incidence.slot) :
      slot.edge.start = vertex := by
    rcases Map.mem_map.mp member with ⟨corner, cornerMember, same⟩
    cases same
    exact (congrArg Stokes.OrientedEdge.start (surface.incidence.slot_edge corner)).trans
      ((surface.links vertex).member_vertex corner cornerMember)
  dsimp only [vertexEdges, OccurrenceIncidence.vertexEdges] at member
  split at member
  · rename_i boundary
    cases member with
    | head =>
      apply Or.inr
      exact (surface.boundaryFinish_vertex (surface.incomingBoundary ⟨vertex, boundary⟩)).symm.trans
        (congrArg Subtype.val (surface.boundaryFinish_incoming ⟨vertex, boundary⟩))
    | tail _ member => exact Or.inl (outgoing member)
  · exact Or.inl (outgoing member)

/-- Count the same actual retained incident edge occurrences at an original vertex. -/
@[expose] def degree (surface : Manifold gluing orders) (vertex : Fin vertexCount) : Nat :=
  surface.incidence.toOccurrenceIncidence.degree surface.links vertex

/-- A closed original link has one incident edge occurrence per retained original corner. -/
theorem degree_closed (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) : surface.degree vertex = (orders vertex).corners.length :=
  surface.incidence.toOccurrenceIncidence.degree_closed surface.links vertex closed

/-- An original boundary path has its retained corner count plus its actual first incoming boundary cell. -/
theorem degree_boundary (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (boundary : (orders vertex).closed = false) : surface.degree vertex = (orders vertex).corners.length + 1 :=
  surface.incidence.toOccurrenceIncidence.degree_boundary surface.links vertex boundary

/-- The exact rational incidence weight retains every original incident corner and its parent face degree. -/
@[expose] def incidenceCurvature (surface : Manifold gluing orders) (vertex : Fin vertexCount) : Rational :=
  surface.incidence.toOccurrenceIncidence.incidenceCurvature surface.links vertex

/-- A closed original triangular link has rational incidence curvature one minus one sixth of its degree. -/
theorem incidenceCurvature_closed (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    surface.incidenceCurvature vertex = 1 - (surface.degree vertex : Rational) / 6 :=
  surface.incidence.toOccurrenceIncidence.incidenceCurvature_closed surface.links vertex closed

/-- A surface with no original boundary cells has curvature one minus one sixth of degree at every original vertex. -/
theorem incidenceCurvature_of_no_boundary (surface : Manifold gluing orders) (closed : owner.boundary.length = 0)
    (vertex : Fin vertexCount) : surface.incidenceCurvature vertex = 1 - (surface.degree vertex : Rational) / 6 :=
  surface.incidence.toOccurrenceIncidence.incidenceCurvature_of_no_boundary surface.links closed vertex

/-- A boundary triangular path has rational incidence curvature one half minus one sixth of its corner count. -/
theorem incidenceCurvature_boundary (surface : Manifold gluing orders) (vertex : Fin vertexCount)
    (boundary : (orders vertex).closed = false) :
    surface.incidenceCurvature vertex = 1 / 2 - ((orders vertex).corners.length : Rational) / 6 :=
  surface.incidence.toOccurrenceIncidence.incidenceCurvature_boundary surface.links vertex boundary

/-- Sum the exact original rational incidence weights in the original bounded vertex order. -/
@[expose] def totalIncidenceCurvature (surface : Manifold gluing orders) : Rational :=
  surface.incidence.toOccurrenceIncidence.totalIncidenceCurvature surface.links

/-- The exact rational incidence weights of every original closed or boundary triangulated manifold sum to Euler. -/
theorem incidenceCurvature_euler (surface : Manifold gluing orders) :
    surface.totalIncidenceCurvature = (owner.eulerCharacteristic : Rational) :=
  surface.incidence.toOccurrenceIncidence.incidenceCurvature_euler surface.links

end Manifold

namespace OccurrenceIncidence

/-- The stronger manifold link retains the same original occurrence link and order. -/
theorem manifoldLinks {manifoldOrders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing manifoldOrders) (vertex : Fin vertexCount) :
    (ofIncidence surface.incidence).VertexLink vertex (manifoldOrders vertex) :=
  surface.links vertex

/-- On a manifold, the original occurrence slots are exactly its retained incident slots. -/
theorem vertexEdges_manifold {manifoldOrders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing manifoldOrders) (vertex : Fin vertexCount) :
    (ofIncidence surface.incidence).vertexEdges (manifoldLinks surface) vertex = surface.vertexEdges vertex :=
  rfl

/-- The occurrence degree agrees with the existing manifold degree on the same original order. -/
theorem degree_manifold {manifoldOrders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing manifoldOrders) (vertex : Fin vertexCount) :
    (ofIncidence surface.incidence).degree (manifoldLinks surface) vertex = surface.degree vertex :=
  rfl

/-- The occurrence weight agrees with the existing manifold weight on the same original order. -/
theorem incidenceCurvature_manifold {manifoldOrders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing manifoldOrders) (vertex : Fin vertexCount) :
    (ofIncidence surface.incidence).incidenceCurvature (manifoldLinks surface) vertex =
      surface.incidenceCurvature vertex :=
  rfl

end OccurrenceIncidence

end Purelib.Topology.Surface.Triangulation
