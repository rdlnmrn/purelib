module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Global
public import Purelib.Topology.Surface.Triangulation.Boundary.Components
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.Fan
import Purelib.Geometry.Rational.Plane.Turn.Direction.Orientation
import Purelib.Data.Rat.Fraction.Order.PositiveMul
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Nodup
import Purelib.Data.List.Reverse
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Fan
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Filter

/-! # The boundary winding of original surface corner and side turns -/

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount} {parameter : Rational}

section Link

variable {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}

/-- The actual source and target rays of one original corner determine its positive sector lift. -/
@[expose] public def sectorTurn (positive : 0 < parameter) (outgoing backwards : Corner owner → Direction parameter)
    (corner : Corner owner) : Lifted parameter :=
  Lifted.positiveTurn positive (Direction.multiply positive (outgoing corner).conjugate (backwards corner))

/-- A closed checked link with a unique geometric cut has exactly one full positive turn.

The two ray functions are evaluated at the same original corner occurrences.
Every actual gluing step joins the outgoing ray of its first occurrence
with the backwards incoming ray of its second occurrence. No successor
permutation, corner sum or winding is supplied separately.
-/
public theorem closed_link_turns (positive : 0 < parameter) (link : VertexLink checked vertex order)
    (closed : order.closed = true) (outgoing backwards : Corner owner → Direction parameter)
    (seam : ∀ first last, checked.successor first = some last → outgoing first = backwards last)
    (proper : ∀ corner ∈ order.corners, 0 < Direction.cross (outgoing corner) (backwards corner))
    (selected : Fin order.corners.length)
    (inside : 0 ≤ Direction.cross (outgoing (order.corners[selected.val]'selected.isLt)) Direction.one ∧
      0 < Direction.cross Direction.one (backwards (order.corners[selected.val]'selected.isLt)))
    (unique : ∀ corner ∈ order.corners, 0 ≤ Direction.cross (outgoing corner) Direction.one ∧
      0 < Direction.cross Direction.one (backwards corner) → corner = order.corners[selected.val]'selected.isLt) :
    Lifted.sum positive (sectorTurn positive outgoing backwards) order.corners = Lifted.fullTurn positive := by
  let read (index : Fin order.corners.length) := order.corners[index.val]'index.isLt
  let preceding (index : Fin order.corners.length) : Fin order.corners.length :=
    if first : index.val = 0 then link.lastIndex else ⟨index.val - 1, by have bound := index.isLt; omega0⟩
  have previous (index : Fin order.corners.length) :
      checked.predecessor (read index) = some (read (preceding index)) := by
    dsimp only [preceding]
    split
    · rename_i first
      have start : read index = link.first := getElem_congr rfl first index.isLt
      rw [start]
      exact checked.predecessor_successor _ _ (link.successor_last_of_closed closed)
    · rename_i later
      have following : index.val - 1 + 1 < order.corners.length := by have bound := index.isLt; omega0
      have stepped := link.successor_at ⟨index.val - 1, by omega0⟩ following
      have position : index.val - 1 + 1 = index.val := by omega0
      have same : order.corners[index.val - 1 + 1]'following = read index :=
        getElem_congr rfl position following
      rw [same] at stepped
      exact checked.predecessor_successor _ _ stepped
  let indices := List.ofFn fun index : Fin order.corners.length => index
  have readWord : indices.map read = order.corners :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin order.corners.length => index) (transform := read)).trans
      (OfFn.Basic.ofFn_getElem order.corners)
  have member (index : Fin order.corners.length) : read index ∈ order.corners :=
    List.getElem_mem index.isLt
  have orderPerm := link.predecessor_permutation closed preceding previous
  have distinct := OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ (same : (_ : Fin order.corners.length) = _) => same)
  have total := Lifted.sum_positive_turns_of_unique_cut positive
    (fun index => Direction.multiply positive (outgoing (read index)).conjugate (backwards (read index)))
    (fun index => outgoing (read index)) (fun index => backwards (read index)) preceding indices orderPerm
    (fun index _ => (seam _ _ (checked.successor_predecessor _ _ (previous index))).symm)
    (fun index _ => by rw [← Direction.multiply_assoc, Direction.multiply_conjugate, Direction.one_multiply])
    (fun index _ => proper (read index) (member index)) distinct selected
    (OfFn.Basic.mem_ofFn.mpr ⟨selected, rfl⟩) inside (fun index _ observes => by
      apply Fin.ext
      exact Nodup.getElem_index_injective link.unique index.isLt selected.isLt
        (unique (read index) (member index) observes))
  rw [← readWord, Lifted.sum_map]
  exact total

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Gaussian.Basic (Canonical)
open Path.Winding

/-- The actual boundary corner scan reads the signed complement of its original checked vertex link.

The topological successor crosses each outgoing edge, so the geometrically
positive sector sequence follows the original link in reverse. The link's
terminal outgoing ray sets the cut. The theorem reads its two endpoint
rays from the same exterior scan and derives all reversed adjacent joins
from the original seams.
-/
public theorem open_link_affine_turn {edge : PolynomialEdge} (link : VertexLink checked vertex order)
    (_opened : order.closed = false) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (startTime : edge.start = 0) (stopTime : edge.stop = 1) (comparison : Comparison edge parameter)
    (outgoing backwards : Corner owner → Direction parameter)
    (seam : ∀ first last, checked.successor first = some last → outgoing first = backwards last)
    (proper : ∀ corner ∈ order.corners, 0 < Direction.cross (outgoing corner) (backwards corner))
    (outward : outgoing link.last = comparison.traversal.terminal.direction)
    (returning : backwards link.first = comparison.traversal.initial.direction.opposite)
    (noReversal : comparison.traversal.initial.direction.opposite ≠ comparison.traversal.terminal.direction)
    (unique : ∀ corner ∈ order.corners, 0 ≤ Direction.cross (outgoing corner) (outgoing link.last) ∧
      0 < Direction.cross (outgoing link.last) (backwards corner) → corner = link.last) :
    comparison.traversal.turn = Lifted.compose (Lifted.halfTurn comparison.traversal.positive)
      (Lifted.sum comparison.traversal.positive (sectorTurn comparison.traversal.positive outgoing backwards)
        order.corners).inverse := by
  let positive := comparison.traversal.positive
  let base := (outgoing link.last).conjugate
  let initial := fun corner => Direction.multiply positive base (outgoing corner)
  let terminal := fun corner => Direction.multiply positive base (backwards corner)
  let relative := fun corner => Direction.multiply positive (outgoing corner).conjugate (backwards corner)
  let steps := link.lastIndex.val
  have length : steps + 1 = order.corners.reverse.length :=
    link.lastIndex_succ.trans (Reverse.length_reverse _).symm
  let items (index : Fin (steps + 1)) :=
    order.corners.reverse[index.val]'(length ▸ index.isLt)
  have word : List.ofFn items = order.corners.reverse :=
    (OfFn.Basic.ofFn_congr_size length items (fun index => order.corners.reverse[index.val]'index.isLt)
      (fun first last same => getElem_congr rfl same _)).trans (OfFn.Basic.ofFn_getElem _)
  have member (index : Fin (steps + 1)) : items index ∈ order.corners := by
    apply (Reverse.mem_reverse order.corners).mp
    exact List.getElem_mem (length ▸ index.isLt)
  have get (index : Fin (steps + 1)) :
      items index = order.corners[order.corners.length - (index.val + 1)]'(by
        have bound := index.isLt
        have same := link.lastIndex_succ
        change steps + 1 = order.corners.length at same
        omega0) :=
    Reverse.getElem_reverse order.corners index.val
      ((link.lastIndex_succ : steps + 1 = order.corners.length) ▸ index.isLt) _ _
  have head : items 0 = link.last := by
    rw [get]
    rfl
  have last : items (Fin.last steps) = link.first := by
    refine (get (Fin.last steps)).trans (getElem_congr rfl ?_ _)
    have same : steps + 1 = order.corners.length := link.lastIndex_succ
    change order.corners.length - (steps + 1) = 0
    omega0
  have joined (index : Fin steps) : initial (items index.succ) = terminal (items index.castSucc) := by
    have after : order.corners.length - (index.val + 1 + 1) + 1 < order.corners.length := by
      have same : steps + 1 = order.corners.length := link.lastIndex_succ
      have bound := index.isLt
      omega0
    have stepped := link.successor_at ⟨order.corners.length - (index.val + 1 + 1), by omega0⟩ after
    have left : items index.succ = order.corners[order.corners.length - (index.val + 1 + 1)]'(by omega0) := get _
    have right : order.corners[order.corners.length - (index.val + 1 + 1) + 1]'after = items index.castSucc := by
      have shifted :
          order.corners.length - (index.val + 1 + 1) + 1 = order.corners.length - (index.val + 1) := by
        have same : steps + 1 = order.corners.length := link.lastIndex_succ
        have bound := index.isLt
        omega0
      exact (getElem_congr (Eq.refl order.corners) shifted after).trans (get index.castSucc).symm
    rw [← left, right] at stepped
    exact congrArg (Direction.multiply positive base) (seam _ _ stepped)
  have products (index : Fin (steps + 1)) :
      Direction.multiply positive (initial (items index)) (relative (items index)) = terminal (items index) := by
    dsimp only [initial, relative, terminal]
    rw [Direction.multiply_assoc, ← Direction.multiply_assoc positive (outgoing (items index)),
      Direction.multiply_conjugate, Direction.one_multiply]
  have oriented (index : Fin (steps + 1)) : 0 < Direction.cross (initial (items index)) (terminal (items index)) :=
    (Direction.cross_multiply_pos_iff positive base _ _).mpr (proper (items index) (member index))
  have atCut : Direction.multiply positive base (outgoing link.last) = Direction.one :=
    Direction.conjugate_multiply positive (outgoing link.last)
  have atStart : initial (items 0) = Direction.one := (congrArg initial head).trans atCut
  have distinct : (List.ofFn items).Nodup := word.symm ▸ Nodup.reverse link.unique
  have endRay : Direction.multiply positive comparison.traversal.terminal.direction
      (terminal (items (Fin.last steps))) = comparison.traversal.initial.direction.opposite := by
    rw [last]
    change Direction.multiply positive comparison.traversal.terminal.direction
      (Direction.multiply positive (outgoing link.last).conjugate (backwards link.first)) = _
    rw [← outward, ← Direction.multiply_assoc, Direction.multiply_conjugate, Direction.one_multiply, returning]
  have endDistinct : terminal (items (Fin.last steps)) ≠ Direction.one := by
    intro same
    rw [same, Direction.multiply_one] at endRay
    exact noReversal endRay.symm
  have only (corner : Corner owner) (retained : corner ∈ List.ofFn items)
      (contains : 0 ≤ Direction.cross (initial corner) Direction.one ∧
        0 < Direction.cross Direction.one (terminal corner)) : corner = items 0 := by
    rw [word] at retained
    have original := (Reverse.mem_reverse order.corners).mp retained
    have lower := contains.1
    have upper := contains.2
    rw [← atCut] at lower upper
    change 0 ≤ Direction.cross (Direction.multiply positive base (outgoing corner))
      (Direction.multiply positive base (outgoing link.last)) at lower
    rw [Direction.cross_multiply_left] at lower
    have startInside := (PositiveMul.nonnegative_mul_iff_of_positive _ _
      (Direction.rotationScale_pos positive base (outgoing corner) (outgoing link.last))).mp lower
    have finishInside :=
      (Direction.cross_multiply_pos_iff positive base (outgoing link.last) (backwards corner)).mp upper
    exact (unique corner original ⟨startInside, finishInside⟩).trans head.symm
  have actual := Comparison.turn_of_affine_fan start finish real imaginary startTime stopTime comparison
    relative initial terminal items joined products oriented atStart distinct endRay endDistinct only
  rw [word, Lifted.sum_reverse] at actual
  exact actual

end Link

/-- The signed side turns of one oriented face equal its actual sector sum minus a half turn.

The same original face's local exterior corners are the complements of
its three original positive sectors. Its independently established
whole tangent winding supplies the full-turn unit.
-/
public theorem face_sides_eq_excess (positive : 0 < parameter)
    (sector side : Corner owner → Lifted parameter) (face : Fin faceCount)
    (whole : Lifted.compose (Lifted.sum positive side (Corner.faceEnumeration owner face))
      (Lifted.sum positive (fun corner => Lifted.compose (Lifted.halfTurn positive) (sector corner).inverse)
        (Corner.faceEnumeration owner face)) = Lifted.fullTurn positive) :
    Lifted.sum positive side (Corner.faceEnumeration owner face) =
      Lifted.compose (Lifted.sum positive sector (Corner.faceEnumeration owner face))
        (Lifted.halfTurn positive).inverse := by
  let half := Lifted.halfTurn positive
  let opening := Lifted.sum positive sector (Corner.faceEnumeration owner face)
  have count : (Corner.faceEnumeration owner face).length = 3 := OfFn.Basic.length_ofFn
  have complement := Lifted.sum_half_complements positive sector (Corner.faceEnumeration owner face)
  have double : Lifted.naturalMultiple half 2 = Lifted.fullTurn positive := by
    rw [show (2 : Nat) = 1 + 1 from rfl, Lifted.naturalMultiple_add,
      Lifted.naturalMultiple_one, Lifted.halfTurn_compose]
  have triple : Lifted.naturalMultiple half 3 = Lifted.compose half (Lifted.fullTurn positive) := by
    rw [show (3 : Nat) = 1 + 2 from rfl, Lifted.naturalMultiple_add, Lifted.naturalMultiple_one, double]
  rw [count, triple] at complement
  have original := whole
  rw [complement] at original
  apply Lifted.compose_right_cancel _ _ (Lifted.compose (Lifted.compose half (Lifted.fullTurn positive))
    opening.inverse)
  refine original.trans ?_
  symm
  rw [Lifted.compose_interchange opening half.inverse (Lifted.compose half (Lifted.fullTurn positive)) opening.inverse]
  rw [Lifted.compose_comm opening (Lifted.compose half (Lifted.fullTurn positive)),
    Lifted.compose_assoc (Lifted.compose half (Lifted.fullTurn positive)) opening,
    Lifted.compose_comm half.inverse opening.inverse, ← Lifted.compose_assoc opening opening.inverse,
    Lifted.compose_inverse opening, Lifted.zero_compose, Lifted.compose_comm half (Lifted.fullTurn positive),
    Lifted.compose_assoc (Lifted.fullTurn positive) half, Lifted.compose_inverse half, Lifted.compose_zero]

/-- The exterior side fold is the original total face excess when internal occurrences reverse.

The checked incidence supplies the actual original boundary and paired
corner occurrences. The source readings on opposite sides have inverse
lifts. Each face excess can be established using that face's own whole
tangent winding.
-/
public theorem boundary_sides_eq_excess (positive : 0 < parameter) (surface : Manifold gluing orders)
    (sector side : Corner owner → Lifted parameter)
    (opposite : ∀ pair ∈ surface.incidence.internalCornerPairs,
      Lifted.compose (side pair.1) (side pair.2) = Lifted.zero positive)
    (faces : ∀ face : Fin faceCount, Lifted.sum positive side (Corner.faceEnumeration owner face) =
      Lifted.compose (Lifted.sum positive sector (Corner.faceEnumeration owner face))
        (Lifted.halfTurn positive).inverse) :
    Lifted.sum positive side surface.incidence.boundaryCorners =
      Lifted.sum positive (fun face => Lifted.compose (Lifted.sum positive sector (Corner.faceEnumeration owner face))
        (Lifted.halfTurn positive).inverse) (List.ofFn (fun face : Fin faceCount => face)) := by
  have sewn := Lifted.sum_sewn_eq positive side (Corner.faceBlocks owner) surface.incidence.boundaryCorners
    surface.incidence.internalCornerPairs surface.incidence.corner_occurrence_permutation opposite
  have blocks := Lifted.sum_flatMap positive side (Corner.faceEnumeration owner)
    (List.ofFn fun face : Fin faceCount => face)
  exact sewn.symm.trans (blocks.trans (Lifted.sum_congr positive _ _ _ (fun face _ => faces face)))

/-- The original ordered exterior winding is the integer Euler turn.

The exterior readings run over the actual retained boundary components.
Each original corner reading is indexed by its incoming boundary slot.
Closed fans contribute a full turn, and an open fan contributes the signed
complement of its complete positive opening. The side fold retains the
actual boundary occurrences and accounts for the original face excesses.
-/
public theorem boundary_winding_eq_euler (positive : 0 < parameter)
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (boundary : BoundaryComponents surface) (sector side : Corner owner → Lifted parameter)
    (exterior : Fin owner.boundary.length → Lifted parameter)
    (closed : ∀ vertex ∈ surface.interiorVertices,
      Lifted.sum positive sector (orders vertex).corners = Lifted.fullTurn positive)
    (opened : ∀ cell, exterior cell = Lifted.compose (Lifted.halfTurn positive)
      (Lifted.sum positive sector (orders (surface.boundaryStart (surface.nextBoundary cell)).val).corners).inverse)
    (excess : Lifted.sum positive side surface.incidence.boundaryCorners =
      Lifted.sum positive (fun face => Lifted.compose (Lifted.sum positive sector (Corner.faceEnumeration owner face))
        (Lifted.halfTurn positive).inverse) (List.ofFn (fun face : Fin faceCount => face))) :
    Lifted.compose
      (Lifted.sum positive exterior (boundary.decomposition.components.flatMap (fun component => component.nodes)))
      (Lifted.sum positive (fun cell => side (surface.incidence.boundaryCorner cell))
        (boundary.decomposition.components.flatMap (fun component => component.nodes))) =
      Lifted.integerTurns positive owner.eulerCharacteristic := by
  let cells := boundary.decomposition.components.flatMap (fun component => component.nodes)
  let canonicalCells := List.ofFn fun cell : Fin owner.boundary.length => cell
  let half := Lifted.halfTurn positive
  let vertexDefect := fun vertex : Fin vertexCount => Lifted.compose
    (Lifted.multiple half (Expression.unitWeight (orders := orders) vertex))
    (Lifted.sum positive sector (orders vertex).corners).inverse
  let atStart := fun cell : Fin owner.boundary.length => vertexDefect (surface.boundaryStart cell).val
  have interior : Lifted.sum positive vertexDefect surface.interiorVertices = Lifted.zero positive := by
    refine (Lifted.sum_congr positive _ vertexDefect (fun _ => Lifted.zero positive) ?_).trans
      (Lifted.sum_zero positive _)
    intro vertex member
    have status : (orders vertex).closed = true := (Filter.mem_filter.mp member).2
    have units : Expression.unitWeight (orders := orders) vertex = 2 := by
      change (if (orders vertex).closed then (2 : Int) else 1) = 2
      rw [status]
      rfl
    have whole : Lifted.multiple half 2 = Lifted.fullTurn positive := by
      change Lifted.naturalMultiple half 2 = Lifted.fullTurn positive
      rw [show (2 : Nat) = 1 + 1 from rfl, Lifted.naturalMultiple_add, Lifted.naturalMultiple_one,
        Lifted.halfTurn_compose]
    change Lifted.compose (Lifted.multiple half (Expression.unitWeight (orders := orders) vertex))
      (Lifted.sum positive sector (orders vertex).corners).inverse = _
    rw [units, whole, closed vertex member]
    exact Lifted.compose_inverse _
  have vertexReading : Lifted.sum positive vertexDefect (List.ofFn fun vertex : Fin vertexCount => vertex) =
      Lifted.sum positive atStart cells := by
    have original := Lifted.sum_permutation positive vertexDefect boundary.vertex_inventory_permutation
    refine original.symm.trans ((Lifted.sum_append positive vertexDefect _ _).trans ?_)
    rw [interior, Lifted.zero_compose]
    exact Lifted.sum_map positive vertexDefect (fun cell => (surface.boundaryStart cell).val) cells
  have cornerReading : Lifted.sum positive exterior cells = Lifted.sum positive atStart cells := by
    have pointwise (cell : Fin owner.boundary.length) :
        exterior cell = atStart (surface.nextBoundary cell) := by
      let vertex := surface.boundaryStart (surface.nextBoundary cell)
      have units : Expression.unitWeight (orders := orders) vertex.val = 1 := by
        change (if (orders vertex.val).closed then (2 : Int) else 1) = 1
        rw [vertex.property]
        rfl
      change _ = Lifted.compose (Lifted.multiple half (Expression.unitWeight (orders := orders) vertex.val)) _
      have once : Lifted.multiple half 1 = half := Lifted.naturalMultiple_one half
      rw [units, once]
      exact opened cell
    have original := Lifted.sum_permutation positive exterior boundary.inventory_permutation
    have changed := Lifted.sum_congr positive canonicalCells exterior
      (fun cell => atStart (surface.nextBoundary cell)) (fun cell _ => pointwise cell)
    have reordered := Lifted.sum_permutation positive atStart boundary.successor_permutation
    have readMap := Lifted.sum_map positive atStart surface.nextBoundary canonicalCells
    exact original.trans (changed.trans (readMap.symm.trans
      (reordered.trans (Lifted.sum_permutation positive atStart boundary.inventory_permutation).symm)))
  have sideReading : Lifted.sum positive (fun cell => side (surface.incidence.boundaryCorner cell)) cells =
      Lifted.sum positive side surface.incidence.boundaryCorners := by
    refine (Lifted.sum_permutation positive _ boundary.inventory_permutation).trans ?_
    rw [surface.incidence.boundaryCorners_original]
    have read := (Lifted.sum_map positive side surface.incidence.boundaryCorner canonicalCells).symm
    rw [OfFn.Basic.map_ofFn (function := fun cell : Fin owner.boundary.length => cell)] at read
    exact read
  have original := corner_inventory_euler positive surface enumeration sector
  exact (congrArg₂ Lifted.compose (cornerReading.trans vertexReading.symm)
    (sideReading.trans excess)).trans original

end Purelib.Geometry.Surfaces.Triangulation.Turning
