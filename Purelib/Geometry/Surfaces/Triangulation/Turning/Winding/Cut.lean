module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Winding
public import Purelib.Data.Fin.Check
import Purelib.Geometry.Rational.Plane.Turn.Direction.Order
import Purelib.Geometry.Rational.Plane.Turn.Direction.Orientation
import Purelib.Data.Rat.Fraction.Order.PositiveMul
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Data.List.Membership

/-! # Exact cut observations in the original occurrence order of a vertex link -/

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Data
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Gaussian.Basic (Canonical)
open Path.Winding
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {parameter : Rational}

section

variable (outgoing backwards : Corner owner → Direction parameter) (order : LinkOrder owner)

/-- Cut membership includes the outgoing border of a positive sector and excludes its backwards incoming border. -/
@[expose] public def cutContains (cut : Direction parameter) (index : Fin order.corners.length) : Prop :=
  let corner := order.corners[index.val]'index.isLt
  0 ≤ Direction.cross (outgoing corner) cut ∧ 0 < Direction.cross cut (backwards corner)

/-- Observe cut membership of the same original bounded occurrence using two exact rational sign decisions. -/
public instance cutContainsDecidable (cut : Direction parameter) (index : Fin order.corners.length) :
    Decidable (cutContains outgoing backwards order cut index) := by
  unfold cutContains
  infer_instance

end

set_option genInjectivity false in
/-- Exact coverage of a supplied ray in an original finite word.

Success retains the unique covering index and both membership readbacks.
Failure either proves that no original occurrence covers the ray or
exhibits two distinct original occurrences which both cover it.
-/
public inductive CutCheck {size : Nat} (contains : Fin size → Prop) where
  /-- The supplied cut is uncovered in every original occurrence. -/
  | missing (absent : ∀ index, ¬ contains index)
  /-- Exactly one original occurrence contains the cut. -/
  | unique (index : Fin size) (inside : contains index) (only : ∀ other, contains other → other = index)
  /-- Both identified original occurrences contain the same cut. -/
  | overlap (first last : Fin size) (different : first ≠ last) (firstInside : contains first)
      (lastInside : contains last)

namespace CutCheck

/-- Scan the original bounded entries once and retain the exact cut occurrence, gap or overlap.

The head decision and the same original suffix observation determine the
result. A missing suffix combines its complete refutation with the head
decision. A repeated occurrence preserves both original bounded indices.
-/
@[expose] public def check : {size : Nat} → (contains : Fin size → Prop) → [DecidablePred contains] →
    CutCheck contains
  | 0, _, _ => .missing (fun index => Fin.elim0 index)
  | _ + 1, contains, _ =>
      let remaining := check (fun index => contains index.succ)
      if head : contains 0 then
        match remaining with
        | .missing absent => .unique 0 head (Fin.casesDependent (fun _ => rfl)
            (fun index present => False.elim (absent index present)))
        | .unique found present _ => .overlap 0 found.succ
            (fun equal => Nat.noConfusion (congrArg Fin.val equal)) head present
        | .overlap first _ _ present _ => .overlap 0 first.succ
            (fun equal => Nat.noConfusion (congrArg Fin.val equal)) head present
      else
        match remaining with
        | .missing absent => .missing (Fin.casesDependent head absent)
        | .unique found present only => .unique found.succ present
            (Fin.casesDependent (fun inside => False.elim (head inside))
              (fun index inside => congrArg Fin.succ (only index inside)))
        | .overlap first last different firstInside lastInside =>
            .overlap first.succ last.succ
              (fun equal => different (Fin.ext (Nat.succ.inj (congrArg Fin.val equal)))) firstInside lastInside

/-- Decide cut coverage on the actual same original ordered vertex link. -/
@[expose] public def ofLink (outgoing backwards : Corner owner → Direction parameter) (order : LinkOrder owner)
    (cut : Direction parameter) : CutCheck (cutContains outgoing backwards order cut) :=
  check (cutContains outgoing backwards order cut)

end CutCheck

section Link

variable {checked : Incidence gluing} {vertex : Fin vertexCount} {order : LinkOrder owner}
  {outgoing backwards : Corner owner → Direction parameter}

/-- Translate bounded strict orientation on the same original list to its occurrence-membership form. -/
private theorem proper_mem
    (proper : ∀ index : Fin order.corners.length,
      0 < Direction.cross (outgoing (order.corners[index.val]'index.isLt))
        (backwards (order.corners[index.val]'index.isLt))) :
    ∀ corner ∈ order.corners, 0 < Direction.cross (outgoing corner) (backwards corner) := by
  intro corner member
  obtain ⟨index, bound, original⟩ := List.Membership.getElem_of_mem member
  exact original ▸ proper ⟨index, bound⟩

/-- Observe the original closed-link winding using the single retained cut occurrence. -/
public theorem closed_link_turns_of_cut (positive : 0 < parameter) (link : VertexLink checked vertex order)
    (closed : order.closed = true)
    (seam : ∀ first last, checked.successor first = some last → outgoing first = backwards last)
    (proper : ∀ index : Fin order.corners.length,
      0 < Direction.cross (outgoing (order.corners[index.val]'index.isLt))
        (backwards (order.corners[index.val]'index.isLt)))
    (selected : Fin order.corners.length) (inside : cutContains outgoing backwards order Direction.one selected)
    (only : ∀ other, cutContains outgoing backwards order Direction.one other → other = selected) :
    Lifted.sum positive (sectorTurn positive outgoing backwards) order.corners = Lifted.fullTurn positive := by
  refine closed_link_turns positive link closed outgoing backwards seam (proper_mem proper) selected inside ?_
  intro corner member present
  obtain ⟨index, bound, original⟩ := List.Membership.getElem_of_mem member
  have observed : cutContains outgoing backwards order Direction.one ⟨index, bound⟩ := by
    change 0 ≤ Direction.cross (outgoing order.corners[index]) Direction.one ∧
      0 < Direction.cross Direction.one (backwards order.corners[index])
    rwa [original]
  have recognized := only ⟨index, bound⟩ observed
  exact original.symm.trans (congrArg (fun index : Fin order.corners.length => order.corners[index.val]'index.isLt)
    recognized)

/-- The outgoing ray at the last original position is a member of its own proper original sector. -/
public theorem open_link_has_cut (link : VertexLink checked vertex order)
    (proper : 0 < Direction.cross (outgoing link.last) (backwards link.last)) :
    cutContains outgoing backwards order (outgoing link.last) link.lastIndex := by
  change 0 ≤ Direction.cross (outgoing link.last) (outgoing link.last) ∧
    0 < Direction.cross (outgoing link.last) (backwards link.last)
  exact ⟨(Direction.cross_self (outgoing link.last)).symm ▸ le_rfl, proper⟩

/-- Observe the original open-link exterior scan using the single retained cut occurrence.

The checked cut is on the actual outgoing boundary ray. Strict
orientation places that ray in the last original link occurrence, so the
retained unique coverage calculation identifies the original open fan.
-/
public theorem open_link_affine_turn_of_cut {edge : PolynomialEdge} (link : VertexLink checked vertex order)
    (opened : order.closed = false) (start finish : Canonical)
    (real : ∀ time, edge.realPart.eval time = start.re + time * (finish.re - start.re))
    (imaginary : ∀ time, edge.imagPart.eval time = start.im + time * (finish.im - start.im))
    (startTime : edge.start = 0) (stopTime : edge.stop = 1) (comparison : Comparison edge parameter)
    (seam : ∀ first last, checked.successor first = some last → outgoing first = backwards last)
    (proper : ∀ index : Fin order.corners.length,
      0 < Direction.cross (outgoing (order.corners[index.val]'index.isLt))
        (backwards (order.corners[index.val]'index.isLt)))
    (outward : outgoing link.last = comparison.traversal.terminal.direction)
    (returning : backwards link.first = comparison.traversal.initial.direction.opposite)
    (noReversal : comparison.traversal.initial.direction.opposite ≠ comparison.traversal.terminal.direction)
    (selected : Fin order.corners.length)
    (only : ∀ other, cutContains outgoing backwards order (outgoing link.last) other → other = selected) :
    comparison.traversal.turn = Lifted.compose (Lifted.halfTurn comparison.traversal.positive)
      (Lifted.sum comparison.traversal.positive (sectorTurn comparison.traversal.positive outgoing backwards)
        order.corners).inverse := by
  have ending := only link.lastIndex (open_link_has_cut link (proper link.lastIndex))
  refine open_link_affine_turn link opened start finish real imaginary startTime stopTime comparison
    outgoing backwards seam (proper_mem proper) outward returning noReversal ?_
  intro corner member present
  obtain ⟨index, bound, original⟩ := List.Membership.getElem_of_mem member
  have observed : cutContains outgoing backwards order (outgoing link.last) ⟨index, bound⟩ := by
    change 0 ≤ Direction.cross (outgoing order.corners[index]) (outgoing link.last) ∧
      0 < Direction.cross (outgoing link.last) (backwards order.corners[index])
    rwa [original]
  have recognized := (only ⟨index, bound⟩ observed).trans ending.symm
  exact original.symm.trans (congrArg (fun index : Fin order.corners.length => order.corners[index.val]'index.isLt)
    recognized)

/-- A unique geometric cut on any original ray gives one full turn for the same closed checked link.

The change of cut multiplies the original directions by the conjugate of
that ray. The actual relative sector turns and their orientation are
preserved. Choosing a sector's own outgoing ray derives the required
covering occurrence directly.
-/
public theorem closed_link_turns_at_cut (positive : 0 < parameter) (link : VertexLink checked vertex order)
    (closed : order.closed = true) (cut : Direction parameter)
    (seam : ∀ first last, checked.successor first = some last → outgoing first = backwards last)
    (proper : ∀ index : Fin order.corners.length,
      0 < Direction.cross (outgoing (order.corners[index.val]'index.isLt))
        (backwards (order.corners[index.val]'index.isLt)))
    (selected : Fin order.corners.length) (inside : cutContains outgoing backwards order cut selected)
    (only : ∀ other, cutContains outgoing backwards order cut other → other = selected) :
    Lifted.sum positive (sectorTurn positive outgoing backwards) order.corners = Lifted.fullTurn positive := by
  let base := cut.conjugate
  let rotate := Direction.multiply positive base
  let first := fun corner => rotate (outgoing corner)
  let last := fun corner => rotate (backwards corner)
  have origin : rotate cut = Direction.one := Direction.conjugate_multiply positive cut
  have lower (a b : Direction parameter) :
      0 ≤ Direction.cross (rotate a) (rotate b) ↔ 0 ≤ Direction.cross a b := by
    change 0 ≤ Direction.cross (Direction.multiply positive base a) (Direction.multiply positive base b) ↔ _
    rw [Direction.cross_multiply_left]
    exact PositiveMul.nonnegative_mul_iff_of_positive _ _ (Direction.rotationScale_pos positive base a b)
  have upper (a b : Direction parameter) :
      0 < Direction.cross (rotate a) (rotate b) ↔ 0 < Direction.cross a b :=
    Direction.cross_multiply_pos_iff positive base a b
  have reads (index : Fin order.corners.length) :
      cutContains first last order Direction.one index ↔ cutContains outgoing backwards order cut index := by
    let corner := order.corners[index.val]'index.isLt
    change (0 ≤ Direction.cross (rotate (outgoing corner)) Direction.one ∧
      0 < Direction.cross Direction.one (rotate (backwards corner))) ↔ _
    rw [← origin]
    constructor
    · intro observed
      exact ⟨(lower _ _).mp observed.1, (upper _ _).mp observed.2⟩
    · intro original
      exact ⟨(lower _ _).mpr original.1, (upper _ _).mpr original.2⟩
  have closedRead := closed_link_turns_of_cut (outgoing := first) (backwards := last) positive link closed
    (fun corner following step => congrArg rotate (seam corner following step))
    (fun index => (upper _ _).mpr (proper index)) selected ((reads selected).mpr inside)
    (fun index observed => only index ((reads index).mp observed))
  have sectors := Lifted.sum_congr positive order.corners
    (sectorTurn positive outgoing backwards) (sectorTurn positive first last) (by
      intro corner _
      exact congrArg (Lifted.positiveTurn positive)
        (Direction.relative_multiply_left positive base (outgoing corner) (backwards corner)).symm)
  exact sectors.trans closedRead

end Link

end Purelib.Geometry.Surfaces.Triangulation.Turning
