module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
public import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Topology.Surface.Triangulation.Link.SuccessorOrder
import Purelib.Data.Fin
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Pairwise
import Purelib.Data.Rat.Fraction.Field
import Purelib.Topology.Mesh.EdgeCancellation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Boundary and incidence of the adjacent cells of a rational graph strip -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Fin (addCases addCases_left addCases_right addCases_split)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh
open IndexedQuadrilaterals (IndexedQuadrilateral)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Surface.Sewing

variable {strip : GraphStrip} {cuts : List Rational}

/-- The lower and upper vertices each retain one index per original slab endpoint. -/
abbrev Vertex (slabs : Slabs strip cuts) :=
  Fin ((slabs.intervals.length + 1) + (slabs.intervals.length + 1))

/-- The left group holds the exact lower ordinate occurrences. -/
@[expose] def lowerVertex (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1)) : slabs.Vertex :=
  index.castAdd _

/-- The right group holds the exact upper ordinate occurrences. -/
@[expose] def upperVertex (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1)) : slabs.Vertex :=
  index.natAdd _

/-- Read the original physical point of each retained graph endpoint. -/
@[expose] def vertex (slabs : Slabs strip cuts) : slabs.Vertex → Point Rational :=
  let x := Interval.Chain.endpoint slabs.intervals strip.horizontal.upper
  addCases (fun index => ⟨x index, strip.lowerAt (x index)⟩)
    (fun index => ⟨x index, strip.upperAt (x index)⟩)

/-- Every generated slab uses its four physical endpoint occurrences in positive boundary order. -/
@[expose] def quadrilateral (slabs : Slabs strip cuts) (cell : slabs.Cell) : IndexedQuadrilateral
    ((slabs.intervals.length + 1) + (slabs.intervals.length + 1)) :=
  ⟨slabs.lowerVertex cell.castSucc, slabs.lowerVertex cell.succ,
    slabs.upperVertex cell.succ, slabs.upperVertex cell.castSucc⟩

/-- The lower endpoint reads the actual left-bank ordinate at that same original horizontal value. -/
theorem lowerVertex_eval (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1)) :
    let x := Interval.Chain.endpoint slabs.intervals strip.horizontal.upper index
    slabs.vertex (slabs.lowerVertex index) = ⟨x, strip.lowerAt x⟩ := by
  dsimp only [vertex, lowerVertex]
  exact addCases_left _ _ index

/-- The upper endpoint reads the actual right-bank ordinate at that same original horizontal value. -/
theorem upperVertex_eval (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1)) :
    let x := Interval.Chain.endpoint slabs.intervals strip.horizontal.upper index
    slabs.vertex (slabs.upperVertex index) = ⟨x, strip.upperAt x⟩ := by
  dsimp only [vertex, upperVertex]
  exact addCases_right _ _ index

/-- The four strip chart endpoints agree with the actual indexed corner coordinates.

The shared vertical edge uses the exact same endpoint indices in consecutive
cells, while the upper and lower horizontal sides keep their own graph sources.
-/
theorem corner_images (slabs : Slabs strip cuts) (regular : strip.Regular) (cell : slabs.Cell) :
    let child := slabs.stripAt cell
    let quad := slabs.quadrilateral cell
    child.forward.eval ⟨child.horizontal.lower, 0⟩ = slabs.vertex quad.first ∧
      child.forward.eval ⟨child.horizontal.upper, 0⟩ = slabs.vertex quad.second ∧
      child.forward.eval ⟨child.horizontal.upper, 1⟩ = slabs.vertex quad.third ∧
      child.forward.eval ⟨child.horizontal.lower, 1⟩ = slabs.vertex quad.fourth := by
  let child := slabs.stripAt cell
  let childRegular := slabs.regularAt regular cell
  have left := Interval.Chain.endpoint_start slabs.intervals strip.horizontal.upper cell
  have right := slabs.chain.endpoint_finish cell
  have lower : child.horizontal.Contains child.horizontal.lower :=
    ⟨Basic.le_refl _, child.horizontal.valid⟩
  have upper : child.horizontal.Contains child.horizontal.upper :=
    ⟨child.horizontal.valid, Basic.le_refl _⟩
  dsimp only [quadrilateral]
  constructor
  · rewrite [forward_eval childRegular _ lower, lowerVertex_eval, left]
    apply Point.ext
    · rfl
    · change strip.lowerAt child.horizontal.lower + 0 * _ = strip.lowerAt child.horizontal.lower
      ring1
  constructor
  · rewrite [forward_eval childRegular _ upper, lowerVertex_eval, right]
    apply Point.ext
    · rfl
    · change strip.lowerAt child.horizontal.upper + 0 * _ = strip.lowerAt child.horizontal.upper
      ring1
  constructor
  · rewrite [forward_eval childRegular _ upper, upperVertex_eval, right]
    apply Point.ext
    · rfl
    · change strip.lowerAt child.horizontal.upper + 1 * _ = strip.upperAt child.horizontal.upper
      change strip.lowerAt child.horizontal.upper +
        1 * (strip.upperAt child.horizontal.upper - strip.lowerAt child.horizontal.upper) = _
      ring1
  · rewrite [forward_eval childRegular _ lower, upperVertex_eval, left]
    apply Point.ext
    · rfl
    · change strip.lowerAt child.horizontal.lower +
        1 * (strip.upperAt child.horizontal.lower - strip.lowerAt child.horizontal.lower) =
        strip.upperAt child.horizontal.lower
      ring1

/-- Consecutive cells have the same physical vertical side at every original height parameter.

The left cell traverses its right side from bottom to top. The right
cell traverses its left side from top to bottom, so their two directed
boundary occurrences are opposed.
-/
theorem verticalSide_eq (slabs : Slabs strip cuts) (regular : strip.Regular)
    (cell : slabs.Cell) (following : cell.val + 1 < slabs.intervals.length) (height : Rational) :
    let left := slabs.stripAt cell
    let right := slabs.stripAt ⟨cell.val + 1, following⟩
    left.forward.eval ⟨left.horizontal.upper, height⟩ =
      right.forward.eval ⟨right.horizontal.lower, height⟩ := by
  let next : slabs.Cell := ⟨cell.val + 1, following⟩
  let left := slabs.stripAt cell
  let right := slabs.stripAt next
  change left.forward.eval ⟨left.horizontal.upper, height⟩ =
    right.forward.eval ⟨right.horizontal.lower, height⟩
  rewrite [forward_eval (slabs.regularAt regular cell) _
      ⟨left.horizontal.valid, Basic.le_refl _⟩,
    forward_eval (slabs.regularAt regular next) _
      ⟨Basic.le_refl _, right.horizontal.valid⟩]
  have joined : left.horizontal.upper = right.horizontal.lower :=
    slabs.chain.adjacent cell.val following
  change (⟨left.horizontal.upper, strip.lowerAt left.horizontal.upper + height *
    (strip.upperAt left.horizontal.upper - strip.lowerAt left.horizontal.upper)⟩ : Point Rational) =
    ⟨right.horizontal.lower, strip.lowerAt right.horizontal.lower + height *
      (strip.upperAt right.horizontal.lower - strip.lowerAt right.horizontal.lower)⟩
  rewrite [joined]
  rfl

/-- Triangulate each original slab across the same positively oriented diagonal. -/
@[expose] def faces (slabs : Slabs strip cuts) :
    Fin (slabs.intervals.length + slabs.intervals.length) →
      Stokes.OrientedTriangle ((slabs.intervals.length + 1) + (slabs.intervals.length + 1)) :=
  addCases (fun cell => (slabs.quadrilateral cell).firstTriangle)
    (fun cell => (slabs.quadrilateral cell).secondTriangle)

/-- The actual directed edge occurrences compute the original internal pairs and exterior. -/
@[expose] def triangulation (slabs : Slabs strip cuts) :
    Stokes.Triangulation ((slabs.intervals.length + 1) + (slabs.intervals.length + 1))
      (slabs.intervals.length + slabs.intervals.length) :=
  EdgeCancellation.triangulateFaces slabs.faces

/-- Automatic cancellation keeps the exact generated face at each original position. -/
theorem triangulation_faces (slabs : Slabs strip cuts)
    (face : Fin (slabs.intervals.length + slabs.intervals.length)) :
    slabs.triangulation.faces face = slabs.faces face := by
  unfold triangulation
  exact EdgeCancellation.triangulateFaces_faces slabs.faces face

/-- One lower and one upper vertex always occupy different bounded indices. -/
private theorem lower_ne_upper (slabs : Slabs strip cuts)
    (left right : Fin (slabs.intervals.length + 1)) :
    slabs.lowerVertex left ≠ slabs.upperVertex right := by
  intro same
  have unequal := left.isLt
  have values := congrArg Fin.val same
  change left.val = slabs.intervals.length + 1 + right.val at values
  omega0

/-- Each of the two face kinds uses three distinct original boundary vertices. -/
theorem distinctFaces (slabs : Slabs strip cuts) : Corner.DistinctFaces slabs.triangulation := by
  intro face
  rewrite [triangulation, EdgeCancellation.triangulateFaces_faces]
  rcases addCases_split face with ⟨cell, original⟩ | ⟨cell, original⟩
  · rewrite [original, faces, addCases_left]
    refine ⟨?_, lower_ne_upper slabs _ _, (lower_ne_upper slabs _ _).symm⟩
    intro equal
    have values := congrArg Fin.val equal
    change cell.val = cell.val + 1 at values
    omega0
  · rewrite [original, faces, addCases_right]
    refine ⟨lower_ne_upper slabs _ _, ?_, (lower_ne_upper slabs _ _).symm⟩
    intro equal
    have values := congrArg Fin.val equal
    change slabs.intervals.length + 1 + (cell.val + 1) = slabs.intervals.length + 1 + cell.val at values
    omega0

/-- Compute the original incidence and its gluing tables on the exact generated triangles. -/
def incidence (slabs : Slabs strip cuts) :
    {gluing : Gluing slabs.triangulation // Incidence gluing} :=
  Gluing.ofTriangulation slabs.triangulation slabs.distinctFaces

/-- A corner of the first triangle in the selected slab. -/
private def firstCorner (slabs : Slabs strip cuts) (cell : slabs.Cell) (position : Fin 3) :
    Corner slabs.triangulation := ⟨cell.castAdd _, position⟩

/-- A corner of the second triangle in the selected slab. -/
private def secondCorner (slabs : Slabs strip cuts) (cell : slabs.Cell) (position : Fin 3) :
    Corner slabs.triangulation := ⟨cell.natAdd _, position⟩

/-- Each actual corner retains its source slab and triangle. -/
private theorem corner_cases (slabs : Slabs strip cuts) (corner : Corner slabs.triangulation) :
    (∃ cell, corner = slabs.firstCorner cell corner.position) ∨
      (∃ cell, corner = slabs.secondCorner cell corner.position) := by
  rcases addCases_split corner.face with ⟨cell, selected⟩ | ⟨cell, selected⟩
  · exact .inl ⟨cell, Corner.ext selected rfl⟩
  · exact .inr ⟨cell, Corner.ext selected rfl⟩

/-- The first triangle visits the left lower, right lower and right upper endpoint values. -/
private theorem first_vertex (slabs : Slabs strip cuts) (cell : slabs.Cell) (position : Fin 3) :
    (slabs.firstCorner cell position).vertex.val =
      if position = 0 then cell.val
      else if position = 1 then cell.val + 1
      else slabs.intervals.length + 1 + (cell.val + 1) := by
  unfold Corner.vertex
  change (SewnPrimitiveFaces.corner (slabs.triangulation.faces (cell.castAdd _)) position).val = _
  rewrite [triangulation, EdgeCancellation.triangulateFaces_faces, faces, addCases_left]
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl <;> rfl

/-- The second triangle visits the left lower, right upper and left upper endpoint values. -/
private theorem second_vertex (slabs : Slabs strip cuts) (cell : slabs.Cell) (position : Fin 3) :
    (slabs.secondCorner cell position).vertex.val =
      if position = 0 then cell.val
      else if position = 1 then slabs.intervals.length + 1 + (cell.val + 1)
      else slabs.intervals.length + 1 + cell.val := by
  unfold Corner.vertex
  change (SewnPrimitiveFaces.corner (slabs.triangulation.faces (cell.natAdd _)) position).val = _
  rewrite [triangulation, EdgeCancellation.triangulateFaces_faces, faces, addCases_right]
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl <;> rfl

/-- The outgoing edge of the first triangle advances its original corner clock. -/
private theorem first_next (slabs : Slabs strip cuts) (cell : slabs.Cell) (position : Fin 3) :
    (slabs.firstCorner cell position).next = slabs.firstCorner cell (Corner.nextPosition position) := rfl

/-- The outgoing edge of the second triangle advances its original corner clock. -/
private theorem second_next (slabs : Slabs strip cuts) (cell : slabs.Cell) (position : Fin 3) :
    (slabs.secondCorner cell position).next = slabs.secondCorner cell (Corner.nextPosition position) := rfl

/-- The first corner of the first triangle reads the left lower endpoint. -/
private theorem first_vertex_zero (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (slabs.firstCorner cell 0).vertex.val = cell.val :=
  slabs.first_vertex cell 0

/-- The second corner of the first triangle reads the right lower endpoint. -/
private theorem first_vertex_one (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (slabs.firstCorner cell 1).vertex.val = cell.val + 1 :=
  slabs.first_vertex cell 1

/-- The third corner of the first triangle reads the right upper endpoint. -/
private theorem first_vertex_two (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (slabs.firstCorner cell 2).vertex.val = slabs.intervals.length + 1 + (cell.val + 1) :=
  slabs.first_vertex cell 2

/-- The first corner of the second triangle reads the left lower endpoint. -/
private theorem second_vertex_zero (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (slabs.secondCorner cell 0).vertex.val = cell.val :=
  slabs.second_vertex cell 0

/-- The second corner of the second triangle reads the right upper endpoint. -/
private theorem second_vertex_one (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (slabs.secondCorner cell 1).vertex.val = slabs.intervals.length + 1 + (cell.val + 1) :=
  slabs.second_vertex cell 1

/-- The third corner of the second triangle reads the left upper endpoint. -/
private theorem second_vertex_two (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (slabs.secondCorner cell 2).vertex.val = slabs.intervals.length + 1 + cell.val :=
  slabs.second_vertex cell 2

/-- The original triangle clock advances its first corner to the second. -/
private theorem next_zero : Corner.nextPosition (0 : Fin 3) = 1 := rfl

/-- The original triangle clock advances its second corner to the third. -/
private theorem next_one : Corner.nextPosition (1 : Fin 3) = 2 := rfl

/-- The original triangle clock advances its third corner back to the first. -/
private theorem next_two : Corner.nextPosition (2 : Fin 3) = 0 := rfl

/-- The directed vertex pair identifies its unique original slab-triangle corner. -/
private theorem edge_injective (slabs : Slabs strip cuts) (left right : Corner slabs.triangulation)
    (equal : left.edge = right.edge) : left = right := by
  have start := congrArg (fun edge : Stokes.OrientedEdge _ => edge.start.val) equal
  have finish := congrArg (fun edge : Stokes.OrientedEdge _ => edge.finish.val) equal
  change left.vertex.val = right.vertex.val at start
  change left.next.vertex.val = right.next.vertex.val at finish
  rcases slabs.corner_cases left with ⟨i, reading⟩ | ⟨i, reading⟩ <;>
    rcases slabs.corner_cases right with ⟨j, other⟩ | ⟨j, other⟩ <;>
    rewrite [reading, other] at start finish ⊢ <;>
    have iBound := i.isLt <;> have jBound := j.isLt <;>
    rcases Purelib.Data.Fin.Cases.three left.position with pos | pos | pos <;>
    rcases Purelib.Data.Fin.Cases.three right.position with nextPos | nextPos | nextPos <;>
    rewrite [pos, nextPos] at start finish ⊢ <;>
    simp only [first_next, second_next, next_zero, next_one, next_two, first_vertex_zero, first_vertex_one,
      first_vertex_two, second_vertex_zero, second_vertex_one, second_vertex_two] at start finish
  all_goals first | (exfalso; omega0) |
    (have same : i.val = j.val := by omega0
     cases Fin.ext same
     rfl)

/-- The original incidence certificate used by the link constructions. -/
private abbrev checked (slabs : Slabs strip cuts) := slabs.incidence.property

/-- A physically reversed original corner is paired by the computed incidence. -/
private theorem mate_of_reverse (slabs : Slabs strip cuts) (original other : Corner slabs.triangulation)
    (reverse : other.edge = original.edge.reverse) : slabs.checked.mate original = some other := by
  cases originalSlot : slabs.checked.slot original with
  | interior index flipped =>
      have actual := slabs.checked.mate_of_internal original index flipped originalSlot
      rw [actual]
      exact congrArg some (slabs.edge_injective _ _ ((slabs.checked.mate_edge _ _ actual).trans reverse.symm))
  | boundary left =>
      have absent := slabs.checked.mate_of_boundary original left originalSlot
      cases otherSlot : slabs.checked.slot other with
      | interior index flipped =>
          have paired := slabs.checked.mate_of_internal other index flipped otherSlot
          have pairedEdge := slabs.checked.mate_edge _ _ paired
          rw [reverse, Stokes.OrientedEdge.reverse_reverse] at pairedEdge
          have same := slabs.edge_injective _ _ pairedEdge
          rw [same] at paired
          rw [slabs.checked.mate_twice _ _ paired] at absent
          cases absent
      | boundary right =>
          have leftEdge := slabs.checked.slot_edge original
          have rightEdge := slabs.checked.slot_edge other
          rw [originalSlot] at leftEdge
          rw [otherSlot] at rightEdge
          change (slabs.triangulation.boundary[left.val]'left.isLt) = original.edge at leftEdge
          change (slabs.triangulation.boundary[right.val]'right.isLt) = other.edge at rightEdge
          have ordered : slabs.triangulation.boundary.Pairwise (fun a b => a ≠ b.reverse) :=
            EdgeCancellation.triangulateFaces_noReversePair slabs.faces
          have different : left.val ≠ right.val := by
            intro atSame
            have sameSlot : left = right := Fin.ext atSame
            cases sameSlot
            have same := slabs.edge_injective original other (leftEdge.symm.trans rightEdge)
            cases same
            exact Corner.edge_nonloop slabs.distinctFaces original
              (congrArg Stokes.OrientedEdge.start reverse)
          rcases Nat.lt_or_ge left.val right.val with forward | backward
          · have prohibited := Purelib.Data.List.Pairwise.pairwise_getElem ordered
              left.val right.val left.isLt right.isLt forward
            rw [leftEdge, rightEdge, reverse, Stokes.OrientedEdge.reverse_reverse] at prohibited
            exact False.elim (prohibited rfl)
          · have strict : right.val < left.val := Nat.lt_of_le_of_ne backward (Ne.symm different)
            have prohibited := Purelib.Data.List.Pairwise.pairwise_getElem ordered
              right.val left.val right.isLt left.isLt strict
            rw [leftEdge, rightEdge, reverse] at prohibited
            exact False.elim (prohibited rfl)

/-- An outgoing edge with no reversed corner is a boundary occurrence in the computed incidence. -/
private theorem mate_none_of_absent (slabs : Slabs strip cuts) (original : Corner slabs.triangulation)
    (absent : ∀ other : Corner slabs.triangulation, other.edge ≠ original.edge.reverse) :
    slabs.checked.mate original = none := by
  cases found : slabs.checked.mate original with
  | none => rfl
  | some other => exact False.elim (absent other (slabs.checked.mate_edge _ _ found))

/-- The diagonal of each slab pairs its first and second original triangles. -/
private theorem diagonal_mate (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    slabs.checked.mate (slabs.firstCorner cell 2) = some (slabs.secondCorner cell 0) := by
  apply slabs.mate_of_reverse
  apply EdgeCancellation.edge_eq_of_endpoints
  all_goals apply Fin.ext
  · change (slabs.secondCorner cell 0).vertex.val = (slabs.firstCorner cell 2).next.vertex.val
    rw [first_next, next_two, second_vertex_zero, first_vertex_zero]
  · change (slabs.secondCorner cell 0).next.vertex.val = (slabs.firstCorner cell 2).vertex.val
    rw [second_next, next_zero, second_vertex_one, first_vertex_two]

/-- The right side of one slab pairs with the same left side of its following slab. -/
private theorem vertical_mate (slabs : Slabs strip cuts) (left right : slabs.Cell)
    (joined : left.val + 1 = right.val) :
    slabs.checked.mate (slabs.firstCorner left 1) = some (slabs.secondCorner right 2) := by
  apply slabs.mate_of_reverse
  apply EdgeCancellation.edge_eq_of_endpoints
  all_goals apply Fin.ext
  · change (slabs.secondCorner right 2).vertex.val = (slabs.firstCorner left 1).next.vertex.val
    rw [first_next, next_one, second_vertex_two, first_vertex_two, joined]
  · change (slabs.secondCorner right 2).next.vertex.val = (slabs.firstCorner left 1).vertex.val
    rw [second_next, next_two, second_vertex_zero, first_vertex_one, joined]

/-- The exterior sides consist of the two graph chains and the first and last vertical edges. -/
private theorem exterior_mate (slabs : Slabs strip cuts) (original : Corner slabs.triangulation)
    (side : (∃ cell, original = slabs.firstCorner cell 0) ∨
      (∃ cell, original = slabs.secondCorner cell 1) ∨
      (∃ cell, cell.val + 1 = slabs.intervals.length ∧ original = slabs.firstCorner cell 1) ∨
      (∃ cell, cell.val = 0 ∧ original = slabs.secondCorner cell 2)) :
    slabs.checked.mate original = none := by
  apply slabs.mate_none_of_absent
  intro other equal
  have start := congrArg (fun edge : Stokes.OrientedEdge _ => edge.start.val) equal
  have finish := congrArg (fun edge : Stokes.OrientedEdge _ => edge.finish.val) equal
  change other.vertex.val = original.next.vertex.val at start
  change other.next.vertex.val = original.vertex.val at finish
  rcases side with ⟨i, reading⟩ | ⟨i, reading⟩ | ⟨i, endpoint, reading⟩ | ⟨i, endpoint, reading⟩ <;>
    rcases slabs.corner_cases other with ⟨j, otherReading⟩ | ⟨j, otherReading⟩ <;>
    rewrite [reading, otherReading] at start finish <;> have iBound := i.isLt <;> have jBound := j.isLt <;>
    rcases Purelib.Data.Fin.Cases.three other.position with pos | pos | pos <;>
    rewrite [pos] at start finish <;>
    simp only [first_next, second_next, next_zero, next_one, next_two, first_vertex_zero, first_vertex_one,
      first_vertex_two, second_vertex_zero, second_vertex_one, second_vertex_two] at start finish <;>
    omega0

/-- Original corners in the two different face banks are distinct. -/
private theorem first_second_ne (slabs : Slabs strip cuts) (left right : slabs.Cell) (p q : Fin 3) :
    slabs.firstCorner left p ≠ slabs.secondCorner right q := by
  intro same
  have faces := congrArg (fun corner : Corner slabs.triangulation => corner.face.val) same
  change left.val = slabs.intervals.length + right.val at faces
  have bound := left.isLt
  omega0

/-- An original corner with a different cyclic coordinate is distinct. -/
private theorem position_ne {slabs : Slabs strip cuts} {a b : Corner slabs.triangulation}
    (different : a.position ≠ b.position) : a ≠ b :=
  fun equal => different (congrArg Corner.position equal)

/-- Classify every original corner at a lower endpoint by its neighboring slabs. -/
private theorem lower_covered (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1))
    (word : List (Corner slabs.triangulation))
    (firstRight : ∀ cell : slabs.Cell, cell.val = index.val → slabs.firstCorner cell 0 ∈ word)
    (secondRight : ∀ cell : slabs.Cell, cell.val = index.val → slabs.secondCorner cell 0 ∈ word)
    (firstLeft : ∀ cell : slabs.Cell, cell.val + 1 = index.val → slabs.firstCorner cell 1 ∈ word) :
    ∀ original : Corner slabs.triangulation, original.vertex = slabs.lowerVertex index → original ∈ word := by
  intro original incident
  have coord := congrArg Fin.val incident
  change original.vertex.val = index.val at coord
  have indexBound := index.isLt
  rcases slabs.corner_cases original with ⟨cell, reading⟩ | ⟨cell, reading⟩ <;>
    rewrite [reading] at coord ⊢ <;> have cellBound := cell.isLt <;>
    rcases Purelib.Data.Fin.Cases.three original.position with pos | pos | pos <;>
    rewrite [pos] at coord ⊢ <;>
    simp only [first_vertex_zero, first_vertex_one, first_vertex_two,
      second_vertex_zero, second_vertex_one, second_vertex_two] at coord
  · exact firstRight cell coord
  · exact firstLeft cell coord
  · omega0
  · exact secondRight cell coord
  · omega0
  · omega0

/-- Classify every original corner at an upper endpoint by its neighboring slabs. -/
private theorem upper_covered (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1))
    (word : List (Corner slabs.triangulation))
    (secondRight : ∀ cell : slabs.Cell, cell.val = index.val → slabs.secondCorner cell 2 ∈ word)
    (firstLeft : ∀ cell : slabs.Cell, cell.val + 1 = index.val → slabs.firstCorner cell 2 ∈ word)
    (secondLeft : ∀ cell : slabs.Cell, cell.val + 1 = index.val → slabs.secondCorner cell 1 ∈ word) :
    ∀ original : Corner slabs.triangulation, original.vertex = slabs.upperVertex index → original ∈ word := by
  intro original incident
  have coord := congrArg Fin.val incident
  change original.vertex.val = slabs.intervals.length + 1 + index.val at coord
  have indexBound := index.isLt
  rcases slabs.corner_cases original with ⟨cell, reading⟩ | ⟨cell, reading⟩ <;>
    rewrite [reading] at coord ⊢ <;> have cellBound := cell.isLt <;>
    rcases Purelib.Data.Fin.Cases.three original.position with pos | pos | pos <;>
    rewrite [pos] at coord ⊢ <;>
    simp only [first_vertex_zero, first_vertex_one, first_vertex_two,
      second_vertex_zero, second_vertex_one, second_vertex_two] at coord
  · omega0
  · omega0
  · exact firstLeft cell (by omega0)
  · omega0
  · exact secondLeft cell (by omega0)
  · exact secondRight cell (by omega0)

/-- Certify a finite original boundary link by its actual successor chain, occurrence list and endpoints. -/
private theorem pathLink (slabs : Slabs strip cuts) (vertex : slabs.Vertex)
    (first : Corner slabs.triangulation) (rest : List (Corner slabs.triangulation))
    (unique : (first :: rest).Nodup)
    (located : ∀ corner ∈ first :: rest, Corner.vertex corner = vertex)
    (covered : ∀ corner : Corner slabs.triangulation, corner.vertex = vertex → corner ∈ first :: rest)
    (chain : (first :: rest).IsChain fun a b => slabs.checked.successor a = some b)
    (incoming : slabs.checked.predecessor first = none)
    (outgoing : slabs.checked.successor (rest.getLastD first) = none) :
    VertexLink slabs.checked vertex (LinkOrder.path (first :: rest)) := by
  refine VertexLink.ofChain (by intro impossible; cases impossible) unique ?_ ?_ chain ⟨incoming, outgoing⟩
  · intro index
    exact located _ (List.getElem_mem index.isLt)
  · intro index incident
    exact covered _ incident

/-- Bottom, top and the two end sides terminate their original successor steps. -/
private theorem exterior_successor (slabs : Slabs strip cuts) (original : Corner slabs.triangulation)
    (side : (∃ cell, original = slabs.firstCorner cell 0) ∨
      (∃ cell, original = slabs.secondCorner cell 1) ∨
      (∃ cell, cell.val + 1 = slabs.intervals.length ∧ original = slabs.firstCorner cell 1) ∨
      (∃ cell, cell.val = 0 ∧ original = slabs.secondCorner cell 2)) :
    slabs.checked.successor original = none := by
  change (slabs.checked.mate original).map Corner.next = none
  rw [slabs.exterior_mate original side]
  rfl

/-- Two different original corners give a duplicate-free two-corner link. -/
private theorem corners_pair_unique {slabs : Slabs strip cuts} {a b : Corner slabs.triangulation}
    (different : a ≠ b) : [a, b].Nodup :=
  .cons (fun _ member => by
    cases member with
    | head => exact different
    | tail _ absent => nomatch absent)
    (.cons (fun _ absent => by nomatch absent) .nil)

/-- Three pairwise different original corners give a duplicate-free three-corner link. -/
private theorem corners_triple_unique {slabs : Slabs strip cuts} {a b c : Corner slabs.triangulation}
    (first : a ≠ b) (last : a ≠ c) (inner : b ≠ c) : [a, b, c].Nodup :=
  .cons (fun _ member => by
    cases member with
    | head => exact first
    | tail _ member =>
        cases member with
        | head => exact last
        | tail _ absent => nomatch absent)
    (corners_pair_unique inner)

/-- The actual two corner occurrences at the lower left endpoint. -/
private def lowerFirst (slabs : Slabs strip cuts) (cell : slabs.Cell) : LinkOrder slabs.triangulation :=
  .path [slabs.secondCorner cell 0, slabs.firstCorner cell 0]

/-- The first slab's lower left endpoint has its genuine boundary link path. -/
private theorem lowerFirst_valid (slabs : Slabs strip cuts) (cell : slabs.Cell) (first : cell.val = 0) :
    VertexLink slabs.checked (slabs.lowerVertex cell.castSucc) (slabs.lowerFirst cell) := by
  apply slabs.pathLink
  · exact corners_pair_unique (Ne.symm (slabs.first_second_ne cell cell 0 0))
  · intro corner member
    cases member with
    | head => exact Fin.ext (slabs.second_vertex_zero cell)
    | tail _ member =>
        cases member with
        | head => exact Fin.ext (slabs.first_vertex_zero cell)
        | tail _ absent => nomatch absent
  · apply slabs.lower_covered
    · intro other equal
      have read : other = cell := Fin.ext equal
      rw [read]
      exact .tail _ (.head _)
    · intro other equal
      have read : other = cell := Fin.ext equal
      rw [read]
      exact .head _
    · intro other equal
      change other.val + 1 = cell.val at equal
      omega0
  · apply List.IsChain.cons_cons
    · change (slabs.checked.mate (slabs.secondCorner cell 0)).map Corner.next = some (slabs.firstCorner cell 0)
      rw [slabs.checked.mate_twice _ _ (slabs.diagonal_mate cell)]
      rfl
    · exact List.IsChain.singleton _
  · change slabs.checked.mate (slabs.secondCorner cell 2) = none
    exact slabs.exterior_mate _ (.inr (.inr (.inr ⟨cell, first, rfl⟩)))
  · exact slabs.exterior_successor _ (.inl ⟨cell, rfl⟩)

/-- The last lower endpoint has exactly the first triangle's corner on the final slab. -/
private def lowerLast (slabs : Slabs strip cuts) (cell : slabs.Cell) : LinkOrder slabs.triangulation :=
  .path [slabs.firstCorner cell 1]

/-- The final slab's lower right endpoint has its genuine one-corner boundary link. -/
private theorem lowerLast_valid (slabs : Slabs strip cuts) (cell : slabs.Cell)
    (last : cell.val + 1 = slabs.intervals.length) :
    VertexLink slabs.checked (slabs.lowerVertex cell.succ) (slabs.lowerLast cell) := by
  apply slabs.pathLink
  · exact .cons (fun _ missing => by nomatch missing) .nil
  · intro corner member
    cases member with
    | head => exact Fin.ext (slabs.first_vertex_one cell)
    | tail _ absent => nomatch absent
  · apply slabs.lower_covered
    · intro other same
      change other.val = cell.val + 1 at same
      have bound := other.isLt
      omega0
    · intro other same
      change other.val = cell.val + 1 at same
      have bound := other.isLt
      omega0
    · intro other same
      have read : other = cell := Fin.ext (by
        change other.val + 1 = cell.val + 1 at same
        omega0)
      rw [read]
      exact .head _
  · exact List.IsChain.singleton _
  · change slabs.checked.mate (slabs.firstCorner cell 0) = none
    exact slabs.exterior_mate _ (.inl ⟨cell, rfl⟩)
  · exact slabs.exterior_successor _ (.inr (.inr (.inl ⟨cell, last, rfl⟩)))

/-- The lower interior seam endpoint visits the previous slab before the following one. -/
private def lowerMiddle (slabs : Slabs strip cuts) (left right : slabs.Cell) : LinkOrder slabs.triangulation :=
  .path [slabs.firstCorner left 1, slabs.secondCorner right 0, slabs.firstCorner right 0]

/-- Two adjoining slabs give the actual three-corner lower seam link. -/
private theorem lowerMiddle_valid (slabs : Slabs strip cuts) (left right : slabs.Cell)
    (joined : left.val + 1 = right.val) :
    VertexLink slabs.checked (slabs.lowerVertex right.castSucc) (slabs.lowerMiddle left right) := by
  apply slabs.pathLink
  · have firstDifferent := slabs.first_second_ne left right 1 0
    have lastDifferent := (slabs.first_second_ne right right 0 0).symm
    have positionDifferent : slabs.firstCorner left 1 ≠ slabs.firstCorner right 0 :=
      position_ne (by change (1 : Fin 3) ≠ 0; decide +kernel)
    exact corners_triple_unique firstDifferent positionDifferent lastDifferent
  · intro corner member
    cases member with
    | head => exact Fin.ext ((slabs.first_vertex_one left).trans joined)
    | tail _ member =>
        cases member with
        | head => exact Fin.ext (slabs.second_vertex_zero right)
        | tail _ member =>
            cases member with
            | head => exact Fin.ext (slabs.first_vertex_zero right)
            | tail _ absent => nomatch absent
  · apply slabs.lower_covered
    · intro other equal
      rw [show other = right from Fin.ext equal]
      exact .tail _ (.tail _ (.head _))
    · intro other equal
      rw [show other = right from Fin.ext equal]
      exact .tail _ (.head _)
    · intro other equal
      rw [show other = left from Fin.ext (by
        change other.val + 1 = right.val at equal
        omega0)]
      exact .head _
  · apply List.IsChain.cons_cons
    · change (slabs.checked.mate (slabs.firstCorner left 1)).map Corner.next = some (slabs.secondCorner right 0)
      rw [slabs.vertical_mate left right joined]
      rfl
    · apply List.IsChain.cons_cons
      · change (slabs.checked.mate (slabs.secondCorner right 0)).map Corner.next =
          some (slabs.firstCorner right 0)
        rw [slabs.checked.mate_twice _ _ (slabs.diagonal_mate right)]
        rfl
      · exact List.IsChain.singleton _
  · change slabs.checked.mate (slabs.firstCorner left 0) = none
    exact slabs.exterior_mate _ (.inl ⟨left, rfl⟩)
  · exact slabs.exterior_successor _ (.inl ⟨right, rfl⟩)

/-- The first upper endpoint has exactly the second triangle's corner on the first slab. -/
private def upperFirst (slabs : Slabs strip cuts) (cell : slabs.Cell) : LinkOrder slabs.triangulation :=
  .path [slabs.secondCorner cell 2]

/-- The first slab's upper left endpoint has its genuine one-corner boundary link. -/
private theorem upperFirst_valid (slabs : Slabs strip cuts) (cell : slabs.Cell) (first : cell.val = 0) :
    VertexLink slabs.checked (slabs.upperVertex cell.castSucc) (slabs.upperFirst cell) := by
  apply slabs.pathLink
  · exact .cons (fun _ missing => by nomatch missing) .nil
  · intro corner member
    cases member with
    | head => exact Fin.ext (slabs.second_vertex_two cell)
    | tail _ absent => nomatch absent
  · apply slabs.upper_covered
    · intro other equal
      rw [show other = cell from Fin.ext equal]
      exact .head _
    · intro other equal
      change other.val + 1 = cell.val at equal
      omega0
    · intro other equal
      change other.val + 1 = cell.val at equal
      omega0
  · exact List.IsChain.singleton _
  · change slabs.checked.mate (slabs.secondCorner cell 1) = none
    exact slabs.exterior_mate _ (.inr (.inl ⟨cell, rfl⟩))
  · exact slabs.exterior_successor _ (.inr (.inr (.inr ⟨cell, first, rfl⟩)))

/-- Upper seam endpoints visit the following slab before the previous one. -/
private def upperMiddle (slabs : Slabs strip cuts) (left right : slabs.Cell) : LinkOrder slabs.triangulation :=
  .path [slabs.secondCorner right 2, slabs.firstCorner left 2, slabs.secondCorner left 1]

/-- Two adjoining slabs give the actual three-corner upper seam link. -/
private theorem upperMiddle_valid (slabs : Slabs strip cuts) (left right : slabs.Cell)
    (joined : left.val + 1 = right.val) :
    VertexLink slabs.checked (slabs.upperVertex right.castSucc) (slabs.upperMiddle left right) := by
  apply slabs.pathLink
  · have firstDifferent := (slabs.first_second_ne left right 2 2).symm
    have lastDifferent := slabs.first_second_ne left left 2 1
    have positionDifferent : slabs.secondCorner right 2 ≠ slabs.secondCorner left 1 :=
      position_ne (by change (2 : Fin 3) ≠ 1; decide +kernel)
    exact corners_triple_unique firstDifferent positionDifferent lastDifferent
  · intro corner member
    cases member with
    | head => exact Fin.ext (slabs.second_vertex_two right)
    | tail _ member =>
        cases member with
        | head => exact Fin.ext ((slabs.first_vertex_two left).trans (congrArg _ joined))
        | tail _ member =>
            cases member with
            | head => exact Fin.ext ((slabs.second_vertex_one left).trans (congrArg _ joined))
            | tail _ absent => nomatch absent
  · apply slabs.upper_covered
    · intro other equal
      rw [show other = right from Fin.ext equal]
      exact .head _
    · intro other equal
      rw [show other = left from Fin.ext (by
        change other.val + 1 = right.val at equal
        omega0)]
      exact .tail _ (.head _)
    · intro other equal
      rw [show other = left from Fin.ext (by
        change other.val + 1 = right.val at equal
        omega0)]
      exact .tail _ (.tail _ (.head _))
  · apply List.IsChain.cons_cons
    · change (slabs.checked.mate (slabs.secondCorner right 2)).map Corner.next = some (slabs.firstCorner left 2)
      rw [slabs.checked.mate_twice _ _ (slabs.vertical_mate left right joined)]
      rfl
    · apply List.IsChain.cons_cons
      · change (slabs.checked.mate (slabs.firstCorner left 2)).map Corner.next =
          some (slabs.secondCorner left 1)
        rw [slabs.diagonal_mate left]
        rfl
      · exact List.IsChain.singleton _
  · change slabs.checked.mate (slabs.secondCorner right 1) = none
    exact slabs.exterior_mate _ (.inr (.inl ⟨right, rfl⟩))
  · exact slabs.exterior_successor _ (.inr (.inl ⟨left, rfl⟩))

/-- The upper terminal endpoint keeps the final slab's two original corners. -/
private def upperLast (slabs : Slabs strip cuts) (cell : slabs.Cell) : LinkOrder slabs.triangulation :=
  .path [slabs.firstCorner cell 2, slabs.secondCorner cell 1]

/-- The final slab's upper right endpoint has its genuine two-corner boundary link. -/
private theorem upperLast_valid (slabs : Slabs strip cuts) (cell : slabs.Cell)
    (last : cell.val + 1 = slabs.intervals.length) :
    VertexLink slabs.checked (slabs.upperVertex cell.succ) (slabs.upperLast cell) := by
  apply slabs.pathLink
  · exact corners_pair_unique (slabs.first_second_ne cell cell 2 1)
  · intro corner member
    cases member with
    | head => exact Fin.ext (slabs.first_vertex_two cell)
    | tail _ member =>
        cases member with
        | head => exact Fin.ext (slabs.second_vertex_one cell)
        | tail _ absent => nomatch absent
  · apply slabs.upper_covered
    · intro other same
      change other.val = cell.val + 1 at same
      have bound := other.isLt
      omega0
    · intro other same
      have read : other = cell := Fin.ext (by
        change other.val + 1 = cell.val + 1 at same
        omega0)
      rw [read]
      exact .head _
    · intro other same
      have read : other = cell := Fin.ext (by
        change other.val + 1 = cell.val + 1 at same
        omega0)
      rw [read]
      exact .tail _ (.head _)
  · apply List.IsChain.cons_cons
    · change (slabs.checked.mate (slabs.firstCorner cell 2)).map Corner.next = some (slabs.secondCorner cell 1)
      rw [slabs.diagonal_mate cell]
      rfl
    · exact List.IsChain.singleton _
  · change slabs.checked.mate (slabs.firstCorner cell 1) = none
    exact slabs.exterior_mate _ (.inr (.inr (.inl ⟨cell, last, rfl⟩)))
  · exact slabs.exterior_successor _ (.inr (.inl ⟨cell, rfl⟩))

/-- A normalized slab chain always has a first cell. -/
private theorem cell_count_positive (slabs : Slabs strip cuts) : 0 < slabs.intervals.length := by
  rw [slabs.intervals_eq]
  cases slabs.cuts <;> apply Nat.zero_lt_succ

/-- Select an original lower endpoint link using its two possible neighboring slabs. -/
private def lowerOrder (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1)) :
    LinkOrder slabs.triangulation :=
  if first : index.val = 0 then slabs.lowerFirst ⟨0, slabs.cell_count_positive⟩
  else
    let left : slabs.Cell := ⟨index.val - 1, by
      have bound := index.isLt
      omega0⟩
    if right : index.val < slabs.intervals.length then slabs.lowerMiddle left ⟨index.val, right⟩
    else slabs.lowerLast left

/-- The selected lower endpoint link follows every original corner exactly once. -/
private theorem lowerOrder_valid (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1)) :
    VertexLink slabs.checked (slabs.lowerVertex index) (slabs.lowerOrder index) := by
  unfold lowerOrder
  split
  · rename_i first
    rw [show slabs.lowerVertex index = slabs.lowerVertex (⟨0, slabs.cell_count_positive⟩ : slabs.Cell).castSucc
      from congrArg slabs.lowerVertex (Fin.ext first)]
    exact slabs.lowerFirst_valid _ rfl
  · rename_i afterFirst
    let left : slabs.Cell := ⟨index.val - 1, by
      have bound := index.isLt
      omega0⟩
    split
    · rename_i following
      let right : slabs.Cell := ⟨index.val, following⟩
      have joined : left.val + 1 = right.val := by
        change index.val - 1 + 1 = index.val
        omega0
      change VertexLink slabs.checked (slabs.lowerVertex right.castSucc) (slabs.lowerMiddle left right)
      exact slabs.lowerMiddle_valid left right joined
    · rename_i last
      have length : left.val + 1 = slabs.intervals.length := by
        change index.val - 1 + 1 = slabs.intervals.length
        have bound := index.isLt
        omega0
      have index_eq : index = left.succ := Fin.ext (by change index.val = index.val - 1 + 1; omega0)
      rw [show slabs.lowerVertex index = slabs.lowerVertex left.succ from congrArg slabs.lowerVertex index_eq]
      exact slabs.lowerLast_valid left length

/-- Select an original upper endpoint link using its two possible neighboring slabs. -/
private def upperOrder (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1)) :
    LinkOrder slabs.triangulation :=
  if first : index.val = 0 then slabs.upperFirst ⟨0, slabs.cell_count_positive⟩
  else
    let left : slabs.Cell := ⟨index.val - 1, by
      have bound := index.isLt
      omega0⟩
    if right : index.val < slabs.intervals.length then slabs.upperMiddle left ⟨index.val, right⟩
    else slabs.upperLast left

/-- The selected upper endpoint link follows every original corner exactly once. -/
private theorem upperOrder_valid (slabs : Slabs strip cuts) (index : Fin (slabs.intervals.length + 1)) :
    VertexLink slabs.checked (slabs.upperVertex index) (slabs.upperOrder index) := by
  unfold upperOrder
  split
  · rename_i first
    rw [show slabs.upperVertex index = slabs.upperVertex (⟨0, slabs.cell_count_positive⟩ : slabs.Cell).castSucc
      from congrArg slabs.upperVertex (Fin.ext first)]
    exact slabs.upperFirst_valid _ rfl
  · rename_i afterFirst
    let left : slabs.Cell := ⟨index.val - 1, by
      have bound := index.isLt
      omega0⟩
    split
    · rename_i following
      let right : slabs.Cell := ⟨index.val, following⟩
      have joined : left.val + 1 = right.val := by
        change index.val - 1 + 1 = index.val
        omega0
      change VertexLink slabs.checked (slabs.upperVertex right.castSucc) (slabs.upperMiddle left right)
      exact slabs.upperMiddle_valid left right joined
    · rename_i last
      have length : left.val + 1 = slabs.intervals.length := by
        change index.val - 1 + 1 = slabs.intervals.length
        have bound := index.isLt
        omega0
      have index_eq : index = left.succ := Fin.ext (by change index.val = index.val - 1 + 1; omega0)
      rw [show slabs.upperVertex index = slabs.upperVertex left.succ from congrArg slabs.upperVertex index_eq]
      exact slabs.upperLast_valid left length

/-- Construct every original vertex link order from its neighboring slab indices. -/
private def linkOrders (slabs : Slabs strip cuts) :
    Purelib.Data.Vector (LinkOrder slabs.triangulation)
      ((slabs.intervals.length + 1) + (slabs.intervals.length + 1)) :=
  Purelib.Data.Vector.Basic.vectorOfFn (addCases slabs.lowerOrder slabs.upperOrder)

/-- Every normalized slab chain has a certified manifold with the original computed incidence. -/
private theorem manifold (slabs : Slabs strip cuts) : Manifold slabs.incidence.val slabs.linkOrders := by
  apply Manifold.ofChecks slabs.incidence.property
  intro vertex
  unfold linkOrders
  rw [Purelib.Data.Vector.Basic.vectorOfFn_apply]
  rcases addCases_split vertex with ⟨index, selected⟩ | ⟨index, selected⟩
  · rw [selected, addCases_left]
    exact slabs.lowerOrder_valid index
  · rw [selected, addCases_right]
    exact slabs.upperOrder_valid index

/-- The standard preparation accepts the original computed incidence of every normalized slab chain. -/
theorem prepareTopology_accepted (slabs : Slabs strip cuts) :
    (Manifold.prepareFromIncidence slabs.incidence.property).Accepted :=
  Manifold.prepareFromIncidence_accepted slabs.manifold

/-- The generated slab topology uses the standard successor links on its original computed incidence.

Every link is accepted for the actual retained intersection pattern of
the slab chain. Each path consists of the one, two or three corner
occurrences of that exact original endpoint.
-/
theorem topology (slabs : Slabs strip cuts) :
    Manifold slabs.incidence.val
      (Purelib.Data.Vector.Basic.vectorOfFn slabs.incidence.property.linkOrder) :=
  Manifold.Preparation.value _ slabs.prepareTopology_accepted

/-- Every original slab vertex has an open boundary link in the standard successor order. -/
theorem linkOrder_open (slabs : Slabs strip cuts) (vertex : slabs.Vertex) :
    (slabs.incidence.property.linkOrder vertex).closed = false := by
  have explicit_open : (slabs.linkOrders vertex).closed = false := by
    unfold linkOrders
    rw [Purelib.Data.Vector.Basic.vectorOfFn_apply]
    rcases addCases_split vertex with ⟨index, selected⟩ | ⟨index, selected⟩
    · rw [selected, addCases_left]
      unfold lowerOrder
      split
      · rfl
      · split <;> rfl
    · rw [selected, addCases_right]
      unfold upperOrder
      split
      · rfl
      · split <;> rfl
  rw [(slabs.manifold.links vertex).linkOrder_eq_of_path explicit_open]
  exact explicit_open

/-- Read the original triangle corner carrying the selected positively oriented quadrilateral side. -/
def sideCorner (slabs : Slabs strip cuts) (cell : slabs.Cell) (side : Fin 4) : Corner slabs.triangulation :=
  if side.val = 0 then slabs.firstCorner cell 0
  else if side.val = 1 then slabs.firstCorner cell 1
  else if side.val = 2 then slabs.secondCorner cell 1
  else slabs.secondCorner cell 2

/-- The four original cell sides use exactly the retained triangle corner codes in boundary order. -/
theorem sideCorners_eq (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (List.ofFn fun side => slabs.sideCorner cell side) =
      [⟨cell.castAdd _, 0⟩, ⟨cell.castAdd _, 1⟩, ⟨cell.natAdd _, 1⟩, ⟨cell.natAdd _, 2⟩] := (rfl)

/-- The two original local diagonal occurrences are the exact reverses of each other. -/
theorem diagonal_edges_reverse (slabs : Slabs strip cuts) (cell : slabs.Cell) :
    (⟨cell.natAdd _, 0⟩ : Corner slabs.triangulation).edge =
      (⟨cell.castAdd _, 2⟩ : Corner slabs.triangulation).edge.reverse :=
  slabs.checked.mate_edge _ _ (slabs.diagonal_mate cell)

/-- Each selected corner reads the ordered endpoints of its original quadrilateral side. -/
theorem sideCorner_edge (slabs : Slabs strip cuts) (cell : slabs.Cell) (side : Fin 4) :
    (slabs.sideCorner cell side).edge = (slabs.quadrilateral cell).boundaryEdge side := by
  have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases cases side with rfl | rfl | rfl | rfl
  all_goals apply EdgeCancellation.edge_eq_of_endpoints <;> apply Fin.ext
  · change (slabs.firstCorner cell 0).vertex.val = cell.val
    exact slabs.first_vertex_zero cell
  · change (slabs.firstCorner cell 1).vertex.val = cell.val + 1
    exact slabs.first_vertex_one cell
  · change (slabs.firstCorner cell 1).vertex.val = cell.val + 1
    exact slabs.first_vertex_one cell
  · change (slabs.firstCorner cell 2).vertex.val = slabs.intervals.length + 1 + (cell.val + 1)
    exact slabs.first_vertex_two cell
  · change (slabs.secondCorner cell 1).vertex.val = slabs.intervals.length + 1 + (cell.val + 1)
    exact slabs.second_vertex_one cell
  · change (slabs.secondCorner cell 2).vertex.val = slabs.intervals.length + 1 + cell.val
    exact slabs.second_vertex_two cell
  · change (slabs.secondCorner cell 2).vertex.val = slabs.intervals.length + 1 + cell.val
    exact slabs.second_vertex_two cell
  · change (slabs.secondCorner cell 0).vertex.val = cell.val
    exact slabs.second_vertex_zero cell

/-- The original graph strip exterior consists of all lower and upper pieces and its two terminal vertical sides. -/
inductive ExteriorSide (slabs : Slabs strip cuts) : slabs.Cell → Fin 4 → Prop
  /-- Every original bottom side belongs to the exterior. -/
  | bottom (cell : slabs.Cell) : ExteriorSide slabs cell 0
  /-- The final original right side belongs to the exterior. -/
  | right (cell : slabs.Cell) (last : cell.val + 1 = slabs.intervals.length) : ExteriorSide slabs cell 1
  /-- Every original top side belongs to the exterior. -/
  | top (cell : slabs.Cell) : ExteriorSide slabs cell 2
  /-- The first original left side belongs to the exterior. -/
  | left (cell : slabs.Cell) (first : cell.val = 0) : ExteriorSide slabs cell 3

/-- The exact exterior side lacks an opposite face slot in the original retained incidence. -/
private theorem exteriorSide_successor (slabs : Slabs strip cuts) {cell : slabs.Cell} {side : Fin 4}
    (exterior : slabs.ExteriorSide cell side) :
    slabs.checked.successor (slabs.sideCorner cell side) = none := by
  cases exterior with
  | bottom =>
      exact slabs.exterior_successor _ (.inl ⟨cell, rfl⟩)
  | right last =>
      exact slabs.exterior_successor _ (.inr (.inr (.inl ⟨cell, last, rfl⟩)))
  | top =>
      exact slabs.exterior_successor _ (.inr (.inl ⟨cell, rfl⟩))
  | left first =>
      exact slabs.exterior_successor _ (.inr (.inr (.inr ⟨cell, first, rfl⟩)))

/-- An original exterior side computes its own original bounded boundary slot. -/
def exteriorSlot (slabs : Slabs strip cuts) {cell : slabs.Cell} {side : Fin 4}
    (exterior : slabs.ExteriorSide cell side) :
    {index : Fin slabs.triangulation.boundary.length //
      slabs.incidence.property.slot (slabs.sideCorner cell side) = .boundary index} :=
  match loc : slabs.incidence.property.slot (slabs.sideCorner cell side) with
  | .boundary index => ⟨index, rfl⟩
  | .interior bank flip => False.elim (by
      have absent := slabs.exteriorSide_successor exterior
      change (slabs.checked.mate (slabs.sideCorner cell side)).map Corner.next = none at absent
      rw [slabs.checked.mate_of_internal _ bank flip loc] at absent
      cases absent)

/-- The computed slot reads back the exact original triangle corner of the supplied exterior side. -/
theorem exteriorSlot_corner (slabs : Slabs strip cuts) {cell : slabs.Cell} {side : Fin 4}
    (exterior : slabs.ExteriorSide cell side) :
    slabs.incidence.property.corner (.boundary (slabs.exteriorSlot exterior).val) = slabs.sideCorner cell side := by
  rw [← (slabs.exteriorSlot exterior).property, slabs.checked.corner_slot]

/-- Every original boundary slot comes from a genuine directed exterior side of a generated slab. -/
theorem exteriorSlot_exhaustive (slabs : Slabs strip cuts) (index : Fin slabs.triangulation.boundary.length) :
    ∃ (cell : slabs.Cell) (side : Fin 4), ∃ exterior : slabs.ExteriorSide cell side,
      (slabs.exteriorSlot exterior).val = index := by
  let corner := slabs.checked.corner (.boundary index)
  have absent := slabs.checked.mate_of_boundary corner index (slabs.checked.slot_corner _)
  have finish (cell : slabs.Cell) (side : Fin 4) (exterior : slabs.ExteriorSide cell side)
      (same : corner = slabs.sideCorner cell side) :
      ∃ (cell : slabs.Cell) (side : Fin 4), ∃ exterior : slabs.ExteriorSide cell side,
        (slabs.exteriorSlot exterior).val = index := by
    refine ⟨cell, side, exterior, ?_⟩
    have step := slabs.checked.slot_corner (.boundary index)
    change slabs.checked.slot corner = .boundary index at step
    rw [same, (slabs.exteriorSlot exterior).property] at step
    cases step
    rfl
  rcases slabs.corner_cases corner with ⟨cell, reading⟩ | ⟨cell, reading⟩
  · rcases Purelib.Data.Fin.Cases.three corner.position with position | position | position
    · exact finish cell 0 (.bottom cell) (reading.trans (congrArg _ position))
    · by_cases next : cell.val + 1 < slabs.intervals.length
      · have hasMate := slabs.vertical_mate cell ⟨cell.val + 1, next⟩ rfl
        rw [reading, position, hasMate] at absent
        cases absent
      · have last : cell.val + 1 = slabs.intervals.length := by
          have bound := cell.isLt
          omega0
        exact finish cell 1 (.right cell last) (reading.trans (congrArg _ position))
    · have hasMate := slabs.diagonal_mate cell
      rw [reading, position, hasMate] at absent
      cases absent
  · rcases Purelib.Data.Fin.Cases.three corner.position with position | position | position
    · have hasMate := slabs.checked.mate_twice _ _ (slabs.diagonal_mate cell)
      rw [reading, position, hasMate] at absent
      cases absent
    · exact finish cell 2 (.top cell) (reading.trans (congrArg _ position))
    · by_cases first : cell.val = 0
      · exact finish cell 3 (.left cell first) (reading.trans (congrArg _ position))
      · let previous : slabs.Cell := ⟨cell.val - 1, by
          have bound := cell.isLt
          omega0⟩
        have joined : previous.val + 1 = cell.val := by
          change cell.val - 1 + 1 = cell.val
          omega0
        have hasMate := slabs.checked.mate_twice _ _ (slabs.vertical_mate previous cell joined)
        rw [reading, position, hasMate] at absent
        cases absent

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
