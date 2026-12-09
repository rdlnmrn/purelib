module

public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Holes.Lift
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Data.List.Nodup
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Surface.Sewing.SimpleBoundaryCycles

/-! Distinct original hole coordinates and injective cached continuation
maps separate every actual indexed source. Stored first-return words are
simple closed boundary cycles on the same retained common vertex bank.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edgeBank : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edgeBank}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole}

/-- The actual lifted source vertices read the same original bounded coordinate positions in their retained order. -/
private theorem word_source_coordinates (continuations : boundary.Continuations identified)
    (positions : List (Fin boundary.keys.length)) (sheet : Fin degree.value) :
    ((continuations.liftWord positions sheet).map Stokes.OrientedEdge.start).map vertices.coordinate =
      positions.map (fun index => (boundary.occurrence index).key.1) := by
  induction positions generalizing sheet with
  | nil => rfl
  | cons index remaining ih =>
      exact congrArg₂ List.cons (congrArg Prod.fst
        (identified.occurrenceEdge_coordinates (boundary.occurrence index) sheet))
          (ih ((continuations.get index).matching.forward sheet))

/-- An original coordinate absent from the retained tail cannot be one of that tail's actual indexed sources. -/
private theorem head_source_fresh (continuations : boundary.Continuations identified)
    (head : Fin boundary.keys.length) (remaining : List (Fin boundary.keys.length))
    (fresh : (boundary.occurrence head).key.1 ∉ remaining.map (fun index => (boundary.occurrence index).key.1))
    (first last : Fin degree.value) : (identified.occurrenceEdge (boundary.occurrence head) first).start ∉
      (continuations.liftWord remaining last).map Stokes.OrientedEdge.start := by
  intro member
  have mapped := Map.mem_map_of_mem (f := vertices.coordinate) member
  have original := word_source_coordinates continuations remaining last ▸ mapped
  have coordinate := congrArg Prod.fst (identified.occurrenceEdge_coordinates (boundary.occurrence head) first)
  exact fresh (coordinate ▸ original)

/-- Distinct original source coordinates give distinct actual indexed source vertices along one saved lift word.

The source coordinate excludes the head from the original retained tail.
Structural recursion consumes the same cached continuation label at each
step and preserves all remaining source occurrences.
-/
private theorem word_sources_nodup (continuations : boundary.Continuations identified)
    (positions : List (Fin boundary.keys.length))
    (simple : (positions.map (fun index => (boundary.occurrence index).key.1)).Nodup) (sheet : Fin degree.value) :
    ((continuations.liftWord positions sheet).map Stokes.OrientedEdge.start).Nodup := by
  induction positions generalizing sheet with
  | nil => exact .nil
  | cons head remaining ih =>
      have parts := List.pairwise_cons.mp simple
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih parts.2 ((continuations.get head).matching.forward sheet)⟩
      intro vertex member equal
      have fresh : (boundary.occurrence head).key.1 ∉ remaining.map
          (fun index => (boundary.occurrence index).key.1) := fun retained => parts.1 _ retained rfl
      exact head_source_fresh continuations head remaining fresh sheet _ (equal.symm ▸ member)

/-- A shared actual indexed source in two lifts of one simple coordinate word identifies their original initial sheets.

Equal source coordinates identify the retained word position. At its
head the same cell embeds injectively; in the unchanged tail the cached
head matching's injectivity recovers the original incoming labels.
-/
private theorem word_source_sheet (continuations : boundary.Continuations identified) :
    (positions : List (Fin boundary.keys.length)) →
    (positions.map (fun index => (boundary.occurrence index).key.1)).Nodup →
    (first last : Fin degree.value) → (vertex : Fin vertices.count) →
    vertex ∈ (continuations.liftWord positions first).map Stokes.OrientedEdge.start →
    vertex ∈ (continuations.liftWord positions last).map Stokes.OrientedEdge.start → first = last
  | [], _, _, _, _, member, _ => (List.not_mem_nil member).elim
  | head :: remaining, simple, first, last, vertex, firstMember, lastMember => by
      have parts := List.pairwise_cons.mp simple
      have fresh : (boundary.occurrence head).key.1 ∉ remaining.map
          (fun index => (boundary.occurrence index).key.1) := fun retained => parts.1 _ retained rfl
      rcases Membership.mem_cons.mp firstMember with firstHead | firstTail
      · rcases Membership.mem_cons.mp lastMember with lastHead | lastTail
        · exact identified.occurrenceEdge_start_injective (boundary.occurrence head) (firstHead.symm.trans lastHead)
        · exact (head_source_fresh continuations head remaining fresh first _ (firstHead ▸ lastTail)).elim
      · rcases Membership.mem_cons.mp lastMember with lastHead | lastTail
        · exact (head_source_fresh continuations head remaining fresh last _ (lastHead ▸ firstTail)).elim
        · exact (continuations.get head).matching.forward_injective
            (word_source_sheet continuations remaining parts.2 _ _ vertex firstTail lastTail)

namespace Lift

variable {continuations : boundary.Continuations identified}

/-- The same retained complete position spine reads exactly the original ordered hole source coordinates. -/
private theorem positions_sources (lifted : continuations.Lift) :
    lifted.positions.map (fun index => (boundary.occurrence index).key.1) = boundary.keys.map Prod.fst := by
  rewrite [lifted.positions_eq, OfFn.Basic.map_ofFn]
  exact (OfFn.Basic.ofFn_congr (fun index => congrArg Prod.fst (boundary.key_eq index))).trans
    (OfFn.Basic.map_ofFn.symm.trans
      (congrArg (fun keys => keys.map Prod.fst) (OfFn.Basic.ofFn_getElem boundary.keys)))

/-- Every actual retained initial-sheet path has distinct indexed source vertices. -/
theorem paths_simple (lifted : continuations.Lift) (sheet : Fin degree.value) :
    ((lifted.paths sheet).map Stokes.OrientedEdge.start).Nodup := by
  rewrite [lifted.paths_eq sheet]
  exact word_sources_nodup continuations lifted.positions
    (lifted.positions_sources.symm ▸ boundary.keys_sources_nodup) sheet

/-- Two original starting-sheet paths sharing an actual indexed source have the same original incoming sheet. -/
theorem paths_source_sheet (lifted : continuations.Lift) (first last : Fin degree.value)
    (vertex : Fin vertices.count) (firstMember : vertex ∈ (lifted.paths first).map Stokes.OrientedEdge.start)
    (lastMember : vertex ∈ (lifted.paths last).map Stokes.OrientedEdge.start) : first = last := by
  rewrite [lifted.paths_eq first] at firstMember
  rewrite [lifted.paths_eq last] at lastMember
  exact word_source_sheet continuations lifted.positions
    (lifted.positions_sources.symm ▸ boundary.keys_sources_nodup) first last vertex firstMember lastMember

/-- Concatenating different original sheet paths preserves every distinct actual indexed source occurrence. -/
private theorem paths_flatMap_simple (lifted : continuations.Lift) (labels : List (Fin degree.value))
    (unique : labels.Nodup) : ((labels.flatMap lifted.paths).map Stokes.OrientedEdge.start).Nodup := by
  induction labels with
  | nil => exact .nil
  | cons sheet remaining ih =>
      rewrite [Flatten.flatMap_cons, Map.map_append]
      apply Nodup.nodup_append (lifted.paths_simple sheet) (ih (List.pairwise_cons.mp unique).2)
      intro first firstMember last lastMember equal
      rcases Map.mem_map.mp lastMember with ⟨edge, included, rfl⟩
      rcases Flatten.mem_flatMap.mp included with ⟨other, retained, member⟩
      have common := equal.symm ▸ Map.mem_map_of_mem (f := Stokes.OrientedEdge.start) member
      exact (List.pairwise_cons.mp unique).1 other retained
        (lifted.paths_source_sheet sheet other first firstMember common)

namespace Cycle

variable {lifted : continuations.Lift} {base : Fin degree.value}

/-- Every stored first-return hole word is an actual simple closed cycle on its retained common vertex bank. -/
theorem simple (cycle : lifted.Cycle base) : (cycle.edges.map Stokes.OrientedEdge.start).Nodup :=
  cycle.edges_eq.symm ▸ paths_flatMap_simple lifted cycle.orbit.labels cycle.orbit.labels_nodup

/-- Every actual indexed edge occurs at most once in the same original first-return hole word. -/
theorem edges_nodup (cycle : lifted.Cycle base) : cycle.edges.Nodup := SimpleBoundaryCycles.edges_nodup cycle.simple

/-- The actual packet index is determined by its retained source position and sheet labels.

Both labels identify the same original indexed occurrence edge. The
retained packet word has no repeated indexed edges, so its original
bounded source positions must agree as well.
-/
theorem source_index_eq (cycle : lifted.Cycle base) {first last : Fin cycle.edges.length}
    (position : (cycle.source first).position = (cycle.source last).position)
    (sheet : (cycle.source first).sheet = (cycle.source last).sheet) : first = last := by
  have same := congrArg₂ (fun place : Fin boundary.keys.length => fun label : Fin degree.value =>
    identified.occurrenceEdge (boundary.occurrence place) label) position sheet
  have original : (cycle.source first).edge = (cycle.source last).edge :=
    (cycle.source first).edge_eq.trans (same.trans (cycle.source last).edge_eq.symm)
  have retained : cycle.edges[first.val]'first.isLt = cycle.edges[last.val]'last.isLt :=
    (cycle.source_edge first).symm.trans (original.trans (cycle.source_edge last))
  exact Fin.ext (Nodup.getElem_index_injective cycle.edges_nodup first.isLt last.isLt retained)

/-- An original first-return hole word has at least four retained indexed edge occurrences. -/
theorem length_ge_four (cycle : lifted.Cycle base) : 4 ≤ cycle.edges.length := by
  have keys := Nat.mul_le_mul_left 4 (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ cells.depth)
  rewrite [Nat.mul_one] at keys
  have original : 4 ≤ boundary.keys.length := keys.trans_eq boundary.keys_length.symm
  exact original.trans
    ((Nat.le_mul_of_pos_left boundary.keys.length cycle.orbit.labels_positive).trans_eq cycle.length.symm)

/-- The same original closed hole cycle contains no edge together with its reverse. -/
theorem no_reverse (cycle : lifted.Cycle base) (edge : Stokes.OrientedEdge vertices.count)
    (member : edge ∈ cycle.edges) : edge.reverse ∉ cycle.edges :=
  SimpleBoundaryCycles.no_reverse cycle.closed cycle.simple ((by decide : 3 ≤ 4).trans cycle.length_ge_four) member

end Cycle

end Lift

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
