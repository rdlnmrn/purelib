module
public import Purelib.Data.Nat.Order
public import Purelib.Data.List.Path
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse

public import Purelib.Topology.BranchedCover.Attachment
public import Purelib.Topology.BranchedCover.Double.Attachment
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

open Purelib.Topology.BranchedCover
open Purelib.Data.Fin.Cyclic

@[expose] public section

/-!
# Cellular boundary of finite attaching walks

This module turns the explicit face attachments into integral cellular
boundary statements.  Paths are finite inductive objects with exact endpoint
types.  Their vertex boundary telescopes constructively, and every cyclic
sheet-labelled face attachment therefore satisfies `d₁ d₂ = 0` pointwise.
-/

namespace Purelib.Topology.Chain.PathBoundary

universe u v w z

/-- A finite edge list with exact initial and final vertices. -/
inductive PathEndpoints {Vertex : Type u} {EdgeLabel : Type v}
    (edgeStart edgeFinish : EdgeLabel -> Vertex) :
    List EdgeLabel -> Vertex -> Vertex -> Prop
  /-- The empty edge word starts and finishes at the same vertex. -/ | nil (vertex : Vertex) :
    PathEndpoints edgeStart edgeFinish [] vertex vertex
  /-- Prepend an edge whose finish is the initial vertex of the retained tail. -/ | cons {edge : EdgeLabel} {remaining :
    List EdgeLabel} {finish : Vertex}
      (tail : PathEndpoints edgeStart edgeFinish remaining
        (edgeFinish edge) finish) :
      PathEndpoints edgeStart edgeFinish (edge :: remaining)
        (edgeStart edge) finish

namespace PathEndpoints

open Purelib.Topology.Chain
/-- Transport the initial vertex of an exact path along an equality. -/
theorem castStart {Vertex : Type u} {EdgeLabel : Type v}
    {edgeStart edgeFinish : EdgeLabel -> Vertex}
    {edges : List EdgeLabel} {left right finish : Vertex}
    (equal : left = right)
    (path : PathEndpoints edgeStart edgeFinish edges left finish) :
    PathEndpoints edgeStart edgeFinish edges right finish := by
  subst right
  exact path

/-- Transport the final vertex of an exact path along an equality. -/
theorem castFinish {Vertex : Type u} {EdgeLabel : Type v}
    {edgeStart edgeFinish : EdgeLabel -> Vertex}
    {edges : List EdgeLabel} {start left right : Vertex}
    (equal : left = right)
    (path : PathEndpoints edgeStart edgeFinish edges start left) :
    PathEndpoints edgeStart edgeFinish edges start right := by
  subst right
  exact path

/-- An empty original edge word has literally equal start and finish vertices. -/
theorem nil_eq {Vertex : Type u} {EdgeLabel : Type v} {edgeStart edgeFinish : EdgeLabel → Vertex}
    {start finish : Vertex} (path : PathEndpoints edgeStart edgeFinish [] start finish) : start = finish := by
  cases path
  rfl

/-- The original first edge determines the starting vertex of a nonempty exact path. -/
theorem cons_start {Vertex : Type u} {EdgeLabel : Type v} {edgeStart edgeFinish : EdgeLabel → Vertex}
    {edge : EdgeLabel} {remaining : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish (edge :: remaining) start finish) : start = edgeStart edge := by
  cases path
  rfl

/-- Remove only the original first edge from a nonempty exact endpoint path. -/
theorem cons_tail {Vertex : Type u} {EdgeLabel : Type v} {edgeStart edgeFinish : EdgeLabel → Vertex}
    {edge : EdgeLabel} {remaining : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish (edge :: remaining) start finish) :
    PathEndpoints edgeStart edgeFinish remaining (edgeFinish edge) finish := by
  cases path with
  | cons tail => exact tail

/-- Concatenate the two original edge words at their retained shared endpoint. -/
theorem append {Vertex : Type u} {EdgeLabel : Type v}
    {edgeStart edgeFinish : EdgeLabel → Vertex}
    {first second : List EdgeLabel} {start middle finish : Vertex}
    (left : PathEndpoints edgeStart edgeFinish first start middle)
    (right : PathEndpoints edgeStart edgeFinish second middle finish) :
    PathEndpoints edgeStart edgeFinish (first ++ second) start finish := by
  induction left with
  | nil => exact right
  | cons tail previous => exact .cons (previous right)

/-- Reading each original vertex preserves the same ordered path as explicit pairs of retained readings. -/
theorem mapVertices {Vertex : Type u} {EdgeLabel : Type v} {Reading : Type w}
    {edgeStart edgeFinish : EdgeLabel → Vertex} {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish) (read : Vertex → Reading) :
    PathEndpoints Prod.fst Prod.snd (edges.map fun edge => (read (edgeStart edge), read (edgeFinish edge)))
      (read start) (read finish) := by
  induction path with
  | nil => exact .nil _
  | cons tail previous => exact .cons previous

/-- Concatenate the retained local words along the same original exact endpoint path.

Every local word starts and finishes at the readings of its original edge
endpoints. Structural concatenation therefore preserves both global
endpoints and the complete original occurrence order.
-/
theorem flatMap {Vertex : Type u} {EdgeLabel : Type v} {Reading : Type w} {LocalEdge : Type z}
    {edgeStart edgeFinish : EdgeLabel → Vertex} {localStart localFinish : LocalEdge → Reading}
    {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish)
    (read : Vertex → Reading) (words : EdgeLabel → List LocalEdge)
    (localPaths : ∀ edge, PathEndpoints localStart localFinish (words edge)
      (read (edgeStart edge)) (read (edgeFinish edge))) :
    PathEndpoints localStart localFinish (edges.flatMap words) (read start) (read finish) := by
  induction path with
  | nil => exact .nil _
  | cons tail previous => exact (localPaths _).append previous

/-- Split an exact path at a displayed concatenation into its same two original words and shared endpoint.

Structural recursion follows the retained prefix. The middle vertex is
the actual endpoint reached by that prefix; both returned paths preserve
their original edges and the full path's original start and finish.
-/
theorem split_append {Vertex : Type u} {EdgeLabel : Type v}
    {edgeStart edgeFinish : EdgeLabel → Vertex} {first second : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish (first ++ second) start finish) :
    ∃ middle, PathEndpoints edgeStart edgeFinish first start middle ∧
      PathEndpoints edgeStart edgeFinish second middle finish := by
  induction first generalizing start with
  | nil => exact ⟨start, .nil _, path⟩
  | cons edge remaining ih =>
      obtain ⟨middle, initialPath, finalPath⟩ := ih path.cons_tail
      exact ⟨middle, castStart path.cons_start.symm (.cons initialPath), finalPath⟩

/-- Reverse the original finite path using an explicit reversal of each edge.

Both reversal laws concern the original endpoint maps. The returned word
retains the same occurrences in reverse order and exchanges its endpoints. -/
theorem reverse {Vertex : Type u} {EdgeLabel : Type v}
    {edgeStart edgeFinish : EdgeLabel → Vertex}
    (reverseEdge : EdgeLabel → EdgeLabel)
    (reverseStart : ∀ edge, edgeStart (reverseEdge edge) = edgeFinish edge)
    (reverseFinish : ∀ edge, edgeFinish (reverseEdge edge) = edgeStart edge)
    {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish) :
    PathEndpoints edgeStart edgeFinish (edges.reverse.map reverseEdge) finish start := by
  induction path with
  | nil point => exact .nil point
  | @cons edge remaining finish tail previous =>
      rw [Purelib.Data.List.Reverse.reverse_cons, Purelib.Data.List.Map.map_append]
      have single : PathEndpoints edgeStart edgeFinish [reverseEdge edge]
          (edgeStart (reverseEdge edge)) (edgeFinish (reverseEdge edge)) := .cons (.nil _)
      have aligned := (single.castStart (reverseStart edge)).castFinish (reverseFinish edge)
      exact previous.append aligned

end PathEndpoints

open Purelib.Topology.Chain in
/-- Materializing a finite sequence with adjacent endpoint equalities gives an exact endpoint path. -/
theorem pathEndpoints_ofFn {Vertex : Type u} {EdgeLabel : Type v}
    (edgeStart edgeFinish : EdgeLabel -> Vertex) :
    forall {steps : Nat} (edgeAt : Fin (steps + 1) -> EdgeLabel),
      (forall index : Fin steps,
        edgeFinish (edgeAt index.castSucc) =
          edgeStart (edgeAt index.succ)) ->
      PathEndpoints edgeStart edgeFinish (List.ofFn edgeAt)
        (edgeStart (edgeAt 0)) (edgeFinish (edgeAt (Fin.last steps)))
  | 0, edgeAt, _ => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ, List.ofFn_zero]
      exact .cons (.nil _)
  | steps + 1, edgeAt, adjacent => by
      rw [Purelib.Data.List.OfFn.Basic.ofFn_succ]
      have tailAdjacent : forall index : Fin steps,
          edgeFinish (edgeAt index.castSucc.succ) =
            edgeStart (edgeAt index.succ.succ) := by
        intro index
        exact adjacent index.succ
      have tailPath := pathEndpoints_ofFn edgeStart edgeFinish
        (fun index : Fin (steps + 1) => edgeAt index.succ) tailAdjacent
      have firstAdjacent : edgeFinish (edgeAt 0) = edgeStart (edgeAt 1) :=
        adjacent 0
      apply PathBoundary.PathEndpoints.cons
      have alignedTail := tailPath.castStart firstAdjacent.symm
      have lastEqual : (Fin.last steps).succ = Fin.last (steps + 1) := by
        apply Fin.ext
        rfl
      have finishEqual :
          edgeFinish (edgeAt (Fin.last steps).succ) =
            edgeFinish (edgeAt (Fin.last (steps + 1))) := by
        rw [lastEqual]
      exact alignedTail.castFinish finishEqual

/-- The same consecutive point bank and actual endpoint readbacks determine an exact finite edge path.

Both endpoints of every retained occurrence are the supplied adjacent
point readings. The empty word keeps its one same endpoint; a nonempty
word uses the original ordered sequence and adjacency constructor. No
orientation, distinctness, replacement point bank or path is assumed.
-/
theorem pathEndpoints_consecutive {Vertex : Type} (count : Nat)
    (point : Fin (count + 1) → Vertex) (first last : Fin count → Vertex)
    (initial : ∀ entry, first entry = point entry.castSucc)
    (terminal : ∀ entry, last entry = point entry.succ) :
    PathEndpoints first last (List.ofFn (fun entry => entry)) (point 0) (point (Fin.last count)) := by
  cases count with
  | zero =>
      rewrite [List.ofFn_zero]
      exact .nil (point 0)
  | succ count =>
      have adjacent (entry : Fin count) : last entry.castSucc = first entry.succ :=
        (terminal entry.castSucc).trans ((congrArg point
          (show entry.castSucc.succ = entry.succ.castSucc from Fin.ext rfl)).trans (initial entry.succ).symm)
      have actual := pathEndpoints_ofFn first last (fun entry => entry) adjacent
      have begin : first 0 = point 0 := (initial 0).trans (congrArg point (Fin.ext rfl))
      have finish : last (Fin.last count) = point (Fin.last (count + 1)) :=
        (terminal (Fin.last count)).trans (congrArg point (Fin.ext rfl))
      exact (actual.castStart begin).castFinish finish

open Purelib.Topology.Chain in
/-- Every explicit cyclic attachment is an exact closed finite path. -/
theorem attachment_path {Vertex : Type} {sheets steps : Nat}
    {edgeStart edgeFinish : Attachment.Edge sheets (steps + 1) -> Vertex}
    (attachment : Attachment.CyclicAttachment sheets (steps + 1) Vertex edgeStart edgeFinish) :
    PathBoundary.PathEndpoints edgeStart edgeFinish attachment.edges
      (edgeStart (attachment.edgeAt 0))
      (edgeStart (attachment.edgeAt 0)) := by
  have adjacent : forall index : Fin steps,
      edgeFinish (attachment.edgeAt index.castSucc) =
        edgeStart (attachment.edgeAt index.succ) := by
    intro index
    have continuous := attachment.continuous index.castSucc
    rw [Successor.cyclicSuccessor_castSucc] at continuous
    exact continuous
  have openPath := pathEndpoints_ofFn edgeStart edgeFinish
    attachment.edgeAt adjacent
  have closes := attachment.continuous (Fin.last steps)
  rw [Successor.cyclicSuccessor_last] at closes
  exact openPath.castFinish closes

/-- Integer indicator of one displayed vertex. -/
def vertexIndicator {Vertex : Type} [DecidableEq Vertex]
    (selected vertex : Vertex) : Int :=
  if vertex = selected then 1 else 0

open Purelib.Topology.Chain
/-- Boundary coefficient of one oriented edge at one vertex. -/
def edgeBoundaryAt {Vertex EdgeLabel : Type} [DecidableEq Vertex]
    (edgeStart edgeFinish : EdgeLabel -> Vertex)
    (edge : EdgeLabel) (vertex : Vertex) : Int :=
  vertexIndicator (edgeFinish edge) vertex -
    vertexIndicator (edgeStart edge) vertex

/-- Boundary coefficient of a displayed finite edge word. -/
def wordBoundaryAt {Vertex EdgeLabel : Type} [DecidableEq Vertex]
    (edgeStart edgeFinish : EdgeLabel -> Vertex) :
    List EdgeLabel -> Vertex -> Int
  | [], _ => 0
  | edge :: remaining, vertex =>
      edgeBoundaryAt edgeStart edgeFinish edge vertex +
        wordBoundaryAt edgeStart edgeFinish remaining vertex

/-- Concatenation adds the exact cached-bank coefficient at each retained vertex. -/
theorem wordBoundaryAt_append {Vertex EdgeLabel : Type} [DecidableEq Vertex]
    (edgeStart edgeFinish : EdgeLabel → Vertex) (first second : List EdgeLabel) (vertex : Vertex) :
    wordBoundaryAt edgeStart edgeFinish (first ++ second) vertex =
      wordBoundaryAt edgeStart edgeFinish first vertex + wordBoundaryAt edgeStart edgeFinish second vertex := by
  induction first with
  | nil =>
      change wordBoundaryAt edgeStart edgeFinish second vertex = 0 + wordBoundaryAt edgeStart edgeFinish second vertex
      ring1
  | cons edge remaining previous =>
      change edgeBoundaryAt edgeStart edgeFinish edge vertex +
          wordBoundaryAt edgeStart edgeFinish (remaining ++ second) vertex =
        (edgeBoundaryAt edgeStart edgeFinish edge vertex + wordBoundaryAt edgeStart edgeFinish remaining vertex) +
          wordBoundaryAt edgeStart edgeFinish second vertex
      rw [previous]
      ring1

/-- Reversing each original edge negates its signed vertex-boundary coefficient. -/
theorem edgeBoundaryAt_reverse {Vertex EdgeLabel : Type} [DecidableEq Vertex]
    (edgeStart edgeFinish : EdgeLabel → Vertex) (reverseEdge : EdgeLabel → EdgeLabel)
    (reverseStart : ∀ edge, edgeStart (reverseEdge edge) = edgeFinish edge)
    (reverseFinish : ∀ edge, edgeFinish (reverseEdge edge) = edgeStart edge)
    (edge : EdgeLabel) (vertex : Vertex) :
    edgeBoundaryAt edgeStart edgeFinish (reverseEdge edge) vertex =
      -edgeBoundaryAt edgeStart edgeFinish edge vertex := by
  unfold edgeBoundaryAt
  rewrite [reverseStart edge, reverseFinish edge]
  ring1

/-- Reversing the original finite edge word negates each retained vertex coefficient. -/
theorem wordBoundaryAt_reverse {Vertex EdgeLabel : Type} [DecidableEq Vertex]
    (edgeStart edgeFinish : EdgeLabel → Vertex) (reverseEdge : EdgeLabel → EdgeLabel)
    (reverseStart : ∀ edge, edgeStart (reverseEdge edge) = edgeFinish edge)
    (reverseFinish : ∀ edge, edgeFinish (reverseEdge edge) = edgeStart edge)
    (edges : List EdgeLabel) (vertex : Vertex) :
    wordBoundaryAt edgeStart edgeFinish (edges.reverse.map reverseEdge) vertex =
      -wordBoundaryAt edgeStart edgeFinish edges vertex := by
  induction edges with
  | nil => rfl
  | cons edge remaining previous =>
      rewrite [Purelib.Data.List.Reverse.reverse_cons, Purelib.Data.List.Map.map_append,
        wordBoundaryAt_append, previous]
      change -wordBoundaryAt edgeStart edgeFinish remaining vertex +
          (edgeBoundaryAt edgeStart edgeFinish (reverseEdge edge) vertex + 0) =
        -(edgeBoundaryAt edgeStart edgeFinish edge vertex + wordBoundaryAt edgeStart edgeFinish remaining vertex)
      rewrite [edgeBoundaryAt_reverse edgeStart edgeFinish reverseEdge reverseStart reverseFinish edge vertex]
      ring1

/-- Finite telescoping: the boundary of a path is final vertex minus initial vertex. -/
theorem wordBoundaryAt_eq_endpoints {Vertex EdgeLabel : Type}
    [DecidableEq Vertex] {edgeStart edgeFinish : EdgeLabel -> Vertex}
    {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish)
    (vertex : Vertex) :
    wordBoundaryAt edgeStart edgeFinish edges vertex =
      vertexIndicator finish vertex - vertexIndicator start vertex := by
  induction path with
  | nil point =>
      unfold wordBoundaryAt
      ring1
  | @cons edge remaining finish tail inductionHypothesis =>
      unfold wordBoundaryAt edgeBoundaryAt
      rw [inductionHypothesis]
      ring1

/-- Pointwise cellular chain condition for every cyclic face attachment. -/
theorem attachment_boundary_zero {Vertex : Type} [DecidableEq Vertex]
    {sheets steps : Nat} {edgeStart edgeFinish : Attachment.Edge sheets (steps + 1) -> Vertex}
    (attachment : Attachment.CyclicAttachment sheets (steps + 1) Vertex edgeStart edgeFinish)
    (vertex : Vertex) :
    wordBoundaryAt edgeStart edgeFinish attachment.edges vertex = 0 := by
  rw [wordBoundaryAt_eq_endpoints (attachment_path attachment)]
  ring1
end Purelib.Topology.Chain.PathBoundary

end

public section

namespace Purelib.Topology.Chain.PathBoundary.PathEndpoints

open Purelib.Data.List

universe u v

/-- Reverse the original word order while exchanging its two endpoint maps.

Every edge value remains unchanged. Structural reversal connects the same
retained occurrences from the original finish back to the original start
under the exchanged interpretation of each edge's endpoints.
-/
theorem reverseOrder {Vertex : Type u} {EdgeLabel : Type v} {edgeStart edgeFinish : EdgeLabel → Vertex}
    {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish) :
    PathEndpoints edgeFinish edgeStart edges.reverse finish start := by
  induction path with
  | nil point => exact .nil point
  | @cons edge remaining finish tail previous =>
      rewrite [Reverse.reverse_cons]
      exact previous.append (.cons (.nil _))

/-- A reflexive transitive relation holding on every retained edge also relates the complete path endpoints.

Structural induction follows the original edge word. Each head relation
composes with the relation on its exact retained tail; an empty word uses
only reflexivity at its unchanged endpoint.
-/
theorem relates {Vertex : Type u} {EdgeLabel : Type v} {edgeStart edgeFinish : EdgeLabel → Vertex}
    {edges : List EdgeLabel} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish edges start finish)
    (relation : Vertex → Vertex → Prop)
    (reflexive : ∀ vertex, relation vertex vertex)
    (transitive : ∀ first middle last, relation first middle → relation middle last → relation first last)
    (related : ∀ edge ∈ edges, relation (edgeStart edge) (edgeFinish edge)) : relation start finish := by
  induction path with
  | nil => exact reflexive _
  | cons tail previous =>
      exact transitive _ _ _ (related _ (.head _))
        (previous (fun edge member => related edge (.tail _ member)))

/-- Relabel the same ordered edge occurrences through actual readbacks of both original endpoint maps.

The two vertex owners and original path are preserved. Only each retained
edge label is mapped, in the same order and with the same multiplicities;
the supplied local endpoint readbacks derive the resulting path incidence.
-/
theorem map {Vertex Label Target : Type} {edgeStart edgeFinish : Label → Vertex}
    {targetStart targetFinish : Target → Vertex} {items : List Label} {first last : Vertex}
    (path : PathEndpoints edgeStart edgeFinish items first last) (label : Label → Target)
    (initial : ∀ item, targetStart (label item) = edgeStart item)
    (terminal : ∀ item, targetFinish (label item) = edgeFinish item) :
    PathEndpoints targetStart targetFinish (items.map label) first last := by
  induction path with
  | nil point => exact .nil point
  | @cons item remaining finish tail previous =>
      exact (PathEndpoints.cons (previous.castStart (terminal item).symm)).castStart (initial item)

/-- Index the original path by its exact ordered list positions.

The original vertex endpoints are retained. Each occurrence is now its
bounded position in the original list, so repeated equal edge labels stay
distinct and the same endpoint certificate applies at every occurrence.
-/
theorem indexed {Vertex Label : Type} {edgeStart edgeFinish : Label → Vertex}
    {word : List Label} {first last : Vertex} (path : PathEndpoints edgeStart edgeFinish word first last) :
    PathEndpoints (fun index : Fin word.length => edgeStart (word.get index))
      (fun index : Fin word.length => edgeFinish (word.get index))
      (List.ofFn fun index => index) first last := by
  induction word generalizing first with
  | nil =>
    rw [List.ofFn_zero]
    exact (PathEndpoints.nil first).castFinish path.nil_eq
  | cons head tail retained =>
    rw [OfFn.Basic.ofFn_succ]
    let start := fun index : Fin (head :: tail).length => edgeStart ((head :: tail).get index)
    let finish := fun index : Fin (head :: tail).length => edgeFinish ((head :: tail).get index)
    have rest := retained path.cons_tail
    have shifted := rest.map (targetStart := start) (targetFinish := finish) Fin.succ (fun _ => rfl) (fun _ => rfl)
    rw [OfFn.Basic.map_ofFn] at shifted
    exact (PathEndpoints.cons shifted).castStart path.cons_start.symm

end Purelib.Topology.Chain.PathBoundary.PathEndpoints

end
namespace Purelib.Topology.Chain.PathBoundary.PathEndpoints

open Purelib.Data.List (Path)

/-- Retain supplied endpoint-list tails while reading each original edge label exactly once.

The second list is the same original finish word, certified by its map
identity. Data recursion follows both retained spines; scalar head/tail
equalities transport only endpoint proofs. No endpoint getter or mapped
tail is recomputed by the recursive construction.
-/
private def toPathOfFinishes {Vertex EdgeLabel : Type} (edgeStart edgeFinish : EdgeLabel → Vertex) :
    (edges : List EdgeLabel) → (vertices : List Vertex) → vertices = edges.map edgeFinish →
      {start finish : Vertex} → PathEndpoints edgeStart edgeFinish edges start finish →
        Path (fun source target => { edge : EdgeLabel // edgeStart edge = source ∧ edgeFinish edge = target })
          (fun _ => True) start vertices
  | [], [], _, start, _, _ => .nil start True.intro
  | [], _ :: _, same, _, _, _ => nomatch same
  | _ :: _, [], same, _, _, _ => nomatch same
  | edge :: remaining, vertex :: vertices, same, _, finish, original =>
      have headOriginal : vertex = edgeFinish edge :=
        congrArg (fun actual : List Vertex => actual.headD (edgeFinish edge)) same
      have tailOriginal : vertices = remaining.map edgeFinish := congrArg List.tail same
      have tail : PathEndpoints edgeStart edgeFinish remaining vertex finish :=
        Eq.mpr (congrArg (fun point : Vertex =>
          PathEndpoints edgeStart edgeFinish remaining point finish) headOriginal) (cons_tail original)
      .cons (remaining := vertices) ⟨edge, (cons_start original).symm, headOriginal.symm⟩
        (toPathOfFinishes edgeStart edgeFinish remaining vertices tailOriginal tail)
termination_by structural edges _ _ _ _ _ => edges

end Purelib.Topology.Chain.PathBoundary.PathEndpoints

public section

namespace Purelib.Topology.Chain.PathBoundary.PathEndpoints

open Purelib.Data.List (Path)

/-- Retain the same ordered edge labels as a dependent path on their genuine endpoint occurrences.

Recursion follows the supplied finite edge list. Each original label is
stored once in the existing subtype with both actual endpoint equations;
the endpoint certificate supplies only erased proofs. Empty and open paths
retain their original endpoints, without selecting a label from a proposition.
-/
def toPath {Vertex EdgeLabel : Type} (edgeStart edgeFinish : EdgeLabel → Vertex) :
    (edges : List EdgeLabel) → {start finish : Vertex} → PathEndpoints edgeStart edgeFinish edges start finish →
      Path (fun source target => { edge : EdgeLabel // edgeStart edge = source ∧ edgeFinish edge = target })
        (fun _ => True) start (edges.map edgeFinish) :=
  fun edges {start} {finish} original =>
    toPathOfFinishes edgeStart edgeFinish edges (edges.map edgeFinish) rfl (start := start) (finish := finish) original

/-- The empty dependent view retains exactly the original source and its trivial inclusion proof. -/
theorem toPath_nil {Vertex EdgeLabel : Type} (edgeStart edgeFinish : EdgeLabel → Vertex)
    {start finish : Vertex} (original : PathEndpoints edgeStart edgeFinish [] start finish) :
    toPath edgeStart edgeFinish [] original = .nil start True.intro := by rfl

/-- A successor retains the same original label, endpoint equalities and actual recursive tail. -/
theorem toPath_cons {Vertex EdgeLabel : Type} (edgeStart edgeFinish : EdgeLabel → Vertex)
    (edge : EdgeLabel) (remaining : List EdgeLabel) {start finish : Vertex}
    (original : PathEndpoints edgeStart edgeFinish (edge :: remaining) start finish) :
    toPath edgeStart edgeFinish (edge :: remaining) original =
      .cons ⟨edge, (cons_start original).symm, rfl⟩
        (toPath edgeStart edgeFinish remaining (cons_tail original)) := by rfl

/-- The dependent path view ends at the original certified finish, including the empty case. -/
theorem toPath_terminal {Vertex EdgeLabel : Type} (edgeStart edgeFinish : EdgeLabel → Vertex)
    (edges : List EdgeLabel) {start finish : Vertex}
    (original : PathEndpoints edgeStart edgeFinish edges start finish) :
    (toPath edgeStart edgeFinish edges original).terminal = finish := by
  induction edges generalizing start with
  | nil => exact nil_eq original
  | cons edge remaining retained =>
      change (toPath edgeStart edgeFinish remaining (cons_tail original)).terminal = finish
      exact retained (cons_tail original)

/-- Reading the dependent path's original labels returns the same complete ordered edge word. -/
theorem toPath_readSteps {Vertex EdgeLabel : Type} (edgeStart edgeFinish : EdgeLabel → Vertex)
    (edges : List EdgeLabel) {start finish : Vertex}
    (original : PathEndpoints edgeStart edgeFinish edges start finish) :
    (toPath edgeStart edgeFinish edges original).readSteps (fun actual => actual.val) = edges := by
  induction edges generalizing start with
  | nil => rfl
  | cons edge remaining retained =>
      change edge :: (toPath edgeStart edgeFinish remaining (cons_tail original)).readSteps
        (fun actual => actual.val) = edge :: remaining
      exact congrArg (List.cons edge) (retained (cons_tail original))

end Purelib.Topology.Chain.PathBoundary.PathEndpoints

end

namespace Purelib.Topology.Chain.PathBoundary

open Purelib.Topology.BranchedCover.Double

/-- The cyclic successor of any non-last index is its ordinary successor. -/
public theorem cyclicSucc_castSucc {count : Nat} (positive : 0 < count + 1)
    (index : Fin count) :
    Attachment.cyclicSucc positive index.castSucc = index.succ := by
  apply Fin.ext
  unfold Attachment.cyclicSucc
  split
  · rfl
  · rename_i notBelow
    exact (notBelow (Nat.succ_lt_succ index.isLt)).elim

/-- The cyclic successor of the final index is zero. -/
public theorem cyclicSucc_last {count : Nat} (positive : 0 < count + 1) :
    Attachment.cyclicSucc positive (Fin.last count) = 0 := by
  apply Fin.ext
  unfold Attachment.cyclicSucc
  split
  · rename_i below
    have lastValue : (Fin.last count).val = count := rfl
    omega0
  · rfl

end Purelib.Topology.Chain.PathBoundary
