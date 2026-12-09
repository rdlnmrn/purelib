module

public import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Membership

/-!
# Joining marked steps of retained labelled edge paths

A marked step is merged into its immediate preceding step. The retained
incoming label and source are paired with the marked step's actual target.
The original endpoint path certifies the resulting exact path.
-/

public section

namespace Purelib.Topology.Chain.PathBoundary

open Purelib.Data.List

universe u v w

variable {Label : Type u} {Vertex : Type v}

/-- Join marked following steps while retaining a supplied incoming edge and its original tail.

A marked next edge supplies only its actual target. Both edges are then
consumed, and the remaining tail starts a fresh incoming edge. Unmarked
steps preserve the original incoming edge. Recursion follows direct tails.
-/
@[expose] def joinMarkedFrom (marked : Label → Bool) (first : Label × (Vertex × Vertex)) :
    List (Label × (Vertex × Vertex)) → List (Label × (Vertex × Vertex))
  | [] => [first]
  | next :: remaining =>
      if marked next.1 then
        let joined := (first.1, (first.2.1, next.2.2))
        match remaining with
        | [] => [joined]
        | last :: tail => joined :: joinMarkedFrom marked last tail
      else first :: joinMarkedFrom marked next remaining
termination_by structural remaining => remaining

/-- Merge each marked following edge into its retained incoming edge.

The two actual input edges supply the incoming label and source and the
following target. No new vertex value is computed, and the original empty
word remains empty.
-/
@[expose] def joinMarked (marked : Label → Bool) :
    List (Label × (Vertex × Vertex)) → List (Label × (Vertex × Vertex))
  | [] => []
  | first :: remaining => joinMarkedFrom marked first remaining

/-- An incoming edge is retained unchanged when its original tail is empty. -/
private theorem joinMarkedFrom_nil (marked : Label → Bool) (incoming : Label × (Vertex × Vertex)) :
    joinMarkedFrom marked incoming [] = [incoming] := rfl

/-- The original Boolean test determines whether the incoming and following edges are joined. -/
private theorem joinMarkedFrom_cons (marked : Label → Bool)
    (incoming next : Label × (Vertex × Vertex)) (remaining : List (Label × (Vertex × Vertex))) :
    joinMarkedFrom marked incoming (next :: remaining) =
      if marked next.1 then
        let joined := (incoming.1, (incoming.2.1, next.2.2))
        match remaining with
        | [] => [joined]
        | last :: tail => joined :: joinMarkedFrom marked last tail
      else incoming :: joinMarkedFrom marked next remaining := by
  cases remaining <;> rfl

/-- Joining an incoming edge to its original exact tail preserves both endpoint values. -/
theorem joinMarkedFrom_endpoints (marked : Label → Bool) :
    ∀ (remaining : List (Label × (Vertex × Vertex))) (incoming : Label × (Vertex × Vertex)) {last : Vertex},
      PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2) remaining incoming.2.2 last →
        PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2)
          (joinMarkedFrom marked incoming remaining) incoming.2.1 last
  | [], incoming, _, path => by
      rewrite [joinMarkedFrom_nil]
      have single : PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2)
          [incoming] incoming.2.1 incoming.2.2 := .cons (.nil _)
      exact single.castFinish path.nil_eq
  | next :: remaining, incoming, _, path => by
      by_cases selected : marked next.1 = true
      · cases remaining with
        | nil =>
            rewrite [joinMarkedFrom_cons, ite_eq_left selected]
            have single : PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2)
                [(incoming.1, (incoming.2.1, next.2.2))] incoming.2.1 next.2.2 := .cons (.nil _)
            exact single.castFinish path.cons_tail.nil_eq
        | cons last tail =>
            rewrite [joinMarkedFrom_cons, ite_eq_left selected]
            have later := joinMarkedFrom_endpoints marked tail last path.cons_tail.cons_tail
            exact .cons (later.castStart path.cons_tail.cons_start.symm)
      · rewrite [joinMarkedFrom_cons, ite_eq_right selected]
        have later := joinMarkedFrom_endpoints marked remaining next path.cons_tail
        exact .cons (later.castStart path.cons_start.symm)
termination_by structural remaining _ _ _ => remaining

/-- Joining marked steps preserves both exact endpoints of the original labelled path.

The original tail after a merged pair starts at the marked step's target.
An unmerged head keeps its original tail path. No closing certificate is
supplied independently of the original path.
-/
theorem joinMarked_endpoints (marked : Label → Bool)
    (word : List (Label × (Vertex × Vertex))) {first last : Vertex}
    (path : PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2) word first last) :
    PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2) (joinMarked marked word) first last := by
  cases word with
  | nil => exact path
  | cons edge remaining =>
      exact (joinMarkedFrom_endpoints marked remaining edge path.cons_tail).castStart path.cons_start.symm

/-- Every joined incoming-tail edge retains an original occurrence or one actual consecutive marked pair.

The ordered prefix and suffix identify that pair in the complete original
incoming edge and tail. Its incoming label and source and following target
are retained literally.
-/
theorem joinMarkedFrom_member (marked : Label → Bool) :
    ∀ (remaining : List (Label × (Vertex × Vertex))) (incoming : Label × (Vertex × Vertex))
      {edge : Label × (Vertex × Vertex)}, edge ∈ joinMarkedFrom marked incoming remaining →
        edge ∈ incoming :: remaining ∨ ∃ before first second after,
          incoming :: remaining = before ++ first :: second :: after ∧ marked second.1 = true ∧
            edge = (first.1, (first.2.1, second.2.2))
  | [], incoming, _, member => Or.inl member
  | next :: remaining, incoming, edge, member => by
      by_cases selected : marked next.1 = true
      · cases remaining with
        | nil =>
            rewrite [joinMarkedFrom_cons, ite_eq_left selected] at member
            exact Or.inr ⟨[], incoming, next, [], rfl, selected, Membership.mem_singleton.mp member⟩
        | cons last tail =>
            rewrite [joinMarkedFrom_cons, ite_eq_left selected] at member
            rcases Membership.mem_cons.mp member with same | member
            · exact Or.inr ⟨[], incoming, next, last :: tail, rfl, selected, same⟩
            · rcases joinMarkedFrom_member marked tail last member with
                original | ⟨before, first, second, after, equal, yes, same⟩
              · exact Or.inl (.tail _ (.tail _ original))
              · exact Or.inr ⟨incoming :: next :: before, first, second, after,
                  congrArg (List.cons incoming) (congrArg (List.cons next) equal), yes, same⟩
      · rewrite [joinMarkedFrom_cons, ite_eq_right selected] at member
        rcases Membership.mem_cons.mp member with same | member
        · cases same
          exact Or.inl (.head _)
        · rcases joinMarkedFrom_member marked remaining next member with
            original | ⟨before, first, second, after, equal, yes, same⟩
          · exact Or.inl (.tail _ original)
          · exact Or.inr ⟨incoming :: before, first, second, after,
              congrArg (List.cons incoming) equal, yes, same⟩
termination_by structural remaining _ _ _ => remaining

/-- Each joined edge is original or a merger of two consecutive original occurrences.

The complete ordered input word identifies every selected pair. A merger
keeps the incoming label and source and the marked following edge's target;
its marker is the same original Boolean decision.
-/
theorem joinMarked_member (marked : Label → Bool)
    (word : List (Label × (Vertex × Vertex))) {edge : Label × (Vertex × Vertex)}
    (member : edge ∈ joinMarked marked word) :
    edge ∈ word ∨ ∃ before first second after,
      word = before ++ first :: second :: after ∧ marked second.1 = true ∧
        edge = (first.1, (first.2.1, second.2.2)) := by
  cases word with
  | nil => nomatch member
  | cons first remaining => exact joinMarkedFrom_member marked remaining first member

/-- An incoming-tail fold is unchanged when every selected pair composes its two original edge actions.

The local law refers to actual consecutive occurrences in the original
word. Structural recursion transports that ordered witness into each
retained tail, without imposing associativity on the accumulator action.
-/
private theorem joinMarkedFrom_foldr {Accumulator : Type w} (marked : Label → Bool)
    (step : (Label × (Vertex × Vertex)) → Accumulator → Accumulator) :
    ∀ (remaining : List (Label × (Vertex × Vertex))) (incoming : Label × (Vertex × Vertex)),
      (∀ before first second after,
        incoming :: remaining = before ++ first :: second :: after → marked second.1 = true →
          ∀ accumulator, step (first.1, (first.2.1, second.2.2)) accumulator =
            step first (step second accumulator)) →
      ∀ accumulator, (joinMarkedFrom marked incoming remaining).foldr step accumulator =
        (incoming :: remaining).foldr step accumulator
  | [], incoming, _pairs, accumulator => rfl
  | next :: remaining, incoming, pairs, accumulator => by
      by_cases selected : marked next.1 = true
      · cases remaining with
        | nil =>
            rewrite [joinMarkedFrom_cons, ite_eq_left selected]
            exact pairs [] incoming next [] rfl selected accumulator
        | cons last tail =>
            have laterPairs : ∀ before first second after,
                last :: tail = before ++ first :: second :: after → marked second.1 = true →
                  ∀ value, step (first.1, (first.2.1, second.2.2)) value =
                    step first (step second value) := by
              intro before first second after same yes value
              exact pairs (incoming :: next :: before) first second after
                (congrArg (List.cons incoming) (congrArg (List.cons next) same)) yes value
            have later := joinMarkedFrom_foldr marked step tail last laterPairs accumulator
            rewrite [joinMarkedFrom_cons, ite_eq_left selected]
            exact (congrArg (step (incoming.1, (incoming.2.1, next.2.2))) later).trans
              (pairs [] incoming next (last :: tail) rfl selected ((last :: tail).foldr step accumulator))
      · have laterPairs : ∀ before first second after,
            next :: remaining = before ++ first :: second :: after → marked second.1 = true →
              ∀ value, step (first.1, (first.2.1, second.2.2)) value = step first (step second value) := by
          intro before first second after same yes value
          exact pairs (incoming :: before) first second after (congrArg (List.cons incoming) same) yes value
        rewrite [joinMarkedFrom_cons, ite_eq_right selected]
        exact congrArg (step incoming) (joinMarkedFrom_foldr marked step remaining next laterPairs accumulator)
termination_by structural remaining _ _ _ => remaining

/-- Joining selected pairs preserves every ordered fold whose original consecutive edge actions compose.

Each local composition uses the actual incoming label and source and the
following target. The original prefix and suffix identify the two consumed
occurrences, and the same accumulator follows their unchanged tail.
-/
theorem joinMarked_foldr {Accumulator : Type w} (marked : Label → Bool)
    (step : (Label × (Vertex × Vertex)) → Accumulator → Accumulator)
    (word : List (Label × (Vertex × Vertex)))
    (pairs : ∀ before first second after,
      word = before ++ first :: second :: after → marked second.1 = true →
        ∀ accumulator, step (first.1, (first.2.1, second.2.2)) accumulator =
          step first (step second accumulator)) (accumulator : Accumulator) :
    (joinMarked marked word).foldr step accumulator = word.foldr step accumulator := by
  cases word with
  | nil => rfl
  | cons incoming remaining => exact joinMarkedFrom_foldr marked step remaining incoming pairs accumulator

/-- A property of all original endpoint values is retained by every joined endpoint.

An unmerged edge uses its original endpoints. A merged edge takes its
source from the incoming occurrence and target from its actual following
occurrence, preserving both supplied endpoint properties.
-/
theorem joinMarked_vertices (marked : Label → Bool) (property : Vertex → Prop)
    (word : List (Label × (Vertex × Vertex)))
    (valid : ∀ edge ∈ word, property edge.2.1 ∧ property edge.2.2)
    {edge : Label × (Vertex × Vertex)} (member : edge ∈ joinMarked marked word) :
    property edge.2.1 ∧ property edge.2.2 := by
  rcases joinMarked_member marked word member with original | ⟨before, first, second, after, equal, _yes, same⟩
  · exact valid edge original
  · have firstMember : first ∈ word := by
      rewrite [equal]
      exact Membership.mem_append.mpr (Or.inr (.head _))
    have secondMember : second ∈ word := by
      rewrite [equal]
      exact Membership.mem_append.mpr (Or.inr (.tail _ (.head _)))
    cases same
    exact ⟨(valid first firstMember).1, (valid second secondMember).2⟩

/-- An incoming label and source property is retained by every joined edge.

A merger keeps both from its actual first occurrence. The original ordered
pair witness therefore supplies the same property after joining.
-/
theorem joinMarked_sources (marked : Label → Bool) (property : Label → Vertex → Prop)
    (word : List (Label × (Vertex × Vertex)))
    (valid : ∀ edge ∈ word, property edge.1 edge.2.1)
    {edge : Label × (Vertex × Vertex)} (member : edge ∈ joinMarked marked word) :
    property edge.1 edge.2.1 := by
  rcases joinMarked_member marked word member with original | ⟨before, first, second, after, equal, _yes, same⟩
  · exact valid edge original
  · have firstMember : first ∈ word := by
      rewrite [equal]
      exact Membership.mem_append.mpr (Or.inr (.head _))
    cases same
    exact valid first firstMember

/-- An unmarked next block starts after the joined incoming block without a cross-block merger.

Both sides retain the original incoming edge and supplied right tail.
Structural recursion only visits the original left tails; the unmarked
right head starts a fresh retained edge.
-/
theorem joinMarkedFrom_append (marked : Label → Bool)
    (head : Label × (Vertex × Vertex)) (right : List (Label × (Vertex × Vertex)))
    (unmarked : marked head.1 = false) :
    ∀ (left : List (Label × (Vertex × Vertex))) (incoming : Label × (Vertex × Vertex)),
      joinMarkedFrom marked incoming (left ++ head :: right) =
        joinMarkedFrom marked incoming left ++ joinMarked marked (head :: right)
  | [], incoming => by
      have rejected : ¬marked head.1 = true := fun yes => Bool.noConfusion (unmarked.symm.trans yes)
      simp only [-eq_self, -iff_self, List.nil_append, joinMarkedFrom_nil, joinMarkedFrom_cons,
        joinMarked, ite_eq_right rejected]
      rfl
  | next :: remaining, incoming => by
      by_cases selected : marked next.1 = true
      · cases remaining with
        | nil =>
            simp only [-eq_self, -iff_self, List.cons_append, List.nil_append,
              joinMarkedFrom_nil, joinMarkedFrom_cons, joinMarked, ite_eq_left selected]; rfl
        | cons last tail =>
            simpa only [-eq_self, -iff_self, List.cons_append, joinMarkedFrom_cons, ite_eq_left selected] using
              congrArg (List.cons (incoming.1, (incoming.2.1, next.2.2)))
                (joinMarkedFrom_append marked head right unmarked tail last)
      · simpa only [-eq_self, -iff_self, List.cons_append, joinMarkedFrom_cons, ite_eq_right selected] using
          congrArg (List.cons incoming)
            (joinMarkedFrom_append marked head right unmarked remaining next)
termination_by structural left _ => left

/-- Joining an original word followed by an unmarked head joins the two retained blocks independently. -/
theorem joinMarked_append (marked : Label → Bool) (left : List (Label × (Vertex × Vertex)))
    (head : Label × (Vertex × Vertex)) (right : List (Label × (Vertex × Vertex)))
    (unmarked : marked head.1 = false) :
    joinMarked marked (left ++ head :: right) = joinMarked marked left ++ joinMarked marked (head :: right) := by
  cases left with
  | nil => rfl
  | cons first remaining => exact joinMarkedFrom_append marked head right unmarked remaining first

/-- Joining nonempty blocks with unmarked heads preserves their original block order.

Each right block starts a fresh retained incoming edge. The supplied head
witnesses concern the actual finite blocks; no edge or endpoint value is
reconstructed during the decomposition.
-/
theorem joinMarked_flatMap {Index : Type w} (marked : Label → Bool)
    (block : Index → List (Label × (Vertex × Vertex))) :
    ∀ rows : List Index,
      (∀ row ∈ rows, ∃ head tail, block row = head :: tail ∧ marked head.1 = false) →
        joinMarked marked (rows.flatMap block) = rows.flatMap (fun row => joinMarked marked (block row)) := by
  intro rows
  induction rows with
  | nil => intro _valid; rfl
  | cons row remaining previous =>
      intro valid
      have tail := previous (fun next included => valid next (.tail _ included))
      cases remaining with
      | nil =>
          change joinMarked marked (block row ++ []) = joinMarked marked (block row) ++ []
          rewrite [List.append_nil, List.append_nil]
          rfl
      | cons next rest =>
          obtain ⟨head, after, equal, unmarked⟩ := valid next (.tail _ (.head _))
          have split : joinMarked marked (block row ++ (next :: rest).flatMap block) =
              joinMarked marked (block row) ++ joinMarked marked ((next :: rest).flatMap block) := by
            change joinMarked marked (block row ++ (block next ++ rest.flatMap block)) =
              joinMarked marked (block row) ++ joinMarked marked (block next ++ rest.flatMap block)
            rewrite [equal]
            exact joinMarked_append marked (block row) head (after ++ rest.flatMap block) unmarked
          exact split.trans (congrArg (List.append (joinMarked marked (block row))) tail)

/-- Before a final marked edge, joining a retained unmarked tail keeps every incoming label exactly once. -/
private theorem joinMarkedFrom_labels_final (marked : Label → Bool)
    (last : Label × (Vertex × Vertex)) (selected : marked last.1 = true) :
    ∀ (remaining : List (Label × (Vertex × Vertex))) (incoming : Label × (Vertex × Vertex)),
      (∀ edge ∈ remaining, marked edge.1 = false) →
        (joinMarkedFrom marked incoming (remaining ++ [last])).map Prod.fst =
          incoming.1 :: remaining.map Prod.fst := by
  intro remaining
  induction remaining with
  | nil =>
      intro incoming _valid
      simp only [-eq_self, -iff_self, List.nil_append, joinMarkedFrom_cons,
        ite_eq_left selected, List.map_cons, List.map_nil]; rfl
  | cons next rest previous =>
      intro incoming valid
      have rejected : ¬marked next.1 = true := fun yes =>
        Bool.noConfusion ((valid next (.head _)).symm.trans yes)
      simpa only [-eq_self, -iff_self, List.cons_append, joinMarkedFrom_cons, ite_eq_right rejected,
          List.map_cons] using
        congrArg (List.cons incoming.1) (previous next (fun edge included => valid edge (.tail _ included)))

/-- A final marked edge is absorbed while retaining exactly the preceding nonempty unmarked label word.

The last merger keeps its incoming label. All earlier unmarked steps are
retained individually, with the same order and multiplicity.
-/
theorem joinMarked_labels_final (marked : Label → Bool) (word : List (Label × (Vertex × Vertex)))
    (nonempty : word ≠ []) (unmarked : ∀ edge ∈ word, marked edge.1 = false)
    (last : Label × (Vertex × Vertex)) (selected : marked last.1 = true) :
    (joinMarked marked (word ++ [last])).map Prod.fst = word.map Prod.fst := by
  cases word with
  | nil => exact False.elim (nonempty rfl)
  | cons first remaining =>
      exact joinMarkedFrom_labels_final marked last selected remaining first
        (fun edge included => unmarked edge (.tail _ included))

namespace PathEndpoints

/-- Mapping labels preserves and reflects the exact path under the composed endpoint maps.

The original word retains every label and its order. Structural induction
transports each exact head and tail, including the empty path's original
endpoint equality. The equivalence is not registered for simplification.
-/
theorem map_edges_iff {Edge : Type u} {Other : Type w} {edgeStart edgeFinish : Other → Vertex}
    (transform : Edge → Other) {word : List Edge} {first last : Vertex} :
    PathEndpoints edgeStart edgeFinish (word.map transform) first last ↔
      PathEndpoints (fun edge => edgeStart (transform edge)) (fun edge => edgeFinish (transform edge))
        word first last := by
  induction word generalizing first with
  | nil => constructor <;> intro path <;> exact (PathEndpoints.nil first).castFinish path.nil_eq
  | cons edge remaining previous =>
      constructor
      · intro path
        have tail := previous.mp path.cons_tail
        have result : PathEndpoints (fun edge => edgeStart (transform edge))
            (fun edge => edgeFinish (transform edge)) (edge :: remaining)
            (edgeStart (transform edge)) last := .cons tail
        exact result.castStart path.cons_start.symm
      · intro path
        have tail := previous.mpr path.cons_tail
        have result : PathEndpoints edgeStart edgeFinish ((edge :: remaining).map transform)
            (edgeStart (transform edge)) last := .cons tail
        exact result.castStart path.cons_start.symm

/-- Two displayed consecutive occurrences in an exact path share their original endpoint. -/
theorem adjacent_word {Edge : Type u} {edgeStart edgeFinish : Edge → Vertex}
    {word : List Edge} {start finish : Vertex}
    (path : PathEndpoints edgeStart edgeFinish word start finish)
    {before after : List Edge} {first second : Edge}
    (same : word = before ++ first :: second :: after) : edgeFinish first = edgeStart second := by
  rewrite [same] at path
  obtain ⟨_middle, _prefix, remaining⟩ := path.split_append
  exact remaining.cons_tail.cons_start

end PathEndpoints

/-- Joining steps stationary under a projection preserves the incoming label's exact projected edge.

The original path supplies the literal shared endpoint between every
selected pair. The marked edge's projected endpoints agree, so its target
has the same projection as the incoming target. Both original cache
readbacks are retained under the same incoming label.
-/
theorem joinMarked_readback {Reading : Type w} (marked : Label → Bool) (read : Vertex → Reading)
    (edgeReading : Label → Reading × Reading) (word : List (Label × (Vertex × Vertex)))
    {start finish : Vertex}
    (path : PathEndpoints (fun entry => entry.2.1) (fun entry => entry.2.2) word start finish)
    (original : ∀ edge ∈ word, (read edge.2.1, read edge.2.2) = edgeReading edge.1)
    (stationary : ∀ edge ∈ word, marked edge.1 = true → read edge.2.1 = read edge.2.2)
    {edge : Label × (Vertex × Vertex)} (member : edge ∈ joinMarked marked word) :
    (read edge.2.1, read edge.2.2) = edgeReading edge.1 := by
  rcases joinMarked_member marked word member with retained | ⟨before, first, second, after, equal, yes, same⟩
  · exact original edge retained
  · have firstMember : first ∈ word := by
      rewrite [equal]
      exact Membership.mem_append.mpr (Or.inr (.head _))
    have secondMember : second ∈ word := by
      rewrite [equal]
      exact Membership.mem_append.mpr (Or.inr (.tail _ (.head _)))
    have adjacent := path.adjacent_word equal
    have target := (congrArg read adjacent).trans (stationary second secondMember yes)
    have sourceEq := congrArg Prod.fst (original first firstMember)
    have targetEq := target.symm.trans (congrArg Prod.snd (original first firstMember))
    cases same
    exact Prod.ext sourceEq targetEq

end Purelib.Topology.Chain.PathBoundary
