module

import Init.Prelude
import Init.Data.List.Basic
public import Purelib.Data.List.Chain
import Purelib.Data.List.OfFn.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Ordered paths with retained dependent steps

Each step keeps its actual source and target indices. The empty path
retains the supplied inclusion predicate at its source, while a successor
continues at the exact target of its retained first step.
-/

public section

namespace Purelib.Data.List

universe u v

set_option genInjectivity false in
/-- An ordered finite path retaining each original source-target step and an included terminal source. -/
inductive Path {α : Type u} (Step : α → α → Type v) (Included : α → Prop) :
    α → List α → Type (max u v) where
  /-- An empty path retains the inclusion certificate at its original source. -/
  | nil (start : α) (included : Included start) : Path Step Included start []
  /-- An actual retained step continues at its exact target before the remaining path. -/
  | cons {start finish : α} {remaining : List α}
      (step : Step start finish) (tail : Path Step Included finish remaining) :
      Path Step Included start (finish :: remaining)

constructive_injectivity Path

namespace Path

variable {α : Type u} {Step : α → α → Type v} {Included : α → Prop}

/-- Read the actual terminal vertex by following the original dependent path's retained spine. -/
@[expose] def terminal : {start : α} → {vertices : List α} → Path Step Included start vertices → α
  | start, _, .nil _ _ => start
  | _, _, .cons _ tail => terminal tail

/-- Concatenate two original dependent paths at their actual shared terminal vertex.

The prefix contributes its retained step objects in order. Its final
inclusion proof is replaced by the suffix's genuine continuation; the
suffix itself is returned unchanged when the prefix is empty.
-/
@[expose] def append : {start : α} → {left right : List α} →
    (first : Path Step Included start left) →
    Path Step Included first.terminal right → Path Step Included start (left ++ right)
  | _, _, _, .nil _ _, last => last
  | _, _, _, .cons actual tail, last => .cons actual (append tail last)

/-- Concatenation retains the same suffix's original terminal vertex. -/
theorem append_terminal {start : α} {left right : List α}
    (first : Path Step Included start left) (last : Path Step Included first.terminal right) :
    (first.append last).terminal = last.terminal := by
  induction first with
  | nil => rfl
  | cons actual tail retained => exact retained last

/-- Read one supplied observation of every original dependent step in its retained occurrence order. -/
@[expose] def readSteps {β : Type _} (read : ∀ {start finish}, Step start finish → β) :
    {start : α} → {vertices : List α} → Path Step Included start vertices → List β
  | _, _, .nil _ _ => []
  | _, _, .cons actual tail => read actual :: readSteps read tail

/-- Concatenation preserves both original ordered observation words and their repeated occurrences. -/
theorem append_readSteps {β : Type _} (read : ∀ {start finish}, Step start finish → β)
    {start : α} {left right : List α} (first : Path Step Included start left)
    (last : Path Step Included first.terminal right) :
    (first.append last).readSteps read = first.readSteps read ++ last.readSteps read := by
  induction first with
  | nil => rfl
  | cons actual tail retained =>
      dsimp only [append, readSteps, List.cons_append]
      exact congrArg (List.cons (read actual)) (retained last)

/-- Mapping the retained step observations reads the same pointwise observations on the original path.

Structural recursion preserves the same dependent step and tail. Only the
supplied scalar observation is composed; no original path, chart or step
is copied or reconstructed.
-/
theorem map_readSteps {β γ : Type _} (read : ∀ {first last}, Step first last → β) (transform : β → γ)
    {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    (path.readSteps read).map transform = path.readSteps (fun actual => transform (read actual)) := by
  induction path with
  | nil => rfl
  | cons head tail retained =>
      dsimp only [readSteps, List.map_cons]
      exact congrArg (List.cons (transform (read head))) retained

/-- The source type index of one bounded actual original path step.

This specifies the retained step's dependent source. The step reader uses
it only as a return-type index; cached endpoint data belongs to the actual
retained step's own operations.
-/
@[expose] def sourceIndex : {start : α} → {vertices : List α} →
    (path : Path Step Included start vertices) → Fin vertices.length → α
  | _, _, .nil _ _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, @Path.cons _ _ _ first _ _ _ _, ⟨0, _⟩ => first
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => sourceIndex tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The target type index of one bounded actual original path step. -/
@[expose] def targetIndex : {start : α} → {vertices : List α} →
    (path : Path Step Included start vertices) → Fin vertices.length → α
  | _, _, .nil _ _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, @Path.cons _ _ _ _ last _ _ _, ⟨0, _⟩ => last
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => targetIndex tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Read the same original dependent step while retaining both actual endpoint indices.

The bounded position belongs to the supplied original path's target word.
The reader traverses its original cons spine and returns that exact stored
step; its source and target remain correctness-bearing return-type indices.
-/
@[expose] def step : {start : α} → {vertices : List α} →
    (path : Path Step Included start vertices) → (index : Fin vertices.length) →
      Step (sourceIndex path index) (targetIndex path index)
  | _, _, .nil _ _, index => False.elim (Nat.not_lt_zero index.val index.isLt)
  | _, _, .cons actual _, ⟨0, _⟩ => actual
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => step tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The same ordered step readings equal their actual bounded-position table.

The finite table reads the original retained step at every original index.
Structural path recursion preserves all dependent endpoints and repeated
occurrences; no equality of reading functions or new path is used.
-/
theorem readSteps_eq_ofFn {β : Type _} (read : ∀ {first last}, Step first last → β)
    {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.readSteps read = List.ofFn (fun index : Fin vertices.length => read (path.step index)) := by
  induction path with
  | nil => rfl
  | cons head tail retained =>
      dsimp only [readSteps]
      rewrite [OfFn.Basic.ofFn_succ]
      exact congrArg (List.cons (read head)) retained

/-- The head position retains the original dependent step's source index. -/
theorem sourceIndex_head {start finish : α} {remaining : List α} (actual : Step start finish)
    (tail : Path Step Included finish remaining) :
    (Path.cons actual tail).sourceIndex ⟨0, Nat.succ_pos remaining.length⟩ = start := rfl

/-- The head position retains the original dependent step's target index. -/
theorem targetIndex_head {start finish : α} {remaining : List α} (actual : Step start finish)
    (tail : Path Step Included finish remaining) :
    (Path.cons actual tail).targetIndex ⟨0, Nat.succ_pos remaining.length⟩ = finish := rfl

/-- Reading the actual first position returns the same stored original step. -/
theorem step_head {start finish : α} {remaining : List α} (actual : Step start finish)
    (tail : Path Step Included finish remaining) :
    (Path.cons actual tail).step ⟨0, Nat.succ_pos remaining.length⟩ = actual := rfl

/-- Successor positions retain the original tail's actual source index. -/
theorem sourceIndex_tail {start finish : α} {remaining : List α} (actual : Step start finish)
    (tail : Path Step Included finish remaining) (index : Fin remaining.length) :
    (Path.cons actual tail).sourceIndex ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩ = tail.sourceIndex index := rfl

/-- Successor positions retain the same original tail's target index. -/
theorem targetIndex_tail {start finish : α} {remaining : List α} (actual : Step start finish)
    (tail : Path Step Included finish remaining) (index : Fin remaining.length) :
    (Path.cons actual tail).targetIndex ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩ = tail.targetIndex index := rfl

/-- Reading a successor position returns the exact original tail step. -/
theorem step_tail {start finish : α} {remaining : List α} (actual : Step start finish)
    (tail : Path Step Included finish remaining) (index : Fin remaining.length) :
    (Path.cons actual tail).step ⟨index.val + 1, Nat.succ_lt_succ index.isLt⟩ = tail.step index := rfl

/-- Count actual original path steps by traversing their retained cons spine. -/
@[expose] def length : {start : α} → {vertices : List α} → Path Step Included start vertices → Nat
  | _, _, .nil _ _ => 0
  | _, _, .cons _ tail => length tail + 1

/-- The actual stored step count equals the original target-word length. -/
theorem length_eq {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.length = vertices.length := by
  induction path with
  | nil _ _ => rfl
  | cons _ _ retained => exact congrArg (fun count : Nat => count + 1) retained

/-- Materialize bounded occurrence positions from one count of the same actual original path.

The computed count is retained outside the entry-producing function.
Only its equality certificate transports index bounds to the original
word; no original endpoint, step or dependent index value is rebuilt.
-/
@[expose] def positions {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    List (Fin vertices.length) :=
  let count := path.length
  List.ofFn fun index : Fin count => ⟨index.val, path.length_eq ▸ index.isLt⟩

/-- Ordered bounded positions retain every original target-word index exactly once. -/
theorem positions_eq {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.positions = List.ofFn (fun index : Fin vertices.length => index) := by
  have transport (first second : Nat) (same : first = second) :
      (List.ofFn fun index : Fin first => (⟨index.val, same ▸ index.isLt⟩ : Fin second)) =
        List.ofFn (fun index : Fin second => index) := by
    cases same
    rfl
  exact transport path.length vertices.length path.length_eq

/-- Reading every original bounded position recovers the same ordered step observations.

The materialized position list and the original dependent spine retain all
repeated occurrences and their original indices. Only their pointwise
readings are identified; neither the path nor its steps are rebuilt.
-/
theorem map_positions {β : Type _} (read : ∀ {first last}, Step first last → β)
    {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.positions.map (fun index => read (path.step index)) = path.readSteps read := by
  rewrite [positions_eq, OfFn.Basic.map_ofFn, readSteps_eq_ofFn]
  rfl

/-- The retained bounded occurrence list has exactly the original target-word length. -/
theorem positions_length {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.positions.length = vertices.length := by
  exact OfFn.Basic.length_ofFn.trans path.length_eq

/-- The actual terminal vertex is the last original target, with the original source for an empty path. -/
theorem terminal_eq_getLastD {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.terminal = vertices.getLastD start := by
  induction path with
  | nil => rfl
  | cons head tail retained =>
      dsimp only [terminal]
      exact retained.trans List.getLastD_cons.symm

/-- The same original dependent path retains its actual terminal inclusion certificate. -/
theorem terminal_included {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    Included path.terminal := by
  induction path with
  | nil _ included => exact included
  | cons _ _ retained => exact retained

/-- Materialize dependent steps along the same original ordered chain.

The supplied adopter reads each actual adjacent pair once. The original
terminal inclusion certificate is transported along the retained list;
no new vertex order or step witness is selected from a proposition.
-/
def ofChain {relation : α → α → Prop}
    (adopt : ∀ first last, relation first last → Step first last) :
    (start : α) → (vertices : List α) → (start :: vertices).IsChain relation →
      Included (vertices.getLastD start) → Path Step Included start vertices
  | start, [], _, included => .nil start included
  | start, next :: remaining, chain, included =>
      let adjacent := Chain.step chain ⟨0, Nat.zero_lt_succ _⟩
        (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      let tail : (next :: remaining).IsChain relation := by
        cases chain with | cons_cons _ retained => exact retained
      .cons (adopt start next adjacent)
        (ofChain adopt next remaining tail (List.getLastD_cons ▸ included))
termination_by structural _ vertices _ _ => vertices

/-- Supplied step observations follow the same actual target occurrences of an adopted original chain.

The pointwise readback concerns the actual adopted step and its original
adjacent target. Structural recursion retains the supplied list and all
repeated occurrences; no new path or observation is computed in the proof.
-/
theorem ofChain_readSteps {β : Type _} {relation : α → α → Prop}
    (adopt : ∀ first last, relation first last → Step first last)
    (read : ∀ {first last}, Step first last → β) (value : α → β)
    (observed : ∀ first last (related : relation first last), read (adopt first last related) = value last)
    (start : α) (vertices : List α) (chain : (start :: vertices).IsChain relation)
    (included : Included (vertices.getLastD start)) :
    (ofChain adopt start vertices chain included).readSteps read = vertices.map value := by
  induction vertices generalizing start with
  | nil => rfl
  | cons next remaining retained =>
      dsimp only [ofChain, readSteps, List.map_cons]
      rewrite [observed start next _]
      exact congrArg (List.cons (value next)) (retained _ _ _)

/-- Pointwise agreement on the same supplied dependent steps preserves their exact ordered readings. -/
theorem readSteps_congr {Beta : Type _}
    (firstRead lastRead : ∀ {first last}, Step first last → Beta)
    (same : ∀ {first last} (actual : Step first last), firstRead actual = lastRead actual)
    {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.readSteps firstRead = path.readSteps lastRead := by
  induction path with
  | nil => rfl
  | cons head tail retained =>
      dsimp only [readSteps]
      rewrite [same head]
      exact congrArg (List.cons (lastRead head)) retained

/-- Retain the supplied bounded steps along their actual indexed vertices.

The original successor table supplies the ordered target word. Structural
recursion stores each supplied step once and keeps the supplied inclusion
certificate at the genuine last vertex, including the empty case.
-/
def ofFn : {count : Nat} → (vertices : Fin (count + 1) → α) →
    (steps : ∀ index : Fin count, Step (vertices index.castSucc) (vertices index.succ)) →
    Included (vertices (Fin.last count)) →
      Path Step Included (vertices 0) (List.ofFn fun index : Fin count => vertices index.succ)
  | 0, vertices, _, included => .nil (vertices 0) included
  | count + 1, vertices, steps, included =>
      let tail := ofFn (count := count) (fun index => vertices index.succ) (fun index => steps index.succ) included
      Eq.ndrec (motive := fun word => Path Step Included (vertices 0) word)
        (.cons (steps 0) tail)
        (OfFn.Basic.ofFn_succ (function := fun index => vertices index.succ)).symm
termination_by structural count => count

/-- Transporting only the target word preserves the same original path's terminal vertex. -/
private theorem terminal_word_transport {first : α} {left right : List α} (same : left = right)
    (path : Path Step Included first left) :
    (Eq.ndrec (motive := fun word => Path Step Included first word) path same).terminal = path.terminal := by
  cases same
  rfl

/-- Transporting only the target word preserves every supplied original step observation. -/
theorem readSteps_word_transport {Beta : Type _} {first : α} {left right : List α}
    (same : left = right) (path : Path Step Included first left)
    (read : ∀ {first last}, Step first last → Beta) :
    (Eq.ndrec (motive := fun word => Path Step Included first word) path same).readSteps read =
      path.readSteps read := by
  cases same
  rfl

/-- A target-word cast reads the same original dependent step at the corresponding finite index.

Only the target-word and bounded index types are transported; the supplied path, dependent step and
observation reader remain the same values.
-/
theorem step_read_word_transport {Beta : Type _} {first : α} {left right : List α}
    (same : left = right) (path : Path Step Included first left)
    (read : ∀ {first last}, Step first last → Beta) (index : Fin right.length) :
    read ((Eq.ndrec (motive := fun word => Path Step Included first word) path same).step index) =
      read (path.step (Fin.cast (congrArg List.length same).symm index)) := by
  cases same
  rfl

/-- The indexed retained path ends at its supplied last vertex, also for an empty table. -/
theorem ofFn_terminal {count : Nat} (vertices : Fin (count + 1) → α)
    (steps : ∀ index : Fin count, Step (vertices index.castSucc) (vertices index.succ))
    (included : Included (vertices (Fin.last count))) :
    (ofFn vertices steps included).terminal = vertices (Fin.last count) := by
  induction count with
  | zero => rfl
  | succ count retained =>
      dsimp only [ofFn]
      rewrite [terminal_word_transport]
      exact retained (fun index => vertices index.succ) (fun index => steps index.succ) included

/-- Reading the indexed path returns the same supplied steps in their original bounded order. -/
theorem ofFn_readSteps {Beta : Type _} {count : Nat}
    (vertices : Fin (count + 1) → α)
    (steps : ∀ index : Fin count, Step (vertices index.castSucc) (vertices index.succ))
    (included : Included (vertices (Fin.last count)))
    (read : ∀ {first last}, Step first last → Beta) :
    (ofFn vertices steps included).readSteps read = List.ofFn (fun index => read (steps index)) := by
  induction count with
  | zero => rfl
  | succ count retained =>
      dsimp only [ofFn]
      rewrite [readSteps_word_transport]
      dsimp only [readSteps]
      rewrite [OfFn.Basic.ofFn_succ]
      exact congrArg (List.cons (read (steps 0)))
        (retained (fun index => vertices index.succ) (fun index => steps index.succ) included)

/-- Equality of complete retained step packages preserves the same original dependent payload. -/
private theorem packed_step_heq {first last next terminal : α}
    (left : Step first last) (right : Step next terminal)
    (same : (⟨first, last, left⟩ : (source : α) × (target : α) × Step source target) =
      ⟨next, terminal, right⟩) : HEq left right := by
  cases same
  rfl

/-- Reading one bounded indexed path step preserves its exact supplied dependent payload.

The supplied scalar coordinate equality identifies the original finite
position. Both endpoint types remain attached to the stored step; the
heterogeneous equality does not equate their indexing families.
-/
theorem ofFn_step {count : Nat} (vertices : Fin (count + 1) → α)
    (steps : ∀ index : Fin count, Step (vertices index.castSucc) (vertices index.succ))
    (included : Included (vertices (Fin.last count))) (index : Fin count)
    (position : Fin (List.ofFn fun entry : Fin count => vertices entry.succ).length)
    (positionOriginal : position.val = index.val) :
    HEq ((ofFn vertices steps included).step position) (steps index) := by
  let pack := fun {first last} (actual : Step first last) =>
    (⟨first, last, actual⟩ : (source : α) × (target : α) × Step source target)
  let path := ofFn vertices steps included
  have table := (readSteps_eq_ofFn pack path).symm.trans (ofFn_readSteps vertices steps included pack)
  have actual := congrArg (fun values => getD values index.val (pack (steps index))) table
  have first := OfFn.Basic.getD_ofFn (fun entry => pack (path.step entry)) position (pack (steps index))
  have last := OfFn.Basic.getD_ofFn (fun entry => pack (steps entry)) index (pack (steps index))
  have selected := congrArg (fun value =>
    getD (List.ofFn fun entry => pack (path.step entry)) value (pack (steps index))) positionOriginal
  exact packed_step_heq _ _ (first.symm.trans (selected.trans (actual.trans last)))

/-- Read one original vertex occurrence, including the source before the first retained step.

The bounded index belongs to the same original target word with its source
adjoined. Structural recursion follows the original path spine without
copying, reordering or testing equality of any vertex or step.
-/
@[expose] def vertex : {start : α} → {vertices : List α} →
    (path : Path Step Included start vertices) → Fin (vertices.length + 1) → α
  | start, _, .nil _ _, _ => start
  | start, _, .cons _ _, ⟨0, _⟩ => start
  | _, _, .cons _ tail, ⟨index + 1, bound⟩ => vertex tail ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- The initial vertex occurrence is the same original path's source. -/
theorem vertex_zero {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.vertex 0 = start := by
  cases path <;> rfl

/-- The final vertex occurrence is the same original path's terminal vertex. -/
theorem vertex_last {start : α} {vertices : List α} (path : Path Step Included start vertices) :
    path.vertex (Fin.last vertices.length) = path.terminal := by
  induction path with
  | nil => rfl
  | cons _ _ retained => exact retained

/-- Each original step starts at its own preceding bounded vertex occurrence. -/
theorem vertex_sourceIndex {start : α} {vertices : List α} (path : Path Step Included start vertices)
    (index : Fin vertices.length) : path.vertex index.castSucc = path.sourceIndex index := by
  induction path with
  | nil => exact Fin.elim0 index
  | cons head tail retained =>
      rcases index with ⟨index, bound⟩
      cases index with
      | zero => rfl
      | succ index => exact retained ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Each original step ends at its own next bounded vertex occurrence. -/
theorem vertex_targetIndex {start : α} {vertices : List α} (path : Path Step Included start vertices)
    (index : Fin vertices.length) : path.vertex index.succ = path.targetIndex index := by
  induction path with
  | nil => exact Fin.elim0 index
  | cons head tail retained =>
      rcases index with ⟨index, bound⟩
      cases index with
      | zero => exact tail.vertex_zero
      | succ index => exact retained ⟨index, Nat.lt_of_succ_lt_succ bound⟩

end Path

end Purelib.Data.List
