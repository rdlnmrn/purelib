module

public import Purelib.RootIsolation.Progressive.Power.Unit.Chain.Path
public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
public import Purelib.RootIsolation.Progressive.Power.Unit.Move.Path.Preparation
public import Purelib.Data.List.DependentProduct
public import Purelib.RootIsolation.Power.Unit.Chain.Vertices
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport
import Purelib.RootIsolation.Power.Unit.Move.Budget

/-!
# Retained endpoint preparations along the original unit-move chain

The original cons spine and its original ordered source product are consumed
together. Each edge reads the head source preparation and the next actual
preparation, with the supplied terminal value used only at the end. Stationary
joins are ordinary cons cells and retain their original three overlaps.
-/

public section

namespace Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain

open Purelib
open Purelib.Data
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Chamber.Frame (ChamberFrame)
open Purelib.RootIsolation.Progressive.Chamber.Path.Basic (ChamberPath)
open Purelib.RootIsolation.Progressive.Power.Unit.Move.Path
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)

/-- Actual saved vertex preparations at the original chain's source occurrences. -/
abbrev SourcePreparations {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish) :=
  List.DependentProduct chain.sourceVertices
    (fun index => UnitVertex.Prepared (chain.sourceVertices.get index) degree degreeTwo)

/-- Read the start preparation from the saved head, using the supplied terminal only for an empty chain. -/
@[expose] def startPreparation {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      SourcePreparations chain → UnitVertex.Prepared finish degree degreeTwo →
      UnitVertex.Prepared start degree degreeTwo
  | _, _, .nil _, _, terminal => terminal
  | _, _, .cons _ _, entries, _ => entries.1

/-- Read the first actual stored preparation of a nonempty original source word. -/
@[expose] def firstPreparation {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      0 < chain.sourceVertices.length → SourcePreparations chain → UnitVertex.Prepared start degree degreeTwo
  | _, _, .nil _, positive, _ => (Nat.not_lt_zero _ positive).elim
  | _, _, .cons _ _, _, entries => entries.1

/-- A nonempty chain reads its same first preparation independently of the supplied terminal. -/
theorem startPreparation_eq_first {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (positive : 0 < chain.sourceVertices.length) (entries : SourcePreparations chain)
    (terminal : UnitVertex.Prepared finish degree degreeTwo) :
    startPreparation chain entries terminal = firstPreparation chain positive entries := by
  cases chain with
  | nil => exact (Nat.not_lt_zero _ positive).elim
  | cons => rfl

/-- The retained actual edge stages at each original cons occurrence.

Only ordinary pairs and unit are added. Every edge retains its original
transported cache and exact endpoint preparations; the source product and
terminal preparation remain the parents of all dependent entries.
-/
@[expose] def EdgeEntries {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      SourcePreparations chain → UnitVertex.Prepared finish degree degreeTwo → Type 2
  | _, _, .nil _, _, _ => PUnit
  | _, _, .cons (source := source) (middle := middle) small remaining, entries, terminal =>
    Preparation.Prepared source.unit middle.unit degree degreeTwo small entries.1.frame
      (startPreparation remaining entries.2 terminal).canonical
      (startPreparation remaining entries.2 terminal).frame ×
      EdgeEntries remaining entries.2 terminal

namespace EdgeEntries

/-- Assemble the same retained edge paths in the original chain order.

Only the supplied cached edge paths are appended. This operation reads
no new vertex, frame, root or numerical edge preparation; it specifies
the whole path retained by the original prepared chain.
-/
@[expose] def path {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      EdgeEntries chain entries terminal →
        ChamberPath (startPreparation chain entries terminal).frame.val terminal.frame.val
  | _, _, .nil _, _, terminal, _ => .nil terminal.frame.val
  | _, _, .cons _ remaining, entries, terminal, edges =>
      edges.1.path.append (path remaining entries.2 terminal edges.2)

/-- Every saved edge fold carries the canonical action in the same original chain order.

The proof composes the pointwise invariants of the supplied retained
edges. No edge builder, root selector or numerical path is executed.
-/
theorem path_finalIndex {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal)
      (index : (startPreparation chain entries terminal).frame.val.Index),
      Fin.cast (congrArg ChamberFrame.degree terminal.frame.property)
        ((path chain entries terminal edges).finalIndex index) =
        chain.toPath.finalIndex
          (Fin.cast (congrArg ChamberFrame.degree (startPreparation chain entries terminal).frame.property) index)
  | _, _, .nil _, _, terminal, _, index => by apply Fin.ext; rfl
  | _, _, .cons _ remaining, entries, terminal, edges, index => by
    have first := edges.1.finalIndex index
    have later := path_finalIndex remaining entries.2 terminal edges.2 (edges.1.path.finalIndex index)
    have joined := edges.1.path.finalIndex_append (path remaining entries.2 terminal edges.2) index
    exact (congrArg (Fin.cast (congrArg ChamberFrame.degree terminal.frame.property)) joined).trans
      (later.trans (congrArg remaining.toPath.finalIndex first))

/-- Read the original cached path prefix ending at a bounded source occurrence.

Only the supplied edge paths before that occurrence are appended. The
endpoint preparation is the same original source-product lookup, and
stationary joins remain ordinary retained edges of this prefix.
-/
@[expose] def sourcePrefix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (position : Fin chain.sourceVertices.length) →
        ChamberPath (startPreparation chain entries terminal).frame.val
          (List.DependentProduct.get chain.sourceVertices entries position).frame.val
  | _, _, .nil _, _, _, _, position => Fin.elim0 position
  | _, _, .cons _ _, entries, _, _, ⟨0, _⟩ => .nil entries.1.frame.val
  | _, _, .cons _ remaining, entries, terminal, edges, ⟨position + 1, bound⟩ =>
      edges.1.path.append
        (sourcePrefix remaining entries.2 terminal edges.2 ⟨position, Nat.lt_of_succ_lt_succ bound⟩)

/-- The same retained bounded edge prefix has the original unit-chain prefix action.

The selected complete source preparation supplies the terminal frame.
Only scalar index equalities are composed, including all stationary
cons occurrences before the bounded source.
-/
theorem sourcePrefix_finalIndex {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (position : Fin chain.sourceVertices.length)
      (index : (startPreparation chain entries terminal).frame.val.Index),
      Fin.cast (congrArg ChamberFrame.degree
        (List.DependentProduct.get chain.sourceVertices entries position).frame.property)
        ((sourcePrefix chain entries terminal edges position).finalIndex index) =
        (chain.sourcePrefix position).toPath.finalIndex
          (Fin.cast (congrArg ChamberFrame.degree (startPreparation chain entries terminal).frame.property) index)
  | _, _, .nil _, _, _, _, position, _ => Fin.elim0 position
  | _, _, .cons _ _, _, _, _, ⟨0, _⟩, _ => by apply Fin.ext; rfl
  | _, _, .cons _ remaining, entries, terminal, edges, ⟨position + 1, bound⟩, index => by
    let selected : Fin remaining.sourceVertices.length := ⟨position, Nat.lt_of_succ_lt_succ bound⟩
    have first := edges.1.finalIndex index
    have later := sourcePrefix_finalIndex remaining entries.2 terminal edges.2 selected (edges.1.path.finalIndex index)
    have joined := edges.1.path.finalIndex_append (sourcePrefix remaining entries.2 terminal edges.2 selected) index
    exact (congrArg (Fin.cast (congrArg ChamberFrame.degree
      (List.DependentProduct.get remaining.sourceVertices entries.2 selected).frame.property)) joined).trans
        (later.trans (congrArg (remaining.sourcePrefix selected).toPath.finalIndex first))

/-- Read the original cached suffix starting at the same bounded source occurrence.

The complete edge and source-product tails are retained. No edge, root,
owner or matching is prepared while reading the suffix.
-/
@[expose] def suffix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (edges : EdgeEntries chain entries terminal) → (position : Fin chain.sourceVertices.length) →
        ChamberPath (List.DependentProduct.get chain.sourceVertices entries position).frame.val terminal.frame.val
  | _, _, .nil _, _, _, _, position => Fin.elim0 position
  | _, _, .cons small remaining, entries, terminal, edges, ⟨0, _⟩ =>
      path (.cons small remaining) entries terminal edges
  | _, _, .cons _ remaining, entries, terminal, edges, ⟨position + 1, bound⟩ =>
      suffix remaining entries.2 terminal edges.2 ⟨position, Nat.lt_of_succ_lt_succ bound⟩

/-- The retained bounded prefix and suffix are the same whole original cached edge path.

This structural identity preserves every original edge value and its
order. The displayed middle frame is its actual stored preparation,
rather than an independently prepared frame at an equal scalar point.
-/
theorem sourcePrefix_append_suffix {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (edges : EdgeEntries chain entries terminal) (position : Fin chain.sourceVertices.length),
      (sourcePrefix chain entries terminal edges position).append (suffix chain entries terminal edges position) =
        path chain entries terminal edges
  | _, _, .nil _, _, _, _, position => Fin.elim0 position
  | _, _, .cons _ _, _, _, _, ⟨0, _⟩ => rfl
  | _, _, .cons _ remaining, entries, terminal, edges, ⟨position + 1, bound⟩ => by
      let selected : Fin remaining.sourceVertices.length := ⟨position, Nat.lt_of_succ_lt_succ bound⟩
      exact (ChamberPath.append_assoc edges.1.path
        (sourcePrefix remaining entries.2 terminal edges.2 selected)
        (suffix remaining entries.2 terminal edges.2 selected)).trans
          (congrArg (fun rest => edges.1.path.append rest)
            (sourcePrefix_append_suffix remaining entries.2 terminal edges.2 selected))

end EdgeEntries

/-- The actual three-overlap phases at each retained original chain edge.

Each head is indexed by the exact saved edge value in the same original
cons cell. The tail keeps the same source-preparation and edge tails; the
empty chain has no phase values.
-/
@[expose] def EdgeEntries.Phases {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      EdgeEntries chain entries terminal → Type 2
  | _, _, .nil _, _, _, _ => PUnit
  | _, _, .cons _ remaining, entries, terminal, edges =>
      Preparation.Prepared.Phases edges.1 × EdgeEntries.Phases remaining entries.2 terminal edges.2

namespace EdgeEntries.Phases

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {source middle finish : UnitVertex}
  {small : UnitMoveSmall source.unit middle.unit degree degreeTwo}
  {remaining : UnitChain degree degreeTwo middle finish}
  {entries : SourcePreparations (UnitChain.cons small remaining)}
  {terminal : UnitVertex.Prepared finish degree degreeTwo}
  {edges : EdgeEntries (UnitChain.cons small remaining) entries terminal}

/-- Read the original head edge's actual retained overlap phases. -/
@[expose] def head (phases : Phases (UnitChain.cons small remaining) entries terminal edges) :
    Preparation.Prepared.Phases edges.1 := phases.1

/-- Read the phase values at the same original source and edge tails. -/
@[expose] def tail (phases : Phases (UnitChain.cons small remaining) entries terminal edges) :
    Phases remaining entries.2 terminal edges.2 := phases.2

end EdgeEntries.Phases

/-- Actual edge stages together with their once-assembled original-order chamber path. -/
@[expose] def Prepared {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo) :=
  (edges : EdgeEntries chain entries terminal) ×
    {value : ChamberPath (startPreparation chain entries terminal).frame.val terminal.frame.val //
      value = EdgeEntries.path chain entries terminal edges}

/-- Assemble every retained edge and its exact three overlap phases once.

The head phase values come from the same supplied source and target caches as
its returned edge. The structural tail retains its own original edge and
phase values; no edge is prepared again when its phases are read.
-/
def prepareWithPhases {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    {start finish : UnitVertex} → (chain : UnitChain degree degreeTwo start finish) →
      (entries : SourcePreparations chain) → (terminal : UnitVertex.Prepared finish degree degreeTwo) →
      (prepared : Prepared chain entries terminal) × EdgeEntries.Phases chain entries terminal prepared.1
  | _, _, .nil _, _, terminal => ⟨⟨PUnit.unit, .nil terminal.frame.val, rfl⟩, PUnit.unit⟩
  | _, _, .cons (source := source) (middle := middle) small remaining, entries, terminal =>
    let target := startPreparation remaining entries.2 terminal
    let head := Preparation.prepareWithPhases source.unit middle.unit degree degreeTwo small
      entries.1.frame target.canonical target.frame entries.1.sourceOwners target.sourceStates
    let tail := prepareWithPhases remaining entries.2 terminal
    let edge := head.1
    let rest := tail.1
    let prepared : Prepared (.cons small remaining) entries terminal :=
      ⟨⟨edge, rest.1⟩, edge.path.append rest.2.val,
        congrArg (fun remaining => edge.path.append remaining) rest.2.property⟩
    ⟨prepared, head.2, tail.2⟩

/-- Assemble every retained edge from its saved source owners and next saved target sources.

No factor or product is used. The tail is structurally the same original
source-product tail, and the final edge consumes the supplied terminal
preparation. Each edge still materializes its own original paid transport,
assignment and three overlaps exactly once, including stationary joins.
-/
def prepare {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo) :
    Prepared chain entries terminal :=
  (prepareWithPhases chain entries terminal).1

/-- The phase-producing operation retains the existing complete prepared chain. -/
theorem prepareWithPhases_prepared {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo) :
    (prepareWithPhases chain entries terminal).1 = prepare chain entries terminal := (rfl)

namespace EdgeEntries.Phases

/-- The retained edge and phase spine is the exact result of the original chain preparation.

This is an equality of the complete dependent pair. It preserves the
original source and terminal owners at every position, including stationary
moves, without retaining a second runtime spine.
-/
@[expose] def FromPreparation {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries chain entries terminal) (phases : Phases chain entries terminal edges) : Prop :=
  (⟨edges, phases⟩ : (edges : EdgeEntries chain entries terminal) × Phases chain entries terminal edges) =
    ⟨(prepareWithPhases chain entries terminal).1.1, (prepareWithPhases chain entries terminal).2⟩

/-- A prepared chain's retained edge and phase pair has its original producer identity. -/
theorem prepareWithPhases_fromPreparation {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
    (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo) :
    FromPreparation chain entries terminal (prepareWithPhases chain entries terminal).1.1
      (prepareWithPhases chain entries terminal).2 := (rfl)

/-- The first aligned edge and its phases are the exact original edge-producer pair. -/
theorem fromPreparation_head {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {source middle finish : UnitVertex} (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (UnitChain.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal)
    (phases : Phases (UnitChain.cons small remaining) entries terminal edges)
    (aligned : FromPreparation (UnitChain.cons small remaining) entries terminal edges phases) :
    (⟨edges.1, phases.1⟩ :
      (edge : Preparation.Prepared source.unit middle.unit degree degreeTwo small entries.1.frame
        (startPreparation remaining entries.2 terminal).canonical
        (startPreparation remaining entries.2 terminal).frame) × Preparation.Prepared.Phases edge) =
      Preparation.prepareWithPhases source.unit middle.unit degree degreeTwo small entries.1.frame
        (startPreparation remaining entries.2 terminal).canonical
        (startPreparation remaining entries.2 terminal).frame entries.1.sourceOwners
        (startPreparation remaining entries.2 terminal).sourceStates := by
  have selected := congrArg (fun value :
      (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal) ×
        Phases (UnitChain.cons small remaining) entries terminal edges =>
    (⟨value.1.1, value.2.1⟩ :
      (edge : Preparation.Prepared source.unit middle.unit degree degreeTwo small entries.1.frame
        (startPreparation remaining entries.2 terminal).canonical
        (startPreparation remaining entries.2 terminal).frame) × Preparation.Prepared.Phases edge)) aligned
  exact selected

/-- The aligned tail retains the exact original tail edge and phase values. -/
theorem fromPreparation_tail {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {source middle finish : UnitVertex} (small : UnitMoveSmall source.unit middle.unit degree degreeTwo)
    (remaining : UnitChain degree degreeTwo middle finish)
    (entries : SourcePreparations (UnitChain.cons small remaining))
    (terminal : UnitVertex.Prepared finish degree degreeTwo)
    (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal)
    (phases : Phases (UnitChain.cons small remaining) entries terminal edges)
    (aligned : FromPreparation (UnitChain.cons small remaining) entries terminal edges phases) :
    FromPreparation remaining entries.2 terminal edges.2 phases.2 := by
  have selected := congrArg (fun value :
      (edges : EdgeEntries (UnitChain.cons small remaining) entries terminal) ×
        Phases (UnitChain.cons small remaining) entries terminal edges =>
    (⟨value.1.2, value.2.2⟩ :
      (edges : EdgeEntries remaining entries.2 terminal) × Phases remaining entries.2 terminal edges)) aligned
  exact selected

end EdgeEntries.Phases

namespace Prepared

/-- Read the same saved edge entries without replaying their builders. -/
@[expose] def edges {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} {chain : UnitChain degree degreeTwo start finish}
    {entries : SourcePreparations chain} {terminal : UnitVertex.Prepared finish degree degreeTwo}
    (prepared : Prepared chain entries terminal) : EdgeEntries chain entries terminal := prepared.1

/-- Read the same assembled path without rerunning any edge or path producer. -/
@[expose] def path {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} {chain : UnitChain degree degreeTwo start finish}
    {entries : SourcePreparations chain} {terminal : UnitVertex.Prepared finish degree degreeTwo}
    (prepared : Prepared chain entries terminal) :
    ChamberPath (startPreparation chain entries terminal).frame.val terminal.frame.val := prepared.2.val

/-- The complete cached path is the original-order concatenation of these same retained edge paths. -/
theorem path_eq {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} {chain : UnitChain degree degreeTwo start finish}
    {entries : SourcePreparations chain} {terminal : UnitVertex.Prepared finish degree degreeTwo}
    (prepared : Prepared chain entries terminal) :
    prepared.path = EdgeEntries.path chain entries terminal prepared.edges := prepared.2.property

/-- The actual saved whole path carries the original canonical chain action.

The retained whole-path identity is consumed before the pointwise edge
fold law. The actual edge caches and their ordered concatenation remain
the supplied values.
-/
theorem finalIndex {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}
    {start finish : UnitVertex} {chain : UnitChain degree degreeTwo start finish}
    {entries : SourcePreparations chain} {terminal : UnitVertex.Prepared finish degree degreeTwo}
    (prepared : Prepared chain entries terminal)
    (index : (startPreparation chain entries terminal).frame.val.Index) :
    Fin.cast (congrArg ChamberFrame.degree terminal.frame.property) (prepared.path.finalIndex index) =
      chain.toPath.finalIndex
        (Fin.cast (congrArg ChamberFrame.degree (startPreparation chain entries terminal).frame.property) index) :=
  (congrArg (fun path : ChamberPath
      (startPreparation chain entries terminal).frame.val terminal.frame.val =>
    Fin.cast (congrArg ChamberFrame.degree terminal.frame.property) (path.finalIndex index)) prepared.path_eq).trans
      (EdgeEntries.path_finalIndex chain entries terminal prepared.edges index)

end Prepared

/-- The retained fold agrees pointwise with the original chain's owner transport.

Only scalar index equalities are composed. The edge agreement is valid for
stationary and ordinary cons cells alike; no equality between matching
functions, paths or independently materialized numerical caches is asserted.
-/
theorem prepare_finalIndex {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} :
    ∀ {start finish : UnitVertex} (chain : UnitChain degree degreeTwo start finish)
      (entries : SourcePreparations chain) (terminal : UnitVertex.Prepared finish degree degreeTwo)
      (index : (startPreparation chain entries terminal).frame.val.Index),
      Fin.cast (congrArg ChamberFrame.degree terminal.frame.property)
        ((prepare chain entries terminal).path.finalIndex index) =
        chain.toPath.finalIndex
          (Fin.cast (congrArg ChamberFrame.degree (startPreparation chain entries terminal).frame.property) index) := by
  intro start finish chain entries terminal index
  exact (prepare chain entries terminal).finalIndex index

end Purelib.RootIsolation.Power.Unit.Chain.Basic.UnitChain
