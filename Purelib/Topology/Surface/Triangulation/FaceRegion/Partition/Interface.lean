module

public import Purelib.Topology.Surface.Triangulation.FaceRegion.Partition
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Gluing
import Purelib.Topology.Surface.Triangulation.Boundary
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Topology.Surface.Triangulation.Link.Endpoints
import Purelib.Data.List.Membership
import Purelib.Data.List.Filter
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Pairwise
import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Tactic.QuotientFreeOmega

/-! # The original vertex links at a closed face partition's interface -/

namespace Purelib.Topology.Surface.Triangulation.FacePartition.Bank

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes

variable {vertices faces labels : Nat} {owner : Triangulation vertices faces} {gluing : Gluing owner}
  {checked : Incidence gluing} {assignment : Fin faces → Fin labels} {bank : Bank checked assignment}
  {label : Fin labels} {receipt : (bank.get label).2.OccurrenceGluing}
  {orders : VectorData (LinkOrder (bank.get label).2.triangulation) (bank.get label).1.vertexCount}

/-- A predicate invariant under original chain steps agrees between every two displayed members. -/
private theorem chain_agrees {Item : Type} {next : Item → Item → Prop} {holds : Item → Prop}
    {items : List Item} (chain : items.IsChain next)
    (stable : ∀ first ∈ items, ∀ last ∈ items, next first last → (holds first ↔ holds last)) :
    ∀ first ∈ items, ∀ last ∈ items, holds first ↔ holds last := by
  induction chain with
  | nil => intro _ impossible; nomatch impossible
  | singleton item =>
    intro first firstMember last lastMember
    have firstEq := Membership.mem_singleton.mp firstMember
    have lastEq := Membership.mem_singleton.mp lastMember
    rw [firstEq, lastEq]
  | @cons_cons first second tail following chain later =>
    have firstSecond := stable first (List.Mem.head _) second (List.Mem.tail _ (List.Mem.head _)) following
    have inner := later (fun x hx y hy => stable x (List.Mem.tail _ hx) y (List.Mem.tail _ hy))
    intro x hx y hy
    cases hx with
    | head =>
      cases hy with
      | head => exact Iff.rfl
      | tail _ hy => exact firstSecond.trans (inner second (List.Mem.head _) y hy)
    | tail _ hx =>
      cases hy with
      | head => exact (inner x hx second (List.Mem.head _)).trans firstSecond.symm
      | tail _ hy => exact inner x hx y hy

/-- This original pair has the given original vertex at one of its two endpoints. -/
@[expose] public def pairIncident (owner : Triangulation vertices faces) (vertex : Fin vertices)
    (pair : Fin owner.internalEdges.length) : Prop :=
  (Slot.interior pair false : Slot owner).edge.start = vertex ∨
    (Slot.interior pair false : Slot owner).edge.finish = vertex

/-- The pair endpoint test does not depend on which original orientation is read. -/
public theorem pairIncident_side (vertex : Fin vertices) (pair : Fin owner.internalEdges.length) (side : Bool) :
    pairIncident owner vertex pair ↔ (Slot.interior pair side : Slot owner).edge.start = vertex ∨
      (Slot.interior pair side : Slot owner).edge.finish = vertex := by
  cases side
  · exact Iff.rfl
  · exact ⟨fun matchEnd => matchEnd.elim Or.inr Or.inl, fun matchEnd => matchEnd.elim Or.inr Or.inl⟩

/-- A compact copy of an endpoint of an exposed original pair has an open link. -/
private theorem open_of_exposed (surface : Manifold receipt.gluing orders)
    (compact : Fin (bank.get label).1.vertexCount) {pair : Fin owner.internalEdges.length} {side : Bool}
    (exposed : pairLabel checked assignment pair side = label ∧
      pairLabel checked assignment pair (!side) ≠ label)
    (endpoint : pairIncident owner ((bank.get label).1.proposal.vertex compact) pair) :
    (orders compact).closed = false := by
  let patch := (bank.get label).2
  let positions := (bank.get label).1.proposal.vertex
  obtain ⟨index, boundary⟩ := (bank.exposed_pair_iff label pair side).mpr exposed
  have edge := patch.boundarySlot_edge index
  rw [boundary] at edge
  rcases (pairIncident_side _ pair side).mp endpoint with start | finish
  · have same : positions (surface.boundaryStart index).val = positions compact :=
      (congrArg positions (surface.boundaryStart_vertex index)).trans
        ((congrArg OrientedEdge.start edge).trans start)
    have located := (bank.get label).1.accepted.verticesUnique same
    exact located ▸ (surface.boundaryStart index).property
  · have same : positions (surface.boundaryFinish index).val = positions compact :=
      (congrArg positions (surface.boundaryFinish_vertex index)).trans
        ((congrArg OrientedEdge.finish edge).trans finish)
    have located := (bank.get label).1.accepted.verticesUnique same
    exact located ▸ (surface.boundaryFinish index).property

/-- If an accepted compact copy is closed, the corresponding original link cannot change its selected label. -/
private theorem label_agrees_of_closed (surface : Manifold receipt.gluing orders)
    (compact : Fin (bank.get label).1.vertexCount) (interior : (orders compact).closed = true)
    {first last : Corner owner} (incident : first.vertex = (bank.get label).1.proposal.vertex compact)
    (step : checked.successor first = some last) :
    (assignment first.face = label ↔ assignment last.face = label) := by
  let across := Incidence.Crossing.ofSuccessor checked step
  have firstLabel : pairLabel checked assignment across.cell across.reversed = assignment first.face :=
    congrArg (fun corner : Corner owner => assignment corner.face) across.source_eq
  have lastLabel : pairLabel checked assignment across.cell (!across.reversed) = assignment last.face :=
    (show pairLabel checked assignment across.cell (!across.reversed) =
        assignment ((checked.corner (.interior across.cell (!across.reversed))).next).face from rfl).trans
      (congrArg (fun corner : Corner owner => assignment corner.face) across.target_eq)
  have endpoint : pairIncident owner ((bank.get label).1.proposal.vertex compact) across.cell := by
    apply (pairIncident_side _ across.cell across.reversed).mpr
    apply Or.inl
    exact (congrArg OrientedEdge.start (checked.corner_edge (.interior across.cell across.reversed))).symm.trans
      ((congrArg Corner.vertex across.source_eq).trans incident)
  constructor
  · intro selected
    by_cases other : assignment last.face = label
    · exact other
    · have exposed : pairLabel checked assignment across.cell across.reversed = label ∧
          pairLabel checked assignment across.cell (!across.reversed) ≠ label :=
        ⟨firstLabel.trans selected, fun same => other (lastLabel.symm.trans same)⟩
      cases interior.symm.trans (open_of_exposed surface compact exposed endpoint)
  · intro selected
    by_cases other : assignment first.face = label
    · exact other
    · have exposed : pairLabel checked assignment across.cell (!across.reversed) = label ∧
          pairLabel checked assignment across.cell (!(!across.reversed)) ≠ label := by
        refine ⟨lastLabel.trans selected, ?_⟩
        rw [Bool.not_not]
        exact fun same => other (firstLabel.symm.trans same)
      cases interior.symm.trans (open_of_exposed surface compact exposed endpoint)

/-- An accepted compact copy of a source vertex is open exactly when another patch uses that source vertex.

A closed compact link excludes every incident exposed original edge.
Propagation along the whole source link then identifies the labels of all
its original corners. In the other direction the compact link's actual
outgoing slot identifies a differently labelled original incident corner.
-/
public theorem compact_link_open_iff_other {sourceOrders : VectorData (LinkOrder owner) vertices}
    (source : Manifold gluing sourceOrders) (closed : owner.boundary.length = 0)
    (surface : Manifold receipt.gluing orders) (compact : Fin (bank.get label).1.vertexCount) :
    let vertex := (bank.get label).1.proposal.vertex compact
    (orders compact).closed = false ↔ ∃ other ∈ bank.incidentLabels vertex, other ≠ label := by
  let patch := (bank.get label).2
  let positions := (bank.get label).1.proposal.vertex
  let vertex := positions compact
  change (orders compact).closed = false ↔ ∃ other ∈ bank.incidentLabels vertex, other ≠ label
  constructor
  · intro opened
    let index := surface.outgoingBoundary ⟨compact, opened⟩
    obtain ⟨pair, _, side, boundary⟩ := bank.boundary_is_crossing closed label index
    have read := patch.boundarySlot_edge index
    rw [boundary] at read
    have first : (Slot.interior pair side : Slot owner).edge.start = vertex :=
      (congrArg OrientedEdge.start read).symm.trans
        ((congrArg positions (surface.boundaryStart_vertex index)).symm.trans
          (congrArg (fun chosen : surface.BoundaryVertex => positions chosen.val)
            (surface.boundaryStart_outgoing ⟨compact, opened⟩)))
    let opposite := checked.corner (.interior pair (!side))
    have last : opposite.next.vertex = vertex := by
      change opposite.edge.finish = vertex
      rw [checked.corner_edge, Slot.opposite_edge]
      exact first
    let other := pairLabel checked assignment pair (!side)
    refine ⟨other, (bank.incidentLabels_iff_corner vertex other).mpr ⟨opposite.next, last, rfl⟩, ?_⟩
    exact ((bank.exposed_pair_iff label pair side).mp ⟨index, boundary⟩).2
  · rintro ⟨other, present, unequal⟩
    cases kind : (orders compact).closed with
    | false => rfl
    | true =>
      obtain ⟨selected, selectedAt, selectedLabel⟩ := (bank.incidentLabels_iff_corner vertex label).mp
        ((bank.mem_incidentLabels vertex label).mpr ⟨compact, rfl⟩)
      obtain ⟨opposite, oppositeAt, oppositeLabel⟩ := (bank.incidentLabels_iff_corner vertex other).mp present
      let link := source.links vertex
      have selectedMember : selected ∈ (sourceOrders vertex).corners := by
        have covered := link.covered selected.code
        rw [LinkOrder.Covered, Corner.ofCode_code] at covered
        exact covered selectedAt
      have oppositeMember : opposite ∈ (sourceOrders vertex).corners := by
        have covered := link.covered opposite.code
        rw [LinkOrder.Covered, Corner.ofCode_code] at covered
        exact covered oppositeAt
      have agrees := chain_agrees (holds := fun corner : Corner owner => assignment corner.face = label)
        link.chain (fun first member last _ step =>
          label_agrees_of_closed surface compact kind (link.member_vertex first member) step)
        selected selectedMember opposite oppositeMember
      exact (unequal (oppositeLabel.symm.trans (agrees.mp selectedLabel))).elim

/-- An original interface vertex belongs to at least two distinct compact patch labels. -/
public abbrev IsInterface (bank : Bank checked assignment) (vertex : Fin vertices) : Prop :=
  1 < (bank.incidentLabels vertex).length

/-- Read every original interface vertex once in original vertex index order. -/
public def interfaceVertices (bank : Bank checked assignment) : List (Fin vertices) :=
  (List.ofFn (fun vertex : Fin vertices => vertex)).filter (fun vertex => decide (bank.IsInterface vertex))

/-- The original retained interface vertex inventory tests precisely the number of incident labels. -/
public theorem mem_interfaceVertices (bank : Bank checked assignment) (vertex : Fin vertices) :
    vertex ∈ bank.interfaceVertices ↔ bank.IsInterface vertex :=
  ⟨fun member => of_decide_eq_true (Filter.mem_filter.mp member).2,
    fun multiple => Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨vertex, rfl⟩, decide_eq_true multiple⟩⟩

/-- The interface inventory includes each original shared vertex at most once. -/
public theorem interfaceVertices_unique (bank : Bank checked assignment) : bank.interfaceVertices.Nodup :=
  Nodup.filter _ (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))

/-- In the presence of one label, an interface is exactly the occurrence of another distinct label. -/
public theorem interface_iff_other (bank : Bank checked assignment) (vertex : Fin vertices)
    (label : Fin labels) (present : label ∈ bank.incidentLabels vertex) :
    bank.IsInterface vertex ↔ ∃ other ∈ bank.incidentLabels vertex, other ≠ label := by
  have unique := bank.incidentLabels_unique vertex
  unfold IsInterface
  cases names : bank.incidentLabels vertex with
  | nil => exact (List.not_mem_nil (names ▸ present)).elim
  | cons first tail =>
    rw [names] at present unique
    cases tail with
    | nil =>
      have firstLabel := Membership.mem_singleton.mp present
      constructor
      · intro impossible
        exact (Nat.lt_irrefl 1 impossible).elim
      · rintro ⟨other, found, different⟩
        exact (different ((Membership.mem_singleton.mp found).trans firstLabel.symm)).elim
    | cons second remaining =>
      constructor
      · intro _
        by_cases different : first = label
        · refine ⟨second, List.Mem.tail first (List.Mem.head _), ?_⟩
          intro same
          exact (List.pairwise_cons.mp unique).1 second (List.Mem.head _) (different.trans same.symm)
        · exact ⟨first, List.Mem.head _, different⟩
      · intro _
        exact Nat.succ_lt_succ (Nat.zero_lt_succ _)

/-- An accepted compact vertex lies on its own boundary precisely at an original interface vertex. -/
public theorem compact_link_open_iff_interface {sourceOrders : VectorData (LinkOrder owner) vertices}
    (source : Manifold gluing sourceOrders) (closed : owner.boundary.length = 0)
    (surface : Manifold receipt.gluing orders) (compact : Fin (bank.get label).1.vertexCount) :
    (orders compact).closed = false ↔ bank.IsInterface ((bank.get label).1.proposal.vertex compact) :=
  (compact_link_open_iff_other source closed surface compact).trans
    ((bank.interface_iff_other _ label ((bank.mem_incidentLabels _ label).mpr ⟨compact, rfl⟩))).symm

/-- Each actual compact boundary bank counts the original interface vertices named by that patch. -/
private theorem boundary_count_at_label {sourceOrders : VectorData (LinkOrder owner) vertices}
    (source : Manifold gluing sourceOrders) (closed : owner.boundary.length = 0)
    (surface : Manifold receipt.gluing orders) :
    ((bank.get label).2.triangulation.boundary.length : Int) =
      sumFin (fun vertex => if bank.Uses label vertex ∧ bank.IsInterface vertex then (1 : Int) else 0) := by
  let positions := (bank.get label).1.proposal.vertex
  let names := surface.boundaryVertices.map positions
  have unique : names.Nodup :=
    Nodup.nodup_map_of_injective (bank.get label).1.accepted.verticesUnique surface.boundaryVertices_unique
  have reads (vertex : Fin vertices) : vertex ∈ names ↔ bank.Uses label vertex ∧ bank.IsInterface vertex := by
    constructor
    · intro member
      obtain ⟨compact, around, same⟩ := Map.mem_map.mp member
      have opened := (surface.mem_boundaryVertices compact).mp around
      exact ⟨⟨compact, same⟩, same ▸ (compact_link_open_iff_interface source closed surface compact).mp opened⟩
    · rintro ⟨⟨compact, actual⟩, multiple⟩
      have opened := (compact_link_open_iff_interface source closed surface compact).mpr (actual.symm ▸ multiple)
      exact Map.mem_map.mpr ⟨compact, (surface.mem_boundaryVertices compact).mpr opened, actual⟩
  have counts := count_inventory names (fun vertex => bank.Uses label vertex ∧ bank.IsInterface vertex) unique reads
  have length : names.length = surface.boundaryVertices.length := Map.length_map positions surface.boundaryVertices
  rw [length] at counts
  exact (congrArg Int.ofNat surface.boundary_count).symm.trans counts

/-- The vertex duplication correction counts two interface edge ends less one copy per interface vertex.

Each actual compact manifold contributes one outgoing boundary edge per
open link. Exactly the original interface vertices have open compact
copies. The sum counts both original endpoints of every crossing pair.
-/
public theorem vertexCorrection_eq_interface (bank : Bank checked assignment)
    {sourceOrders : VectorData (LinkOrder owner) vertices} (source : Manifold gluing sourceOrders)
    (closed : owner.boundary.length = 0)
    (receipts : ∀ label, (bank.get label).2.OccurrenceGluing)
    {patchOrders : ∀ label, VectorData (LinkOrder (bank.get label).2.triangulation)
      (bank.get label).1.vertexCount}
    (surfaces : ∀ label, Manifold (receipts label).gluing (patchOrders label)) :
    bank.vertexCorrection =
      2 * ((crossingPairs checked assignment).length : Int) - (bank.interfaceVertices.length : Int) := by
  let openCopies (vertex : Fin vertices) :=
    if bank.IsInterface vertex then ((bank.incidentLabels vertex).length : Int) else 0
  let interface (vertex : Fin vertices) := if bank.IsInterface vertex then (1 : Int) else 0
  have column (vertex : Fin vertices) :
      sumFin (fun label => if bank.Uses label vertex ∧ bank.IsInterface vertex then (1 : Int) else 0) =
        openCopies vertex := by
    if multiple : bank.IsInterface vertex then
      rw [show openCopies vertex = (bank.incidentLabels vertex).length from ite_eq_left multiple]
      refine (sumFin_congr (fun label => ?_)).trans
        (count_inventory (bank.incidentLabels vertex) (fun label => bank.Uses label vertex)
          (bank.incidentLabels_unique vertex) (bank.mem_incidentLabels vertex)).symm
      if used : bank.Uses label vertex then
        rw [ite_eq_left ⟨used, multiple⟩, ite_eq_left used]
      else
        rw [ite_eq_right (fun both => used both.1), ite_eq_right used]
    else
      rw [show openCopies vertex = 0 from ite_eq_right multiple]
      exact (sumFin_congr (fun _ => ite_eq_right (fun found => multiple found.2))).trans sumFin_zero
  have copies : sumFin openCopies = 2 * ((crossingPairs checked assignment).length : Int) := by
    refine (sumFin_congr column).symm.trans ?_
    rw [sumFin_swap]
    exact (sumFin_congr (fun label => (boundary_count_at_label source closed (surfaces label)).symm)).trans
      (bank.boundary_count closed)
  have census : (bank.interfaceVertices.length : Int) = sumFin interface :=
    count_inventory _ bank.IsInterface bank.interfaceVertices_unique bank.mem_interfaceVertices
  have difference (vertex : Fin vertices) :
      ((bank.incidentLabels vertex).length : Int) - 1 = openCopies vertex - interface vertex := by
    if multiple : bank.IsInterface vertex then
      rw [show openCopies vertex = (bank.incidentLabels vertex).length from ite_eq_left multiple,
        show interface vertex = 1 from ite_eq_left multiple]
    else
      let actual := source.firstCorner vertex
      have named := (bank.incidentLabels_iff_corner vertex (assignment actual.val.face)).mpr
        ⟨actual.val, actual.property, rfl⟩
      have positive : 0 < (bank.incidentLabels vertex).length := by
        cases names : bank.incidentLabels vertex with
        | nil => exact (List.not_mem_nil (names ▸ named)).elim
        | cons => exact Nat.zero_lt_succ _
      rw [show openCopies vertex = 0 from ite_eq_right multiple,
        show interface vertex = 0 from ite_eq_right multiple]
      have atMost : (bank.incidentLabels vertex).length ≤ 1 := Nat.le_of_not_lt multiple
      omega0
  rw [bank.vertexCorrection_sum, sumFin_congr difference, sumFin_sub, copies, ← census]

/-- The endpoint test decides the actual two named vertices of one original pair. -/
public instance pairIncidentDecidable (vertex : Fin vertices) (pair : Fin owner.internalEdges.length) :
    Decidable (pairIncident owner vertex pair) := by
  unfold pairIncident
  infer_instance

/-- List the original crossing pairs incident to the given original vertex, in original pair order. -/
public def crossingAt (checked : Incidence gluing) (assignment : Fin faces → Fin labels) (vertex : Fin vertices) :
    List (Fin owner.internalEdges.length) :=
  (crossingPairs checked assignment).filter (fun pair => decide (pairIncident owner vertex pair))

/-- A listed pair is exactly an original crossing with this original vertex at one endpoint. -/
public theorem mem_crossingAt (vertex : Fin vertices) (pair : Fin owner.internalEdges.length) :
    pair ∈ crossingAt checked assignment vertex ↔
      pair ∈ crossingPairs checked assignment ∧ pairIncident owner vertex pair :=
  ⟨fun found => ⟨(Filter.mem_filter.mp found).1, of_decide_eq_true (Filter.mem_filter.mp found).2⟩,
    fun found => Filter.mem_filter.mpr ⟨found.1, decide_eq_true found.2⟩⟩

/-- Choose the forward orientation if it starts at the named original vertex, and reverse otherwise. -/
private def outwardSide (vertex : Fin vertices) (pair : Fin owner.internalEdges.length) : Bool :=
  decide ((Slot.interior pair false : Slot owner).edge.start ≠ vertex)

/-- The orientation from the named original endpoint starts there. -/
private theorem outwardSide_starts (vertex : Fin vertices) (pair : Fin owner.internalEdges.length)
    (incident : pairIncident owner vertex pair) :
    (Slot.interior pair (outwardSide vertex pair) : Slot owner).edge.start = vertex := by
  unfold outwardSide
  by_cases forward : (Slot.interior pair false : Slot owner).edge.start = vertex
  · rw [decide_eq_false (fun missing => missing forward)]
    exact forward
  · rw [decide_eq_true forward]
    exact incident.elim (fun impossible => (forward impossible).elim) (fun finish => finish)

/-- The original paired edge has distinct endpoints by its actual incident triangle. -/
private theorem pair_not_loop (checked : Incidence gluing) (pair : Fin owner.internalEdges.length) :
    (Slot.interior pair false : Slot owner).edge.start ≠ (Slot.interior pair false : Slot owner).edge.finish := by
  let corner := checked.corner (.interior pair false)
  have edge := checked.corner_edge (.interior pair false)
  intro same
  exact Corner.edge_nonloop checked.distinctFaces corner
    ((congrArg OrientedEdge.start edge).trans (same.trans (congrArg OrientedEdge.finish edge).symm))

/-- An actual starting orientation at this vertex is the unique orientation selected by the endpoint test. -/
private theorem outwardSide_eq (checked : Incidence gluing) (vertex : Fin vertices)
    (pair : Fin owner.internalEdges.length) (side : Bool)
    (start : (Slot.interior pair side : Slot owner).edge.start = vertex) : outwardSide vertex pair = side := by
  unfold outwardSide
  cases side
  · exact decide_eq_false (fun different => different start)
  · apply decide_eq_true
    intro forward
    exact pair_not_loop checked pair (forward.trans start.symm)

/-- Read the label of the actual original side directed away from the named original vertex. -/
private def outwardLabel (checked : Incidence gluing) (assignment : Fin faces → Fin labels) (vertex : Fin vertices)
    (pair : Fin owner.internalEdges.length) : Fin labels :=
  pairLabel checked assignment pair (outwardSide vertex pair)

/-- A crossing keeps its two distinct face labels in either orientation. -/
private theorem crossing_diff (pair : Fin owner.internalEdges.length) (side : Bool)
    (crossed : pair ∈ crossingPairs checked assignment) :
    pairLabel checked assignment pair side ≠ pairLabel checked assignment pair (!side) := by
  have separated := (mem_crossingPairs checked assignment pair).mp crossed
  cases side
  · exact separated
  · exact separated.symm

/-- A listed crossing's label uses the same original endpoint, and some other label uses that endpoint as well. -/
private theorem outwardLabel_interface (bank : Bank checked assignment) (vertex : Fin vertices)
    (pair : Fin owner.internalEdges.length) (found : pair ∈ crossingAt checked assignment vertex) :
    outwardLabel checked assignment vertex pair ∈ bank.incidentLabels vertex ∧ bank.IsInterface vertex := by
  let side := outwardSide vertex pair
  let corner := checked.corner (.interior pair side)
  let reverse := checked.corner (.interior pair (!side))
  let label := outwardLabel checked assignment vertex pair
  let other := pairLabel checked assignment pair (!side)
  have hit := (mem_crossingAt vertex pair).mp found
  have start := outwardSide_starts vertex pair hit.2
  have enters : corner.vertex = vertex :=
    (congrArg OrientedEdge.start (checked.corner_edge (.interior pair side))).trans start
  have opposite : reverse.next.vertex = vertex := by
    change reverse.edge.finish = vertex
    rw [checked.corner_edge, Slot.opposite_edge]
    exact start
  have original := (bank.incidentLabels_iff_corner vertex label).mpr ⟨corner, enters, rfl⟩
  refine ⟨original, (bank.interface_iff_other vertex label original).mpr ⟨other, ?_, ?_⟩⟩
  · exact (bank.incidentLabels_iff_corner vertex other).mpr ⟨reverse.next, opposite, rfl⟩
  · exact (crossing_diff pair side hit.1).symm

/-- The original outgoing compact boundary slot of a source vertex reads its exact crossing pair and orientation. -/
private theorem outwardBoundary_at (bank : Bank checked assignment) (vertex : Fin vertices)
    (pair : Fin owner.internalEdges.length) (found : pair ∈ crossingAt checked assignment vertex)
    (label : Fin labels) (same : outwardLabel checked assignment vertex pair = label) :
    ∃ index : Fin (bank.get label).2.triangulation.boundary.length,
      (bank.get label).2.boundarySlot index = .interior pair (outwardSide vertex pair) ∧
      (bank.get label).1.proposal.vertex
        ((bank.get label).2.triangulation.boundary[index.val]'index.isLt).start = vertex := by
  have hit := (mem_crossingAt vertex pair).mp found
  let side := outwardSide vertex pair
  have exposed : pairLabel checked assignment pair side = label ∧
      pairLabel checked assignment pair (!side) ≠ label :=
    ⟨same, fun equal => crossing_diff pair side hit.1 (same.trans equal.symm)⟩
  obtain ⟨index, original⟩ := (bank.exposed_pair_iff label pair side).mpr exposed
  have edge := (bank.get label).2.boundarySlot_edge index
  rw [original] at edge
  exact ⟨index, original, (congrArg OrientedEdge.start edge).trans (outwardSide_starts vertex pair hit.2)⟩

/-- Manifold boundary links make the actual crossing-to-label map injective at a fixed original vertex. -/
private theorem outwardLabel_unique (bank : Bank checked assignment) (vertex : Fin vertices)
    {receipts : ∀ label, (bank.get label).2.OccurrenceGluing}
    {patchOrders : ∀ label, VectorData (LinkOrder (bank.get label).2.triangulation)
      (bank.get label).1.vertexCount}
    (surfaces : ∀ label, Manifold (receipts label).gluing (patchOrders label))
    (first last : Fin owner.internalEdges.length) (firstHit : first ∈ crossingAt checked assignment vertex)
    (lastHit : last ∈ crossingAt checked assignment vertex)
    (same : outwardLabel checked assignment vertex first = outwardLabel checked assignment vertex last) :
    first = last := by
  let label := outwardLabel checked assignment vertex first
  let surface := surfaces label
  let positions := (bank.get label).1.proposal.vertex
  obtain ⟨start, firstSlot, firstVertex⟩ := outwardBoundary_at bank vertex first firstHit label rfl
  obtain ⟨finish, lastSlot, lastVertex⟩ := outwardBoundary_at bank vertex last lastHit label same.symm
  have start_eq : positions (surface.boundaryStart start).val = vertex :=
    (congrArg positions (surface.boundaryStart_vertex start)).trans firstVertex
  have finish_eq : positions (surface.boundaryStart finish).val = vertex :=
    (congrArg positions (surface.boundaryStart_vertex finish)).trans lastVertex
  have localVertex := (bank.get label).1.accepted.verticesUnique (start_eq.trans finish_eq.symm)
  have sameIndex : start = finish :=
    (surface.outgoing_boundaryStart start).symm.trans
      ((congrArg surface.outgoingBoundary (Subtype.ext localVertex)).trans
        (surface.outgoing_boundaryStart finish))
  exact (Slot.interior.inj (firstSlot.symm.trans
    ((congrArg (bank.get label).2.boundarySlot sameIndex).trans lastSlot))).1

/-- Every incident label of an original interface vertex has its unique original outgoing compact boundary side. -/
private theorem outwardLabel_complete (bank : Bank checked assignment)
    {receipt : (bank.get label).2.OccurrenceGluing}
    {orders : VectorData (LinkOrder (bank.get label).2.triangulation) (bank.get label).1.vertexCount}
    {sourceOrders : VectorData (LinkOrder owner) vertices} (source : Manifold gluing sourceOrders)
    (closed : owner.boundary.length = 0)
    (surface : Manifold receipt.gluing orders) (vertex : Fin vertices)
    (multiple : bank.IsInterface vertex) (present : label ∈ bank.incidentLabels vertex) :
    ∃ pair ∈ crossingAt checked assignment vertex, outwardLabel checked assignment vertex pair = label := by
  obtain ⟨compact, same⟩ := (bank.mem_incidentLabels vertex label).mp present
  have opened := (compact_link_open_iff_interface source closed surface compact).mpr (same.symm ▸ multiple)
  let boundary := surface.outgoingBoundary ⟨compact, opened⟩
  obtain ⟨pair, crossed, side, original⟩ := bank.boundary_is_crossing closed label boundary
  let positions := (bank.get label).1.proposal.vertex
  have start : positions ((bank.get label).2.triangulation.boundary[boundary.val]'boundary.isLt).start = vertex :=
    (congrArg positions (surface.boundaryStart_vertex boundary)).symm.trans
      ((congrArg (fun read : surface.BoundaryVertex => positions read.val)
        (surface.boundaryStart_outgoing ⟨compact, opened⟩)).trans same)
  have edge := (bank.get label).2.boundarySlot_edge boundary
  rw [original] at edge
  have starts := (congrArg OrientedEdge.start edge).symm.trans start
  have hit := (pairIncident_side vertex pair side).mpr (.inl starts)
  refine ⟨pair, (mem_crossingAt vertex pair).mpr ⟨crossed, hit⟩, ?_⟩
  unfold outwardLabel
  rw [outwardSide_eq checked vertex pair side starts]
  exact ((bank.exposed_pair_iff label pair side).mp ⟨boundary, original⟩).1

/-- The incident crossing pairs are in bijection with the distinct labels at each original interface vertex.

An accepted compact link over a shared vertex has one actual outgoing
boundary side. Each crossing has one orientation starting at that vertex,
so it is counted once there and retains its actual incident patch label.
-/
public theorem crossingAt_count (bank : Bank checked assignment)
    {sourceOrders : VectorData (LinkOrder owner) vertices} (source : Manifold gluing sourceOrders)
    (closed : owner.boundary.length = 0)
    (receipts : ∀ label, (bank.get label).2.OccurrenceGluing)
    {patchOrders : ∀ label, VectorData (LinkOrder (bank.get label).2.triangulation)
      (bank.get label).1.vertexCount}
    (surfaces : ∀ label, Manifold (receipts label).gluing (patchOrders label)) (vertex : Fin vertices) :
    (crossingAt checked assignment vertex).length =
      if bank.IsInterface vertex then (bank.incidentLabels vertex).length else 0 := by
  let pairs := crossingAt checked assignment vertex
  let label := outwardLabel checked assignment vertex
  if multiple : bank.IsInterface vertex then
    rw [ite_eq_left multiple]
    have pairUnique : pairs.Nodup :=
      Nodup.filter _ (crossingPairs_unique checked assignment)
    have labelUnique : (pairs.map label).Nodup := by
      apply Pairwise.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun {first last} firstHit lastHit different matching =>
        different (outwardLabel_unique bank vertex surfaces first last firstHit lastHit matching)) pairUnique
    have same := Permutation.of_nodup_mem_iff labelUnique (bank.incidentLabels_unique vertex) (by
      intro selected
      constructor
      · intro found
        obtain ⟨pair, hit, rfl⟩ := Map.mem_map.mp found
        exact (outwardLabel_interface bank vertex pair hit).1
      · intro found
        exact Map.mem_map.mpr (outwardLabel_complete bank source closed (surfaces selected) vertex multiple found))
    exact (Map.length_map label pairs).symm.trans (Permutation.length_eq same)
  else
    rw [ite_eq_right multiple]
    cases kept : pairs with
    | nil => exact congrArg List.length kept
    | cons first tail =>
      have hit : first ∈ pairs := kept.symm ▸ List.Mem.head tail
      exact (multiple (outwardLabel_interface bank vertex first hit).2).elim

/-- The closed original Euler count is the compact patch sum corrected by the actual interface graph.

The interface graph contributes one vertex for each original shared
vertex and one edge for each actual crossing pair.
-/
public theorem euler_fold_interface (bank : Bank checked assignment)
    {sourceOrders : VectorData (LinkOrder owner) vertices} (source : Manifold gluing sourceOrders)
    (closed : owner.boundary.length = 0)
    (receipts : ∀ label, (bank.get label).2.OccurrenceGluing)
    {patchOrders : ∀ label, VectorData (LinkOrder (bank.get label).2.triangulation)
      (bank.get label).1.vertexCount}
    (surfaces : ∀ label, Manifold (receipts label).gluing (patchOrders label)) :
    owner.eulerCharacteristic = sumFin (fun label => (bank.get label).2.triangulation.eulerCharacteristic) +
      (bank.interfaceVertices.length : Int) - ((crossingPairs checked assignment).length : Int) := by
  rw [bank.euler_fold closed, bank.vertexCorrection_eq_interface source closed receipts surfaces]
  omega0

end Purelib.Topology.Surface.Triangulation.FacePartition.Bank
