module

public import Purelib.Topology.Surface.Triangulation.FaceRegion.Induced
public import Purelib.Topology.Surface.Triangulation.FaceRegion.Excision.Accounting
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Filter
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Triangulation.Euler.Cells
import Purelib.Tactic.QuotientFreeOmega

/-! # The finite Euler fold of an original face partition -/

namespace Purelib.Topology.Surface.Triangulation.FacePartition

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open RegionProposal (Named Selection)

variable {vertices faces labels : Nat} {owner : Triangulation vertices faces} {gluing : Gluing owner}
  {checked : Incidence gluing} {assignment : Fin faces → Fin labels}

/-- One actual induced patch and its same compact labels, for a single original face label. -/
public abbrev Patch (checked : Incidence gluing) (assignment : Fin faces → Fin labels) (label : Fin labels) :=
  (selected : Selection owner (fun face => assignment face = label)) × Selection.Induced selected checked

/-- Retain the actual induced patches at every original label. -/
public abbrev Bank (checked : Incidence gluing) (assignment : Fin faces → Fin labels) :=
  DependentVector (Patch checked assignment)

/-- Construct and materialize each induced original-label region once. -/
public def Bank.build (checked : Incidence gluing) (assignment : Fin faces → Fin labels) : Bank checked assignment :=
  DependentVector.ofFn fun label =>
    let selected := RegionProposal.select owner (fun face => assignment face = label)
    ⟨selected, selected.induce checked⟩

/-- The face label of one exact original orientation of a paired edge. -/
@[expose] public def pairLabel (checked : Incidence gluing) (assignment : Fin faces → Fin labels)
    (pair : Fin owner.internalEdges.length) (side : Bool) : Fin labels :=
  assignment (checked.corner (.interior pair side)).face

/-- Every original pair whose two exact incident faces have different labels. -/
public def crossingPairs (checked : Incidence gluing) (assignment : Fin faces → Fin labels) :
    List (Fin owner.internalEdges.length) :=
  (List.ofFn (fun pair : Fin owner.internalEdges.length => pair)).filter
    (fun pair => decide (pairLabel checked assignment pair false ≠ pairLabel checked assignment pair true))

/-- The original crossing bank lists each original pair at most once. -/
public theorem crossingPairs_unique (checked : Incidence gluing) (assignment : Fin faces → Fin labels) :
    (crossingPairs checked assignment).Nodup :=
  Filter.pairwise_filter _ (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))

/-- The crossing list filters the original pair enumeration in its original order. -/
public theorem crossingPairs_eq (checked : Incidence gluing) (assignment : Fin faces → Fin labels) :
    crossingPairs checked assignment = (List.ofFn (fun pair : Fin owner.internalEdges.length => pair)).filter
      (fun pair => decide (pairLabel checked assignment pair false ≠ pairLabel checked assignment pair true)) :=
  (rfl)

/-- Membership of the original crossing bank tests precisely the two actual face labels. -/
public theorem mem_crossingPairs (checked : Incidence gluing) (assignment : Fin faces → Fin labels)
    (pair : Fin owner.internalEdges.length) : pair ∈ crossingPairs checked assignment ↔
      pairLabel checked assignment pair false ≠ pairLabel checked assignment pair true := by
  constructor
  · intro hit
    exact of_decide_eq_true (Filter.mem_filter.mp hit).2
  · intro crossing
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨pair, rfl⟩, decide_eq_true crossing⟩

/-- Finite positive indicators count their exact original filtered entries. -/
private theorem filter_count_int {Item : Type} {count : Nat} (read : Fin count → Item) (keep : Item → Prop)
    [DecidablePred keep] : (((List.ofFn read).filter (fun entry => decide (keep entry))).length : Int) =
      sumFin (fun index => if keep (read index) then (1 : Int) else 0) := by
  induction count with
  | zero => rfl
  | succ count later =>
    rw [OfFn.Basic.ofFn_succ, sumFin_succ]
    have tail := later (fun index => read index.succ)
    if chosen : keep (read 0) then
      rw [Filter.filter_cons_of_pos (predicate := fun entry => decide (keep entry)) (decide_eq_true chosen),
        ite_eq_left chosen, List.length_cons]
      omega0
    else
      rw [Filter.filter_cons_of_neg (predicate := fun entry => decide (keep entry))
        (fun found => chosen (of_decide_eq_true found)), ite_eq_right chosen]
      omega0

/-- One unit at every original finite index counts that index domain. -/
private theorem sum_ones (count : Nat) : sumFin (fun _ : Fin count => (1 : Int)) = (count : Int) := by
  induction count with
  | zero => rfl
  | succ count later =>
    rw [sumFin_succ, later]
    omega0

/-- A duplicate-free original index list is counted by its exact retained selection predicate. -/
public theorem count_inventory {count : Nat} (inventory : List (Fin count)) (keep : Fin count → Prop)
    [DecidablePred keep] (unique : inventory.Nodup) (reads : ∀ index, index ∈ inventory ↔ keep index) :
    (inventory.length : Int) = sumFin (fun index => if keep index then (1 : Int) else 0) := by
  let complete := List.ofFn (fun index : Fin count => index)
  let chosen := complete.filter (fun index => decide (keep index))
  have kept (index : Fin count) : index ∈ chosen ↔ keep index :=
    ⟨fun hit => of_decide_eq_true (Filter.mem_filter.mp hit).2,
      fun yes => Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, decide_eq_true yes⟩⟩
  have distinct : chosen.Nodup := Filter.pairwise_filter _
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
  have length := Permutation.length_eq
    (Permutation.of_nodup_mem_iff unique distinct (fun index => (reads index).trans (kept index).symm))
  exact (congrArg Int.ofNat length).trans (filter_count_int (fun index : Fin count => index) keep)

/-- Injective names in a compact bank count the original slots certified by its exact readback. -/
private theorem count_names {count size : Nat} (names : Fin size → Fin count) (keep : Fin count → Prop)
    [DecidablePred keep] (injective : Function.Injective names)
    (reads : ∀ index, (∃ compact, names compact = index) ↔ keep index) :
    (size : Int) = sumFin (fun index => if keep index then (1 : Int) else 0) := by
  have counted := count_inventory (List.ofFn names) keep (OfFn.Nodup.nodup_ofFn_of_injective injective)
    (fun index => OfFn.Basic.mem_ofFn.trans (reads index))
  rw [OfFn.Basic.length_ofFn] at counted
  exact counted

/-- Distinctness of the actual paired slots implies distinctness of their original pair indices. -/
private theorem pair_names_unique (indices : List (Fin owner.internalEdges.length))
    (slots : (indices.flatMap (fun pair => ([.interior pair false, .interior pair true] : List (Slot owner)))).Nodup) :
    indices.Nodup := by
  induction indices with
  | nil => exact List.nodup_nil
  | cons pair rest later =>
    rw [Flatten.flatMap_cons] at slots
    have split := Permutation.nodup_append_parts slots
    apply List.pairwise_cons.mpr
    refine ⟨?_, later split.2.1⟩
    intro other member same
    cases same
    exact split.2.2 (.interior pair false) (List.Mem.head _)
      (.interior pair false) (Flatten.mem_flatMap.mpr ⟨pair, member, List.Mem.head _⟩) rfl

namespace Bank

variable (bank : Bank checked assignment)

/-- The compact patch uses the given original vertex at one of its retained labels. -/
public abbrev Uses (label : Fin labels) (vertex : Fin vertices) : Prop :=
  Named (bank.get label).1.proposal.vertex vertex

/-- Every original vertex has the executable list of actual patches that use it. -/
public def incidentLabels (vertex : Fin vertices) : List (Fin labels) :=
  (List.ofFn (fun label : Fin labels => label)).filter (fun label => decide (bank.Uses label vertex))

/-- An incident label is exactly one of the actual compact banks naming the same original vertex. -/
public theorem mem_incidentLabels (vertex : Fin vertices) (label : Fin labels) :
    label ∈ bank.incidentLabels vertex ↔ bank.Uses label vertex := by
  constructor
  · intro present
    exact of_decide_eq_true (Filter.mem_filter.mp present).2
  · intro used
    exact Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨label, rfl⟩, decide_eq_true used⟩

/-- Each actual original vertex contributes an incident label at most once. -/
public theorem incidentLabels_unique (vertex : Fin vertices) : (bank.incidentLabels vertex).Nodup :=
  Filter.pairwise_filter _ (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))

/-- The vertex census names exactly the label of an actual original face corner at that vertex. -/
public theorem incidentLabels_iff_corner (vertex : Fin vertices) (label : Fin labels) :
    label ∈ bank.incidentLabels vertex ↔
      ∃ corner : Corner owner, corner.vertex = vertex ∧ assignment corner.face = label := by
  let selected := (bank.get label).1
  apply (bank.mem_incidentLabels vertex label).trans
  constructor
  · rintro ⟨compact, actual⟩
    obtain ⟨face, slot, used⟩ := selected.accepted.used compact
    let corner : Corner owner := ⟨selected.proposal.face face, slot⟩
    have reads := selected.accepted.faceReadback face slot
    have named := (congrArg selected.proposal.vertex used).trans actual
    exact ⟨corner, reads.symm.trans named, selected.accepted.inside face⟩
  · rintro ⟨corner, position, selectedFace⟩
    obtain ⟨compact, original⟩ := selected.accepted.covers corner.face selectedFace
    let vertexAt := SewnPrimitiveFaces.corner (selected.proposal.triangles compact) corner.position
    have read := selected.accepted.faceReadback compact corner.position
    change selected.proposal.vertex vertexAt = _ at read
    rw [original] at read
    exact ⟨vertexAt, read.trans position⟩

/-- The vertex correction counts extra original vertex occurrences across all actual patches.

An unused original vertex contributes minus one. A vertex used by exactly one patch
contributes zero, and each additional label contributes one.
-/
public def vertexCorrection : Int := sumFin (fun vertex => ((bank.incidentLabels vertex).length : Int) - 1)

/-- Read the vertex correction as the sum of the original per-vertex patch census. -/
public theorem vertexCorrection_sum : bank.vertexCorrection =
    sumFin (fun vertex => ((bank.incidentLabels vertex).length : Int) - 1) := (rfl)

/-- The actual patch face counts sum to the original face count. -/
public theorem face_count : sumFin (fun label => ((bank.get label).1.faceCount : Int)) = (faces : Int) := by
  have row (label : Fin labels) : ((bank.get label).1.faceCount : Int) =
      sumFin (fun face => if assignment face = label then (1 : Int) else 0) := by
    let selected := (bank.get label).1
    exact count_names selected.proposal.face (fun face => assignment face = label) selected.accepted.facesUnique
      (fun face => ⟨fun ⟨compact, read⟩ => read ▸ selected.accepted.inside compact, selected.accepted.covers face⟩)
  have column (face : Fin faces) : sumFin (fun label => if assignment face = label then (1 : Int) else 0) = 1 :=
    (sumFin_congr (fun label => by
      by_cases same : assignment face = label
      · rw [ite_eq_left same, ite_eq_left same.symm]
      · rw [ite_eq_right same, ite_eq_right (Ne.symm same)])).trans
      (sumFin_ite_eq (assignment face) (fun _ => (1 : Int)))
  exact (sumFin_congr row).trans ((sumFin_swap _).trans ((sumFin_congr column).trans (sum_ones faces)))

/-- Total compact vertex counts equal the original per-vertex patch incidence count. -/
public theorem vertex_count : sumFin (fun label => ((bank.get label).1.vertexCount : Int)) =
    sumFin (fun vertex => ((bank.incidentLabels vertex).length : Int)) := by
  have row (label : Fin labels) : ((bank.get label).1.vertexCount : Int) =
      sumFin (fun vertex => if bank.Uses label vertex then (1 : Int) else 0) :=
    count_names (bank.get label).1.proposal.vertex (bank.Uses label) (bank.get label).1.accepted.verticesUnique
      (fun _ => Iff.rfl)
  have column (vertex : Fin vertices) : ((bank.incidentLabels vertex).length : Int) =
      sumFin (fun label => if bank.Uses label vertex then (1 : Int) else 0) :=
    filter_count_int (fun label : Fin labels => label) (fun label => bank.Uses label vertex)
  exact (sumFin_congr row).trans ((sumFin_swap _).trans (sumFin_congr (fun vertex => (column vertex).symm)))

/-- The original vertex count accounts for one copy of every bounded original vertex label. -/
public theorem vertex_correction_eq : bank.vertexCorrection =
    sumFin (fun label => ((bank.get label).1.vertexCount : Int)) - (vertices : Int) := by
  unfold vertexCorrection
  rw [sumFin_sub, sum_ones, ← bank.vertex_count]

/-- Every original internal pair is kept in one exact patch or counted once as crossing. -/
public theorem internal_count : sumFin (fun label => ((bank.get label).2.triangulation.internalEdges.length : Int)) +
    ((crossingPairs checked assignment).length : Int) = (owner.internalEdges.length : Int) := by
  let sameLabels := fun pair : Fin owner.internalEdges.length =>
    pairLabel checked assignment pair false = pairLabel checked assignment pair true
  have kept (label : Fin labels) : ((bank.get label).2.triangulation.internalEdges.length : Int) =
      sumFin (fun pair => if pairLabel checked assignment pair false = label ∧
        pairLabel checked assignment pair true = label then (1 : Int) else 0) := by
    rw [(bank.get label).2.internal_length]
    let member := fun face => assignment face = label
    exact count_inventory (checked.selectedPairs member) _
      (pair_names_unique _ (checked.selectedPairSlots_unique member)) (checked.mem_selectedPairs member)
  have once (pair : Fin owner.internalEdges.length) :
      sumFin (fun label => if pairLabel checked assignment pair false = label ∧
        pairLabel checked assignment pair true = label then (1 : Int) else 0) =
      if sameLabels pair then 1 else 0 := by
    if same : sameLabels pair then
      rw [ite_eq_left same]
      refine (sumFin_congr (fun label => ?_)).trans
        (sumFin_ite_eq (pairLabel checked assignment pair false) (fun _ => (1 : Int)))
      if assigned : label = pairLabel checked assignment pair false then
        rw [ite_eq_left assigned, ite_eq_left ⟨assigned.symm, same.symm.trans assigned.symm⟩]
      else
        rw [ite_eq_right assigned, ite_eq_right (fun both => assigned both.1.symm)]
    else
      rw [ite_eq_right same]
      exact (sumFin_congr (fun label => ite_eq_right (fun both => same (both.1.trans both.2.symm)))).trans sumFin_zero
  have crossed : ((crossingPairs checked assignment).length : Int) =
      sumFin (fun pair => if ¬ sameLabels pair then (1 : Int) else 0) :=
    filter_count_int (fun pair : Fin owner.internalEdges.length => pair) (fun pair => ¬ sameLabels pair)
  rw [sumFin_congr kept, sumFin_swap, sumFin_congr once, crossed, ← sumFin_add]
  exact (sumFin_congr (fun pair => by
    if same : sameLabels pair then rw [ite_eq_left same, ite_eq_right (fun no => no same)]; rfl
    else rw [ite_eq_right same, ite_eq_left same]; rfl)).trans (sum_ones owner.internalEdges.length)

/-- An actual boundary occurrence of this original oriented pair exists at exactly its exposed patch label. -/
public theorem exposed_pair_iff (label : Fin labels) (pair : Fin owner.internalEdges.length) (side : Bool) :
    (∃ index, (bank.get label).2.boundarySlot index = .interior pair side) ↔
      pairLabel checked assignment pair side = label ∧ pairLabel checked assignment pair (!side) ≠ label := by
  let patch := (bank.get label).2
  constructor
  · rintro ⟨index, read⟩
    have exposed : checked.Exposed (fun face => assignment face = label) (.interior pair side) :=
      read ▸ patch.boundarySlot_exposed index
    exact exposed
  · intro exposed
    exact patch.boundarySlot_complete (.interior pair side) exposed

/-- A crossing has both exact compact boundary orientations, in its two distinct original face labels. -/
public theorem crossing_pair_exposed (pair : Fin owner.internalEdges.length)
    (crossing : pair ∈ crossingPairs checked assignment) :
    (∃ index, (bank.get (pairLabel checked assignment pair false)).2.boundarySlot index = .interior pair false) ∧
    (∃ index, (bank.get (pairLabel checked assignment pair true)).2.boundarySlot index = .interior pair true) := by
  have separated := (mem_crossingPairs checked assignment pair).mp crossing
  exact ⟨(bank.exposed_pair_iff _ pair false).mpr ⟨rfl, separated.symm⟩,
    (bank.exposed_pair_iff _ pair true).mpr ⟨rfl, separated⟩⟩

/-- For a closed whole, every compact boundary occurrence comes from an actual original crossing pair. -/
public theorem boundary_is_crossing (closed : owner.boundary.length = 0) (label : Fin labels)
    (index : Fin (bank.get label).2.triangulation.boundary.length) :
    ∃ pair ∈ crossingPairs checked assignment, ∃ side, (bank.get label).2.boundarySlot index = .interior pair side := by
  let patch := (bank.get label).2
  match actual : patch.boundarySlot index with
  | .boundary first => exact (Nat.not_lt_zero first.val (closed ▸ first.isLt)).elim
  | .interior pair side =>
    have exposed := (bank.exposed_pair_iff label pair side).mp ⟨index, actual⟩
    refine ⟨pair, (mem_crossingPairs checked assignment pair).mpr ?_, side, rfl⟩
    intro same
    cases side
    · exact exposed.2 (same.symm.trans exposed.1)
    · exact exposed.2 (same.trans exposed.1)

/-- The sum of the actual compact boundary counts is twice the original crossing pair count. -/
public theorem boundary_count (closed : owner.boundary.length = 0) :
    sumFin (fun label => ((bank.get label).2.triangulation.boundary.length : Int)) =
      2 * ((crossingPairs checked assignment).length : Int) := by
  have row (label : Fin labels) :
      3 * ((bank.get label).1.faceCount : Int) = ((bank.get label).2.triangulation.boundary.length : Int) +
        2 * ((bank.get label).2.triangulation.internalEdges.length : Int) := by
    have counted := (bank.get label).2.triangulation.cell_count
    omega0
  have total := sumFin_congr row
  rw [sumFin_mul_left, sumFin_add, sumFin_mul_left, bank.face_count] at total
  have whole := owner.cell_count
  rw [closed, Nat.zero_add] at whole
  have internals := bank.internal_count
  omega0

/-- The actual compact patches recover the closed original Euler characteristic with its interface correction.

The Euler sum uses each induced patch's actual Stokes owner. A crossing pair contributes one edge
correction, and every original vertex contributes its number of incident patch labels minus one.
-/
public theorem euler_fold (closed : owner.boundary.length = 0) :
    owner.eulerCharacteristic = sumFin (fun label => (bank.get label).2.triangulation.eulerCharacteristic) +
      ((crossingPairs checked assignment).length : Int) - bank.vertexCorrection := by
  have row (label : Fin labels) : (bank.get label).2.triangulation.eulerCharacteristic =
      ((bank.get label).1.vertexCount : Int) - ((bank.get label).2.triangulation.boundary.length : Int) -
        ((bank.get label).2.triangulation.internalEdges.length : Int) + ((bank.get label).1.faceCount : Int) := by
    unfold Triangulation.eulerCharacteristic
    omega0
  rw [sumFin_congr row, sumFin_add, sumFin_sub, sumFin_sub, bank.face_count, bank.boundary_count closed,
    bank.vertex_correction_eq]
  have internals := bank.internal_count
  unfold Triangulation.eulerCharacteristic
  rw [closed, Nat.zero_add]
  omega0

end Bank
end Purelib.Topology.Surface.Triangulation.FacePartition
