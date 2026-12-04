module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
public import Purelib.Data.Vector.Basic
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic

/-!
# Original ambient vertices of a partition's implicit sections

The submitted index bank assigns each original tetrahedron vertex its
ambient index. Exact position checks recover the original coordinates,
and the checked uniqueness of ambient positions gives shared edges the
same endpoint keys. Each original equation value is sampled once.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index vertices vertices_mkDivMod)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (VertexReadings)

variable {box : Box}

set_option genInjectivity false in
/-- Finite ambient positions and the proposed global index of every original tetrahedron corner. -/
public structure AmbientProposal (partition : box.Partition) where
  /-- The number of submitted ambient positions. -/
  count : Nat
  /-- The original spatial position of each submitted ambient index. -/
  positions : Fin count → Vector3 Rational
  /-- Index each original local corner in the submitted ambient bank. -/
  corner : Index partition → Fin 4 → Fin count

namespace AmbientProposal

variable {partition : box.Partition}

/-- Equal physical positions must use the same ambient index. -/
@[expose] public def Unique (proposal : AmbientProposal partition) (first last : Fin proposal.count) : Prop :=
  proposal.positions first = proposal.positions last → first = last

/-- Compare the exact submitted positions and ambient indices. -/
public instance (proposal : AmbientProposal partition) (first last : Fin proposal.count) :
    Decidable (proposal.Unique first last) := by
  unfold Unique
  infer_instance

/-- Each submitted corner must read the exact original tetrahedron vertex. -/
@[expose] public def Matches (proposal : AmbientProposal partition)
    (cell : Index partition) (index : Fin 4) : Prop :=
  proposal.positions (proposal.corner cell index) = vertices partition cell index

/-- Compare the two original spatial readbacks of this local corner. -/
public instance (proposal : AmbientProposal partition) (cell : Index partition) (index : Fin 4) :
    Decidable (proposal.Matches cell index) := by
  unfold Matches
  infer_instance

end AmbientProposal

set_option genInjectivity false in
/-- The checked ambient index bank of the original partition. -/
public structure AmbientVertices (partition : box.Partition) where
  /-- The submitted original ambient data. -/
  proposal : AmbientProposal partition
  /-- Original ambient indices separate distinct positions. -/
  unique : ∀ first last, proposal.Unique first last
  /-- The ambient bank reads every original tetrahedral corner exactly. -/
  vertex_eq : ∀ cell index, proposal.Matches cell index

namespace AmbientProposal

variable {partition : box.Partition}

set_option genInjectivity false in
/-- The checked ambient bank or an exact failure at original indices. -/
public inductive Outcome (proposal : AmbientProposal partition) where
  /-- The original submitted bank was certified. -/
  | certified (ambient : AmbientVertices partition) (original : ambient.proposal = proposal)
  /-- Two different submitted indices have the same physical position. -/
  | duplicate (first last : Fin proposal.count) (violated : ¬ proposal.Unique first last)
  /-- The submitted ambient index for an original corner gives a different physical position. -/
  | unmatched (cell : Index partition) (index : Fin 4) (violated : ¬ proposal.Matches cell index)

/-- Scan the remaining original indices while retaining the checked prefix.

Read the next index directly from its natural offset. The fixed predicate
continues to refer to the original bank throughout the scan.
-/
private def checkRemaining {count : Nat} (predicate : Fin count → Prop) [DecidablePred predicate] :
    (remaining offset : Nat) → offset + remaining = count →
    (∀ index : Fin count, index.val < offset → predicate index) → Check predicate
  | 0, offset, ends, checked => .valid fun index =>
    checked index (show index.val < offset from (Nat.add_zero offset).trans ends ▸ index.isLt)
  | remaining + 1, offset, ends, checked =>
    have inside : offset < count := by
      rw [← ends, Nat.add_succ]
      exact Nat.lt_succ_of_le (Nat.le_add_right offset remaining)
    let index : Fin count := ⟨offset, inside⟩
    if accepted : predicate index then
      checkRemaining predicate remaining (offset + 1) (by rw [Nat.succ_add, ← Nat.add_succ]; exact ends)
        fun other before =>
          match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ before) with
          | .inl earlier => checked other earlier
          | .inr same => (Fin.ext same : other = index).symm ▸ accepted
    else .invalid index accepted

/-- Check the original indices in order, stopping at the first failed predicate. -/
private def checkIndices {count : Nat} (predicate : Fin count → Prop) [DecidablePred predicate] :
    Check predicate :=
  checkRemaining predicate count 0 (Nat.zero_add _) fun index impossible =>
    False.elim (Nat.not_lt_zero index.val impossible)

/-- Verify every ambient pair and each original local corner. -/
public def verify (proposal : AmbientProposal partition) : Outcome proposal :=
  match checkIndices fun pair : Fin (proposal.count * proposal.count) =>
      proposal.Unique (divNat pair) (modNat pair) with
  | .invalid pair violated => .duplicate (divNat pair) (modNat pair) violated
  | .valid unique =>
    match checkIndices fun pair : Fin ((partition.leaves.length * 6) * 4) =>
        proposal.Matches (divNat pair) (modNat pair) with
    | .invalid pair violated => .unmatched (divNat pair) (modNat pair) violated
    | .valid matched =>
      .certified ⟨proposal, (fun first last => by
        have same := unique (Fin.mkDivMod first last)
        rw [divNat_mkDivMod, modNat_mkDivMod] at same
        exact same), (fun cell index => by
        have same := matched (Fin.mkDivMod cell index)
        rw [divNat_mkDivMod, modNat_mkDivMod] at same
        exact same)⟩ rfl

end AmbientProposal

namespace AmbientVertices

variable {partition : box.Partition}

/-- Construct the checked ambient bank from the partition's actual corner occurrences.

Visit the original leaf, tetrahedron and local corner indices in that
order. The first occurrence of each position supplies the ambient index.
Cache all local index lookups in the same packed source occurrence order.
-/
public def ofPartition (partition : box.Partition) : AmbientVertices partition := by
  let occurrence (index : Fin ((partition.leaves.length * 6) * 4)) :=
    vertices partition (divNat index) (modNat index)
  let original := List.ofFn occurrence
  let word := Deduplicate.firstOccurrences original
  have present (index : Fin ((partition.leaves.length * 6) * 4)) : occurrence index ∈ word :=
    (Deduplicate.mem_firstOccurrences _ original).mpr (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  let locate (index : Fin ((partition.leaves.length * 6) * 4)) : Fin word.length :=
    Membership.indexOf (occurrence index) word (present index)
  let table := VectorData.Basic.vectorOfFn locate
  let proposal : AmbientProposal partition :=
    ⟨word.length, (fun index => word[index.val]'index.isLt),
      (fun cell index => table.get (Fin.mkDivMod cell index))⟩
  refine ⟨proposal, ?_, ?_⟩
  · intro first last same
    apply Fin.ext
    exact Nodup.getElem_index_injective (Deduplicate.firstOccurrences_nodup original) first.isLt last.isLt same
  · intro cell index
    let packed := Fin.mkDivMod cell index
    change word[(table.get packed).val]'(table.get packed).isLt = vertices partition cell index
    rw [show table.get packed = locate packed from VectorData.Basic.vectorOfFn_apply locate packed]
    refine (Membership.indexOf_getElem (occurrence packed) word (present packed)).trans ?_
    change vertices partition (divNat packed) (modNat packed) = vertices partition cell index
    rw [show packed = Fin.mkDivMod cell index from rfl, divNat_mkDivMod, modNat_mkDivMod]

/-- Each generated ambient index is used by at least one original tetrahedral corner. -/
public theorem ofPartition_corner_surjective (partition : box.Partition)
    (index : Fin (ofPartition partition).proposal.count) :
    ∃ cell slot, (ofPartition partition).proposal.corner cell slot = index := by
  let ambient := ofPartition partition
  let occurrence (packed : Fin ((partition.leaves.length * 6) * 4)) :=
    vertices partition (divNat packed) (modNat packed)
  let original := List.ofFn occurrence
  let word := Deduplicate.firstOccurrences original
  have present : ambient.proposal.positions index ∈ word := by
    exact List.getElem_mem index.isLt
  have inOriginal := (Deduplicate.mem_firstOccurrences _ original).mp present
  obtain ⟨packed, source⟩ := OfFn.Basic.mem_ofFn.mp inOriginal
  refine ⟨divNat packed, modNat packed, ambient.unique _ _ ?_⟩
  exact (ambient.vertex_eq (divNat packed) (modNat packed)).trans source

/-- Verifying the original proposal of a checked ambient bank recovers that same bank. -/
public theorem verify_eq (ambient : AmbientVertices partition) :
    ambient.proposal.verify = .certified ambient rfl := by
  cases computed : ambient.proposal.verify with
  | certified checked original =>
    cases ambient
    cases checked
    cases original
    rfl
  | duplicate first last violation =>
    exact False.elim (violation (ambient.unique first last))
  | unmatched cell index violation =>
    exact False.elim (violation (ambient.vertex_eq cell index))

/-- Equal original tetrahedral vertices read the same checked ambient index. -/
public theorem corner_eq_of_position_eq (ambient : AmbientVertices partition)
    (first last : Index partition) (i j : Fin 4)
    (same : vertices partition first i = vertices partition last j) :
    ambient.proposal.corner first i = ambient.proposal.corner last j :=
  ambient.unique _ _ ((ambient.vertex_eq first i).trans (same.trans (ambient.vertex_eq last j).symm))

set_option genInjectivity false in
/-- The exact original equation values on a checked ambient bank. -/
public structure Samples (ambient : AmbientVertices partition) (equation : Sparse Rational 3) where
  /-- The value at each original ambient index in its retained order. -/
  values : VectorData Rational ambient.proposal.count
  /-- Each value reads back to the original equation at that same physical position. -/
  value_eq : ∀ index, values.get index = spatialEval equation (ambient.proposal.positions index)

/-- Evaluate the original sparse equation once at each retained ambient position. -/
public def sample (ambient : AmbientVertices partition) (equation : Sparse Rational 3) : Samples ambient equation :=
  let evaluate := fun index => spatialEval equation (ambient.proposal.positions index)
  ⟨VectorData.Basic.vectorOfFn evaluate, VectorData.Basic.vectorOfFn_apply evaluate⟩

namespace Samples

variable {ambient : AmbientVertices partition} {equation : Sparse Rational 3}

/-- Read an original tetrahedron's local values from its checked ambient indices. -/
public def readings (samples : Samples ambient equation)
    (leaf : Fin partition.leaves.length) (index : Fin 6) :
    VertexReadings equation (partition.leaves.get leaf) index :=
  let cell := Fin.mkDivMod leaf index
  VertexReadings.ofValues (fun vertex => samples.values.get (ambient.proposal.corner cell vertex)) fun vertex => by
    rw [samples.value_eq]
    have same := ambient.vertex_eq cell vertex
    change ambient.proposal.positions (ambient.proposal.corner cell vertex) = vertices partition cell vertex at same
    rw [same]
    change spatialEval equation (vertices partition (Fin.mkDivMod leaf index) vertex) = _
    rw [vertices_mkDivMod]

/-- Reading a local sampled vertex uses its original ambient table entry. -/
public theorem readings_value (samples : Samples ambient equation)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (vertex : Fin 4) :
    (samples.readings leaf index).value vertex =
      samples.values.get (ambient.proposal.corner (Fin.mkDivMod leaf index) vertex) := by
  unfold readings
  exact VertexReadings.ofValues_value _ _ vertex

/-- Inspect the original partition's sections using the same sampled ambient values. -/
public def inspectSections (samples : Samples ambient equation)
    (fallback : Option (FaceValueRange.Fallback equation) := none) : SectionVolume equation partition :=
  SectionVolume.inspectWith equation partition samples.readings fallback

/-- The cached section inspection uses the exact original ambient readings throughout its partition. -/
public theorem inspectSections_eq (samples : Samples ambient equation)
    (fallback : Option (FaceValueRange.Fallback equation)) :
    samples.inspectSections fallback = SectionVolume.inspectWith equation partition samples.readings fallback :=
  (rfl)

/-- Reading an ordinary section inspection recovers the exact cached ambient vertex values. -/
public theorem inspectSections_readings (samples : Samples ambient equation)
    (fallback : Option (FaceValueRange.Fallback equation))
    (leaf : Fin partition.leaves.length) (index : Fin 6) :
    (((samples.inspectSections fallback).get leaf).get index).readings = samples.readings leaf index := by
  rw [samples.inspectSections_eq, SectionVolume.inspectWith_get equation partition samples.readings leaf index fallback]
  exact TetrahedronInspection.inspectReadings_readings (samples.readings leaf index) fallback

/-- Resolved sections using the retained ambient observations have nonzero local vertex values. -/
public theorem readings_nonzero (samples : Samples ambient equation)
    (volume : SectionVolume equation partition)
    (original : ∀ leaf index, ((volume.get leaf).get index).readings = samples.readings leaf index)
    (ready : ∀ leaf, volume.LeafResolved leaf)
    (leaf : Fin partition.leaves.length) (index : Fin 6) (vertex : Fin 4) :
    (samples.readings leaf index).value vertex ≠ 0 := by
  rw [← original leaf index]
  exact ((volume.get leaf).get index).nonzero (ready leaf index) vertex

end Samples

end AmbientVertices

end Purelib.Geometry.Surfaces.Implicit
