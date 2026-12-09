module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
public import Purelib.Data.Vector.Basic
import Purelib.Data.List.Deduplicate.Ordered

/-!
# Original ambient vertices of a partition's implicit sections

The submitted index bank assigns each original tetrahedron vertex its
ambient index. Exact position checks recover the original coordinates,
and the checked uniqueness of ambient positions gives shared edges the
same endpoint keys. Each original equation value is sampled once.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check divNat modNat divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.Data.List.Deduplicate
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

/-- Direct constructor-level strict order on integers (quotient-free and `propext`-free). -/
private def intLt : Int → Int → Bool
  | .negSucc m, .negSucc n => decide (n < m)
  | .negSucc _, .ofNat _ => true
  | .ofNat _, .negSucc _ => false
  | .ofNat m, .ofNat n => decide (m < n)

/-- `intLt` is irreflexive. -/
private theorem intLt_irrefl : ∀ value : Int, intLt value value = false
  | .negSucc m => decide_eq_false (Nat.lt_irrefl m)
  | .ofNat m => decide_eq_false (Nat.lt_irrefl m)

/-- `intLt` is transitive. -/
private theorem intLt_trans : ∀ (a b c : Int), intLt a b = true → intLt b c = true → intLt a c = true
  | .negSucc _, .negSucc _, .negSucc _, h1, h2 =>
      decide_eq_true (Nat.lt_trans (of_decide_eq_true h2) (of_decide_eq_true h1))
  | .negSucc _, .negSucc _, .ofNat _, _, _ => rfl
  | .negSucc _, .ofNat _, .ofNat _, _, _ => rfl
  | .ofNat _, .ofNat _, .ofNat _, h1, h2 =>
      decide_eq_true (Nat.lt_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
  | .negSucc _, .ofNat _, .negSucc _, _, h2 => by cases h2
  | .ofNat _, .negSucc _, _, h1, _ => by cases h1
  | .ofNat _, .ofNat _, .negSucc _, _, h2 => by cases h2

/-- Strict canonical-representation order on rationals (no cross-multiplication). -/
private def ratLt (first last : Rational) : Bool :=
  match intLt first.num last.num with
  | true => true
  | false =>
      if first.num = last.num then decide (first.den < last.den) else false

/-- `ratLt` is irreflexive. -/
private theorem ratLt_irrefl (value : Rational) : ratLt value value = false := by
  unfold ratLt
  rw [intLt_irrefl, ite_eq_left rfl]
  exact decide_eq_false (Nat.lt_irrefl value.den)

/-- `ratLt` is transitive. -/
private theorem ratLt_trans (first middle last : Rational)
    (h1 : ratLt first middle = true) (h2 : ratLt middle last = true) :
    ratLt first last = true := by
  unfold ratLt at h1 h2 ⊢
  cases h1n : intLt first.num middle.num with
  | true =>
      cases h2n : intLt middle.num last.num with
      | true => rw [intLt_trans _ _ _ h1n h2n]
      | false =>
          rw [h2n] at h2
          by_cases h2e : middle.num = last.num
          · rw [← h2e, h1n]
          · rw [ite_eq_right h2e] at h2; cases h2
  | false =>
      rw [h1n] at h1
      by_cases h1e : first.num = middle.num
      · rw [ite_eq_left h1e] at h1
        have h1d : first.den < middle.den := of_decide_eq_true h1
        cases h2n : intLt middle.num last.num with
        | true => rw [h1e, h2n]
        | false =>
            rw [h2n] at h2
            by_cases h2e : middle.num = last.num
            · rw [ite_eq_left h2e] at h2
              have h2d : middle.den < last.den := of_decide_eq_true h2
              have hfn : intLt first.num last.num = false := by rw [h1e, h2e, intLt_irrefl]
              rw [hfn, ite_eq_left (h1e.trans h2e)]
              exact decide_eq_true (Nat.lt_trans h1d h2d)
            · rw [ite_eq_right h2e] at h2; cases h2
      · rw [ite_eq_right h1e] at h1; cases h1

/-- Strict lexicographic order on 3D rational vectors. -/
private def vec3Lt (first last : Vector3 Rational) : Bool :=
  match ratLt first.t last.t with
  | true => true
  | false =>
      if first.t = last.t then
        match ratLt first.r last.r with
        | true => true
        | false =>
            if first.r = last.r then ratLt first.s last.s else false
      else false

/-- `vec3Lt` is irreflexive. -/
private theorem vec3Lt_irrefl (point : Vector3 Rational) : vec3Lt point point = false := by
  unfold vec3Lt
  rw [ratLt_irrefl, ite_eq_left rfl, ratLt_irrefl, ite_eq_left rfl, ratLt_irrefl]

/-- `vec3Lt` is transitive. -/
private theorem vec3Lt_trans (first middle last : Vector3 Rational)
    (h1 : vec3Lt first middle = true) (h2 : vec3Lt middle last = true) :
    vec3Lt first last = true := by
  unfold vec3Lt at h1 h2 ⊢
  cases h1t : ratLt first.t middle.t with
  | true =>
      cases h2t : ratLt middle.t last.t with
      | true => rw [ratLt_trans _ _ _ h1t h2t]
      | false =>
          rw [h2t] at h2
          by_cases h2te : middle.t = last.t
          · rw [← h2te, h1t]
          · rw [ite_eq_right h2te] at h2; cases h2
  | false =>
      rw [h1t] at h1
      by_cases h1te : first.t = middle.t
      · rw [ite_eq_left h1te] at h1
        cases h2t : ratLt middle.t last.t with
        | true => rw [h1te, h2t]
        | false =>
            rw [h2t] at h2
            by_cases h2te : middle.t = last.t
            · rw [ite_eq_left h2te] at h2
              have hft : ratLt first.t last.t = false := by rw [h1te, h2te, ratLt_irrefl]
              rw [hft, ite_eq_left (h1te.trans h2te)]
              cases h1r : ratLt first.r middle.r with
              | true =>
                  cases h2r : ratLt middle.r last.r with
                  | true => rw [ratLt_trans _ _ _ h1r h2r]
                  | false =>
                      rw [h2r] at h2
                      by_cases h2re : middle.r = last.r
                      · rw [← h2re, h1r]
                      · rw [ite_eq_right h2re] at h2; cases h2
              | false =>
                  rw [h1r] at h1
                  by_cases h1re : first.r = middle.r
                  · rw [ite_eq_left h1re] at h1
                    cases h2r : ratLt middle.r last.r with
                    | true => rw [h1re, h2r]
                    | false =>
                        rw [h2r] at h2
                        by_cases h2re : middle.r = last.r
                        · rw [ite_eq_left h2re] at h2
                          have hfr : ratLt first.r last.r = false := by rw [h1re, h2re, ratLt_irrefl]
                          rw [hfr, ite_eq_left (h1re.trans h2re)]
                          exact ratLt_trans _ _ _ h1 h2
                        · rw [ite_eq_right h2re] at h2; cases h2
                  · rw [ite_eq_right h1re] at h1; cases h1
            · rw [ite_eq_right h2te] at h2; cases h2
      · rw [ite_eq_right h1te] at h1; cases h1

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
  match Ordered.checkUniqueOrdered vec3Lt vec3Lt_irrefl vec3Lt_trans proposal.positions with
  | .duplicate first last distinct equal => .duplicate first last (fun unique => distinct (unique equal))
  | .unique unique =>
    let leafArr := partition.leaves.toArray
    have cornerEq (cell : Index partition) (index : Fin 4) :
        (leafArr[(divNat cell).val]'(divNat cell).isLt).tetrahedronVertices (modNat cell) index =
          vertices partition cell index := by
      have h := congrFun (vertices_mkDivMod partition (divNat cell) (modNat cell)) index
      rw [mkDivMod_divNat_modNat] at h
      exact h.symm
    match checkIndices fun pair : Fin ((partition.leaves.length * 6) * 4) =>
        let cell := divNat pair
        let index := modNat pair
        proposal.positions (proposal.corner cell index) =
          (leafArr[(divNat cell).val]'(divNat cell).isLt).tetrahedronVertices (modNat cell) index with
    | .invalid pair violated =>
      .unmatched (divNat pair) (modNat pair) (fun same =>
        violated (same.trans (cornerEq (divNat pair) (modNat pair)).symm))
    | .valid matched =>
      .certified ⟨proposal, unique, (fun cell index => by
        have same := matched (Fin.mkDivMod cell index)
        rw [divNat_mkDivMod, modNat_mkDivMod] at same
        exact same.trans (cornerEq cell index))⟩ rfl

end AmbientProposal

namespace AmbientVertices

variable {partition : box.Partition}

/-- Construct the checked ambient bank from the partition's actual corner occurrences.

Visit the original leaf, tetrahedron and local corner indices in that
order, deduplicating positions via canonical lexicographic sorting and
caching all local index lookups in arrays for constant-time readback.
-/
public def ofPartition (partition : box.Partition) : AmbientVertices partition := by
  let leafArr := partition.leaves.toArray
  let occurrence (index : Fin ((partition.leaves.length * 6) * 4)) : Vector3 Rational :=
    let cell := divNat index
    (leafArr[(divNat cell).val]'(divNat cell).isLt).tetrahedronVertices (modNat cell) (modNat index)
  let dedup := Ordered.deduplicateOrdered vec3Lt vec3Lt_irrefl vec3Lt_trans occurrence
  let proposal : AmbientProposal partition :=
    ⟨dedup.values.size,
      (fun index => dedup.values[index.val]'index.isLt),
      (fun cell index =>
        let packed := Fin.mkDivMod cell index
        dedup.indexOf[packed.val]'(dedup.indexOf_size.symm ▸ packed.isLt))⟩
  refine ⟨proposal, ?_, ?_⟩
  · intro first last same
    exact dedup.unique first last same
  · intro cell index
    let packed := Fin.mkDivMod cell index
    have hMatch : dedup.values[(dedup.indexOf[packed.val]'(dedup.indexOf_size.symm ▸ packed.isLt)).val]'_ =
        occurrence packed := dedup.matchesSource packed
    refine hMatch.trans ?_
    change (leafArr[(divNat (divNat packed)).val]'_).tetrahedronVertices (modNat (divNat packed)) (modNat packed) =
      vertices partition cell index
    rw [show packed = Fin.mkDivMod cell index from rfl, divNat_mkDivMod, modNat_mkDivMod]
    have h := congrFun (vertices_mkDivMod partition (divNat cell) (modNat cell)) index
    rw [mkDivMod_divNat_modNat] at h
    exact h.symm

/-- Each generated ambient index is used by at least one original tetrahedral corner. -/
public theorem ofPartition_corner_surjective (partition : box.Partition)
    (index : Fin (ofPartition partition).proposal.count) :
    ∃ cell slot, (ofPartition partition).proposal.corner cell slot = index := by
  let leafArr := partition.leaves.toArray
  let occurrence (packed : Fin ((partition.leaves.length * 6) * 4)) : Vector3 Rational :=
    let cell := divNat packed
    (leafArr[(divNat cell).val]'(divNat cell).isLt).tetrahedronVertices (modNat cell) (modNat packed)
  let dedup := Ordered.deduplicateOrdered vec3Lt vec3Lt_irrefl vec3Lt_trans occurrence
  obtain ⟨packed, source⟩ := dedup.origin index
  have occEq : occurrence packed = vertices partition (divNat packed) (modNat packed) := by
    have h := congrFun (vertices_mkDivMod partition (divNat (divNat packed)) (modNat (divNat packed))) (modNat packed)
    rw [mkDivMod_divNat_modNat] at h
    exact h.symm
  refine ⟨divNat packed, modNat packed, (ofPartition partition).unique _ _ ?_⟩
  exact ((ofPartition partition).vertex_eq (divNat packed) (modNat packed)).trans (occEq.symm.trans source.symm)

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
