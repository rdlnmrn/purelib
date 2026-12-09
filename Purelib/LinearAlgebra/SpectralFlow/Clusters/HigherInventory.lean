module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.IndexedInventory
public import Purelib.Data.List.Bijection
public import Purelib.RootIsolation.Exact.Divisibility
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.FilterMap
meta import Purelib.Elab.ConstructiveInjectivity

/-! Retained classifications and inside assignments for one higher spectral factor. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic
open Purelib.RootIsolation
open Purelib.RootIsolation.Exact.Ownership
open Purelib.Polynomial.Dense.Gaussian.Squarefree.Decomposition

section Higher

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable (spectrum : BoxSpectrum piece t)
variable (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
variable (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
variable (pairwise : factors.Pairwise fun left right =>
  Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
variable (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
variable (factor : Fin factors.length)
variable (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
variable (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
variable (branch : (factors.get factor).result = .higher boxes degree)
variable {target : Box} {count : Nat}
variable (localOutput : Exact.Basic.Output (factors.get factor).entry.part.polynomial target count)
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (entries : List (IndexedRectangleAttempt spectrum localOutput.support budget))

/-- The original result index of this factor's displayed degree index. -/
abbrev higherResultIndex (index : Fin (factors.get factor).entry.part.polynomial.natDegree) :
    ResultIndex spectrum.result := observed.symm ▸ (⟨factor, index⟩ : RootIndex factors)

/-- The original stored inventory occurrence for one factor/root index. -/
abbrev HigherOccurrence (index : Fin (factors.get factor).entry.part.polynomial.natDegree) :=
  List.Search.Occurrence (fun entry => entry.1 = higherResultIndex spectrum preprocessing factors nonempty
    pairwise observed factor index) entries

/-- The retained numerical state bank of this same boxed factor. -/
abbrev higherStateCache :=
  spectrum.factorStates preprocessing factors nonempty pairwise observed factor

/-- An inside stage of the original result-indexed owner. -/
abbrev HigherInsideStage (index : Fin (factors.get factor).entry.part.polynomial.natDegree) :=
  {stage : Nat // (spectrum.ownerBoxes
    (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index) stage).StrictInterior
      localOutput.support}

/-- The original exact rectangle state is the same retained factor-owner box. -/
theorem higherOwnerBox_eq (index : Fin (factors.get factor).entry.part.polynomial.natDegree) (stage : Nat) :
    spectrum.ownerBoxes (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index)
        stage =
      (higherStateCache spectrum preprocessing factors nonempty pairwise observed factor).ownerBox
        (.higher boxes degree branch index) stage := by
  rw [spectrum.ownerBoxes_factor preprocessing factors nonempty pairwise observed]
  change (higherStateCache spectrum preprocessing factors nonempty pairwise observed factor).ownerBox
    (FactorRoot.ofFin (factors.get factor) (.higher boxes degree branch index : FactorRoot (factors.get factor)).toFin)
    stage = _
  rw [FactorRoot.ofFin_toFin]

/-- Translate an inside stage to the same retained higher-factor root. -/
theorem higherInsideStage_factor (index : Fin (factors.get factor).entry.part.polynomial.natDegree)
    (stage : HigherInsideStage spectrum preprocessing factors nonempty pairwise observed factor localOutput index) :
    ((higherStateCache spectrum preprocessing factors nonempty pairwise observed factor).ownerBox
      (.higher boxes degree branch index) stage.val).StrictInterior localOutput.support := by
  rw [← higherOwnerBox_eq spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch]
  exact stage.property

set_option genInjectivity false in
/-- The retained scan result for one original higher-factor index.

An inside result stores the actual computed assignment. An unresolved result
retains the original occurrence and both absent stage readings.
-/
inductive HigherOwnerEntry (index : Fin (factors.get factor).entry.part.polynomial.natDegree) where
  /-- The original scan found an inside stage and constructed its local owner. -/
  | inside (selected : HigherOccurrence spectrum preprocessing factors nonempty pairwise observed factor
        localOutput budget entries index)
      (stage : HigherInsideStage spectrum preprocessing factors nonempty pairwise observed factor localOutput index)
      (stage_eq : (rectangleInventoryLookupScan selected).insideStage = some stage)
      (assignment : Reambient.Assignment localOutput (boxes.isolation.trackAt index).initial.box)
      (assignment_eq : assignment = assignHigherBox
        (higherStateCache spectrum preprocessing factors nonempty pairwise observed factor)
        boxes degree branch index localOutput stage.val
        (higherInsideStage_factor spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
          localOutput index stage) positive)
  /-- The original scan found a separated stage. -/
  | outside (selected : HigherOccurrence spectrum preprocessing factors nonempty pairwise observed factor
        localOutput budget entries index)
      (stage : {stage : Nat // (spectrum.ownerBoxes
        (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index) stage).Separated
          localOutput.support})
      (stage_eq : (rectangleInventoryLookupScan selected).outsideStage = some stage)
  /-- Neither geometric classification was resolved by the retained scan. -/
  | unresolved (selected : HigherOccurrence spectrum preprocessing factors nonempty pairwise observed factor
        localOutput budget entries index)
      (noInside : (rectangleInventoryLookupScan selected).insideStage = none)
      (noOutside : (rectangleInventoryLookupScan selected).outsideStage = none)

constructive_injectivity HigherOwnerEntry

/-- Classify an original higher-factor owner using its already retained inventory entry. -/
@[expose] def higherOwnerEntry (actual : entries = rectangleInventory spectrum localOutput.support budget)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree) :
    HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries index := by
  let selected := (rectangleInventoryLookup spectrum localOutput.support budget entries actual
    (higherResultIndex spectrum preprocessing factors nonempty pairwise observed factor index)).val
  let scan := rectangleInventoryLookupScan selected
  cases inside : scan.insideStage with
  | some stage =>
    let assignment := assignHigherBox
      (higherStateCache spectrum preprocessing factors nonempty pairwise observed factor)
      boxes degree branch index localOutput stage.val
      (higherInsideStage_factor spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput index stage) positive
    exact .inside selected stage inside assignment rfl
  | none =>
    cases outside : scan.outsideStage with
    | some stage => exact .outside selected stage outside
    | none => exact .unresolved selected inside outside

/-- Materialize one retained classification per original degree index, in its original order. -/
@[expose] def higherOwnerInventory (actual : entries = rectangleInventory spectrum localOutput.support budget) :
    List ((index : Fin (factors.get factor).entry.part.polynomial.natDegree) ×
      HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries index) :=
  List.ofFn fun index => ⟨index, higherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor
    boxes degree branch localOutput positive budget entries actual index⟩

/-- Every original factor/degree index occurs in the materialized owner inventory. -/
theorem higherOwnerInventory_covers (actual : entries = rectangleInventory spectrum localOutput.support budget)
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree) :
    ∃ entry ∈ higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree
        branch localOutput positive budget entries actual, entry.1 = index := by
  refine ⟨⟨index, higherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch localOutput positive budget entries actual index⟩, ?_, rfl⟩
  exact List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩

/-- The materialized row preserves the complete original degree-index order. -/
theorem higherOwnerInventory_indices (actual : entries = rectangleInventory spectrum localOutput.support budget) :
    (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries actual).map Sigma.fst =
        List.ofFn (fun index : Fin (factors.get factor).entry.part.polynomial.natDegree => index) := by
  unfold higherOwnerInventory
  rw [List.OfFn.Basic.map_ofFn]
  rfl

/-- Read whether one retained owner entry is unresolved. -/
@[expose] def HigherOwnerEntry.isUnresolved
    {index : Fin (factors.get factor).entry.part.polynomial.natDegree}
    (entry : HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries index) : Bool :=
  match entry with
  | .inside _ _ _ _ _ => false
  | .outside _ _ _ => false
  | .unresolved _ _ _ => true

/-- Read all original degree indices whose retained scans remain unresolved. -/
@[expose] def higherOwnerUnresolved
    (inventory : List ((index : Fin (factors.get factor).entry.part.polynomial.natDegree) ×
      HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries index)) :
    List (Fin (factors.get factor).entry.part.polynomial.natDegree) :=
  inventory.filterMap fun entry => match entry.2 with
    | .unresolved _ _ _ => some entry.1
    | .inside _ _ _ _ _ => none
    | .outside _ _ _ => none

/-- The unresolved index list contains exactly the unresolved entries of the supplied row. -/
theorem higherOwnerUnresolved_mem
    (inventory : List ((index : Fin (factors.get factor).entry.part.polynomial.natDegree) ×
      HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries index))
    (index : Fin (factors.get factor).entry.part.polynomial.natDegree) :
    index ∈ higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries inventory ↔
      ∃ entry ∈ inventory, entry.1 = index ∧ entry.2.isUnresolved = true := by
  constructor
  · intro member
    obtain ⟨entry, present, selected⟩ := List.FilterMap.mem_filterMap.mp member
    cases result : entry.2 with
    | inside _ _ _ _ _ =>
      rw [result] at selected
      cases selected
    | outside _ _ _ =>
      rw [result] at selected
      cases selected
    | unresolved _ _ _ =>
      have same : entry.1 = index := by
        rw [result] at selected
        exact Option.some.inj selected
      refine ⟨entry, present, same, ?_⟩
      rw [result]
      rfl
  · rintro ⟨entry, present, same, unresolved⟩
    apply List.FilterMap.mem_filterMap.mpr
    refine ⟨entry, present, ?_⟩
    cases result : entry.2 with
    | inside _ _ _ _ _ =>
      rw [result] at unresolved
      cases unresolved
    | outside _ _ _ =>
      rw [result] at unresolved
      cases unresolved
    | unresolved _ _ _ =>
      exact congrArg some same

/-- Read original degree indices and local owners from the retained inside assignments. -/
@[expose] def higherOwnerInside
    (inventory : List ((index : Fin (factors.get factor).entry.part.polynomial.natDegree) ×
      HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries index)) :
    List (Fin (factors.get factor).entry.part.polynomial.natDegree × Fin localOutput.tracks.length) :=
  inventory.filterMap fun entry => match entry.2 with
    | .inside _ _ _ assignment _ => some (entry.1, assignment.owner)
    | .outside _ _ _ => none
    | .unresolved _ _ _ => none

/-- The retained entry's correspondence obligations against one local-to-original map.

Inside assignments must return both ways; outside owners must not occur in
the map. An unresolved entry asserts neither classification nor exclusion.
-/
def HigherOwnerEntry.mapConsistent
    {index : Fin (factors.get factor).entry.part.polynomial.natDegree}
    (entry : HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries index)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length) : Prop :=
  match entry with
  | .inside _ _ _ assignment _ =>
      (∀ localIndex, owner localIndex = boxes.isolation.trackIndex index →
        assignment.owner = localIndex) ∧
      owner assignment.owner = boxes.isolation.trackIndex index
  | .outside _ _ _ => ∀ localIndex, owner localIndex ≠ boxes.isolation.trackIndex index
  | .unresolved _ _ _ => True

/-- Each retained factor entry agrees with the original completed assignment map.

The inside equalities use both cached root comparisons; the outside case uses
the original separated stage. Unresolved entries yield no owner assertion.
-/
theorem higherOwnerEntry_mapConsistent
    (supported : ∀ index, (localOutput.tracks.get index).initial.box.Refines localOutput.support)
    (attempts : Reambient.AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
      localOutput boxes.isolation positive)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, (attempts.get index).owner? = some (owner index))
    {index : Fin (factors.get factor).entry.part.polynomial.natDegree}
    (entry : HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries index) :
    HigherOwnerEntry.mapConsistent spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries entry owner := by
  cases entry with
  | inside _ _ _ assignment _ =>
    let input : FTA.Squarefree.Input (factors.get factor).entry.part.polynomial :=
      ⟨(factors.get factor).entry.part.squarefree, degree⟩
    constructor
    · intro localIndex same
      let forward := (attempts.get localIndex).assignmentOfOwner (readback localIndex)
      exact Reambient.Assignment.return_owner_at input localIndex forward.val (boxes.isolation.trackIndex index)
        (forward.property.trans same) assignment
    · let forward := (attempts.get assignment.owner).assignmentOfOwner (readback assignment.owner)
      exact forward.property.symm.trans (Reambient.Assignment.return_owner_at input
        (boxes.isolation.trackIndex index) assignment assignment.owner rfl forward.val)
  | outside selected stage stageEq =>
    have outside : ((higherStateCache spectrum preprocessing factors nonempty pairwise observed factor).ownerBox
        (.higher boxes degree branch index) stage.val).Separated localOutput.support := by
      rw [← higherOwnerBox_eq spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch]
      exact stage.property
    exact fun localIndex => higherOutside_not_mapped
      (higherStateCache spectrum preprocessing factors nonempty pairwise observed factor)
      boxes degree branch localOutput localIndex (supported localIndex) attempts (owner localIndex)
      (readback localIndex) index stage.val outside
  | unresolved _ _ _ => exact True.intro

/-- Every entry in the actual stored row satisfies the same correspondence obligations. -/
theorem higherOwnerInventory_mapConsistent
    (supported : ∀ index, (localOutput.tracks.get index).initial.box.Refines localOutput.support)
    (attempts : Reambient.AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
      localOutput boxes.isolation positive)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, (attempts.get index).owner? = some (owner index))
    (inventory : List ((index : Fin (factors.get factor).entry.part.polynomial.natDegree) ×
      HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries index)) :
    ∀ entry ∈ inventory, HigherOwnerEntry.mapConsistent spectrum preprocessing factors nonempty pairwise observed
      factor boxes degree branch localOutput positive budget entries entry.2 owner := by
  intro entry _
  exact higherOwnerEntry_mapConsistent spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch localOutput positive budget entries supported attempts owner readback entry.2

/-- Every stored inside assignment identifies its original owner in the completed map.

The converse equality identifies any local index with that same original owner,
so the result also exposes uniqueness without discarding the actual row entry.
-/
theorem higherOwnerInside_consistent
    (supported : ∀ index, (localOutput.tracks.get index).initial.box.Refines localOutput.support)
    (attempts : Reambient.AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
      localOutput boxes.isolation positive)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, (attempts.get index).owner? = some (owner index))
    (inventory : List ((index : Fin (factors.get factor).entry.part.polynomial.natDegree) ×
      HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries index))
    (pair : Fin (factors.get factor).entry.part.polynomial.natDegree × Fin localOutput.tracks.length)
    (present : pair ∈ higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree
      branch localOutput positive budget entries inventory) :
    owner pair.2 = boxes.isolation.trackIndex pair.1 ∧
      ∀ localIndex, owner localIndex = boxes.isolation.trackIndex pair.1 → pair.2 = localIndex := by
  obtain ⟨⟨index, entry⟩, member, selected⟩ := List.FilterMap.mem_filterMap.mp present
  have consistent := higherOwnerEntry_mapConsistent spectrum preprocessing factors nonempty pairwise observed
    factor boxes degree branch localOutput positive budget entries supported attempts owner readback entry
  cases entry with
  | inside occurrence stage stageEq assignment assignmentEq =>
    have same : (index, assignment.owner) = pair := Option.some.inj selected
    cases same
    exact ⟨consistent.2, consistent.1⟩
  | outside occurrence stage stageEq => cases selected
  | unresolved occurrence noInside noOutside => cases selected

/-- A row with distinct original indices has distinct retained inside assignments. -/
private theorem higherOwnerInside_nodup_of_indices
    (inventory : List ((index : Fin (factors.get factor).entry.part.polynomial.natDegree) ×
      HigherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries index))
    (unique : (inventory.map Sigma.fst).Nodup) :
    (higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries inventory).Nodup := by
  induction inventory with
  | nil => exact .nil
  | cons head tail ih =>
    rcases head with ⟨index, entry⟩
    have distinct := List.pairwise_cons.mp unique
    cases entry with
    | inside occurrence stage stageEq assignment assignmentEq =>
      change ((index, assignment.owner) ::
        higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
          localOutput positive budget entries tail).Nodup
      apply List.Pairwise.cons
      · intro pair member equal
        obtain ⟨⟨other, otherEntry⟩, present, selected⟩ := List.FilterMap.mem_filterMap.mp member
        cases otherEntry with
        | inside occurrence stage stageEq assignment assignmentEq =>
          have selectedPair : (other, assignment.owner) = pair :=
            Option.some.inj selected
          apply distinct.1 other (List.Map.mem_map_of_mem present)
          exact (congrArg Prod.fst equal).trans (congrArg Prod.fst selectedPair).symm
        | outside occurrence stage stageEq => cases selected
        | unresolved occurrence noInside noOutside => cases selected
      · exact ih distinct.2
    | outside occurrence stage stageEq => exact ih distinct.2
    | unresolved occurrence noInside noOutside => exact ih distinct.2

/-- The generated inside row contains no duplicate assignments. -/
theorem higherOwnerInside_nodup (actual : entries = rectangleInventory spectrum localOutput.support budget) :
    (higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries
      (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries actual)).Nodup := by
  apply higherOwnerInside_nodup_of_indices
  rw [higherOwnerInventory_indices]
  exact List.OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal)

/-- The completed owner map bijects the generated inside row with local track indices.

Every original factor index is classified by the generated row. The absence
of unresolved scans rules out precisely the branch that has no exclusion proof.
The backward map uses the retained local-to-original assignment and the
original isolation's length equality.
-/
def higherOwnerInside_bijection
    (actual : entries = rectangleInventory spectrum localOutput.support budget)
    (supported : ∀ index, (localOutput.tracks.get index).initial.box.Refines localOutput.support)
    (attempts : Reambient.AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
      localOutput boxes.isolation positive)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, (attempts.get index).owner? = some (owner index))
    (resolved : higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise observed factor boxes degree
      branch localOutput positive budget entries
        (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
          localOutput positive budget entries actual) = []) :
    Purelib.Data.List.Bijection.ListBijection
      (higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries
        (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
          localOutput positive budget entries actual))
      (List.ofFn fun index : Fin localOutput.tracks.length => index) := by
  let row := higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
    localOutput positive budget entries actual
  let original := fun index => Fin.cast boxes.isolation.tracks_length (owner index)
  have original_track (index) : boxes.isolation.trackIndex (original index) = owner index := by
    apply Fin.ext
    rfl
  refine ⟨Prod.snd, (fun index => (original index, index)), ?_, ?_, ?_, ?_⟩
  · intro pair _
    exact List.OfFn.Basic.mem_ofFn.mpr ⟨pair.2, rfl⟩
  · intro index _
    let entry := higherOwnerEntry spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries actual (original index)
    have member : ⟨original index, entry⟩ ∈ row :=
      List.OfFn.Basic.mem_ofFn.mpr ⟨original index, rfl⟩
    have consistent := higherOwnerEntry_mapConsistent spectrum preprocessing factors nonempty pairwise observed
      factor boxes degree branch localOutput positive budget entries supported attempts owner readback entry
    cases classification : entry with
    | inside occurrence stage stageEq assignment assignmentEq =>
      have same : assignment.owner = index := by
        rw [classification] at consistent
        exact consistent.1 index (original_track index).symm
      apply List.FilterMap.mem_filterMap.mpr
      refine ⟨⟨original index, entry⟩, member, ?_⟩
      rw [classification]
      exact congrArg some (Prod.ext rfl same)
    | outside occurrence stage stageEq =>
      rw [classification] at consistent
      exact False.elim (consistent index (original_track index).symm)
    | unresolved occurrence noInside noOutside =>
      have unresolved : original index ∈ higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise
          observed factor boxes degree branch localOutput positive budget entries row := by
        apply (higherOwnerUnresolved_mem spectrum preprocessing factors nonempty pairwise observed factor boxes degree
          branch localOutput positive budget entries row (original index)).mpr
        refine ⟨⟨original index, entry⟩, member, rfl, ?_⟩
        rw [classification]
        rfl
      rw [resolved] at unresolved
      cases unresolved
  · intro pair member
    have consistent := higherOwnerInside_consistent spectrum preprocessing factors nonempty pairwise observed factor
      boxes degree branch localOutput positive budget entries supported attempts owner readback row pair
      member
    apply Prod.ext
    · apply Fin.ext
      change (owner pair.2).val = pair.1.val
      exact congrArg (fun index : Fin boxes.isolation.tracks.length => index.val) consistent.1
    · rfl
  · intro index _
    rfl

/-- A resolved factor row has one inside occurrence for each local track.

Both lists are duplicate-free: the row retains the original distinct factor
indices, while the local list enumerates its bounded indices. The equality
therefore follows from the computed owner bijection.
-/
theorem higherOwnerInside_length
    (actual : entries = rectangleInventory spectrum localOutput.support budget)
    (supported : ∀ index, (localOutput.tracks.get index).initial.box.Refines localOutput.support)
    (attempts : Reambient.AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
      localOutput boxes.isolation positive)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, (attempts.get index).owner? = some (owner index))
    (resolved : higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise observed factor boxes degree
      branch localOutput positive budget entries
        (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
          localOutput positive budget entries actual) = []) :
    (higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
      localOutput positive budget entries
      (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries actual)).length = localOutput.tracks.length := by
  have bijection := higherOwnerInside_bijection spectrum preprocessing factors nonempty pairwise observed factor boxes
    degree branch localOutput positive budget entries actual supported attempts owner readback resolved
  have result := bijection.length_eq
      (higherOwnerInside_nodup spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries actual)
      (List.OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal))
  rw [List.OfFn.Basic.length_ofFn] at result
  exact result

end Higher

section HigherWinding

variable {n : Nat} {piece : RawPiece n} {t : Rational}
variable (spectrum : BoxSpectrum piece t)
variable (preprocessing : Compute.PositivePreprocessing (atParameter piece.entries ⟨t, 0⟩))
variable (factors : List FTA.Multiplicity.Basic.BoxFactor) (nonempty : factors ≠ [])
variable (pairwise : factors.Pairwise fun left right =>
  Purelib.Polynomial.Dense.Gaussian.Multiplicity.CoprimeRelation left.entry.part right.entry.part)
variable (observed : spectrum.result = .positive preprocessing factors nonempty pairwise)
variable (factor : Fin factors.length)
variable (boxes : FTA.Squarefree.BoxResult (factors.get factor).entry.part.polynomial)
variable (degree : 2 ≤ (factors.get factor).entry.part.polynomial.natDegree)
variable (branch : (factors.get factor).result = .higher boxes degree)
variable {target : Box}
variable (initial : Purelib.Polynomial.Clearance.Box.Region.ClearRegion
  (factors.get factor).entry.part.polynomial target)
variable (localOutput : Exact.Basic.Output (factors.get factor).entry.part.polynomial target
  (Exact.Divisibility.regionCount initial))
variable {epsilon : Rational} (positive : 0 < epsilon) (budget : Nat)
variable (entries : List (IndexedRectangleAttempt spectrum localOutput.support budget))

/-- The original factor winding counts the actual resolved inside-owner row.

The local output has the original region's computed count and support. Its
track count is compared to the retained assignments through the completed
owner map, independently of the winding normalization theorem.
-/
theorem higherOwnerInside_winding
    (supportEq : localOutput.support = initial.box)
    (actual : entries = rectangleInventory spectrum localOutput.support budget)
    (supported : ∀ index, (localOutput.tracks.get index).initial.box.Refines localOutput.support)
    (attempts : Reambient.AttemptCache ⟨(factors.get factor).entry.part.squarefree, degree⟩
      localOutput boxes.isolation positive)
    (owner : Fin localOutput.tracks.length → Fin boxes.isolation.tracks.length)
    (readback : ∀ index, (attempts.get index).owner? = some (owner index))
    (resolved : higherOwnerUnresolved spectrum preprocessing factors nonempty pairwise observed factor boxes degree
      branch localOutput positive budget entries
        (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
          localOutput positive budget entries actual) = []) :
    Purelib.Polynomial.Winding.Box.Basic.quadrupledBoxWinding
        (factors.get factor).entry.part.polynomial localOutput.support =
      4 * ((higherOwnerInside spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
        localOutput positive budget entries
        (higherOwnerInventory spectrum preprocessing factors nonempty pairwise observed factor boxes degree branch
          localOutput positive budget entries actual)).length : Int) := by
  have count := higherOwnerInside_length spectrum preprocessing factors nonempty pairwise observed factor boxes degree
    branch localOutput positive budget entries actual supported attempts owner readback resolved
  have countEq := localOutput.tracks_length.symm.trans count.symm
  calc
    _ = Purelib.Polynomial.Winding.Box.Basic.quadrupledBoxWinding
        (factors.get factor).entry.part.polynomial initial.box :=
      congrArg (Purelib.Polynomial.Winding.Box.Basic.quadrupledBoxWinding
        (factors.get factor).entry.part.polynomial) supportEq
    _ = 4 * (Exact.Divisibility.regionCount initial : Int) :=
      Exact.Divisibility.regionCount_spec degree (factors.get factor).entry.part.squarefree
        (boxes.elimination (Nat.lt_of_lt_of_le Nat.zero_lt_two degree)) initial
    _ = _ := congrArg (fun value : Nat => 4 * (value : Int)) countEq

end HigherWinding

end Purelib.LinearAlgebra.SpectralFlow.Clusters

end
