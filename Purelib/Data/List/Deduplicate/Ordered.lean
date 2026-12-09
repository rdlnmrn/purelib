module

import Purelib.Data.Fin.Check
import Purelib.Data.List.Deduplicate
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Sort.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Order-assisted finite deduplication and uniqueness checks

Finite families over a strictly ordered carrier are deduplicated in exact
first-occurrence order and checked for uniqueness in `O(n log n)` time by
sorting tagged entries, scattering results into arrays via `List.toArray`, and
certifying injectivity and readback in `O(n log n)` / linear scans. Any
unexpected failure falls back to the quadratic reference scan.
-/

namespace Purelib.Data.List.Deduplicate.Ordered

open Purelib.Data.Fin (Check)
open Purelib.Data.List

set_option genInjectivity false in
/-- Retained unique array, original-index lookup table, and checked correspondence for a finite family. -/
public structure OrderedDeduplication {Alpha : Type} {count : Nat} (source : Fin count → Alpha) where
  /-- Deduplicated entries in exact first-occurrence array order. -/
  values : Array Alpha
  /-- For each original index, the position of its equal entry in `values`. -/
  indexOf : Array (Fin values.size)
  /-- The lookup table has one entry per original index. -/
  indexOf_size : indexOf.size = count
  /-- Distinct positions in `values` carry distinct entries. -/
  unique : ∀ first last : Fin values.size, values[first.val]'first.isLt = values[last.val]'last.isLt → first = last
  /-- Every original index reads back its exact source entry through `indexOf`. -/
  matchesSource : ∀ index : Fin count,
    let slot := indexOf[index.val]'(indexOf_size.symm ▸ index.isLt)
    values[slot.val]'slot.isLt = source index
  /-- Every retained unique entry occurs at an actual original index. -/
  origin : ∀ slot : Fin values.size, ∃ index : Fin count, values[slot.val]'slot.isLt = source index

set_option genInjectivity false in
/-- Certified uniqueness or an explicit colliding pair for a finite family. -/
public inductive CheckUnique {Alpha : Type} {count : Nat} (source : Fin count → Alpha) where
  /-- Distinct original indices carry distinct entries. -/
  | unique (injective : ∀ first last : Fin count, source first = source last → first = last)
  /-- Two distinct original indices carry equal entries. -/
  | duplicate (first last : Fin count) (distinct : first ≠ last) (equal : source first = source last)

/-- Strict step monotonicity along an array implies strict order between any two increasing indices. -/
private theorem strictlyIncreasing_lt {Alpha : Type} (lt : Alpha → Alpha → Bool)
    (lt_trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (values : Array Alpha)
    (adjacent : ∀ step : Fin (values.size - 1),
      lt (values[step.val]'(by omega0)) (values[step.val + 1]'(by omega0)) = true) :
    ∀ (gap : Nat) (first : Nat) (bound : first + gap + 1 < values.size),
      lt (values[first]'(by omega0)) (values[first + gap + 1]'bound) = true
  | 0, first, bound => adjacent ⟨first, by omega0⟩
  | gap + 1, first, bound =>
      let prev := strictlyIncreasing_lt lt lt_trans values adjacent gap first (by omega0)
      let step := adjacent ⟨first + gap + 1, by omega0⟩
      lt_trans _ _ _ prev step

/-- Adjacent strict order implies injectivity on all array positions. -/
private theorem unique_of_strictlyIncreasing {Alpha : Type} (lt : Alpha → Alpha → Bool)
    (lt_irrefl : ∀ a, lt a a = false)
    (lt_trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (values : Array Alpha)
    (adjacent : ∀ step : Fin (values.size - 1),
      lt (values[step.val]'(by omega0)) (values[step.val + 1]'(by omega0)) = true)
    (first last : Fin values.size)
    (equal : values[first.val]'first.isLt = values[last.val]'last.isLt) : first = last := by
  by_cases hlt : first.val < last.val
  · have hstep := strictlyIncreasing_lt lt lt_trans values adjacent (last.val - first.val - 1) first.val (by omega0)
    have hidx : first.val + (last.val - first.val - 1) + 1 = last.val := by omega0
    have hltTrue : lt (values[first.val]'first.isLt) (values[last.val]'last.isLt) = true := by
      have hsame : values[first.val + (last.val - first.val - 1) + 1]'(by omega0) = values[last.val]'last.isLt := by
        congr 1
      rw [← hsame]
      exact hstep
    rw [equal, lt_irrefl] at hltTrue
    cases hltTrue
  · by_cases hgt : last.val < first.val
    · have hstep := strictlyIncreasing_lt lt lt_trans values adjacent (first.val - last.val - 1) last.val (by omega0)
      have hidx : last.val + (first.val - last.val - 1) + 1 = first.val := by omega0
      have hltTrue : lt (values[last.val]'last.isLt) (values[first.val]'first.isLt) = true := by
        have hsame : values[last.val + (first.val - last.val - 1) + 1]'(by omega0) = values[first.val]'first.isLt := by
          congr 1
        rw [← hsame]
        exact hstep
      rw [equal, lt_irrefl] at hltTrue
      cases hltTrue
    · exact Fin.ext (by omega0)

/-- Project raw group indices into bounded `Fin size` entries, returning `none` if any index is out of range. -/
private def boundSlots (size : Nat) : List Nat → List (Fin size) → Option (List (Fin size))
  | [], revAcc => some revAcc.reverse
  | slot :: rest, revAcc =>
      if bound : slot < size then
        boundSlots size rest (⟨slot, bound⟩ :: revAcc)
      else none

/-- Check whether consecutive entries of an array are strictly increasing under `lt`. -/
private def checkStrictlyIncreasing {Alpha : Type} (lt : Alpha → Alpha → Bool) (values : Array Alpha) :
    Check (fun step : Fin (values.size - 1) =>
      lt (values[step.val]'(by omega0)) (values[step.val + 1]'(by omega0)) = true) :=
  Check.check _

/-- Pair each entry of an index list with its sequential position `0, 1, ...` for inverse-permutation sorting. -/
private def indexPairs {count : Nat} : List (Fin count) → Nat → List (Fin count × Nat) → List (Fin count × Nat)
  | [], _, acc => acc
  | item :: rest, pos, acc => indexPairs rest (pos + 1) ((item, pos) :: acc)

/-- Scan adjacent sorted positions for an immediate duplicate pair. -/
private def findAdjacentDuplicate {Alpha : Type} [DecidableEq Alpha] {count : Nat}
    (source : Fin count → Alpha) (perm : Array (Fin count)) :
    (step : Nat) → Option ((first : Fin count) × (last : Fin count) × PLift (first ≠ last ∧ source first = source last))
  | 0 => none
  | step + 1 =>
      if h : step + 1 < perm.size then
        let first := perm[step]'(by omega0)
        let last := perm[step + 1]'h
        if neq : first ≠ last then
          if eq : source first = source last then
            some ⟨first, last, ⟨⟨neq, eq⟩⟩⟩
          else findAdjacentDuplicate source perm step
        else findAdjacentDuplicate source perm step
      else findAdjacentDuplicate source perm step

/-- Quadratic fallback uniqueness check over all ordered pairs of indices. -/
private def fallbackCheckUnique {Alpha : Type} [DecidableEq Alpha] {count : Nat}
    (source : Fin count → Alpha) : CheckUnique source :=
  match Check.check (fun first : Fin count => ∀ last : Fin count, source first = source last → first = last) with
  | .valid all => .unique all
  | .invalid first failed =>
      match Check.check (fun last : Fin count => source first = source last → first = last) with
      | .valid all => False.elim (failed all)
      | .invalid last violated =>
          if eq : source first = source last then
            if same : first = last then
              False.elim (violated (fun _ => same))
            else .duplicate first last same eq
          else False.elim (violated (fun h => False.elim (eq h)))

/-- Check uniqueness of a finite family in `O(n log n)` using a strict order and linear certificate scans. -/
@[noinline, nospecialize] public def checkUniqueOrdered {Alpha : Type} [DecidableEq Alpha] {count : Nat}
    (lt : Alpha → Alpha → Bool)
    (lt_irrefl : ∀ a, lt a a = false)
    (lt_trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (source : Fin count → Alpha) : CheckUnique source :=
  let tagged := List.ofFn fun index : Fin count => (source index, index)
  let sorted := Sort.mergeSort tagged (fun left right => !lt right.1 left.1)
  let permList := sorted.map Prod.snd
  let perm := permList.toArray
  if permSize : perm.size = count then
    match findAdjacentDuplicate source perm (count - 1) with
    | some ⟨first, last, ⟨⟨neq, eq⟩⟩⟩ => .duplicate first last neq eq
    | none =>
        let invPairs := indexPairs permList 0 []
        let invSorted := Sort.mergeSort invPairs (fun left right => decide (left.1.val ≤ right.1.val))
        match boundSlots count (invSorted.map Prod.snd) [] with
        | none => fallbackCheckUnique source
        | some invList =>
            let inv := invList.toArray
            if invSize : inv.size = count then
              let sortedVals := (sorted.map Prod.fst).toArray
              if valsSize : sortedVals.size = count then
                match Check.check (fun pos : Fin count =>
                    sortedVals[pos.val]'(Nat.lt_of_lt_of_eq pos.isLt valsSize.symm) =
                      source (perm[pos.val]'(Nat.lt_of_lt_of_eq pos.isLt permSize.symm))) with
                | .invalid _ _ => fallbackCheckUnique source
                | .valid valsMatch =>
                    match checkStrictlyIncreasing lt sortedVals with
                    | .invalid _ _ => fallbackCheckUnique source
                    | .valid strictlyInc =>
                        match Check.check (fun index : Fin count =>
                            let pos := inv[index.val]'(Nat.lt_of_lt_of_eq index.isLt invSize.symm)
                            perm[pos.val]'(Nat.lt_of_lt_of_eq pos.isLt permSize.symm) = index) with
                        | .invalid _ _ => fallbackCheckUnique source
                        | .valid invOk =>
                            .unique fun first last same => by
                              let posFirst := inv[first.val]'(Nat.lt_of_lt_of_eq first.isLt invSize.symm)
                              let posLast := inv[last.val]'(Nat.lt_of_lt_of_eq last.isLt invSize.symm)
                              have hFirst :
                                  sortedVals[posFirst.val]'(Nat.lt_of_lt_of_eq posFirst.isLt valsSize.symm) =
                                    source first := by
                                rw [valsMatch posFirst, invOk first]
                              have hLast :
                                  sortedVals[posLast.val]'(Nat.lt_of_lt_of_eq posLast.isLt valsSize.symm) =
                                    source last := by
                                rw [valsMatch posLast, invOk last]
                              have hValEq :
                                  sortedVals[posFirst.val]'(Nat.lt_of_lt_of_eq posFirst.isLt valsSize.symm) =
                                    sortedVals[posLast.val]'(Nat.lt_of_lt_of_eq posLast.isLt valsSize.symm) :=
                                hFirst.trans (same.trans hLast.symm)
                              have hPosEq :
                                  (⟨posFirst.val, Nat.lt_of_lt_of_eq posFirst.isLt valsSize.symm⟩ :
                                    Fin sortedVals.size) =
                                  ⟨posLast.val, Nat.lt_of_lt_of_eq posLast.isLt valsSize.symm⟩ :=
                                unique_of_strictlyIncreasing lt lt_irrefl lt_trans sortedVals strictlyInc _ _ hValEq
                              have hValPosEq : posFirst.val = posLast.val :=
                                congrArg (fun x : Fin sortedVals.size => x.val) hPosEq
                              have h1 := invOk first
                              have h2 := invOk last
                              change perm[posFirst.val]'(Nat.lt_of_lt_of_eq posFirst.isLt permSize.symm) = first at h1
                              change perm[posLast.val]'(Nat.lt_of_lt_of_eq posLast.isLt permSize.symm) = last at h2
                              rw [← h1, ← h2]
                              congr 1
              else fallbackCheckUnique source
            else fallbackCheckUnique source
  else fallbackCheckUnique source

/-- Collect consecutive equal-key entries into `(earliestOrigin, representative, members)` groups. -/
private def groupSortedFirstOccurrence {Alpha : Type} [DecidableEq Alpha] {count : Nat} :
    List (Alpha × Fin count) → Option (Fin count × Alpha × List (Fin count)) →
      List (Fin count × Alpha × List (Fin count)) →
      List (Fin count × Alpha × List (Fin count))
  | [], none, acc => acc
  | [], some current, acc => current :: acc
  | (value, index) :: rest, none, acc =>
      groupSortedFirstOccurrence rest (some (index, value, [index])) acc
  | (value, index) :: rest, some (minIdx, current, members), acc =>
      if value = current then
        let nextMin := if index.val < minIdx.val then index else minIdx
        groupSortedFirstOccurrence rest (some (nextMin, current, index :: members)) acc
      else
        groupSortedFirstOccurrence rest (some (index, value, [index])) ((minIdx, current, members) :: acc)

/-- Push `(member, groupId)` assignments for every index in one group. -/
private def assignMembers {count : Nat} (groupId : Nat) :
    List (Fin count) → List (Fin count × Nat) → List (Fin count × Nat)
  | [], acc => acc
  | member :: rest, acc => assignMembers groupId rest ((member, groupId) :: acc)

/-- Materialize first-occurrence-ordered groups into reversed values, origins, and `(originalIndex, groupId)` pairs. -/
private def emitGroups {Alpha : Type} {count : Nat} :
    List (Fin count × Alpha × List (Fin count)) → Nat →
      List Alpha → List (Fin count) → List (Fin count × Nat) →
      List Alpha × List (Fin count) × List (Fin count × Nat)
  | [], _, revVals, revOrigins, assigned => (revVals, revOrigins, assigned)
  | (origin, value, members) :: rest, groupId, revVals, revOrigins, assigned =>
      emitGroups rest (groupId + 1) (value :: revVals) (origin :: revOrigins)
        (assignMembers groupId members assigned)

/-- Quadratic fallback deduplication using `Deduplicate.firstOccurrences`. -/
private def fallbackDeduplicate {Alpha : Type} [DecidableEq Alpha] {count : Nat}
    (source : Fin count → Alpha) : OrderedDeduplication source :=
  let original := List.ofFn source
  let word := Deduplicate.firstOccurrences original
  let values := word.toArray
  have present (index : Fin count) : source index ∈ word :=
    (Deduplicate.mem_firstOccurrences _ original).mpr (OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  let locate (index : Fin count) : Fin values.size :=
    Membership.indexOf (source index) word (present index)
  let indexList := List.ofFn locate
  let indexOf := indexList.toArray
  have indexOf_size : indexOf.size = count := OfFn.Basic.length_ofFn
  { values := values
    indexOf := indexOf
    indexOf_size := indexOf_size
    unique := fun first last same => Fin.ext
      (Nodup.getElem_index_injective (Deduplicate.firstOccurrences_nodup original) first.isLt last.isLt same)
    matchesSource := fun index => by
      have bound : index.val < indexList.length := Nat.lt_of_lt_of_eq index.isLt indexOf_size.symm
      have slotEq : indexOf[index.val]'(indexOf_size.symm ▸ index.isLt) = locate index :=
        OfFn.Basic.getElem_ofFn locate index bound
      change word[(indexOf[index.val]'(indexOf_size.symm ▸ index.isLt)).val]'_ = source index
      rw [slotEq]
      exact Membership.indexOf_getElem (source index) word (present index)
    origin := fun slot => by
      have member : values[slot.val]'slot.isLt ∈ word := List.getElem_mem slot.isLt
      have inOriginal := (Deduplicate.mem_firstOccurrences _ original).mp member
      obtain ⟨index, same⟩ := OfFn.Basic.mem_ofFn.mp inOriginal
      exact ⟨index, same.symm⟩ }

/-- Deduplicate a finite family in `O(n log n)` preserving exact first-occurrence order, certifying all invariants. -/
@[noinline, nospecialize] public def deduplicateOrdered {Alpha : Type} [DecidableEq Alpha] {count : Nat}
    (lt : Alpha → Alpha → Bool)
    (lt_irrefl : ∀ a, lt a a = false)
    (lt_trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true)
    (source : Fin count → Alpha) : OrderedDeduplication source :=
  let tagged := List.ofFn fun index : Fin count => (source index, index)
  let sorted := Sort.mergeSort tagged (fun left right => !lt right.1 left.1)
  let groups := groupSortedFirstOccurrence sorted none []
  let orderedGroups := Sort.mergeSort groups (fun left right => decide (left.1.val ≤ right.1.val))
  let (revVals, revOrigins, assigned) := emitGroups orderedGroups 0 [] [] []
  let values := revVals.reverse.toArray
  let origins := revOrigins.reverse.toArray
  let byIndex := Sort.mergeSort assigned (fun left right => decide (left.1.val ≤ right.1.val))
  match boundSlots values.size (byIndex.map Prod.snd) [] with
  | none => fallbackDeduplicate source
  | some slotList =>
      let indexOf := slotList.toArray
      if sizeEq : indexOf.size = count then
        if originSizeEq : origins.size = values.size then
          match checkUniqueOrdered lt lt_irrefl lt_trans (fun slot : Fin values.size => values[slot.val]'slot.isLt) with
          | .duplicate _ _ _ _ => fallbackDeduplicate source
          | .unique uniqueVals =>
              match Check.check (fun index : Fin count =>
                  let slot := indexOf[index.val]'(Nat.lt_of_lt_of_eq index.isLt sizeEq.symm)
                  values[slot.val]'slot.isLt = source index) with
              | .invalid _ _ => fallbackDeduplicate source
              | .valid matchesAll =>
                  match Check.check (fun slot : Fin values.size =>
                      values[slot.val]'slot.isLt =
                        source (origins[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt originSizeEq.symm))) with
                  | .invalid _ _ => fallbackDeduplicate source
                  | .valid originsAll =>
                      { values := values
                        indexOf := indexOf
                        indexOf_size := sizeEq
                        unique := uniqueVals
                        matchesSource := matchesAll
                        origin := fun slot =>
                          ⟨origins[slot.val]'(Nat.lt_of_lt_of_eq slot.isLt originSizeEq.symm), originsAll slot⟩ }
        else fallbackDeduplicate source
      else fallbackDeduplicate source

end Purelib.Data.List.Deduplicate.Ordered
