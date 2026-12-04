module

import Purelib.Data.List.OfFn.Basic
-- Exposed extraction outcomes retain the original membership certificates.
public import Purelib.Data.List.Membership
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map
import Purelib.Data.List.Zip
import Init.Data.Fin.Fold
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data.List

/-!
# List permutation certificates

Positive certificates use the constructors of `List.Perm`. In particular, flat-map
transport does not use the generic `filterMap_eq_map` proof route, and the
positive checker does not use generic erase lemmas or a choice-based
propositional decision instance. All searches recurse on displayed lists.
Negative certificates use structural finite-list length preservation and
common-head cancellation. Cancellation follows the displayed permutation and
retains an explicit intermediate occurrence in every composition step.
-/

public section

namespace Purelib.Data.List.Permutation

universe u v
variable {Alpha : Type u} {Beta : Type v}

/-- Every displayed list permutes to itself. -/
theorem refl : (values : List Alpha) → List.Perm values values
  | [] => .nil
  | head :: tail => .cons head (Permutation.refl tail)

/-- Reverse a retained permutation certificate between two lists. -/
theorem symm {left right : List Alpha} (permutation : List.Perm left right) : List.Perm right left := by
  induction permutation with
  | nil => exact .nil
  | cons head tail ih => exact .cons head ih
  | swap first second tail => exact .swap second first tail
  | trans first second ihFirst ihSecond => exact .trans ihSecond ihFirst

/-- Mapping the same function preserves every retained permutation occurrence and multiplicity. -/
theorem map (function : Alpha → Beta) {left right : List Alpha} (permutation : List.Perm left right) :
    List.Perm (left.map function) (right.map function) := by
  induction permutation with
  | nil => exact .nil
  | cons head tail retained => exact .cons (function head) retained
  | swap first second tail => exact .swap (function first) (function second) (tail.map function)
  | trans first second before after => exact .trans before after

/-- Appending the same displayed prefix preserves a permutation of the tails. -/
theorem append_left (before : List Alpha) {left right : List Alpha} (permutation : List.Perm left right) :
    List.Perm (before ++ left) (before ++ right) := by
  induction before with
  | nil => exact permutation
  | cons head tail ih => exact .cons head ih

/-- Appending the same retained suffix preserves a permutation of the original prefixes. -/
theorem append_right (after : List Alpha) {left right : List Alpha} (permutation : List.Perm left right) :
    List.Perm (left ++ after) (right ++ after) := by
  induction permutation with
  | nil => exact Permutation.refl _
  | cons head tail retained => exact .cons head retained
  | swap first second tail => exact .swap first second (tail ++ after)
  | trans first second before last => exact .trans before last

/-- Moving a displayed entry across a finite prefix preserves list permutation. -/
theorem move_head (head : Alpha) (before after : List Alpha) :
    List.Perm (head :: (before ++ after)) (before ++ head :: after) := by
  induction before with
  | nil => exact refl _
  | cons first tail ih => exact .trans (.swap first head _) (.cons first ih)

/-- Exchanging two displayed list blocks preserves their combined multiplicities.

The original tail remains unchanged. Structural induction moves each head
past the second displayed block, retaining all occurrences in both blocks. -/
theorem append_swap (first second tail : List Alpha) : List.Perm (first ++ second ++ tail) (second ++ first ++ tail) :=
  by
  induction first with
  | nil =>
      have emptyRight : second ++ [] = second := by
        induction second with
        | nil => rfl
        | cons head remaining ih => exact congrArg (List.cons head) ih
      rewrite [List.nil_append, emptyRight]
      exact refl _
  | cons head remaining ih =>
      exact (List.Perm.cons head ih).trans (by
        simpa only [List.cons_append, Append.append_assoc] using move_head head second (remaining ++ tail))

/-- A displayed finite list permutes to its original reversed word.

Structural induction retains the tail reversal and moves the original
head across that displayed reversed tail. Every occurrence and its
multiplicity remain unchanged.
-/
theorem reverse (values : List Alpha) : List.Perm values values.reverse := by
  induction values with
  | nil => exact .nil
  | cons head tail retained =>
      rewrite [Reverse.reverse_cons]
      have moved := move_head head tail.reverse []
      rewrite [Append.append_nil] at moved
      exact (List.Perm.cons head retained).trans moved

/-- A list permutation induces a permutation of its finite flat-map outputs.

Each source occurrence contributes its complete retained output block. Induction on
the permutation composes block moves without changing their contents. -/
theorem flatMap (values : Alpha → List Beta) {left right : List Alpha} (permutation : List.Perm left right) :
    List.Perm (left.flatMap values) (right.flatMap values) := by
  induction permutation with
  | nil => exact .nil
  | cons head tail ih => exact append_left (values head) ih
  | swap first second tail =>
      simpa only [Flatten.flatMap_cons, Append.append_assoc] using append_swap (values second) (values
        first) (tail.flatMap values)
  | trans first second ihFirst ihSecond => exact .trans ihFirst ihSecond

/-- Two ordered maps of the same retained list permute to their consecutive per-entry pairs.

The original left and right occurrences are both retained. Structural
induction moves the current right occurrence across the remaining left
block, then preserves the original paired tail.
-/
theorem interleave_maps (left right : Alpha → Beta) (entries : List Alpha) :
    List.Perm (entries.map left ++ entries.map right) (entries.flatMap (fun entry => [left entry, right entry])) := by
  induction entries with
  | nil => exact .nil
  | cons head tail retained =>
      change List.Perm (left head :: (tail.map left ++ right head :: tail.map right))
        (left head :: right head :: tail.flatMap (fun entry => [left entry, right entry]))
      exact .cons (left head) ((symm (move_head (right head) (tail.map left) (tail.map right))).trans
        (.cons (right head) retained))

/-- Two equally long mapped words permute to the actual zip with the reversed second word.

The original second occurrences are reversed once. The retained zip's
projection laws and the existing interleaving permutation preserve every
original occurrence, including repeated values.
-/
theorem interleave_zip_reverse {Gamma : Type*} (first : Alpha → Gamma) (second : Beta → Gamma)
    (left : List Alpha) (right : List Beta) (size : left.length = right.length) :
    List.Perm (left.map first ++ right.map second)
      ((left.zip right.reverse).flatMap (fun pair => [first pair.1, second pair.2])) := by
  let paired := left.zip right.reverse
  have pairedSize : left.length = right.reverse.length := size.trans (Reverse.length_reverse right).symm
  have firstRead : paired.map (fun pair => first pair.1) = left.map first :=
    (Map.map_map first Prod.fst paired).symm.trans
      (congrArg (List.map first) (Zip.map_fst_zip (Nat.le_of_eq pairedSize)))
  have secondRead : paired.map (fun pair => second pair.2) = right.reverse.map second :=
    (Map.map_map second Prod.snd paired).symm.trans
      (congrArg (List.map second) (Zip.map_snd_zip (Nat.le_of_eq pairedSize.symm)))
  have interleaved := interleave_maps (fun pair : Alpha × Beta => first pair.1)
    (fun pair : Alpha × Beta => second pair.2) paired
  rewrite [firstRead, secondRead] at interleaved
  exact (append_left (left.map first) (map second (reverse right))).trans interleaved

/-- A permutation preserves and reflects membership of every displayed entry.

Induction on the retained permutation transports the original membership
constructors. Adjacent swaps change only the position of the first two
occurrences, retaining every occurrence in their common tail. -/
theorem mem_iff {left right : List Alpha} (permutation : List.Perm left right) (value : Alpha) :
    value ∈ left ↔ value ∈ right := by
  induction permutation with
  | nil => exact Iff.rfl
  | cons head tail ih =>
      constructor
      · intro member
        cases member with
        | head => exact List.Mem.head _
        | tail _ member => exact List.Mem.tail head (ih.mp member)
      · intro member
        cases member with
        | head => exact List.Mem.head _
        | tail _ member => exact List.Mem.tail head (ih.mpr member)
  | swap first second remaining =>
      constructor
      · intro member
        cases member with
        | head => exact List.Mem.tail first (List.Mem.head remaining)
        | tail _ member =>
            cases member with
            | head => exact List.Mem.head _
            | tail _ member => exact List.Mem.tail first (List.Mem.tail second member)
      · intro member
        cases member with
        | head => exact List.Mem.tail second (List.Mem.head remaining)
        | tail _ member =>
            cases member with
            | head => exact List.Mem.head _
            | tail _ member => exact List.Mem.tail second (List.Mem.tail first member)
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- A permutation preserves the length of its displayed lists.

Each retained head contributes one successor on both sides, and adjacent
swaps retain the same two entries. Composition transports the scalar length
equality through the intermediate list. -/
theorem length_eq {left right : List Alpha} (permutation : List.Perm left right) :
    left.length = right.length := by
  induction permutation with
  | nil => rfl
  | cons head tail ih => exact congrArg Nat.succ ih
  | swap first second remaining => rfl
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- Removing the same displayed occurrence preserves the remaining permutation.

The two inputs retain explicit prefixes and suffixes around the original
occurrence. Permutation induction transports those decompositions, including
a witnessed intermediate occurrence in each composition step. -/
theorem remove_same {value : Alpha} {beforeLeft beforeRight afterLeft afterRight : List Alpha} :
    List.Perm (beforeLeft ++ value :: afterLeft) (beforeRight ++ value :: afterRight) →
      List.Perm (beforeLeft ++ afterLeft) (beforeRight ++ afterRight) := by
  suffices ∀ left right (_ : List.Perm left right) {beforeLeft beforeRight afterLeft afterRight},
      beforeLeft ++ value :: afterLeft = left → beforeRight ++ value :: afterRight = right →
        List.Perm (beforeLeft ++ afterLeft) (beforeRight ++ afterRight) from
    (this _ _ · rfl rfl)
  intro left right permutation
  induction permutation using List.Perm.recOnSwap' with
    intro beforeLeft beforeRight afterLeft afterRight leftEq rightEq
  | nil =>
      cases beforeLeft with
      | nil => nomatch leftEq
      | cons head tail => nomatch leftEq
  | cons head permutation ih =>
      cases beforeLeft <;> cases beforeRight <;>
        dsimp at leftEq rightEq <;> injections <;> subst_vars
      · exact permutation
      · exact permutation.trans (symm (move_head _ _ _))
      · exact (move_head _ _ _).trans permutation
      · exact (ih rfl rfl).cons _
  | swap' first second permutation ih =>
      obtain _ | ⟨headLeft, _ | ⟨nextLeft, beforeLeft⟩⟩ := beforeLeft
        <;> obtain _ | ⟨headRight, _ | ⟨nextRight, beforeRight⟩⟩ := beforeRight
        <;> dsimp at leftEq rightEq <;> injections <;> subst_vars
        <;> try exact permutation.cons _
      · exact (permutation.trans (symm (move_head _ _ _))).cons headRight
      · exact ((permutation.trans (symm (move_head _ _ _))).cons _).trans (.swap _ _ _)
      · exact ((move_head _ _ _).trans permutation).cons headLeft
      · exact (List.Perm.swap _ _ _).trans (((move_head _ _ _).trans permutation).cons headRight)
      · exact (ih rfl rfl).swap' _ _
  | trans first second ihFirst ihSecond =>
      subst leftEq rightEq
      have member : value ∈ beforeLeft ++ value :: afterLeft :=
        Membership.mem_append.mpr (Or.inr (List.Mem.head afterLeft))
      obtain ⟨beforeMiddle, afterMiddle, equal⟩ :=
        Membership.split_of_mem ((mem_iff first value).mp member)
      cases equal
      exact (ihFirst rfl rfl).trans (ihSecond rfl rfl)

/-- Cancelling a common displayed head preserves permutation of the tails.

The original head is removed from both retained lists. No equality decision
or selected replacement occurrence is needed to transport their permutation. -/
theorem cons_inv {head : Alpha} {left right : List Alpha}
    (permutation : List.Perm (head :: left) (head :: right)) : List.Perm left right :=
  remove_same (beforeLeft := []) (beforeRight := []) permutation

/-- A permutation transports duplicate-freeness to its target list.

Each original head remains distinct from the transported tail. Adjacent
swaps retain the same two inequalities and their unchanged duplicate-free
tail, while composition transports the original certificate successively. -/
theorem nodup {left right : List Alpha} (permutation : List.Perm left right) (unique : left.Nodup) : right.Nodup := by
  induction permutation with
  | nil => exact .nil
  | cons head tail ih =>
      rcases List.pairwise_cons.mp unique with ⟨fresh, remaining⟩
      exact List.pairwise_cons.mpr ⟨fun value member => fresh value ((mem_iff tail value).mpr member), ih
        remaining⟩
  | swap first second remaining =>
      rcases List.pairwise_cons.mp unique with ⟨firstFresh, restUnique⟩
      rcases List.pairwise_cons.mp restUnique with ⟨secondFresh, tailUnique⟩
      apply List.pairwise_cons.mpr
      constructor
      · intro value member
        rcases Membership.mem_cons.mp member with equal | member
        · cases equal
          exact Ne.symm (firstFresh first List.mem_cons_self)
        · exact secondFresh value member
      · exact List.pairwise_cons.mpr ⟨fun value member => firstFresh value (List.mem_cons_of_mem _ member), tailUnique⟩
  | trans first second ihFirst ihSecond => exact ihSecond (ihFirst unique)

open Purelib.Data.List.Permutation in
/-- Duplicate-freeness of an appended list certifies its two original blocks.

The retained blocks are individually duplicate-free. Every occurrence in
the first block differs from every occurrence in the second, with the
cross-block inequality supplied by the original list's head relations. -/
theorem nodup_append_parts : ∀ {left right : List Alpha}, (left ++ right).Nodup →
    left.Nodup ∧ right.Nodup ∧ ∀ first ∈ left, ∀ second ∈ right, first ≠ second
  | [], _, unique => ⟨.nil, unique, fun _ member => (List.not_mem_nil member).elim⟩
  | head :: tail, right, unique => by
      rcases List.pairwise_cons.mp unique with ⟨headFresh, remaining⟩
      rcases nodup_append_parts remaining with ⟨tailUnique, rightUnique, cross⟩
      refine ⟨List.pairwise_cons.mpr ⟨fun value member => headFresh value (Membership.mem_append.mpr (Or.inl member)),
        tailUnique⟩,
        rightUnique, ?_⟩
      intro first member second secondMember
      rcases Membership.mem_cons.mp member with equal | member
      · cases equal
        exact headFresh second (Membership.mem_append.mpr (Or.inr secondMember))
      · exact cross first member second secondMember

/-- Duplicate-free lists with the same members retain a permutation certificate.

Membership supplies an actual split of the target at each retained source head.
Moving that occurrence to the front and using both freshness certificates
reduces the claim to the original two tails. -/
theorem of_nodup_mem_iff : ∀ {left right : List Alpha},
    left.Nodup → right.Nodup → (∀ value, value ∈ left ↔ value ∈ right) →
    List.Perm left right
  | [], right, _, _, members => by
      cases right with
      | nil => exact .nil
      | cons head tail => exact False.elim (List.not_mem_nil ((members head).mpr (List.Mem.head tail)))
  | head :: tail, right, leftUnique, rightUnique, members => by
      obtain ⟨before, after, split⟩ := Membership.split_of_mem ((members head).mp (List.Mem.head tail))
      cases split
      have moved : List.Perm (before ++ head :: after) (head :: (before ++ after)) :=
        symm (move_head head before after)
      have rightParts := List.pairwise_cons.mp (nodup moved rightUnique)
      have leftParts := List.pairwise_cons.mp leftUnique
      have tails : ∀ value, value ∈ tail ↔ value ∈ before ++ after := by
        intro value
        constructor
        · intro member
          have inRight := (mem_iff moved value).mp
            ((members value).mp (List.Mem.tail head member))
          cases inRight with
          | head => exact False.elim (leftParts.1 head member rfl)
          | tail _ retained => exact retained
        · intro member
          have inLeft := (members value).mpr ((mem_iff moved value).mpr
            (List.Mem.tail head member))
          cases inLeft with
          | head => exact False.elim (rightParts.1 head member rfl)
          | tail _ retained => exact retained
      exact (List.Perm.cons head (of_nodup_mem_iff leftParts.2 rightParts.2 tails)).trans
        (symm moved)

/-- A retained permutation preserves a product with associative commutative multiplication.

The finite product uses the supplied multiplication and unit. Explicit scalar
associativity and commutativity identify the adjacent swapped heads; composition
then transports the same original product through the intermediate list. -/
theorem prod_eq [Mul Alpha] [One Alpha]
    (mulAssoc : ∀ first second third : Alpha,
      (first * second) * third = first * (second * third))
    (mulComm : ∀ first second : Alpha, first * second = second * first)
    {left right : List Alpha} (permutation : List.Perm left right) : left.prod = right.prod := by
  induction permutation with
  | nil => rfl
  | cons head permutation ih => exact congrArg (fun value => head * value) ih
  | swap first second tail =>
      change second * (first * tail.prod) = first * (second * tail.prod)
      exact (mulAssoc second first tail.prod).symm.trans
        ((congrArg (fun value => value * tail.prod) (mulComm second first)).trans
          (mulAssoc first second tail.prod))
  | trans first second ihFirst ihSecond => exact ihFirst.trans ihSecond

/-- Every entry of a materialized finite family retains its original source index.

Membership follows the original bounded right-fold loop used by List.ofFn.
Each step prepends the original indexed value and retains the existing
accumulator, without changing the materialized family or its index bounds. -/
theorem ofFn_mem {size : Nat} (value : Fin size → Alpha) (index : Fin size) : value index ∈ List.ofFn value := by
  have cacheMember : ∀ (fuel : Nat) (bound : fuel ≤ size) (cache : List Alpha)
      {entry : Alpha}, entry ∈ cache →
        entry ∈ Fin.foldr.loop size (fun index tail => value index :: tail) fuel bound cache := by
    intro fuel
    induction fuel with
    | zero => intro bound cache entry member; exact member
    | succ fuel ih =>
        intro bound cache entry member
        change entry ∈ Fin.foldr.loop size (fun index tail => value index :: tail)
          fuel (Nat.le_of_lt bound) (value ⟨fuel, bound⟩ :: cache)
        exact ih _ _ (List.Mem.tail _ member)
  have indexedMember : ∀ (fuel : Nat) (bound : fuel ≤ size) (cache : List Alpha),
      index.val < fuel →
        value index ∈ Fin.foldr.loop size (fun index tail => value index :: tail) fuel bound cache := by
    intro fuel
    induction fuel with
    | zero =>
        intro bound cache impossible
        exact (Nat.not_lt_zero index.val impossible).elim
    | succ fuel ih =>
        intro bound cache retained
        change value index ∈ Fin.foldr.loop size (fun index tail => value index :: tail)
          fuel (Nat.le_of_lt bound) (value ⟨fuel, bound⟩ :: cache)
        by_cases last : index.val = fuel
        · have equal : (⟨fuel, bound⟩ : Fin size) = index := Fin.ext last.symm
          rw [← equal]
          exact cacheMember fuel (Nat.le_of_lt bound) _ (List.Mem.head cache)
        · exact ih _ _ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ retained) last)
  change value index ∈ Fin.foldr.loop size (fun index tail => value index :: tail)
    size (Nat.le_refl size) []
  exact indexedMember size (Nat.le_refl size) [] index.isLt

set_option genInjectivity false in
/-- Retain a list with one selected occurrence removed and its permutation certificate.

The remaining list is executable data. The stored permutation moves exactly the
requested occurrence to the front of the original list. -/
structure Extraction (needle : Alpha) (values : List Alpha) where
  /-- The original list with the selected matching occurrence removed. -/ remaining : List Alpha
  /-- Moving the selected occurrence to the front permutes the original list to this retained remainder. -/ ordering :
    List.Perm values (needle :: remaining)

constructive_injectivity Extraction

open Purelib.Data.List.Permutation in
set_option genInjectivity false in
/-- Return a certified occurrence extraction or evidence that the requested value is
absent.

Both outcomes concern the exact input list and target. Successful extraction retains
the remaining list and its ordering certificate. -/
inductive ExtractionResult (needle : Alpha) (values : List Alpha) where
  /-- The requested value has no occurrence in the original list. -/ | missing (absent : needle ∉ values)
  /-- Retain the computed remainder and its extraction permutation. -/ | found (extraction : Extraction needle values)

constructive_injectivity ExtractionResult

open Purelib.Data.List.Permutation in
/-- Scan a finite list for one occurrence and retain the certified remainder.

Decidable equality selects the first matching head. Failure proves absence from the
entire input; success preserves all remaining occurrences and their order. -/
@[expose] def extract [DecidableEq Alpha] (needle : Alpha) : (values : List Alpha) → ExtractionResult needle values
  | [] => .missing (fun member => List.not_mem_nil member)
  | head :: tail =>
      if equal : head = needle then .found ⟨tail, by cases equal; exact refl _⟩
      else
        match Permutation.extract needle tail with
        | .missing absent => .missing (by
            intro member
            rcases Membership.mem_cons.mp member with same | remaining
            · exact equal same.symm
            · exact absent remaining)
        | .found found => .found
            ⟨head :: found.remaining, (List.Perm.cons head found.ordering).trans (.swap _ _ _)⟩

/-- Retain a permutation proof between the two supplied finite lists.

The certificate refers to the exact source and target lists, preserving occurrence
multiplicity without identifying their order. -/
structure Certificate (left right : List Alpha) : Type u where
  /-- The two indexed lists have exactly the same occurrences up to permutation. -/ permutation : List.Perm left right

set_option genInjectivity false in
/-- Retain a finite obstruction to permutation of two displayed lists.

An unmatched target suffix or a missing source occurrence closes the obstruction.
Matched steps preserve the actual extraction remainder and the recursive failure
certificate. -/
inductive Invalid : List Alpha → List Alpha → Type u where
  /-- The source is exhausted while the target still contains a displayed occurrence. -/ | excess (head : Alpha) (tail :
    List Alpha) : Permutation.Invalid [] (head :: tail)
  /-- The next source occurrence is absent from the retained target list. -/ | missing (head : Alpha) (tail right : List
    Alpha) (absent : head ∉ right) : Permutation.Invalid (head :: tail) right
  /-- A matched occurrence leaves the displayed remainder with its own retained obstruction. -/ | matched (head : Alpha)
    (tail right remaining : List Alpha)
      (ordering : List.Perm right (head :: remaining)) (invalid : Permutation.Invalid tail remaining)
        : Permutation.Invalid (head :: tail) right

constructive_injectivity Invalid

open Purelib.Data.List.Permutation
/-- Every retained permutation obstruction rules out permutation of its indexed lists.

Induction through matched extraction steps transports a hypothetical permutation to
the retained remainder until the explicit excess or missing occurrence contradicts
it. -/
theorem Invalid.notPerm {left right : List Alpha} (invalid : Invalid left right) : ¬ List.Perm left right := by
  induction invalid with
  | excess head tail =>
      intro permutation
      exact Nat.noConfusion (length_eq permutation)
  | missing head tail right absent =>
      intro permutation
      exact absent ((mem_iff permutation head).mp List.mem_cons_self)
  | matched head tail right remaining ordering invalid ih =>
      intro permutation
      exact ih (cons_inv (permutation.trans ordering))

/-- Decide permutation by repeatedly extracting matching occurrences from the target
list.

Success returns a certificate for the exact input lists. Failure retains an indexed
obstruction, including each actual remainder used by the recursive finite check. -/
@[expose] def certify [DecidableEq Alpha] : (left right : List Alpha) → Except (Invalid left right) (Certificate left
  right)
  | [], [] => .ok ⟨.nil⟩
  | [], head :: tail => .error (.excess head tail)
  | head :: tail, right =>
      let rec extractHere : (values : List Alpha) →
          Except { token : Unit // head ∉ values }
            { remaining : List Alpha // List.Perm values (head :: remaining) }
        | [] => .error ⟨(), fun member => List.not_mem_nil member⟩
        | first :: rest =>
            if equal : first = head then
              .ok ⟨rest, by cases equal; exact refl _⟩
            else
              match extractHere rest with
              | .error ⟨_, absent⟩ => .error ⟨(), by
                  intro member
                  rcases Membership.mem_cons.mp member with same | remaining
                  · exact equal same.symm
                  · exact absent remaining⟩
              | .ok ⟨remaining, ordering⟩ => .ok
                  ⟨first :: remaining,
                    (List.Perm.cons first ordering).trans (.swap _ _ _)⟩
      match extractHere right with
      | .error ⟨_, absent⟩ => .error (.missing head tail right absent)
      | .ok ⟨remaining, ordering⟩ =>
          match Permutation.certify tail remaining with
          | .error invalid => .error (.matched head tail right remaining ordering invalid)
          | .ok certificate => .ok
              ⟨(List.Perm.cons head certificate.permutation).trans (symm ordering)⟩

/-- Count actual occurrences of one value in the same original finite list. -/
@[expose] def occurrenceCount [DecidableEq Alpha] (needle : Alpha) : List Alpha → Nat
  | [] => 0
  | head :: tail => if head = needle then occurrenceCount needle tail + 1 else occurrenceCount needle tail

/-- Count the requested value before an actual bounded list position. -/
@[expose] def occurrenceBefore [DecidableEq Alpha] (needle : Alpha) : List Alpha → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | head :: tail, index + 1 =>
      if head = needle then occurrenceBefore needle tail index + 1 else occurrenceBefore needle tail index

/-- Original occurrence counts are preserved by the supplied finite permutation proof. -/
private theorem occurrenceCount_eq [DecidableEq Alpha] (needle : Alpha) {left right : List Alpha}
    (ordered : List.Perm left right) : occurrenceCount needle left = occurrenceCount needle right := by
  induction ordered with
  | nil => rfl
  | cons head _ retained =>
      dsimp only [occurrenceCount]
      by_cases same : head = needle
      · rewrite [ite_eq_left same, ite_eq_left same, retained]
        rfl
      · rewrite [ite_eq_right same, ite_eq_right same]
        exact retained
  | swap first second tail =>
      dsimp only [occurrenceCount]
      by_cases firstSame : first = needle <;> by_cases secondSame : second = needle
      · simp only [ite_eq_left firstSame, ite_eq_left secondSame, -eq_self, -iff_self]
        rfl
      · simp only [ite_eq_left firstSame, ite_eq_right secondSame, -eq_self, -iff_self]
        rfl
      · simp only [ite_eq_right firstSame, ite_eq_left secondSame, -eq_self, -iff_self]
        rfl
      · simp only [ite_eq_right firstSame, ite_eq_right secondSame, -eq_self, -iff_self]
        rfl
  | trans _ _ first last => exact first.trans last

/-- A bounded actual value has a strictly smaller preceding-occurrence rank than its full count. -/
private theorem occurrenceBefore_lt [DecidableEq Alpha] (needle : Alpha) :
    ∀ (values : List Alpha) (index : Fin values.length), values.get index = needle →
      occurrenceBefore needle values index.val < occurrenceCount needle values
  | [], index, _ => Fin.elim0 index
  | head :: tail, index, reading => by
      revert reading
      refine Fin.cases ?_ ?_ index
      · intro reading
        change head = needle at reading
        dsimp only [occurrenceBefore, occurrenceCount]
        rewrite [ite_eq_left reading]
        exact Nat.zero_lt_succ _
      · intro next reading
        change tail.get next = needle at reading
        have retained := occurrenceBefore_lt needle tail next reading
        change (if head = needle then occurrenceBefore needle tail next.val + 1
          else occurrenceBefore needle tail next.val) < occurrenceCount needle (head :: tail)
        dsimp only [occurrenceCount]
        by_cases same : head = needle
        · rewrite [ite_eq_left same, ite_eq_left same]
          exact Nat.succ_lt_succ retained
        · rewrite [ite_eq_right same, ite_eq_right same]
          exact retained

/-- Select the original bounded position of one numbered occurrence by actual list recursion. -/
@[expose] def occurrenceSelect [DecidableEq Alpha] (needle : Alpha) :
    (values : List Alpha) → (ordinal : Nat) → ordinal < occurrenceCount needle values → Fin values.length
  | [], ordinal, bound => False.elim (Nat.not_lt_zero ordinal bound)
  | head :: tail, ordinal, bound =>
      if same : head = needle then
        if first : ordinal = 0 then 0
        else
          have remaining : ordinal - 1 < occurrenceCount needle tail := by
            dsimp only [occurrenceCount] at bound
            rewrite [ite_eq_left same] at bound
            omega0
          (occurrenceSelect needle tail (ordinal - 1) remaining).succ
      else
        have remaining : ordinal < occurrenceCount needle tail := by
          dsimp only [occurrenceCount] at bound
          rewrite [ite_eq_right same] at bound
          exact bound
        (occurrenceSelect needle tail ordinal remaining).succ

/-- The selected actual list position contains the requested original value. -/
private theorem occurrenceSelect_value [DecidableEq Alpha] (needle : Alpha) :
    ∀ (values : List Alpha) (ordinal : Nat) (bound : ordinal < occurrenceCount needle values),
      values.get (occurrenceSelect needle values ordinal bound) = needle
  | [], ordinal, bound => False.elim (Nat.not_lt_zero ordinal bound)
  | head :: tail, ordinal, bound => by
      dsimp only [occurrenceSelect]
      by_cases same : head = needle
      · rewrite [dite_eq_left same]
        by_cases first : ordinal = 0
        · rewrite [dite_eq_left first]
          exact same
        · rewrite [dite_eq_right first]
          exact occurrenceSelect_value needle tail _ _
      · rewrite [dite_eq_right same]
        exact occurrenceSelect_value needle tail _ _

/-- The selected original position retains exactly the requested duplicate-occurrence rank. -/
private theorem occurrenceSelect_before [DecidableEq Alpha] (needle : Alpha) :
    ∀ (values : List Alpha) (ordinal : Nat) (bound : ordinal < occurrenceCount needle values),
      occurrenceBefore needle values (occurrenceSelect needle values ordinal bound).val = ordinal
  | [], ordinal, bound => False.elim (Nat.not_lt_zero ordinal bound)
  | head :: tail, ordinal, bound => by
      dsimp only [occurrenceSelect]
      by_cases same : head = needle
      · rewrite [dite_eq_left same]
        by_cases first : ordinal = 0
        · rewrite [dite_eq_left first]
          exact first.symm
        · rewrite [dite_eq_right first]
          dsimp only [Fin.val_succ, occurrenceBefore]
          rewrite [ite_eq_left same, occurrenceSelect_before needle tail]
          omega0
      · rewrite [dite_eq_right same]
        dsimp only [Fin.val_succ, occurrenceBefore]
        rewrite [ite_eq_right same]
        exact occurrenceSelect_before needle tail _ _

/-- Equal requested occurrence ordinals retain the same original bounded selection. -/
private theorem occurrenceSelect_congr [DecidableEq Alpha] (needle : Alpha) (values : List Alpha)
    (first last : Nat) (firstBound : first < occurrenceCount needle values)
    (lastBound : last < occurrenceCount needle values) (same : first = last) :
    occurrenceSelect needle values first firstBound = occurrenceSelect needle values last lastBound := by
  cases same
  rfl

/-- Selecting the original value's actual preceding-occurrence rank recovers its same bounded position. -/
private theorem occurrenceSelect_index [DecidableEq Alpha] (needle : Alpha) :
    ∀ (values : List Alpha) (index : Fin values.length) (reading : values.get index = needle),
      occurrenceSelect needle values (occurrenceBefore needle values index.val)
        (occurrenceBefore_lt needle values index reading) = index
  | [], index, _ => Fin.elim0 index
  | head :: tail, index, reading => by
      revert reading
      refine Fin.cases ?_ ?_ index
      · intro reading
        change head = needle at reading
        change occurrenceSelect needle (head :: tail) 0 _ = 0
        dsimp only [occurrenceSelect]
        rewrite [dite_eq_left reading, dite_eq_left (rfl : (0 : Nat) = 0)]
        rfl
      · intro next reading
        change tail.get next = needle at reading
        have retained := occurrenceSelect_index needle tail next reading
        change occurrenceSelect needle (head :: tail)
          (if head = needle then occurrenceBefore needle tail next.val + 1
            else occurrenceBefore needle tail next.val) _ = next.succ
        by_cases same : head = needle
        · have paid : occurrenceBefore needle tail next.val + 1 < occurrenceCount needle (head :: tail) := by
            dsimp only [occurrenceCount]
            rewrite [ite_eq_left same]
            exact Nat.succ_lt_succ (occurrenceBefore_lt needle tail next reading)
          have transport := occurrenceSelect_congr needle (head :: tail)
            (if head = needle then occurrenceBefore needle tail next.val + 1
              else occurrenceBefore needle tail next.val)
            (occurrenceBefore needle tail next.val + 1)
            (occurrenceBefore_lt needle (head :: tail) next.succ reading) paid (ite_eq_left same)
          apply transport.trans
          dsimp only [occurrenceSelect]
          rewrite [dite_eq_left same, dite_eq_right (Nat.succ_ne_zero _)]
          exact congrArg Fin.succ retained
        · have paid : occurrenceBefore needle tail next.val < occurrenceCount needle (head :: tail) := by
            dsimp only [occurrenceCount]
            rewrite [ite_eq_right same]
            exact occurrenceBefore_lt needle tail next reading
          have transport := occurrenceSelect_congr needle (head :: tail)
            (if head = needle then occurrenceBefore needle tail next.val + 1
              else occurrenceBefore needle tail next.val)
            (occurrenceBefore needle tail next.val)
            (occurrenceBefore_lt needle (head :: tail) next.succ reading) paid (ite_eq_right same)
          apply transport.trans
          dsimp only [occurrenceSelect]
          rewrite [dite_eq_right same]
          exact congrArg Fin.succ retained

/-- Match one original bounded occurrence to the same numbered value occurrence in the retained target list. -/
@[expose] def matchingIndex [DecidableEq Alpha] (left right : List Alpha) (ordered : List.Perm left right)
    (index : Fin left.length) : Fin right.length :=
  let needle := left.get index
  let ordinal := occurrenceBefore needle left index.val
  have bound : ordinal < occurrenceCount needle right := by
    have counts := occurrenceCount_eq needle ordered
    rewrite [← counts]
    exact occurrenceBefore_lt needle left index rfl
  occurrenceSelect needle right ordinal bound

/-- The matched occurrence retains the same original value in both ordered lists. -/
private theorem matchingIndex_value [DecidableEq Alpha] (left right : List Alpha) (ordered : List.Perm left right)
    (index : Fin left.length) : right.get (matchingIndex left right ordered index) = left.get index :=
  occurrenceSelect_value _ right _ _

/-- Matching retains the original duplicate-occurrence rank in the two actual ordered lists. -/
private theorem matchingIndex_before [DecidableEq Alpha] (left right : List Alpha) (ordered : List.Perm left right)
    (index : Fin left.length) :
    occurrenceBefore (left.get index) right (matchingIndex left right ordered index).val =
      occurrenceBefore (left.get index) left index.val :=
  occurrenceSelect_before _ right _ _

/-- An original value and its duplicate-occurrence rank identify one bounded position in the same list. -/
private theorem occurrence_index_unique [DecidableEq Alpha] (needle : Alpha) (values : List Alpha)
    (first last : Fin values.length) (firstValue : values.get first = needle)
    (lastValue : values.get last = needle)
    (same : occurrenceBefore needle values first.val = occurrenceBefore needle values last.val) : first = last := by
  have selected := occurrenceSelect_congr needle values _ _
    (occurrenceBefore_lt needle values first firstValue) (occurrenceBefore_lt needle values last lastValue) same
  exact (occurrenceSelect_index needle values first firstValue).symm.trans
    (selected.trans (occurrenceSelect_index needle values last lastValue))

/-- Matching an actual retained value occurrence in both directions recovers its same original bounded index. -/
theorem matchingIndex_inverse [DecidableEq Alpha] (left right : List Alpha) (ordered : List.Perm left right)
    (index : Fin left.length) :
    matchingIndex right left (symm ordered) (matchingIndex left right ordered index) = index := by
  let next := matchingIndex left right ordered index
  let previous := matchingIndex right left (symm ordered) next
  have nextValue : right.get next = left.get index := matchingIndex_value left right ordered index
  have previousValue : left.get previous = right.get next := matchingIndex_value right left (symm ordered) next
  have previousRank := matchingIndex_before right left (symm ordered) next
  have nextRank := matchingIndex_before left right ordered index
  have same : occurrenceBefore (left.get index) left previous.val =
      occurrenceBefore (left.get index) right next.val :=
    (congrArg (fun needle => occurrenceBefore needle left previous.val) nextValue).symm.trans
      (previousRank.trans (congrArg (fun needle => occurrenceBefore needle right next.val) nextValue))
  exact occurrence_index_unique (left.get index) left previous index (previousValue.trans nextValue) rfl
    (same.trans nextRank)

/-- Construct the original bounded bijection between two genuinely permuted ordered occurrence lists.

Executable equality decisions match the same duplicate-occurrence rank in
the retained source and target. The supplied finite permutation proves
only count sufficiency; no proof is eliminated into the constructed index
data. Both inverse maps retain the original lists and recover every actual
occurrence separately, including equal repeated values.
-/
@[expose] def bijection [DecidableEq Alpha] (left right : List Alpha) (ordered : List.Perm left right) :
    Purelib.Data.Fin.Bijection left.length right.length :=
  { forward := matchingIndex left right ordered
    backward := matchingIndex right left (symm ordered)
    backward_forward := matchingIndex_inverse left right ordered
    forward_backward := matchingIndex_inverse right left (symm ordered) }

/-- The constructed original occurrence bijection preserves the actual list value at every supplied source index. -/
theorem bijection_value [DecidableEq Alpha] (left right : List Alpha) (ordered : List.Perm left right)
    (index : Fin left.length) : right.get ((bijection left right ordered).forward index) = left.get index :=
  matchingIndex_value left right ordered index

end Purelib.Data.List.Permutation

end
