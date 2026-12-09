module

public import Purelib.LinearAlgebra.LinearProgramming.BasisSelection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.FilterMap
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup

/-! Finite enumeration, lookup, and row-order invariance of strictly feasible symbolic bases. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.List

variable {m n : Nat} {p : Program m n}

set_option genInjectivity false in
/-- A feasible basis together with the inverse used to construct its dictionary. -/
structure FeasibleBasis (p : Program m n) where
  /-- Sorted basic variables in original program coordinates. -/
  key : Basis m n
  /-- The retained inverse of exactly these columns. -/
  frame : BasisInverse p key
  /-- All symbolic basic coordinates are strictly positive. -/
  positive : ∀ i, lexPos (frame.perturbation i)

private theorem Dictionary.perturbation_of_label (D : Dictionary p m) {B : Basis m n} (F : BasisInverse p B)
    (same : D.key = B) {i t : Fin m} (label : D.tableau.basis i = B.label t) (k : Fin (m + 1)) :
    D.tableau.perturbation i k = F.perturbation t k := by
  subst B
  have rows := D.canonical.injective (label.trans (D.orderedRow t).property.symm)
  exact (congrArg (fun j => D.tableau.perturbation j k) rows).trans (D.perturbation_read F t k)

namespace FeasibleBasis

/-- Reconstruct the dictionary using the retained inverse without repeating the determinant test. -/
def dictionary (b : FeasibleBasis p) : PerturbedDictionary p := b.frame.dictionary b.positive

/-- The reconstructed dictionary has the stored labels in their original sorted order. -/
theorem label (b : FeasibleBasis p) (i : Fin m) : b.dictionary.base.tableau.basis i = b.key.label i :=
  b.frame.dictionary_label b.positive i

/-- Sorting the dictionary's basic labels gives the original key. -/
theorem dictionary_key (b : FeasibleBasis p) : b.dictionary.base.key = b.key := by
  apply Basis.eq_of_members
  intro j
  constructor
  · intro mem
    obtain ⟨i, hi⟩ := (b.dictionary.base.tableau.mem_basisSet b.dictionary.base.canonical j).mp mem
    exact ((b.label i).symm.trans hi) ▸ b.key.contains_label i
  · intro mem
    exact (b.dictionary.base.tableau.mem_basisSet b.dictionary.base.canonical j).mpr
      ⟨b.key.position j mem, (b.label _).trans (b.key.label_position mem)⟩

section Reordering

variable (b : FeasibleBasis p) (D : PerturbedDictionary p) (same : D.base.key = b.key)
include same

private theorem coords {i t : Fin m} (label : D.base.tableau.basis i = b.key.label t) (k : Fin (m + 1)) :
    D.base.tableau.perturbation i k = b.dictionary.base.tableau.perturbation t k :=
  (D.base.perturbation_of_label b.frame same label k).trans
    (b.dictionary.base.perturbation_of_label b.frame b.dictionary_key (b.label t) k).symm

private theorem coeff {i t : Fin m} (label : D.base.tableau.basis i = b.key.label t) (e : Fin n) :
    D.base.tableau.matrix i e = b.dictionary.base.tableau.matrix t e :=
  (D.base.represents.matrix i e).trans ((sumFin_congr fun k =>
    congrArg (fun v => v * p.matrix k e) (b.coords D same label k.succ)).trans
      (b.dictionary.base.represents.matrix t e).symm)

private theorem ratio {i t : Fin m} (label : D.base.tableau.basis i = b.key.label t) (e : Fin n) (k : Fin (m + 1)) :
    LexRHS.ratio D.base.tableau.perturbation (fun j => D.base.tableau.matrix j e) i k =
      LexRHS.ratio b.dictionary.base.tableau.perturbation (fun j => b.dictionary.base.tableau.matrix j e) t k :=
  congrArg₂ (· * ·) (congrArg (fun v : Rational => v⁻¹) (b.coeff D same label e)) (b.coords D same label k)

/-- A sorted basis representative and any dictionary with those same columns select the same leaving variable. -/
theorem leaving_label (e : Fin n)
    (l : LexRHS.LeavingRow D.base.tableau.perturbation (fun i => D.base.tableau.matrix i e))
    (r : LexRHS.LeavingRow b.dictionary.base.tableau.perturbation (fun i => b.dictionary.base.tableau.matrix i e)) :
    D.base.tableau.basis l.index = b.key.label r.index := by
  let x := D.base.tableau.basis l.index
  have memX : x ∈ b.key.val := same ▸ (D.base.tableau.mem_basisSet D.base.canonical x).mpr ⟨l.index, rfl⟩
  let t := b.key.position x memX
  have X : D.base.tableau.basis l.index = b.key.label t := (b.key.label_position memX).symm
  have memY : b.key.label r.index ∈ D.base.key.val := same.symm ▸ b.key.contains_label r.index
  let j := D.base.basicRow (b.key.label r.index) memY
  have Y := j.property
  by_cases eq : t = r.index
  · exact X.trans (congrArg b.key.label eq)
  · have diff : j.val ≠ l.index := fun h => eq (b.key.label_injective
        (X.symm.trans ((congrArg D.base.tableau.basis h.symm).trans Y)))
    have lt := l.strict j.val diff (r.positive.trans_eq (b.coeff D same Y e).symm)
    have gt := r.strict t eq (l.positive.trans_eq (b.coeff D same X e))
    exact (LexOrder.irrefl _ (LexOrder.trans (LexOrder.congr (b.ratio D same X e) (b.ratio D same Y e) lt) gt)).elim

end Reordering

private def retain {B : Basis m n} : BasisSelection p B → Option (FeasibleBasis p)
  | .accepted F pos => some ⟨B, F, pos⟩
  | .singular _ | .rejected .. => none

private theorem retains_key {B : Basis m n} {b : FeasibleBasis p} (d : BasisSelection p B)
    (h : retain d = some b) : b.key = B := by
  cases d with
  | accepted F pos => exact congrArg FeasibleBasis.key (Option.some.inj h).symm
  | singular _ => exact nomatch h
  | rejected _ _ _ => exact nomatch h

private def enumerate (p : Program m n) (bs : List (Basis m n)) : List (FeasibleBasis p) :=
  bs.filterMap (fun B => retain (selectBasis p B))

private theorem keys_subset (bs : List (Basis m n)) {B : Basis m n}
    (h : B ∈ (enumerate p bs).map FeasibleBasis.key) : B ∈ bs := by
  obtain ⟨b, member, rfl⟩ := Map.mem_map.mp h
  obtain ⟨k, present, eq⟩ := FilterMap.mem_filterMap.mp member
  exact (retains_key _ eq).symm ▸ present

private theorem unique (bs : List (Basis m n)) (distinct : bs.Nodup) :
    ((enumerate p bs).map FeasibleBasis.key).Nodup := by
  induction bs with
  | nil => exact List.Pairwise.nil
  | cons B bs ih =>
    obtain ⟨fresh, rest⟩ := List.pairwise_cons.mp distinct
    unfold enumerate
    cases found : retain (selectBasis p B) with
    | none => rw [FilterMap.filterMap_cons_none (function := fun k => retain (selectBasis p k)) found]; exact ih rest
    | some b =>
      rw [FilterMap.filterMap_cons_some (function := fun k => retain (selectBasis p k)) found, List.map_cons]
      exact .cons (fun a mem same => fresh a (keys_subset bs mem) ((retains_key _ found).symm.trans same)) (ih rest)

end FeasibleBasis

set_option genInjectivity false in
/-- An indexed enumeration of the feasible bases of one rational program. -/
structure FeasibleBases (p : Program m n) where
  /-- The inverse-bearing entries are retained in Pascal enumeration order. -/
  entries : List (FeasibleBasis p)
  /-- Sorted labels at the corresponding positions, used for dictionary lookup. -/
  keys : List (Basis m n)
  /-- The keys refer to these exact retained entries. -/
  keys_eq : keys = entries.map FeasibleBasis.key
  /-- Each key identifies a unique entry. -/
  distinct : keys.Nodup
  /-- Every attainable perturbed dictionary has a representative. -/
  complete : ∀ D : PerturbedDictionary p, D.base.key ∈ keys

namespace FeasibleBases

/-- Test every sorted basis once, retaining exactly the bases with positive symbolic rows. -/
def ofProgram (p : Program m n) : FeasibleBases p :=
  let entries := FeasibleBasis.enumerate p (allBases m n)
  { entries, keys := entries.map FeasibleBasis.key, keys_eq := rfl
    distinct := FeasibleBasis.unique _ (allBases_nodup m n)
    complete := fun D => by
      obtain ⟨F, pos, eq⟩ := D.exists_accepted (selectBasis p D.base.key)
      apply Map.mem_map.mpr
      refine ⟨⟨D.base.key, F, pos⟩, FilterMap.mem_filterMap.mpr ⟨D.base.key, mem_allBases _, ?_⟩, rfl⟩
      rw [eq]
      rfl }

variable (S : FeasibleBases p)

/-- Read the cached inverse-bearing entry at a bounded index. -/
def entry (i : Fin S.keys.length) : FeasibleBasis p :=
  S.entries[i.val]'(Nat.lt_of_lt_of_eq i.isLt (S.keys_eq ▸ Map.length_map _ _))

private theorem entry_key (i : Fin S.keys.length) : (S.entry i).key = S.keys[i.val]'i.isLt := by
  have mapped := Map.getElem_map FeasibleBasis.key S.entries i.val
    (Nat.lt_of_lt_of_eq i.isLt (S.keys_eq ▸ Map.length_map _ _))
    (Nat.lt_of_lt_of_eq i.isLt (congrArg List.length S.keys_eq))
  exact mapped.symm.trans (by cases S with | mk entries keys eq _ _ => cases eq; rfl)

/-- Locate the unique position of a possibly reordered dictionary. -/
def locate (D : PerturbedDictionary p) : Fin S.keys.length :=
  Membership.indexOf D.base.key S.keys (S.complete D)

/-- The selected entry carries exactly the supplied dictionary's basic labels. -/
theorem locate_key (D : PerturbedDictionary p) : (S.entry (S.locate D)).key = D.base.key :=
  (S.entry_key _).trans (Membership.indexOf_getElem D.base.key S.keys _)

/-- Equal basic labels identify the same finite position. -/
theorem index_injective {i j : Fin S.keys.length} (same : (S.entry i).key = (S.entry j).key) : i = j :=
  Fin.ext (Nodup.getElem_index_injective S.distinct i.isLt j.isLt
    ((S.entry_key i).symm.trans (same.trans (S.entry_key j))))

end FeasibleBases

end Purelib.LinearAlgebra.LinearProgramming

end
