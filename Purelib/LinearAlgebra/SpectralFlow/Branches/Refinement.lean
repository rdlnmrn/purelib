module

public import Purelib.Data.Relation.Refinement
public import Purelib.LinearAlgebra.SpectralFlow.Branches.Fibre
import Purelib.Tactic.QuotientFreeOmega

/-!
# Budget refinement of pointwise Hermitian eigenvalue fibres

Constructs `SpectralPartition.refine` and `SpectralPartition.refineMorphism`,
realizing budget refinement of pointwise Hermitian eigenvalue fibres as a
`Purelib.Data.Relation.Refinement` in which every finer candidate lies
inside a unique parent candidate and multiplicities are conserved across every
continuation list.
-/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Branches

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Relation
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix.Hermitian

/-! ## 1. Interval-containment continuation predicate -/

/-- Continuation relation for budget refinement: the finer enclosure lies inside the coarser one. -/
structure WindowContains (oldCand newCand : EigenvalueCandidate) : Prop where
  /-- Coarser lower endpoint bounds finer lower endpoint from below. -/
  lower_le : oldCand.lower ≤ newCand.lower
  /-- Finer upper endpoint is bounded above by coarser upper endpoint. -/
  upper_le : newCand.upper ≤ oldCand.upper

/-- Reflexivity of `WindowContains`. -/
theorem WindowContains.refl (cand : EigenvalueCandidate) : WindowContains cand cand :=
  ⟨_root_.le_refl _, _root_.le_refl _⟩

/-- Transitivity of `WindowContains`. -/
theorem WindowContains.trans {a b c : EigenvalueCandidate}
    (ab : WindowContains a b) (bc : WindowContains b c) : WindowContains a c :=
  ⟨ab.lower_le.trans bc.lower_le, bc.upper_le.trans ab.upper_le⟩

/-! ## 2. Window-list refinement and index-block accounting -/

/-- Refine every window in a list by `extraDepth` bisection steps and concatenate. -/
@[expose] def refineWindowList {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) : List (CertifiedWindow A hA) → List (CertifiedWindow A hA)
  | [] => []
  | w :: ws => bisectWindow A hA extraDepth w ++ refineWindowList A hA extraDepth ws

/-- `refineWindowList` preserves `OrderedInBounds`. -/
theorem refineWindowList_ordered {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) {lo hi : Rational} {ws : List (CertifiedWindow A hA)}
    (hOrd : OrderedInBounds lo hi ws) :
    OrderedInBounds lo hi (refineWindowList A hA extraDepth ws) := by
  induction ws generalizing lo with
  | nil => exact hOrd
  | cons w ws ih =>
      unfold refineWindowList
      exact orderedInBounds_append
        (orderedInBounds_widen hOrd.1 (_root_.le_refl _) (bisectWindow_ordered A hA extraDepth w))
        (ih hOrd.2)

/-- `refineWindowList` preserves total multiplicity. -/
theorem refineWindowList_multiplicity {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) (ws : List (CertifiedWindow A hA)) :
    windowListMultiplicity (refineWindowList A hA extraDepth ws) = windowListMultiplicity ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      unfold refineWindowList
      rw [windowListMultiplicity_append, bisectWindow_multiplicity, ih]
      rfl

/-- Starting index in `refineWindowList` of the block produced from parent index `idx`. -/
@[expose] def refineBlockOffset {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) : List (CertifiedWindow A hA) → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | w :: ws, k + 1 => (bisectWindow A hA extraDepth w).length + refineBlockOffset A hA extraDepth ws k

/-- Length of the refined block produced from parent window `i`. -/
@[expose] def refineBlockLength {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) (ws : List (CertifiedWindow A hA)) (i : Fin ws.length) : Nat :=
  (bisectWindow A hA extraDepth (ws[i.val])).length

/-- Every refined block lies within `(refineWindowList A hA extraDepth ws).length`. -/
theorem refineBlock_end_le {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) (ws : List (CertifiedWindow A hA)) (i : Fin ws.length) :
    refineBlockOffset A hA extraDepth ws i.val + refineBlockLength A hA extraDepth ws i ≤
      (refineWindowList A hA extraDepth ws).length := by
  induction ws with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          unfold refineBlockOffset refineBlockLength refineWindowList
          rw [List.length_append, Nat.zero_add]
          exact Nat.le_add_right _ _
      | succ k =>
          have hSub := ih ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
          unfold refineBlockOffset refineBlockLength refineWindowList
          rw [List.length_append]
          change (bisectWindow A hA extraDepth w).length +
              refineBlockOffset A hA extraDepth ws k +
              (bisectWindow A hA extraDepth (ws[k]'(Nat.lt_of_succ_lt_succ hiv))).length ≤ _
          change refineBlockOffset A hA extraDepth ws k +
              (bisectWindow A hA extraDepth (ws[k]'(Nat.lt_of_succ_lt_succ hiv))).length ≤ _ at hSub
          omega0

/-- Blocks for strictly earlier parents end before blocks for later parents start. -/
theorem refineBlock_disjoint {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) (ws : List (CertifiedWindow A hA)) {i j : Fin ws.length}
    (hLt : i.val < j.val) :
    refineBlockOffset A hA extraDepth ws i.val + refineBlockLength A hA extraDepth ws i ≤
      refineBlockOffset A hA extraDepth ws j.val := by
  induction ws with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      cases iv with
      | zero =>
          cases jv with
          | zero => exact (Nat.lt_irrefl 0 hLt).elim
          | succ j' =>
              unfold refineBlockOffset refineBlockLength
              rw [Nat.zero_add]
              exact Nat.le_add_right _ _
      | succ i' =>
          cases jv with
          | zero => exact (Nat.not_lt_zero _ hLt).elim
          | succ j' =>
              have hSub := ih (i := ⟨i', Nat.lt_of_succ_lt_succ hiv⟩)
                (j := ⟨j', Nat.lt_of_succ_lt_succ hjv⟩) (Nat.lt_of_succ_lt_succ hLt)
              unfold refineBlockOffset refineBlockLength
              change (bisectWindow A hA extraDepth w).length +
                  refineBlockOffset A hA extraDepth ws i' +
                  (bisectWindow A hA extraDepth (ws[i']'(Nat.lt_of_succ_lt_succ hiv))).length ≤
                (bisectWindow A hA extraDepth w).length + refineBlockOffset A hA extraDepth ws j'
              change refineBlockOffset A hA extraDepth ws i' +
                  (bisectWindow A hA extraDepth (ws[i']'(Nat.lt_of_succ_lt_succ hiv))).length ≤
                refineBlockOffset A hA extraDepth ws j' at hSub
              omega0

/-- Indexing into `refineWindowList` at `offset + rel` reads the `rel`-th element of parent `i`'s block. -/
theorem refineWindowList_getElem_block {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) (ws : List (CertifiedWindow A hA)) (i : Fin ws.length)
    (rel : Nat) (hRel : rel < refineBlockLength A hA extraDepth ws i)
    (hBound : refineBlockOffset A hA extraDepth ws i.val + rel <
      (refineWindowList A hA extraDepth ws).length) :
    (refineWindowList A hA extraDepth ws)[refineBlockOffset A hA extraDepth ws i.val + rel]'hBound =
      (bisectWindow A hA extraDepth (ws[i.val]))[rel]'hRel := by
  induction ws with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          let xs := bisectWindow A hA extraDepth w
          let ys := refineWindowList A hA extraDepth ws
          have hRel' : rel < xs.length := hRel
          have hBound' : 0 + rel < (xs ++ ys).length := hBound
          have hPos : 0 + rel < xs.length := by rw [Nat.zero_add]; exact hRel'
          have hL : (xs ++ ys)[0 + rel]'hBound' = xs[0 + rel]'hPos :=
            listGetElem_append_left xs ys hPos hBound'
          have hEq : xs[0 + rel]'hPos = xs[rel]'hRel' := by congr 1; omega0
          exact hL.trans hEq
      | succ k =>
          let i' : Fin ws.length := ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
          let xs := bisectWindow A hA extraDepth w
          let ys := refineWindowList A hA extraDepth ws
          let off := refineBlockOffset A hA extraDepth ws k
          have hBound' : xs.length + off + rel < (xs ++ ys).length := hBound
          have hGe : xs.length ≤ xs.length + off + rel := by omega0
          have hRight : xs.length + off + rel - xs.length < ys.length := by
            have hLen : xs.length + off + rel < xs.length + ys.length := List.length_append ▸ hBound'
            omega0
          have hR : (xs ++ ys)[xs.length + off + rel]'hBound' =
              ys[xs.length + off + rel - xs.length]'hRight :=
            listGetElem_append_right xs ys hGe hBound' hRight
          have hSubBound : off + rel < ys.length := by
            have hLen : xs.length + off + rel < xs.length + ys.length := List.length_append ▸ hBound'
            omega0
          have hIdxEq : ys[xs.length + off + rel - xs.length]'hRight = ys[off + rel]'hSubBound := by
            congr 1; omega0
          exact (hR.trans hIdxEq).trans (ih i' hRel hSubBound)

/-- Locate the parent index `i` and within-block offset `rel` for any index in `refineWindowList`. -/
@[expose] def locateParent {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) :
    (ws : List (CertifiedWindow A hA)) →
    (idx : Fin (refineWindowList A hA extraDepth ws).length) →
    { p : Fin ws.length × Nat //
      p.2 < refineBlockLength A hA extraDepth ws p.1 ∧
      idx.val = refineBlockOffset A hA extraDepth ws p.1.val + p.2 }
  | [], idx => Fin.elim0 idx
  | w :: ws, idx =>
      let L := (bisectWindow A hA extraDepth w).length
      if hLeft : idx.val < L then
        ⟨(⟨0, Nat.succ_pos _⟩, idx.val), hLeft, by unfold refineBlockOffset; omega0⟩
      else
        have hGe : L ≤ idx.val := Nat.le_of_not_lt hLeft
        have hSubLt : idx.val - L < (refineWindowList A hA extraDepth ws).length := by
          have hLen := idx.isLt
          unfold refineWindowList at hLen
          rw [List.length_append] at hLen
          dsimp only [L] at hLen hGe
          omega0
        let sub := locateParent A hA extraDepth ws ⟨idx.val - L, hSubLt⟩
        ⟨(⟨sub.val.1.val + 1, Nat.succ_lt_succ sub.val.1.isLt⟩, sub.val.2),
          sub.property.1, by
            have hEq := sub.property.2
            unfold refineBlockOffset
            dsimp only [L] at hGe hEq ⊢
            omega0⟩

/-- `prefixMultiplicity` over `refineWindowList` at `offset + rel` decomposes cleanly. -/
theorem prefixMultiplicity_refineWindowList {n : Nat} (A : SquareMatrix Canonical n) (hA : IsHermitian A)
    (extraDepth : Nat) (ws : List (CertifiedWindow A hA)) (i : Fin ws.length)
    (rel : Nat) (hRel : rel < refineBlockLength A hA extraDepth ws i) :
    prefixMultiplicity (refineWindowList A hA extraDepth ws)
        (refineBlockOffset A hA extraDepth ws i.val + rel) =
      prefixMultiplicity ws i.val + prefixMultiplicity (bisectWindow A hA extraDepth (ws[i.val])) rel := by
  induction ws with
  | nil => exact Fin.elim0 i
  | cons w ws ih =>
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          let xs := bisectWindow A hA extraDepth w
          let ys := refineWindowList A hA extraDepth ws
          have hRel' : rel < xs.length := hRel
          change prefixMultiplicity (xs ++ ys) (0 + rel) =
            prefixMultiplicity (w :: ws) 0 + prefixMultiplicity xs rel
          rw [Nat.zero_add, prefixMultiplicity_append_left xs ys hRel']
          have hPref0 : prefixMultiplicity (w :: ws) 0 = 0 := by
            unfold prefixMultiplicity
            exact (sumFinNat_congr fun j => ite_eq_right (Nat.not_lt_zero _)).trans sumFinNat_zero
          rw [hPref0, Nat.zero_add]
      | succ k =>
          let i' : Fin ws.length := ⟨k, Nat.lt_of_succ_lt_succ hiv⟩
          let xs := bisectWindow A hA extraDepth w
          let ys := refineWindowList A hA extraDepth ws
          let off := refineBlockOffset A hA extraDepth ws k
          change prefixMultiplicity (xs ++ ys) (xs.length + off + rel) =
            prefixMultiplicity (w :: ws) (k + 1) +
              prefixMultiplicity (bisectWindow A hA extraDepth (ws[i'.val])) rel
          have hAssoc : xs.length + off + rel = xs.length + (off + rel) := by omega0
          rw [hAssoc, prefixMultiplicity_append_right xs ys (off + rel),
            bisectWindow_multiplicity A hA extraDepth w, ih i' hRel]
          have hPrefSucc : prefixMultiplicity (w :: ws) (k + 1) =
              w.candidate.multiplicity + prefixMultiplicity ws k := by
            unfold prefixMultiplicity
            change (if 0 < k + 1 then w.candidate.multiplicity else 0) +
                sumFinNat (fun j : Fin ws.length =>
                  if j.succ.val < k + 1 then ((w :: ws)[j.succ.val]).candidate.multiplicity else 0) =
              w.candidate.multiplicity +
                sumFinNat (fun j : Fin ws.length =>
                  if j.val < k then (ws[j.val]).candidate.multiplicity else 0)
            rw [ite_eq_left (Nat.succ_pos _)]
            congr 1
            apply sumFinNat_congr
            intro j
            by_cases h : j.val < k
            · rw [ite_eq_left (by change j.val + 1 < k + 1; omega0), ite_eq_left h]; rfl
            · rw [ite_eq_right (by change ¬ j.val + 1 < k + 1; omega0), ite_eq_right h]
          rw [hPrefSucc]
          dsimp only [i']
          omega0

/-! ## 3. `SpectralPartition.refine` and `Relation.Refinement` -/

/-- Build a contiguous list of `Fin m` indices `[start, start + 1, ..., start + len - 1]`. -/
@[expose] def finRangeSlice (m start : Nat) : (len : Nat) → start + len ≤ m → List (Fin m)
  | 0, _ => []
  | len + 1, hBound =>
      ⟨start, by omega0⟩ :: finRangeSlice m (start + 1) len (by omega0)

/-- Membership characterization of `finRangeSlice`. -/
theorem mem_finRangeSlice {m start len : Nat} (hBound : start + len ≤ m) (x : Fin m) :
    x ∈ finRangeSlice m start len hBound ↔ start ≤ x.val ∧ x.val < start + len := by
  induction len generalizing start with
  | zero =>
      constructor
      · intro h; cases h
      · intro ⟨h1, h2⟩
        rw [Nat.add_zero] at h2
        exact (Nat.not_lt.mpr h1 h2).elim
  | succ k ih =>
      have hStepBound : start + 1 + k ≤ m := by
        have hEq : start + 1 + k = start + (k + 1) := by omega0
        exact hEq ▸ hBound
      have hStartLt : start < m := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos k)) hBound
      constructor
      · intro h
        change x ∈ ⟨start, hStartLt⟩ :: finRangeSlice m (start + 1) k hStepBound at h
        cases h with
        | head =>
            exact ⟨Nat.le_refl start, Nat.lt_add_of_pos_right (Nat.succ_pos k)⟩
        | tail _ hTail =>
            have hSub := (ih hStepBound).mp hTail
            have hEq : start + 1 + k = start + (k + 1) := by omega0
            exact ⟨Nat.le_trans (Nat.le_succ start) hSub.1, hEq ▸ hSub.2⟩
      · intro ⟨h1, h2⟩
        change x ∈ ⟨start, hStartLt⟩ :: finRangeSlice m (start + 1) k hStepBound
        match Nat.decEq x.val start with
        | isTrue hEq =>
            have hFin : x = ⟨start, hStartLt⟩ := Fin.ext hEq
            rw [hFin]
            exact List.Mem.head _
        | isFalse hNe =>
            have hGe : start + 1 ≤ x.val := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 (fun h => hNe h.symm))
            have hEq : start + (k + 1) = start + 1 + k := by omega0
            exact List.Mem.tail _ ((ih hStepBound).mpr ⟨hGe, hEq ▸ h2⟩)

/-- Sum of `f` over `finRangeSlice m start len` equals `sumFinNat` over `Fin len`. -/
theorem foldr_finRangeSlice {m start len : Nat} (hBound : start + len ≤ m) (f : Fin m → Nat) :
    ((finRangeSlice m start len hBound).map f).foldr Nat.add 0 =
      sumFinNat (fun j : Fin len => f ⟨start + j.val, by omega0⟩) := by
  induction len generalizing start with
  | zero => rfl
  | succ k ih =>
      change ((⟨start, by omega0⟩ :: finRangeSlice m (start + 1) k (by omega0)).map f).foldr Nat.add 0 = _
      rw [List.map_cons, List.foldr_cons, ih (by omega0)]
      change f ⟨start, by omega0⟩ +
          sumFinNat (fun j : Fin k => f ⟨start + 1 + j.val, by omega0⟩) =
        f ⟨start + 0, by omega0⟩ +
          sumFinNat (fun j : Fin k => f ⟨start + j.succ.val, by omega0⟩)
      have hHead : f ⟨start, by omega0⟩ = f ⟨start + 0, by omega0⟩ :=
        congrArg f (Fin.ext (Nat.add_zero start).symm)
      rw [hHead]
      congr 1
      apply sumFinNat_congr
      intro j
      exact congrArg f (Fin.ext (by change start + 1 + j.val = start + (j.val + 1); omega0))

namespace SpectralPartition

/-- Refine every window of a `SpectralPartition` by `extraDepth` bisection steps. -/
@[expose] def refine {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) (extraDepth : Nat) : SpectralPartition A hA where
  outerLower := part.outerLower
  outerUpper := part.outerUpper
  windows := refineWindowList A hA extraDepth part.windows
  ordered := refineWindowList_ordered A hA extraDepth part.ordered
  totalMultiplicity := (refineWindowList_multiplicity A hA extraDepth part.windows).trans part.totalMultiplicity
  gapFree := fun idx => by
    let loc := locateParent A hA extraDepth part.windows idx
    let i := loc.val.1
    let rel := loc.val.2
    let refined := refineWindowList A hA extraDepth part.windows
    let off := refineBlockOffset A hA extraDepth part.windows i.val
    have hRel : rel < refineBlockLength A hA extraDepth part.windows i := loc.property.1
    have hIdxEq : idx.val = off + rel := loc.property.2
    have hBound : off + rel < refined.length := hIdxEq ▸ idx.isLt
    have hGet : refined[idx.val] =
        (bisectWindow A hA extraDepth (part.windows[i.val]))[rel]'hRel := by
      have h1 : refined[idx.val] = refined[off + rel]'hBound := by congr 1
      exact h1.trans (refineWindowList_getElem_block A hA extraDepth part.windows i rel hRel hBound)
    change negInertiaAt A hA (refined[idx.val]).candidate.lower = prefixMultiplicity refined idx.val
    rw [hGet]
    have hBisect := bisectWindow_gapFree A hA extraDepth (part.windows[i.val]) ⟨rel, hRel⟩
    have hParentGap := part.gapFree i
    have hPref := prefixMultiplicity_refineWindowList A hA extraDepth part.windows i rel hRel
    have hPrefEq : prefixMultiplicity refined idx.val = prefixMultiplicity refined (off + rel) :=
      congrArg (prefixMultiplicity refined) hIdxEq
    rw [hPrefEq, hPref]
    exact hBisect.trans (by rw [hParentGap])

/-- Construct the `Purelib.Data.Relation.Refinement` morphism from `part` to `part.refine extraDepth`. -/
@[expose] def refineMorphism {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) (extraDepth : Nat) :
    Refinement part.toFibre (part.refine extraDepth).toFibre WindowContains where
  continues := fun oldLabel =>
    finRangeSlice (part.refine extraDepth).windows.length
      (refineBlockOffset A hA extraDepth part.windows oldLabel.val)
      (refineBlockLength A hA extraDepth part.windows oldLabel)
      (refineBlock_end_le A hA extraDepth part.windows oldLabel)
  covers := fun newLabel =>
    let loc := locateParent A hA extraDepth part.windows newLabel
    ⟨loc.val.1, (mem_finRangeSlice _ newLabel).mpr ⟨by
      have hEq := loc.property.2; omega0, by
      have hRel := loc.property.1; have hEq := loc.property.2; omega0⟩⟩
  persists := fun oldLabel newLabel hMem => by
    have hRange := (mem_finRangeSlice _ newLabel).mp hMem
    let refined := refineWindowList A hA extraDepth part.windows
    let off := refineBlockOffset A hA extraDepth part.windows oldLabel.val
    let rel := newLabel.val - off
    have hRel : rel < refineBlockLength A hA extraDepth part.windows oldLabel := by
      dsimp only [rel, off]; omega0
    have hIdxEq : newLabel.val = off + rel := by dsimp only [rel, off]; omega0
    have hBound : off + rel < refined.length := hIdxEq ▸ newLabel.isLt
    have hGet : refined[newLabel.val] =
        (bisectWindow A hA extraDepth (part.windows[oldLabel.val]))[rel]'hRel := by
      have h1 : refined[newLabel.val] = refined[off + rel]'hBound := by congr 1
      exact h1.trans (refineWindowList_getElem_block A hA extraDepth part.windows oldLabel rel hRel hBound)
    have hOrd := orderedInBounds_get_le
      (bisectWindow_ordered A hA extraDepth (part.windows[oldLabel.val])) ⟨rel, hRel⟩
    change WindowContains (part.windows[oldLabel.val]).candidate (refined[newLabel.val]).candidate
    rw [hGet]
    exact ⟨hOrd.1, hOrd.2⟩

/-- Every candidate in `part.refine extraDepth` lies inside a unique parent candidate of `part`. -/
theorem refineMorphism_unique_parent {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) (extraDepth : Nat)
    {old1 old2 : Fin part.toFibre.count} {newLabel : Fin (part.refine extraDepth).toFibre.count}
    (h1 : newLabel ∈ (part.refineMorphism extraDepth).continues old1)
    (h2 : newLabel ∈ (part.refineMorphism extraDepth).continues old2) :
    old1 = old2 := by
  have r1 := (mem_finRangeSlice _ newLabel).mp h1
  have r2 := (mem_finRangeSlice _ newLabel).mp h2
  by_cases hEq : old1 = old2
  · exact hEq
  · have hNe : old1.val ≠ old2.val := fun h => hEq (Fin.ext h)
    by_cases hLt : old1.val < old2.val
    · have hDisj := refineBlock_disjoint A hA extraDepth part.windows hLt
      omega0
    · have hGt : old2.val < old1.val := by omega0
      have hDisj := refineBlock_disjoint A hA extraDepth part.windows hGt
      omega0

/-- Refinement preserves exact multiplicity across every parent's `continues` list. -/
theorem refineMorphism_preserves_multiplicity {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) (extraDepth : Nat) (oldLabel : Fin part.toFibre.count) :
    (((part.refineMorphism extraDepth).continues oldLabel).map
      (fun j => ((part.refine extraDepth).toFibre.candidate j).multiplicity)).foldr Nat.add 0 =
      (part.toFibre.candidate oldLabel).multiplicity := by
  let oldIdx : Fin part.windows.length := oldLabel
  let refined := refineWindowList A hA extraDepth part.windows
  change ((finRangeSlice refined.length
      (refineBlockOffset A hA extraDepth part.windows oldIdx.val)
      (refineBlockLength A hA extraDepth part.windows oldIdx)
      (refineBlock_end_le A hA extraDepth part.windows oldIdx)).map
      (fun j : Fin refined.length => (refined[j.val]).candidate.multiplicity)).foldr Nat.add 0 =
    (part.windows[oldIdx.val]).candidate.multiplicity
  rw [foldr_finRangeSlice]
  have hSumEq : sumFinNat (fun j : Fin (refineBlockLength A hA extraDepth part.windows oldIdx) =>
      (refined[refineBlockOffset A hA extraDepth part.windows oldIdx.val + j.val]'(by
          have hEnd := refineBlock_end_le A hA extraDepth part.windows oldIdx
          dsimp only [refined]; omega0)).candidate.multiplicity) =
      sumFinNat (fun j : Fin (bisectWindow A hA extraDepth (part.windows[oldIdx.val])).length =>
        ((bisectWindow A hA extraDepth (part.windows[oldIdx.val]))[j.val]).candidate.multiplicity) := by
    apply sumFinNat_congr
    intro j
    have hBound : refineBlockOffset A hA extraDepth part.windows oldIdx.val + j.val < refined.length := by
      have hEnd := refineBlock_end_le A hA extraDepth part.windows oldIdx
      dsimp only [refined]; omega0
    have hGet := refineWindowList_getElem_block A hA extraDepth part.windows oldIdx j.val j.isLt hBound
    exact congrArg (fun w : CertifiedWindow A hA => w.candidate.multiplicity) hGet
  rw [hSumEq, sumFinNat_windowListMultiplicity, bisectWindow_multiplicity]

end SpectralPartition

/-- Public budget-refinement builder at the `EigenvalueFibre` level. -/
@[expose] def EigenvalueFibre.refine {n : Nat} {A : SquareMatrix Canonical n} {hA : IsHermitian A}
    (part : SpectralPartition A hA) (extraDepth : Nat) :
    Refinement part.toFibre (part.refine extraDepth).toFibre WindowContains :=
  part.refineMorphism extraDepth

end Purelib.LinearAlgebra.SpectralFlow.Branches
