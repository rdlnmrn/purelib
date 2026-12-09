module

public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.SidePositions
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Sewing.PrimitiveSewing
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceSides
import Purelib.Data.Fin.Cases
import Purelib.Data.Vector.Basic

/-! # Pure 0-binder transfer of cyclic contact defects via universal mismatch equality -/

namespace Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank

open Purelib.Data
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicOuterRefinement (SidePosition)
open Purelib.Topology.Polygon.Stokes (OrientedTriangle)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)

/-- Zero primitive table on all faces. -/
private def zeroValues {count : Nat} : Fin count → PrimitiveValues 3 :=
  fun _ => vectorOfFn (fun _ => (0 : Canonical))

/-- Indicator primitive table supported on a single face with given corner values. -/
private def deltaValues {count : Nat} (f : Fin count) (a b c : Canonical) :
    Fin count → PrimitiveValues 3 :=
  fun face =>
    vectorOfFn (fun corner : Fin 3 =>
      if face = f then
        match corner.val with
        | 0 => a
        | 1 => b
        | _ => c
      else 0)

/-- Cyclic edge increment on a single face indexed by optional starting corner. -/
private def optCyclicInc (o : Option (Fin 3)) (a b c : Canonical) : Canonical :=
  match o with
  | none => 0
  | some i =>
    match i.val with
    | 0 => b - a
    | 1 => c - b
    | _ => a - c

/-- Read the increment of a cyclic source edge on `deltaValues`. -/
private theorem sourceEdge_increment_deltaValues {count : Nat} (e : SourceEdge count)
    (hOrd : e.last = cyclicSuccessor (by decide) e.first) (f : Fin count) (a b c : Canonical) :
    e.increment (deltaValues f a b c) =
      optCyclicInc (if e.source = f then some e.first else none) a b c := by
  dsimp only [SourceEdge.increment, deltaValues]
  rw [vectorOfFn_apply, vectorOfFn_apply]
  by_cases h : e.source = f
  · have hPos {α : Type} (x y : α) : (if e.source = f then x else y) = x := by
      split
      · rfl
      · rename_i hc; exact absurd h hc
    rw [hPos, hPos, hPos, hOrd]
    rcases Fin.Cases.three e.first with h0 | h1 | h2
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]; rfl
  · have hNeg {α : Type} (x y : α) : (if e.source = f then x else y) = y := by
      split
      · rename_i hc; exact absurd hc h
      · rfl
    rw [hNeg, hNeg, hNeg]
    exact Gaussian.Basic.sub_self 0

/-- Three-probe squared-norm signature distinguishing all unordered cyclic edge pairs. -/
private def pairSig (x y : Option (Fin 3)) : Rational × Rational × Rational :=
  let c3 : Canonical := 1 + 1 + 1
  (normSq (optCyclicInc x 0 1 0 + optCyclicInc y 0 1 0),
   normSq (optCyclicInc x 0 0 1 + optCyclicInc y 0 0 1),
   normSq (optCyclicInc x 0 1 c3 + optCyclicInc y 0 1 c3))

private theorem pairSig_comm (x y : Option (Fin 3)) : pairSig x y = pairSig y x := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => revert b; decide +kernel
  | some a =>
    cases y with
    | none => revert a; decide +kernel
    | some b => revert a b; decide +kernel

private theorem pairSig_single_ne_zero (a : Fin 3) : pairSig (some a) none ≠ pairSig none none := by
  revert a; decide +kernel

private theorem pairSig_pair_ne_zero (a b : Fin 3) : pairSig (some a) (some b) ≠ pairSig none none := by
  revert a b; decide +kernel

private theorem pairSig_single_inj (a c : Fin 3)
    (h : pairSig (some a) none = pairSig (some c) none) : a = c := by
  revert a c h; decide +kernel

private theorem pairSig_pair_inj (a b c d : Fin 3)
    (h : pairSig (some a) (some b) = pairSig (some c) (some d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  revert a b c d h; decide +kernel

/-- Build a `SourceEdge` equality from equal source face and equal first corner under cyclic order. -/
private theorem sourceEdge_eq_of_cyclic {count : Nat} {e1 e2 : SourceEdge count}
    (h1 : e1.last = cyclicSuccessor (by decide) e1.first)
    (h2 : e2.last = cyclicSuccessor (by decide) e2.first)
    (hSrc : e1.source = e2.source) (hFirst : e1.first = e2.first) : e1 = e2 := by
  cases e1 with
  | mk s1 f1 l1 =>
    cases e2 with
    | mk s2 f2 l2 =>
      dsimp only at h1 h2 hSrc hFirst
      subst hSrc; subst hFirst
      have hLast : l1 = l2 := h1.trans h2.symm
      subst hLast; rfl

/-- Helper: evaluate an `if p then some i else none` when `p` holds. -/
private theorem optSlot_pos {α : Type} {p : Prop} [Decidable p] (h : p) (a : α) :
    (if p then some a else none) = some a := by
  split
  · rfl
  · rename_i hc; exact absurd h hc

/-- Helper: evaluate an `if p then some i else none` when `p` fails. -/
private theorem optSlot_neg {α : Type} {p : Prop} [Decidable p] (h : ¬ p) (a : α) :
    (if p then some a else none) = none := by
  split
  · rename_i hc; exact absurd hc h
  · rfl

/-- Universal mismatch equality on cyclic contacts forces identical source edges up to swap. -/
private theorem contact_eq_or_swap_of_mismatch_eq {vertices count : Nat}
    {native : Fin count → OrientedTriangle vertices}
    (actual paid : SourceContact native)
    (al : actual.left.last = cyclicSuccessor (by decide) actual.left.first)
    (ar : actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (pl : paid.left.last = cyclicSuccessor (by decide) paid.left.first)
    (pr : paid.right.last = cyclicSuccessor (by decide) paid.right.first)
    (hAll : ∀ values : Fin count → PrimitiveValues 3, actual.mismatch values = paid.mismatch values) :
    (actual.left = paid.left ∧ actual.right = paid.right) ∨
      (actual.left = paid.right ∧ actual.right = paid.left) := by
  let slot (e : SourceEdge count) (f : Fin count) : Option (Fin 3) :=
    if e.source = f then some e.first else none
  have hAt (f : Fin count) (a b c : Canonical) :
      normSq (optCyclicInc (slot actual.left f) a b c + optCyclicInc (slot actual.right f) a b c) =
        normSq (optCyclicInc (slot paid.left f) a b c + optCyclicInc (slot paid.right f) a b c) := by
    have hm := hAll (deltaValues f a b c)
    dsimp only [SourceContact.mismatch] at hm
    rw [sourceEdge_increment_deltaValues actual.left al f a b c,
      sourceEdge_increment_deltaValues actual.right ar f a b c,
      sourceEdge_increment_deltaValues paid.left pl f a b c,
      sourceEdge_increment_deltaValues paid.right pr f a b c] at hm
    exact hm
  have hSig (f : Fin count) :
      pairSig (slot actual.left f) (slot actual.right f) =
        pairSig (slot paid.left f) (slot paid.right f) := by
    let c3 : Canonical := 1 + 1 + 1
    exact Prod.ext (hAt f 0 1 0) (Prod.ext (hAt f 0 0 1) (hAt f 0 1 c3))
  have hPaidNonzero (f : Fin count) (hf : paid.left.source = f ∨ paid.right.source = f) :
      pairSig (slot paid.left f) (slot paid.right f) ≠ pairSig none none := by
    cases hf with
    | inl hL =>
      dsimp only [slot]; rw [optSlot_pos hL]
      by_cases hR : paid.right.source = f
      · rw [optSlot_pos hR]; exact pairSig_pair_ne_zero _ _
      · rw [optSlot_neg hR]; exact pairSig_single_ne_zero _
    | inr hR =>
      dsimp only [slot]; rw [optSlot_pos hR]
      by_cases hL : paid.left.source = f
      · rw [optSlot_pos hL]; exact pairSig_pair_ne_zero _ _
      · rw [optSlot_neg hL]; rw [pairSig_comm]; exact pairSig_single_ne_zero _
  by_cases hSame : actual.left.source = actual.right.source
  · let f := actual.left.source
    have hPL : paid.left.source = f := by
      by_cases h : paid.left.source = f
      · exact h
      · exfalso
        have hAct : pairSig (slot actual.left paid.left.source) (slot actual.right paid.left.source) =
            pairSig none none := by
          dsimp only [slot]
          have h1 : actual.left.source ≠ paid.left.source := fun e => h e.symm
          have h2 : actual.right.source ≠ paid.left.source := fun e => h (hSame.trans e).symm
          rw [optSlot_neg h1, optSlot_neg h2]
        exact hPaidNonzero paid.left.source (.inl rfl) ((hSig paid.left.source).symm.trans hAct)
    have hPR : paid.right.source = f := by
      by_cases h : paid.right.source = f
      · exact h
      · exfalso
        have hAct : pairSig (slot actual.left paid.right.source) (slot actual.right paid.right.source) =
            pairSig none none := by
          dsimp only [slot]
          have h1 : actual.left.source ≠ paid.right.source := fun e => h e.symm
          have h2 : actual.right.source ≠ paid.right.source := fun e => h (hSame.trans e).symm
          rw [optSlot_neg h1, optSlot_neg h2]
        exact hPaidNonzero paid.right.source (.inr rfl) ((hSig paid.right.source).symm.trans hAct)
    have hF := hSig f
    dsimp only [slot] at hF
    rw [optSlot_pos rfl, optSlot_pos hSame.symm, optSlot_pos hPL, optSlot_pos hPR] at hF
    rcases pairSig_pair_inj _ _ _ _ hF with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨sourceEdge_eq_of_cyclic al pl hPL.symm h1,
        sourceEdge_eq_of_cyclic ar pr (hSame.symm.trans hPR.symm) h2⟩
    · exact .inr ⟨sourceEdge_eq_of_cyclic al pr hPR.symm h1,
        sourceEdge_eq_of_cyclic ar pl (hSame.symm.trans hPL.symm) h2⟩
  · let f := actual.left.source
    let g := actual.right.source
    have hTouch (x : Fin count) (hx : pairSig (slot paid.left x) (slot paid.right x) ≠ pairSig none none) :
        paid.left.source = x ∨ paid.right.source = x := by
      by_cases hL : paid.left.source = x
      · exact .inl hL
      · by_cases hR : paid.right.source = x
        · exact .inr hR
        · exfalso
          apply hx
          dsimp only [slot]; rw [optSlot_neg hL, optSlot_neg hR]
    have hFNonzero : pairSig (slot paid.left f) (slot paid.right f) ≠ pairSig none none := by
      rw [← hSig f]; dsimp only [slot]; rw [optSlot_pos rfl, optSlot_neg (fun e => hSame e.symm)]
      exact pairSig_single_ne_zero _
    have hGNonzero : pairSig (slot paid.left g) (slot paid.right g) ≠ pairSig none none := by
      rw [← hSig g]; dsimp only [slot]; rw [optSlot_neg hSame, optSlot_pos rfl, pairSig_comm]
      exact pairSig_single_ne_zero _
    rcases hTouch f hFNonzero with hPLF | hPRF
    · rcases hTouch g hGNonzero with hPLG | hPRG
      · exact absurd (hPLF.symm.trans hPLG) hSame
      · have hF := hSig f; dsimp only [slot] at hF
        rw [optSlot_pos rfl, optSlot_neg (fun e => hSame e.symm), optSlot_pos hPLF,
          optSlot_neg (fun e => hSame (e.symm.trans hPRG))] at hF
        have hG := hSig g; dsimp only [slot] at hG
        rw [optSlot_neg hSame, optSlot_pos rfl, optSlot_neg (fun e => hSame (hPLF.symm.trans e)), optSlot_pos hPRG,
          pairSig_comm, pairSig_comm none] at hG
        exact .inl ⟨sourceEdge_eq_of_cyclic al pl hPLF.symm (pairSig_single_inj _ _ hF),
          sourceEdge_eq_of_cyclic ar pr hPRG.symm (pairSig_single_inj _ _ hG)⟩
    · rcases hTouch g hGNonzero with hPLG | hPRG
      · have hF := hSig f; dsimp only [slot] at hF
        rw [optSlot_pos rfl, optSlot_neg (fun e => hSame e.symm),
          optSlot_neg (fun e => hSame (e.symm.trans hPLG)), optSlot_pos hPRF, pairSig_comm none] at hF
        have hG := hSig g; dsimp only [slot] at hG
        rw [optSlot_neg hSame, optSlot_pos rfl, optSlot_pos hPLG,
          optSlot_neg (fun e => hSame (hPRF.symm.trans e)), pairSig_comm none] at hG
        exact .inr ⟨sourceEdge_eq_of_cyclic al pr hPRF.symm (pairSig_single_inj _ _ hF),
          sourceEdge_eq_of_cyclic ar pl hPLG.symm (pairSig_single_inj _ _ hG)⟩
      · exact absurd (hPRF.symm.trans hPRG) hSame

/-- Opaque norm-squared defect sum of a native contact, preventing premature `.left`/`.right` projections. -/
public def contactDefectNormSq {vertices count : Nat} {native : Fin count → OrientedTriangle vertices}
    (defect : SourceEdge count → Canonical) (c : SourceContact native) : Rational :=
  normSq (defect c.left + defect c.right)

/-- Definitional readback of `contactDefectNormSq`. -/
public theorem contactDefectNormSq_eq {vertices count : Nat} {native : Fin count → OrientedTriangle vertices}
    (defect : SourceEdge count → Canonical) (c : SourceContact native) :
    contactDefectNormSq defect c = normSq (defect c.left + defect c.right) := by
  rfl

/-- Transfer a contact defect bound between two cyclic contacts with identical universal mismatch. -/
public theorem bound_of_mismatch_eq {vertices count : Nat} {native : Fin count → OrientedTriangle vertices}
    (actual paid : SourceContact native)
    (al : actual.left.last = cyclicSuccessor (by decide) actual.left.first)
    (ar : actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (pl : paid.left.last = cyclicSuccessor (by decide) paid.left.first)
    (pr : paid.right.last = cyclicSuccessor (by decide) paid.right.first)
    (defect : SourceEdge count → Canonical) (target : Rational)
    (hAll : ∀ values : Fin count → PrimitiveValues 3, actual.mismatch values = paid.mismatch values)
    (hB : contactDefectNormSq defect paid ≤ target) :
    contactDefectNormSq defect actual ≤ target := by
  unfold contactDefectNormSq at hB ⊢
  rcases contact_eq_or_swap_of_mismatch_eq actual paid al ar pl pr hAll with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hB
  · rw [h1, h2, Gaussian.Basic.add_comm]; exact hB

/-- Zero-binder elimination of `PreparedCapAt.annularSide_mismatch_eq` for arbitrary defect functions. -/
public theorem bound_of_sidePosition_mismatch {vertices count rows interior : Nat}
    {native : Fin count → OrientedTriangle vertices}
    (actual : SourceContact native)
    (al : actual.left.last = cyclicSuccessor (by decide) actual.left.first)
    (ar : actual.right.last = cyclicSuccessor (by decide) actual.right.first)
    (defect : SourceEdge count → Canonical) (target : Rational)
    (inner radial diagonal : Fin rows → SourceContact native)
    (fan : Fin rows → Fin interior → SourceContact native)
    (position : SidePosition rows interior)
    (same : ∀ values : Fin count → PrimitiveValues 3,
      SidePosition.rec (motive := fun _ => Prop)
        (fun _ _ => False)
        (fun r => actual.mismatch values = (inner r).mismatch values)
        (fun r => actual.mismatch values = (radial r).mismatch values)
        (fun r => actual.mismatch values = (radial r).mismatch values)
        (fun r f => actual.mismatch values = (fan r f).mismatch values)
        (fun r f => actual.mismatch values = (fan r f).mismatch values)
        (fun r => actual.mismatch values = (diagonal r).mismatch values)
        (fun r => actual.mismatch values = (diagonal r).mismatch values)
        position)
    (hInnerOrd : ∀ r, (inner r).left.last = cyclicSuccessor (by decide) (inner r).left.first ∧
      (inner r).right.last = cyclicSuccessor (by decide) (inner r).right.first)
    (hRowOrd : ∀ r, (radial r).left.last = cyclicSuccessor (by decide) (radial r).left.first ∧
      (radial r).right.last = cyclicSuccessor (by decide) (radial r).right.first)
    (hFanOrd : ∀ r f, (fan r f).left.last = cyclicSuccessor (by decide) (fan r f).left.first ∧
      (fan r f).right.last = cyclicSuccessor (by decide) (fan r f).right.first)
    (hDiagOrd : ∀ r, (diagonal r).left.last = cyclicSuccessor (by decide) (diagonal r).left.first ∧
      (diagonal r).right.last = cyclicSuccessor (by decide) (diagonal r).right.first)
    (hInner : ∀ r, contactDefectNormSq defect (inner r) ≤ target)
    (hRadial : ∀ r, contactDefectNormSq defect (radial r) ≤ target)
    (hFan : ∀ r f, contactDefectNormSq defect (fan r f) ≤ target)
    (hDiag : ∀ r, contactDefectNormSq defect (diagonal r) ≤ target) :
    contactDefectNormSq defect actual ≤ target := by
  cases position with
  | outerBoundary _ _ => exact (same zeroValues).elim
  | innerBoundary r =>
    exact bound_of_mismatch_eq actual (inner r) al ar (hInnerOrd r).1 (hInnerOrd r).2 defect target same (hInner r)
  | rowExit r =>
    exact bound_of_mismatch_eq actual (radial r) al ar (hRowOrd r).1 (hRowOrd r).2 defect target same (hRadial r)
  | rowEntry r =>
    exact bound_of_mismatch_eq actual (radial r) al ar (hRowOrd r).1 (hRowOrd r).2 defect target same (hRadial r)
  | fanExit r f =>
    exact bound_of_mismatch_eq actual (fan r f) al ar (hFanOrd r f).1 (hFanOrd r f).2 defect target same (hFan r f)
  | fanEntry r f =>
    exact bound_of_mismatch_eq actual (fan r f) al ar (hFanOrd r f).1 (hFanOrd r f).2 defect target same (hFan r f)
  | diagonalFan r =>
    exact bound_of_mismatch_eq actual (diagonal r) al ar (hDiagOrd r).1 (hDiagOrd r).2 defect target same (hDiag r)
  | diagonalSecond r =>
    exact bound_of_mismatch_eq actual (diagonal r) al ar (hDiagOrd r).1 (hDiagOrd r).2 defect target same (hDiag r)

end Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
