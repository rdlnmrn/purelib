module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Diagram.Reidemeister
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Topology.Knot.Invariants.KauffmanBracket.LocalTangle
import Purelib.Tactic.QuotientFreeOmega

/-!
# Reidemeister III invariance of the Kauffman bracket

Proves `bracket_slideR3 : bracket (slideR3 D cfg) = bracket D` using 11 kernel-checked
`LocalTangleCert` certificates on the 12-slot Reidemeister III tangle.
-/

namespace Purelib.Topology.Knot.Invariants.KauffmanBracket.SlideR3

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Diagram.Reidemeister
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.LocalTangle

public section

/-! ## Reidemeister III invariance (`slideR3`) -/

/-- Exact 12-slot local tangle for Reidemeister III (`k = 6` boundary, `j = 6` internal).
Slots `0..5` (boundary in `D`):
  `0 = in(over a)`, `1 = in(under a)`, `2 = in(under b)`,
  `3 = out(over b)`, `4 = out(over c)`, `5 = out(under c)`.
Slots `6..11` (internal in `D`):
  `6 = out(over a)`, `7 = in(over b)`, `8 = out(under a)`,
  `9 = in(over c)`, `10 = out(under b)`, `11 = in(under c)`. -/
@[expose] def r3IntEdge (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => ⟨1, by decide⟩ | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩ | 3 => ⟨2, by decide⟩
  | 4 => ⟨5, by decide⟩ | _ => ⟨4, by decide⟩

/-- Crossing index `(0 = a, 1 = b, 2 = c)` and offset `r ∈ {0,1,2,3}` of slot `u : Fin 12` in `D`. -/
@[expose] def r3LeftSlotInfo (u : Fin 12) : Nat × Nat :=
  match u.val with
  | 0 => (0, 0) | 1 => (0, 2) | 2 => (1, 2) | 3 => (1, 1) | 4 => (2, 1) | 5 => (2, 3)
  | 6 => (0, 1) | 7 => (1, 0) | 8 => (0, 3) | 9 => (2, 0) | 10 => (1, 3) | _ => (2, 2)

/-- Inverse lookup from `(crossing 0..2, offset 0..3)` back to slot `Fin 12` in `D`. -/
@[expose] def r3LeftOfInfo (ci r : Nat) : Fin 12 :=
  match ci, r with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨6, by decide⟩ | 0, 2 => ⟨1, by decide⟩ | 0, _ => ⟨8, by decide⟩
  | 1, 0 => ⟨7, by decide⟩ | 1, 1 => ⟨3, by decide⟩ | 1, 2 => ⟨2, by decide⟩ | 1, _ => ⟨10, by decide⟩
  | _, 0 => ⟨9, by decide⟩ | _, 1 => ⟨4, by decide⟩ | _, 2 => ⟨11, by decide⟩ | _, _ => ⟨5, by decide⟩

/-- Crossing index `(0 = a, 1 = b, 2 = c)` and offset `r ∈ {0,1,2,3}` of `r3Cycle(slot u)` in `D'`.
Recall `r3Cycle`: `over a ↦ over b ↦ over c ↦ under c ↦ under b ↦ under a ↦ over a`. -/
@[expose] def r3RightSlotInfo (u : Fin 12) : Nat × Nat :=
  match u.val with
  | 0 => (1, 0) | 1 => (0, 0) | 2 => (0, 2) | 3 => (2, 1) | 4 => (2, 3) | 5 => (1, 3)
  | 6 => (1, 1) | 7 => (2, 0) | 8 => (0, 1) | 9 => (2, 2) | 10 => (0, 3) | _ => (1, 2)

/-- Inverse lookup from `(crossing 0..2, offset 0..3)` in `D'` back to slot `Fin 12` (via `r3Cycle⁻¹`). -/
@[expose] def r3RightOfInfo (ci r : Nat) : Fin 12 :=
  match ci, r with
  | 0, 0 => ⟨1, by decide⟩ | 0, 1 => ⟨8, by decide⟩ | 0, 2 => ⟨2, by decide⟩ | 0, _ => ⟨10, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨6, by decide⟩ | 1, 2 => ⟨11, by decide⟩ | 1, _ => ⟨5, by decide⟩
  | _, 0 => ⟨7, by decide⟩ | _, 1 => ⟨3, by decide⟩ | _, 2 => ⟨9, by decide⟩ | _, _ => ⟨4, by decide⟩

/-- Local smoothing involution on `Fin 12` for the left (pre-slide) R3 triangle with orientations `(oa, ob, oc)`. -/
@[expose] def r3LeftSmooth (oa ob oc : Bool) (u : Fin 12) : Fin 12 :=
  let (ci, r) := r3LeftSlotInfo u
  let ori := if ci = 0 then oa else if ci = 1 then ob else oc
  r3LeftOfInfo ci (smoothOffset ori r)

/-- Local smoothing involution on `Fin 12` for the right (post-slide, conjugated back by `r3Cycle`) R3 triangle. -/
@[expose] def r3RightSmooth (oa ob oc : Bool) (u : Fin 12) : Fin 12 :=
  let (ci, r) := r3RightSlotInfo u
  let ori := if ci = 0 then oa else if ci = 1 then ob else oc
  r3RightOfInfo ci (smoothOffset ori r)

/-- Helper building a loop-free (`K₁ = K₂ = 0`) R3 `LocalTangleCert` via `mkLocalTangleCert`. -/
private def mkR3Cert0 (S₁ S₂ : Fin 12 → Fin 12)
    (hCheck : checkLocalTangleCert r3IntEdge S₁ S₂
      (fun r : Fin 0 => False.elim (Nat.not_lt_zero r.val r.isLt))
      (fun r : Fin 0 => False.elim (Nat.not_lt_zero r.val r.isLt))
      (fun _ => none) (fun _ => none) = true) :
    LocalTangleCert 6 6 0 0 r3IntEdge S₁ S₂ :=
  mkLocalTangleCert r3IntEdge S₁ S₂
    (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
    (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
    (fun _ => none) (fun _ => none) hCheck

-- The 9 loop-free R3 certificates (all checked by kernel `decide +kernel` with zero axioms!):
private def r3Cert_OOO :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3LeftSmooth true true true) (r3RightSmooth true true true) :=
  mkR3Cert0 _ _ (by decide +kernel)

private def r3Cert_OUU :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3LeftSmooth true false false) (r3RightSmooth false false true) :=
  mkR3Cert0 _ _ (by decide +kernel)

private def r3Cert_UUO :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3LeftSmooth false false true) (r3RightSmooth true false false) :=
  mkR3Cert0 _ _ (by decide +kernel)

private def r3Cert_L_OOU_UOO :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3LeftSmooth true true false) (r3LeftSmooth false true true) :=
  mkR3Cert0 _ _ (by decide +kernel)

private def r3Cert_L_OOU_UUU :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3LeftSmooth true true false) (r3LeftSmooth false false false) :=
  mkR3Cert0 _ _ (by decide +kernel)

private def r3Cert_LR_OOU_OUO :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3LeftSmooth true true false) (r3RightSmooth true false true) :=
  mkR3Cert0 _ _ (by decide +kernel)

private def r3Cert_R_OOU_UOO :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3RightSmooth true true false) (r3RightSmooth false true true) :=
  mkR3Cert0 _ _ (by decide +kernel)

private def r3Cert_R_OOU_UUU :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3RightSmooth true true false) (r3RightSmooth false false false) :=
  mkR3Cert0 _ _ (by decide +kernel)

private def r3Cert_LR_OUO_OOU :
    LocalTangleCert 6 6 0 0 r3IntEdge (r3LeftSmooth true false true) (r3RightSmooth true true false) :=
  mkR3Cert0 _ _ (by decide +kernel)

-- The 2 single-loop (`K₁ = 0, K₂ = 2`) R3 certificates (left `(U, O, U)` and right `(U, O, U)`):
private def r3LoopRep (r : Fin 2) : Fin 12 :=
  if r.val = 0 then ⟨6, by decide⟩ else ⟨7, by decide⟩

private def r3LoopOrb (u : Fin 12) : Option (Fin 2) :=
  if u.val = 6 || u.val = 9 || u.val = 10 then some ⟨0, by decide⟩
  else if u.val = 7 || u.val = 8 || u.val = 11 then some ⟨1, by decide⟩
  else none

private def r3Cert_L_OOU_UOU :
    LocalTangleCert 6 6 0 2 r3IntEdge (r3LeftSmooth true true false) (r3LeftSmooth false true false) :=
  mkLocalTangleCert r3IntEdge _ _
    (fun r => False.elim (Nat.not_lt_zero r.val r.isLt)) r3LoopRep
    (fun _ => none) r3LoopOrb (by decide +kernel)

private def r3Cert_R_OOU_UOU :
    LocalTangleCert 6 6 0 2 r3IntEdge (r3RightSmooth true true false) (r3RightSmooth false true false) :=
  mkLocalTangleCert r3IntEdge _ _
    (fun r => False.elim (Nat.not_lt_zero r.val r.isLt)) r3LoopRep
    (fun _ => none) r3LoopOrb (by decide +kernel)

/-- Lifts `r3Cycle cfg` from ports `Fin (2 * c)` to half-edges `Fin (4 * c)`. -/
@[expose] def r3Half {D : LinkDiagram} (cfg : R3Config D) :
    Bijection (4 * D.crossings) (4 * D.crossings) where
  forward h :=
    let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
    ⟨2 * ((r3Cycle cfg).forward p).val + h.val % 2, by have := ((r3Cycle cfg).forward p).isLt; omega0⟩
  backward h :=
    let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
    ⟨2 * ((r3Cycle cfg).backward p).val + h.val % 2, by have := ((r3Cycle cfg).backward p).isLt; omega0⟩
  backward_forward h := by
    apply Fin.ext
    let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
    have hDiv : (2 * ((r3Cycle cfg).forward p).val + h.val % 2) / 2 = ((r3Cycle cfg).forward p).val := by omega0
    have hMod : (2 * ((r3Cycle cfg).forward p).val + h.val % 2) % 2 = h.val % 2 := by omega0
    have hP : (⟨(2 * ((r3Cycle cfg).forward p).val + h.val % 2) / 2,
        by have := ((r3Cycle cfg).forward p).isLt; omega0⟩ : Fin (2 * D.crossings)) = (r3Cycle cfg).forward p :=
      Fin.ext hDiv
    change 2 * ((r3Cycle cfg).backward _).val + _ = h.val
    rw [hP, (r3Cycle cfg).backward_forward, hMod]
    change 2 * (h.val / 2) + h.val % 2 = h.val
    omega0
  forward_backward h := by
    apply Fin.ext
    let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
    have hDiv : (2 * ((r3Cycle cfg).backward p).val + h.val % 2) / 2 = ((r3Cycle cfg).backward p).val := by omega0
    have hMod : (2 * ((r3Cycle cfg).backward p).val + h.val % 2) % 2 = h.val % 2 := by omega0
    have hP : (⟨(2 * ((r3Cycle cfg).backward p).val + h.val % 2) / 2,
        by have := ((r3Cycle cfg).backward p).isLt; omega0⟩ : Fin (2 * D.crossings)) = (r3Cycle cfg).backward p :=
      Fin.ext hDiv
    change 2 * ((r3Cycle cfg).forward _).val + _ = h.val
    rw [hP, (r3Cycle cfg).forward_backward, hMod]
    change 2 * (h.val / 2) + h.val % 2 = h.val
    omega0

/-- Modifies a boolean smoothing state at three distinct crossings `a, b, c`. -/
@[expose] def setTriple {n : Nat} (s : Fin n → Bool) (a b c : Fin n) (ba bb bc : Bool)
    (i : Fin n) : Bool :=
  if i = a then ba else if i = b then bb else if i = c then bc else s i

/-- Helper decomposing `sumStates` into the 8 combinations at three distinct crossings `a, b, c`. -/
private theorem sumStates_group_triple {n : Nat} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {f : (Fin n → Bool) → LaurentInt}
    (hCong : ∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → f s₁ = f s₂) :
    sumStates n f =
      sumStates n (fun s =>
        if s a = false ∧ s b = false ∧ s c = false then
          add
            (add (add (f (setTriple s a b c false false false)) (f (setTriple s a b c false false true)))
                 (add (f (setTriple s a b c false true false)) (f (setTriple s a b c false true true))))
            (add (add (f (setTriple s a b c true false false)) (f (setTriple s a b c true false true)))
                 (add (f (setTriple s a b c true true false)) (f (setTriple s a b c true true true))))
        else zero) := by
  let boolEq (x y : Bool) : Bool := match x, y with | false, false => true | true, true => true | _, _ => false
  let ind (ba bb bc : Bool) : (Fin n → Bool) → LaurentInt :=
    fun s => match boolEq (s a) ba, boolEq (s b) bb, boolEq (s c) bc with
      | true, true, true => f s
      | _, _, _ => zero
  have hSplit : sumStates n f =
      add
        (add (add (sumStates n (ind false false false)) (sumStates n (ind false false true)))
             (add (sumStates n (ind false true false)) (sumStates n (ind false true true))))
        (add (add (sumStates n (ind true false false)) (sumStates n (ind true false true)))
             (add (sumStates n (ind true true false)) (sumStates n (ind true true true)))) := by
    rw [← sumStates_add, ← sumStates_add, ← sumStates_add, ← sumStates_add,
        ← sumStates_add, ← sumStates_add, ← sumStates_add]
    refine sumStates_congr (fun s => ?_)
    dsimp only [ind, boolEq]
    cases ha : s a <;> cases hb : s b <;> cases hc : s c <;> (
      dsimp only
      repeat (first | rw [add_zero] | rw [zero_add]))
  have hShiftBit : ∀ (ba bb bc : Bool),
      sumStates n (ind ba bb bc) =
        sumStates n (fun s =>
          if s a = false ∧ s b = false ∧ s c = false then f (setTriple s a b c ba bb bc) else zero) := by
    intro ba bb bc
    let flipIf (k : Fin n) (flag : Bool) (s : Fin n → Bool) : Fin n → Bool :=
      fun i => if flag then (if i = k then !(s i) else s i) else s i
    have hFlipStep : ∀ (k : Fin n) (flag : Bool) (g : (Fin n → Bool) → LaurentInt),
        (∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → g s₁ = g s₂) →
        sumStates n (fun s => g (flipIf k flag s)) = sumStates n g := by
      intro k flag g hG
      cases flag with
      | false => exact sumStates_congr (fun s => hG _ _ (fun _ => rfl))
      | true => exact sumStates_flip_bit k hG
    have hIndCong : ∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → ind ba bb bc s₁ = ind ba bb bc s₂ := by
      intro s₁ s₂ hS
      dsimp only [ind]
      rw [hS a, hS b, hS c]
      cases boolEq (s₂ a) ba <;> cases boolEq (s₂ b) bb <;> cases boolEq (s₂ c) bc <;>
        first | rfl | exact hCong s₁ s₂ hS
    have hFlipCong : ∀ (k : Fin n) (flag : Bool) (s₁ s₂ : Fin n → Bool),
        (∀ i, s₁ i = s₂ i) → ∀ i, flipIf k flag s₁ i = flipIf k flag s₂ i := by
      intro k flag s₁ s₂ hS i
      dsimp only [flipIf]
      cases flag with
      | false => exact hS i
      | true =>
          by_cases h : i = k
          · rw [ite_eq_left h, ite_eq_left h, hS i]
          · rw [ite_eq_right h, ite_eq_right h, hS i]
    have h1 := hFlipStep a ba (ind ba bb bc) hIndCong
    have h2 := hFlipStep b bb (fun s => ind ba bb bc (flipIf a ba s))
      (fun s₁ s₂ hS => hIndCong _ _ (hFlipCong a ba s₁ s₂ hS))
    have h3 := hFlipStep c bc (fun s => ind ba bb bc (flipIf a ba (flipIf b bb s)))
      (fun s₁ s₂ hS => hIndCong _ _ (hFlipCong a ba _ _ (hFlipCong b bb s₁ s₂ hS)))
    rw [← h1, ← h2, ← h3]
    refine sumStates_congr (fun s => ?_)
    have hEval : ∀ i : Fin n,
        flipIf a ba (flipIf b bb (flipIf c bc s)) i =
        (if i = a then (if ba then !(s a) else s a)
         else if i = b then (if bb then !(s b) else s b)
         else if i = c then (if bc then !(s c) else s c)
         else s i) := by
      intro i
      dsimp only [flipIf]
      have hT : ∀ {α : Type} (x y : α), (if true = true then x else y) = x := fun _ _ => rfl
      have hF : ∀ {α : Type} (x y : α), (if false = true then x else y) = y := fun _ _ => rfl
      by_cases hia : i = a
      · have hib : i ≠ b := fun h => hab (hia.symm.trans h)
        have hic : i ≠ c := fun h => hac (hia.symm.trans h)
        rw [ite_eq_left hia]
        cases ba <;> cases bb <;> cases bc <;> (
          repeat (first | rw [hT] | rw [hF] | rw [ite_eq_left hia] | rw [ite_eq_right hib] | rw [ite_eq_right hic])
          rw [hia])
      · rw [ite_eq_right hia]
        by_cases hib : i = b
        · have hic : i ≠ c := fun h => hbc (hib.symm.trans h)
          rw [ite_eq_left hib]
          cases ba <;> cases bb <;> cases bc <;> (
            repeat (first | rw [hT] | rw [hF] | rw [ite_eq_right hia] | rw [ite_eq_left hib] | rw [ite_eq_right hic])
            rw [hib])
        · rw [ite_eq_right hib]
          by_cases hic : i = c
          · rw [ite_eq_left hic]
            cases ba <;> cases bb <;> cases bc <;> (
              repeat (first | rw [hT] | rw [hF] | rw [ite_eq_right hia] | rw [ite_eq_right hib] | rw [ite_eq_left hic])
              rw [hic])
          · rw [ite_eq_right hic]
            cases ba <;> cases bb <;> cases bc <;> (
              repeat (first | rw [hT] | rw [hF] | rw [ite_eq_right hia] | rw [ite_eq_right hib] | rw [ite_eq_right
                  hic]))
    have hAtA := hEval a; rw [ite_eq_left rfl] at hAtA
    have hAtB := hEval b; rw [ite_eq_right hab.symm, ite_eq_left rfl] at hAtB
    have hAtC := hEval c; rw [ite_eq_right hac.symm, ite_eq_right hbc.symm, ite_eq_left rfl] at hAtC
    dsimp only [ind]
    rw [hAtA, hAtB, hAtC]
    have hFlipEq : ∀ x b : Bool, boolEq (if b then !x else x) b = !x := by
      intro x b; cases x <;> cases b <;> rfl
    rw [hFlipEq (s a) ba, hFlipEq (s b) bb, hFlipEq (s c) bc]
    by_cases hCond : s a = false ∧ s b = false ∧ s c = false
    · rw [ite_eq_left hCond, hCond.1, hCond.2.1, hCond.2.2]
      change f (flipIf a ba (flipIf b bb (flipIf c bc s))) = f (setTriple s a b c ba bb bc)
      refine hCong _ _ (fun i => ?_)
      rw [hEval i]
      unfold setTriple
      rcases hCond with ⟨hsa, hsb, hsc⟩
      by_cases hia : i = a
      · rw [ite_eq_left hia, ite_eq_left hia, hsa]; cases ba <;> rfl
      · rw [ite_eq_right hia, ite_eq_right hia]
        by_cases hib : i = b
        · rw [ite_eq_left hib, ite_eq_left hib, hsb]; cases bb <;> rfl
        · rw [ite_eq_right hib, ite_eq_right hib]
          by_cases hic : i = c
          · rw [ite_eq_left hic, ite_eq_left hic, hsc]; cases bc <;> rfl
          · rw [ite_eq_right hic, ite_eq_right hic]
    · rw [ite_eq_right hCond]
      cases ha : s a <;> cases hb : s b <;> cases hc : s c <;>
        (first | exact False.elim (hCond ⟨ha, hb, hc⟩) | rfl)
  rw [hSplit,
      hShiftBit false false false, hShiftBit false false true,
      hShiftBit false true false, hShiftBit false true true,
      hShiftBit true false false, hShiftBit true false true,
      hShiftBit true true false, hShiftBit true true true,
      ← sumStates_add, ← sumStates_add, ← sumStates_add, ← sumStates_add,
      ← sumStates_add, ← sumStates_add, ← sumStates_add]
  refine sumStates_congr (fun s => ?_)
  by_cases hCond : s a = false ∧ s b = false ∧ s c = false
  · rw [ite_eq_left hCond, ite_eq_left hCond, ite_eq_left hCond, ite_eq_left hCond,
        ite_eq_left hCond, ite_eq_left hCond, ite_eq_left hCond, ite_eq_left hCond, ite_eq_left hCond]
  · rw [ite_eq_right hCond, ite_eq_right hCond, ite_eq_right hCond, ite_eq_right hCond,
        ite_eq_right hCond, ite_eq_right hCond, ite_eq_right hCond, ite_eq_right hCond, ite_eq_right hCond]
    repeat rw [add_zero]

private theorem r3LeftSlotInfo_snd_lt (u : Fin 12) : (r3LeftSlotInfo u).2 < 4 := by
  revert u; decide

private theorem r3LeftSlotInfo_fst_lt (u : Fin 12) : (r3LeftSlotInfo u).1 < 3 := by
  revert u; decide

private theorem r3LeftOfInfo_slot (u : Fin 12) :
    r3LeftOfInfo (r3LeftSlotInfo u).1 (r3LeftSlotInfo u).2 = u := by
  revert u; decide

private theorem r3RightSlotInfo_snd_lt (u : Fin 12) : (r3RightSlotInfo u).2 < 4 := by
  revert u; decide

private theorem r3RightSlotInfo_fst_lt (u : Fin 12) : (r3RightSlotInfo u).1 < 3 := by
  revert u; decide

private theorem r3LeftSlotInfo_ofInfo (ci : Fin 3) (r : Fin 4) :
    r3LeftSlotInfo (r3LeftOfInfo ci.val r.val) = (ci.val, r.val) := by
  revert ci r; decide

private theorem r3RightSlotInfo_ofInfo (ci : Fin 3) (r : Fin 4) :
    r3RightSlotInfo (r3RightOfInfo ci.val r.val) = (ci.val, r.val) := by
  revert ci r; decide

private def r3ConjSmooth (D : LinkDiagram) (cfg : R3Config D) (s : Fin D.crossings → Bool) :
    Bijection (4 * D.crossings) (4 * D.crossings) :=
  let halfBij := r3Half cfg
  let halfBijInv : Bijection (4 * D.crossings) (4 * D.crossings) :=
    { forward := halfBij.backward
      backward := halfBij.forward
      backward_forward := halfBij.forward_backward
      forward_backward := halfBij.backward_forward }
  Bijection.comp halfBijInv (Bijection.comp (smoothInv (slideR3 D cfg) s) halfBij)

private def r3InfoToHalf {D : LinkDiagram} (cfg : R3Config D) (ci r : Nat) (hr : r < 4) : Fin (4 * D.crossings) :=
  let cIdx : Fin D.crossings := if ci = 0 then cfg.a else if ci = 1 then cfg.b else cfg.c
  ⟨4 * cIdx.val + r, by have := cIdx.isLt; omega0⟩

private def r3Loc {D : LinkDiagram} (cfg : R3Config D) (u : Fin 12) : Fin (4 * D.crossings) :=
  let pr := r3LeftSlotInfo u
  r3InfoToHalf cfg pr.1 pr.2 (r3LeftSlotInfo_snd_lt u)

/-- Conjugation and locality properties of `r3Half cfg` for Reidemeister III. -/
private theorem r3Half_conj_properties (D : LinkDiagram) (cfg : R3Config D) :
    (∀ u₁ u₂ : Fin 12, r3Loc cfg u₁ = r3Loc cfg u₂ → u₁ = u₂) ∧
    (∀ i : Fin 6, (edgeInv D).forward (r3Loc cfg ⟨6 + i.val, by have := i.isLt; omega0⟩) =
      r3Loc cfg ⟨6 + (r3IntEdge i).val, by have := (r3IntEdge i).isLt; omega0⟩) ∧
    (∀ h : Fin (4 * D.crossings), edgeInvFwd (slideR3 D cfg) ((r3Half cfg).forward h) =
      (r3Half cfg).forward (edgeInvFwd D h)) ∧
    (∀ u : Fin 12, (r3Half cfg).forward (r3Loc cfg u) =
      r3InfoToHalf cfg (r3RightSlotInfo u).1 (r3RightSlotInfo u).2 (r3RightSlotInfo_snd_lt u)) ∧
    (∀ h : Fin (4 * D.crossings), (∀ u, r3Loc cfg u ≠ h) →
      let c : Fin D.crossings := ⟨h.val / 4, by have := h.isLt; omega0⟩
      c ≠ cfg.a ∧ c ≠ cfg.b ∧ c ≠ cfg.c) ∧
    (∀ h : Fin (4 * D.crossings), (∀ u, r3Loc cfg u ≠ h) →
      (r3Half cfg).forward h = h ∧ (r3Half cfg).backward h = h) := by
  let D' := slideR3 D cfg
  let n := D.crossings
  have hn : n = D.crossings := rfl
  have hCross : D'.crossings = n := rfl
  let loc := r3Loc cfg
  have hLocInj : ∀ u₁ u₂ : Fin 12, loc u₁ = loc u₂ → u₁ = u₂ := by
    intro u₁ u₂ hEq
    have hVal := congrArg Fin.val hEq
    have hDiv : (loc u₁).val / 4 = (loc u₂).val / 4 := congrArg (· / 4) hVal
    have hMod : (loc u₁).val % 4 = (loc u₂).val % 4 := congrArg (· % 4) hVal
    have hInfo : ∀ u : Fin 12,
        (loc u).val / 4 = (if (r3LeftSlotInfo u).1 = 0 then cfg.a.val
          else if (r3LeftSlotInfo u).1 = 1 then cfg.b.val else cfg.c.val) ∧
        (loc u).val % 4 = (r3LeftSlotInfo u).2 := by
      intro u
      have hSnd : (r3LeftSlotInfo u).2 < 4 := r3LeftSlotInfo_snd_lt u
      let cIdx : Fin n := if (r3LeftSlotInfo u).1 = 0 then cfg.a
        else if (r3LeftSlotInfo u).1 = 1 then cfg.b else cfg.c
      have hLocVal : (loc u).val = 4 * cIdx.val + (r3LeftSlotInfo u).2 := rfl
      have hCVal : cIdx.val = (if (r3LeftSlotInfo u).1 = 0 then cfg.a.val
          else if (r3LeftSlotInfo u).1 = 1 then cfg.b.val else cfg.c.val) := by
        dsimp only [cIdx]
        by_cases h0 : (r3LeftSlotInfo u).1 = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases h1 : (r3LeftSlotInfo u).1 = 1
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
      rw [hLocVal, ← hCVal]
      exact ⟨by omega0, by omega0⟩
    have hD1 := (hInfo u₁).1; have hM1 := (hInfo u₁).2
    have hD2 := (hInfo u₂).1; have hM2 := (hInfo u₂).2
    rw [hD1, hD2] at hDiv
    rw [hM1, hM2] at hMod
    have hCiEq : (r3LeftSlotInfo u₁).1 = (r3LeftSlotInfo u₂).1 := by
      have h1 : (r3LeftSlotInfo u₁).1 < 3 := r3LeftSlotInfo_fst_lt u₁
      have h2 : (r3LeftSlotInfo u₂).1 < 3 := r3LeftSlotInfo_fst_lt u₂
      have := cfg.laws.hab; have := cfg.laws.hac; have := cfg.laws.hbc
      by_cases a1 : (r3LeftSlotInfo u₁).1 = 0 <;> by_cases a2 : (r3LeftSlotInfo u₂).1 = 0
      · exact a1.trans a2.symm
      · rw [ite_eq_left a1, ite_eq_right a2] at hDiv
        by_cases b2 : (r3LeftSlotInfo u₂).1 = 1
        · rw [ite_eq_left b2] at hDiv; exact False.elim (cfg.laws.hab hDiv)
        · rw [ite_eq_right b2] at hDiv; exact False.elim (cfg.laws.hac hDiv)
      · rw [ite_eq_right a1, ite_eq_left a2] at hDiv
        by_cases b1 : (r3LeftSlotInfo u₁).1 = 1
        · rw [ite_eq_left b1] at hDiv; exact False.elim (cfg.laws.hab hDiv.symm)
        · rw [ite_eq_right b1] at hDiv; exact False.elim (cfg.laws.hac hDiv.symm)
      · rw [ite_eq_right a1, ite_eq_right a2] at hDiv
        by_cases b1 : (r3LeftSlotInfo u₁).1 = 1 <;> by_cases b2 : (r3LeftSlotInfo u₂).1 = 1
        · exact b1.trans b2.symm
        · rw [ite_eq_left b1, ite_eq_right b2] at hDiv; exact False.elim (cfg.laws.hbc hDiv)
        · rw [ite_eq_right b1, ite_eq_left b2] at hDiv; exact False.elim (cfg.laws.hbc hDiv.symm)
        · omega0
    rw [← r3LeftOfInfo_slot u₁, ← r3LeftOfInfo_slot u₂, hCiEq, hMod]
  have hIntE : ∀ i : Fin 6,
      (edgeInv D).forward (loc ⟨6 + i.val, by have := i.isLt; omega0⟩) =
        loc ⟨6 + (r3IntEdge i).val, by have := (r3IntEdge i).isLt; omega0⟩ := by
    intro i
    rcases i with ⟨iv, hiv⟩
    match iv, hiv with
    | 0, _ =>
        have hL : loc ⟨6, by decide⟩ = outHalf (overPort cfg.a) :=
          Fin.ext (by change 4 * cfg.a.val + 1 = 2 * (2 * cfg.a.val) + 1; omega0)
        have hR : loc ⟨7, by decide⟩ = inHalf (overPort cfg.b) :=
          Fin.ext (by change 4 * cfg.b.val + 0 = 2 * (2 * cfg.b.val); omega0)
        change edgeInvFwd D (loc ⟨6, by decide⟩) = loc ⟨7, by decide⟩
        rw [hL, hR, edgeInvFwd_out, cfg.laws.edgeAB]
    | 1, _ =>
        have hL : loc ⟨7, by decide⟩ = inHalf (overPort cfg.b) :=
          Fin.ext (by change 4 * cfg.b.val + 0 = 2 * (2 * cfg.b.val); omega0)
        have hR : loc ⟨6, by decide⟩ = outHalf (overPort cfg.a) :=
          Fin.ext (by change 4 * cfg.a.val + 1 = 2 * (2 * cfg.a.val) + 1; omega0)
        change edgeInvFwd D (loc ⟨7, by decide⟩) = loc ⟨6, by decide⟩
        rw [hL, hR, edgeInvFwd_in, ← cfg.laws.edgeAB, D.glue.backward_forward]
    | 2, _ =>
        have hL : loc ⟨8, by decide⟩ = outHalf (underPort cfg.a) :=
          Fin.ext (by change 4 * cfg.a.val + 3 = 2 * (2 * cfg.a.val + 1) + 1; omega0)
        have hR : loc ⟨9, by decide⟩ = inHalf (overPort cfg.c) :=
          Fin.ext (by change 4 * cfg.c.val + 0 = 2 * (2 * cfg.c.val); omega0)
        change edgeInvFwd D (loc ⟨8, by decide⟩) = loc ⟨9, by decide⟩
        rw [hL, hR, edgeInvFwd_out, cfg.laws.edgeAC]
    | 3, _ =>
        have hL : loc ⟨9, by decide⟩ = inHalf (overPort cfg.c) :=
          Fin.ext (by change 4 * cfg.c.val + 0 = 2 * (2 * cfg.c.val); omega0)
        have hR : loc ⟨8, by decide⟩ = outHalf (underPort cfg.a) :=
          Fin.ext (by change 4 * cfg.a.val + 3 = 2 * (2 * cfg.a.val + 1) + 1; omega0)
        change edgeInvFwd D (loc ⟨9, by decide⟩) = loc ⟨8, by decide⟩
        rw [hL, hR, edgeInvFwd_in, ← cfg.laws.edgeAC, D.glue.backward_forward]
    | 4, _ =>
        have hL : loc ⟨10, by decide⟩ = outHalf (underPort cfg.b) :=
          Fin.ext (by change 4 * cfg.b.val + 3 = 2 * (2 * cfg.b.val + 1) + 1; omega0)
        have hR : loc ⟨11, by decide⟩ = inHalf (underPort cfg.c) :=
          Fin.ext (by change 4 * cfg.c.val + 2 = 2 * (2 * cfg.c.val + 1); omega0)
        change edgeInvFwd D (loc ⟨10, by decide⟩) = loc ⟨11, by decide⟩
        rw [hL, hR, edgeInvFwd_out, cfg.laws.edgeBC]
    | 5, _ =>
        have hL : loc ⟨11, by decide⟩ = inHalf (underPort cfg.c) :=
          Fin.ext (by change 4 * cfg.c.val + 2 = 2 * (2 * cfg.c.val + 1); omega0)
        have hR : loc ⟨10, by decide⟩ = outHalf (underPort cfg.b) :=
          Fin.ext (by change 4 * cfg.b.val + 3 = 2 * (2 * cfg.b.val + 1) + 1; omega0)
        change edgeInvFwd D (loc ⟨11, by decide⟩) = loc ⟨10, by decide⟩
        rw [hL, hR, edgeInvFwd_in, ← cfg.laws.edgeBC, D.glue.backward_forward]
    | iv + 6, hiv => exact False.elim (by omega0)
  let halfBij := r3Half cfg
  have hR3HalfPort : ∀ p : Fin (2 * n),
      halfBij.forward (inHalf p) = inHalf ((r3Cycle cfg).forward p) ∧
      halfBij.forward (outHalf p) = outHalf ((r3Cycle cfg).forward p) := by
    intro p
    constructor
    · apply Fin.ext
      change 2 * ((r3Cycle cfg).forward ⟨(2 * p.val) / 2, _⟩).val + (2 * p.val) % 2 =
        2 * ((r3Cycle cfg).forward p).val
      have hP : (⟨(2 * p.val) / 2, by have := p.isLt; omega0⟩ : Fin (2 * n)) = p :=
        Fin.ext (by change (2 * p.val) / 2 = p.val; omega0)
      rw [hP]; omega0
    · apply Fin.ext
      change 2 * ((r3Cycle cfg).forward ⟨(2 * p.val + 1) / 2, _⟩).val + (2 * p.val + 1) % 2 =
        2 * ((r3Cycle cfg).forward p).val + 1
      have hP : (⟨(2 * p.val + 1) / 2, by have := p.isLt; omega0⟩ : Fin (2 * n)) = p :=
        Fin.ext (by change (2 * p.val + 1) / 2 = p.val; omega0)
      rw [hP]; omega0
  have hEdgeConj : ∀ h : Fin (4 * n),
      edgeInvFwd D' (halfBij.forward h) = halfBij.forward (edgeInvFwd D h) := by
    intro h
    let p : Fin (2 * n) := ⟨h.val / 2, by have := h.isLt; omega0⟩
    by_cases hEven : h.val % 2 = 0
    · have hIn : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
      rw [hIn, (hR3HalfPort p).1, edgeInvFwd_in D p, (hR3HalfPort (D.glue.backward p)).2]
      refine Eq.trans (edgeInvFwd_in D' ((r3Cycle cfg).forward p)) ?_
      apply congrArg outHalf
      change (r3Cycle cfg).forward (D.glue.backward ((r3Cycle cfg).backward ((r3Cycle cfg).forward p))) = _
      rw [(r3Cycle cfg).backward_forward]
    · have hOut : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
      rw [hOut, (hR3HalfPort p).2, edgeInvFwd_out D p, (hR3HalfPort (D.glue.forward p)).1]
      refine Eq.trans (edgeInvFwd_out D' ((r3Cycle cfg).forward p)) ?_
      apply congrArg inHalf
      change (r3Cycle cfg).forward (D.glue.forward ((r3Cycle cfg).backward ((r3Cycle cfg).forward p))) = _
      rw [(r3Cycle cfg).backward_forward]
  have hR3Half_loc : ∀ u : Fin 12,
      halfBij.forward (loc u) =
        r3InfoToHalf cfg (r3RightSlotInfo u).1 (r3RightSlotInfo u).2 (r3RightSlotInfo_snd_lt u) := by
    intro u
    have hCycleEval :
        (r3Cycle cfg).forward (overPort cfg.a) = overPort cfg.b ∧
        (r3Cycle cfg).forward (overPort cfg.b) = overPort cfg.c ∧
        (r3Cycle cfg).forward (overPort cfg.c) = underPort cfg.c ∧
        (r3Cycle cfg).forward (underPort cfg.c) = underPort cfg.b ∧
        (r3Cycle cfg).forward (underPort cfg.b) = underPort cfg.a ∧
        (r3Cycle cfg).forward (underPort cfg.a) = overPort cfg.a := by
      have h1 := cfg.laws.hab; have h2 := cfg.laws.hac; have h3 := cfg.laws.hbc
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold r3Cycle r3CycleFwd; dsimp only; rw [ite_eq_left rfl]
      · unfold r3Cycle r3CycleFwd; dsimp only
        rw [ite_eq_right (by change 2 * cfg.b.val ≠ 2 * cfg.a.val; omega0), ite_eq_left rfl]
      · unfold r3Cycle r3CycleFwd; dsimp only
        rw [ite_eq_right (by change 2 * cfg.c.val ≠ 2 * cfg.a.val; omega0),
            ite_eq_right (by change 2 * cfg.c.val ≠ 2 * cfg.b.val; omega0), ite_eq_left rfl]
      · unfold r3Cycle r3CycleFwd; dsimp only
        rw [ite_eq_right (by change 2 * cfg.c.val + 1 ≠ 2 * cfg.a.val; omega0),
            ite_eq_right (by change 2 * cfg.c.val + 1 ≠ 2 * cfg.b.val; omega0),
            ite_eq_right (by change 2 * cfg.c.val + 1 ≠ 2 * cfg.c.val; omega0), ite_eq_left rfl]
      · unfold r3Cycle r3CycleFwd; dsimp only
        rw [ite_eq_right (by change 2 * cfg.b.val + 1 ≠ 2 * cfg.a.val; omega0),
            ite_eq_right (by change 2 * cfg.b.val + 1 ≠ 2 * cfg.b.val; omega0),
            ite_eq_right (by change 2 * cfg.b.val + 1 ≠ 2 * cfg.c.val; omega0),
            ite_eq_right (by change 2 * cfg.b.val + 1 ≠ 2 * cfg.c.val + 1; omega0), ite_eq_left rfl]
      · unfold r3Cycle r3CycleFwd; dsimp only
        rw [ite_eq_right (by change 2 * cfg.a.val + 1 ≠ 2 * cfg.a.val; omega0),
            ite_eq_right (by change 2 * cfg.a.val + 1 ≠ 2 * cfg.b.val; omega0),
            ite_eq_right (by change 2 * cfg.a.val + 1 ≠ 2 * cfg.c.val; omega0),
            ite_eq_right (by change 2 * cfg.a.val + 1 ≠ 2 * cfg.c.val + 1; omega0),
            ite_eq_right (by change 2 * cfg.a.val + 1 ≠ 2 * cfg.b.val + 1; omega0), ite_eq_left rfl]
    have hInOver : ∀ c : Fin n, inHalf (overPort c) = ⟨4 * c.val + 0, by have := c.isLt; omega0⟩ :=
      fun c => Fin.ext (by change 2 * (2 * c.val) = 4 * c.val + 0; omega0)
    have hOutOver : ∀ c : Fin n, outHalf (overPort c) = ⟨4 * c.val + 1, by have := c.isLt; omega0⟩ :=
      fun c => Fin.ext (by change 2 * (2 * c.val) + 1 = 4 * c.val + 1; omega0)
    have hInUnder : ∀ c : Fin n, inHalf (underPort c) = ⟨4 * c.val + 2, by have := c.isLt; omega0⟩ :=
      fun c => Fin.ext (by change 2 * (2 * c.val + 1) = 4 * c.val + 2; omega0)
    have hOutUnder : ∀ c : Fin n, outHalf (underPort c) = ⟨4 * c.val + 3, by have := c.isLt; omega0⟩ :=
      fun c => Fin.ext (by change 2 * (2 * c.val + 1) + 1 = 4 * c.val + 3; omega0)
    rcases u with ⟨v, hv⟩
    match v, hv with
    | 0, _ =>
        change halfBij.forward ⟨4 * cfg.a.val + 0, _⟩ = ⟨4 * cfg.b.val + 0, _⟩
        rw [← hInOver cfg.a, ← hInOver cfg.b]
        exact (hR3HalfPort (overPort cfg.a)).1.trans (congrArg inHalf hCycleEval.1)
    | 1, _ =>
        change halfBij.forward ⟨4 * cfg.a.val + 2, _⟩ = ⟨4 * cfg.a.val + 0, _⟩
        rw [← hInUnder cfg.a, ← hInOver cfg.a]
        exact (hR3HalfPort (underPort cfg.a)).1.trans (congrArg inHalf hCycleEval.2.2.2.2.2)
    | 2, _ =>
        change halfBij.forward ⟨4 * cfg.b.val + 2, _⟩ = ⟨4 * cfg.a.val + 2, _⟩
        rw [← hInUnder cfg.b, ← hInUnder cfg.a]
        exact (hR3HalfPort (underPort cfg.b)).1.trans (congrArg inHalf hCycleEval.2.2.2.2.1)
    | 3, _ =>
        change halfBij.forward ⟨4 * cfg.b.val + 1, _⟩ = ⟨4 * cfg.c.val + 1, _⟩
        rw [← hOutOver cfg.b, ← hOutOver cfg.c]
        exact (hR3HalfPort (overPort cfg.b)).2.trans (congrArg outHalf hCycleEval.2.1)
    | 4, _ =>
        change halfBij.forward ⟨4 * cfg.c.val + 1, _⟩ = ⟨4 * cfg.c.val + 3, _⟩
        rw [← hOutOver cfg.c, ← hOutUnder cfg.c]
        exact (hR3HalfPort (overPort cfg.c)).2.trans (congrArg outHalf hCycleEval.2.2.1)
    | 5, _ =>
        change halfBij.forward ⟨4 * cfg.c.val + 3, _⟩ = ⟨4 * cfg.b.val + 3, _⟩
        rw [← hOutUnder cfg.c, ← hOutUnder cfg.b]
        exact (hR3HalfPort (underPort cfg.c)).2.trans (congrArg outHalf hCycleEval.2.2.2.1)
    | 6, _ =>
        change halfBij.forward ⟨4 * cfg.a.val + 1, _⟩ = ⟨4 * cfg.b.val + 1, _⟩
        rw [← hOutOver cfg.a, ← hOutOver cfg.b]
        exact (hR3HalfPort (overPort cfg.a)).2.trans (congrArg outHalf hCycleEval.1)
    | 7, _ =>
        change halfBij.forward ⟨4 * cfg.b.val + 0, _⟩ = ⟨4 * cfg.c.val + 0, _⟩
        rw [← hInOver cfg.b, ← hInOver cfg.c]
        exact (hR3HalfPort (overPort cfg.b)).1.trans (congrArg inHalf hCycleEval.2.1)
    | 8, _ =>
        change halfBij.forward ⟨4 * cfg.a.val + 3, _⟩ = ⟨4 * cfg.a.val + 1, _⟩
        rw [← hOutUnder cfg.a, ← hOutOver cfg.a]
        exact (hR3HalfPort (underPort cfg.a)).2.trans (congrArg outHalf hCycleEval.2.2.2.2.2)
    | 9, _ =>
        change halfBij.forward ⟨4 * cfg.c.val + 0, _⟩ = ⟨4 * cfg.c.val + 2, _⟩
        rw [← hInOver cfg.c, ← hInUnder cfg.c]
        exact (hR3HalfPort (overPort cfg.c)).1.trans (congrArg inHalf hCycleEval.2.2.1)
    | 10, _ =>
        change halfBij.forward ⟨4 * cfg.b.val + 3, _⟩ = ⟨4 * cfg.a.val + 3, _⟩
        rw [← hOutUnder cfg.b, ← hOutUnder cfg.a]
        exact (hR3HalfPort (underPort cfg.b)).2.trans (congrArg outHalf hCycleEval.2.2.2.2.1)
    | 11, _ =>
        change halfBij.forward ⟨4 * cfg.c.val + 2, _⟩ = ⟨4 * cfg.b.val + 2, _⟩
        rw [← hInUnder cfg.c, ← hInUnder cfg.b]
        exact (hR3HalfPort (underPort cfg.c)).1.trans (congrArg inHalf hCycleEval.2.2.2.1)
    | v + 12, hv => exact False.elim (by omega0)
  have hNotInLoc_crossing : ∀ h : Fin (4 * n), (∀ u, loc u ≠ h) →
      let c : Fin n := ⟨h.val / 4, by have := h.isLt; omega0⟩
      c ≠ cfg.a ∧ c ≠ cfg.b ∧ c ≠ cfg.c := by
    intro h hNotIn
    let c : Fin n := ⟨h.val / 4, by have := h.isLt; omega0⟩
    let r := h.val % 4
    have hr : r < 4 := by omega0
    have hHit : ∀ ci : Fin 3, (ci.val = 0 → c = cfg.a) → (ci.val = 1 → c = cfg.b) → (ci.val = 2 → c = cfg.c) →
        False := by
      intro ci ha hb hc
      let u := r3LeftOfInfo ci.val r
      have hInfoU : r3LeftSlotInfo u = (ci.val, r) := r3LeftSlotInfo_ofInfo ci ⟨r, hr⟩
      have hEq : loc u = h := by
        apply Fin.ext
        change 4 * (if (r3LeftSlotInfo u).1 = 0 then cfg.a else if (r3LeftSlotInfo u).1 = 1 then cfg.b else cfg.c).val +
          (r3LeftSlotInfo u).2 = h.val
        rw [hInfoU]; dsimp only
        by_cases h0 : ci.val = 0
        · rw [ite_eq_left h0, ← ha h0]; change 4 * (h.val / 4) + h.val % 4 = h.val; omega0
        · rw [ite_eq_right h0]
          by_cases h1 : ci.val = 1
          · rw [ite_eq_left h1, ← hb h1]; change 4 * (h.val / 4) + h.val % 4 = h.val; omega0
          · have h2 : ci.val = 2 := by have := ci.isLt; omega0
            rw [ite_eq_right h1, ← hc h2]; change 4 * (h.val / 4) + h.val % 4 = h.val; omega0
      exact hNotIn u hEq
    exact ⟨fun ha => hHit ⟨0, by decide⟩ (fun _ => ha) (fun h => by cases h) (fun h => by cases h),
      fun hb => hHit ⟨1, by decide⟩ (fun h => by cases h) (fun _ => hb) (fun h => by cases h),
      fun hc => hHit ⟨2, by decide⟩ (fun h => by cases h) (fun h => by cases h) (fun _ => hc)⟩
  have hR3Half_ext : ∀ h : Fin (4 * n), (∀ u, loc u ≠ h) →
      halfBij.forward h = h ∧ halfBij.backward h = h := by
    intro h hNotIn
    have ⟨hNeA, hNeB, hNeC⟩ := hNotInLoc_crossing h hNotIn
    have hValA : h.val / 4 ≠ cfg.a.val := fun hv => hNeA (Fin.ext hv)
    have hValB : h.val / 4 ≠ cfg.b.val := fun hv => hNeB (Fin.ext hv)
    have hValC : h.val / 4 ≠ cfg.c.val := fun hv => hNeC (Fin.ext hv)
    let p : Fin (2 * n) := ⟨h.val / 2, by have := h.isLt; omega0⟩
    have hFixP : (r3Cycle cfg).forward p = p := by
      unfold r3Cycle r3CycleFwd; dsimp only
      rw [ite_eq_right (by change h.val / 2 ≠ 2 * cfg.a.val; omega0),
          ite_eq_right (by change h.val / 2 ≠ 2 * cfg.b.val; omega0),
          ite_eq_right (by change h.val / 2 ≠ 2 * cfg.c.val; omega0),
          ite_eq_right (by change h.val / 2 ≠ 2 * cfg.c.val + 1; omega0),
          ite_eq_right (by change h.val / 2 ≠ 2 * cfg.b.val + 1; omega0),
          ite_eq_right (by change h.val / 2 ≠ 2 * cfg.a.val + 1; omega0)]
    have hFwd : halfBij.forward h = h := by
      apply Fin.ext
      change 2 * ((r3Cycle cfg).forward p).val + h.val % 2 = h.val
      rw [hFixP]; change 2 * (h.val / 2) + h.val % 2 = h.val; omega0
    exact ⟨hFwd, by have hB := congrArg halfBij.backward hFwd; rw [halfBij.backward_forward] at hB; exact hB.symm⟩
  exact ⟨hLocInj, hIntE, hEdgeConj, hR3Half_loc, hNotInLoc_crossing, hR3Half_ext⟩

/-- Oriented-smoothing-parameterized state on `D` at the three R3 crossings `(a, b, c)`. -/
private def r3StateOf (D : LinkDiagram) (cfg : R3Config D) (s : Fin D.crossings → Bool)
    (oa ob oc : Bool) : Fin D.crossings → Bool :=
  let mkBool (o : Bool) : Bool := if cfg.sign == .positive then !o else o
  setTriple s cfg.a cfg.b cfg.c (mkBool oa) (mkBool ob) (mkBool oc)

/-- Smooth-involution compatibility facts for `r3Loc` and `r3ConjSmooth` in Reidemeister III. -/
private theorem slideR3_smooth_facts (D : LinkDiagram) (cfg : R3Config D) :
    (∀ (s : Fin D.crossings → Bool) (oa ob oc : Bool),
      orbitCount (stateStep (slideR3 D cfg) (r3StateOf D cfg s oa ob oc)) =
        orbitCount (Bijection.comp (r3ConjSmooth D cfg (r3StateOf D cfg s oa ob oc)) (edgeInv D))) ∧
    (∀ (s : Fin D.crossings → Bool) (oa ob oc : Bool) (u : Fin 12),
      (smoothInv D (r3StateOf D cfg s oa ob oc)).forward (r3Loc cfg u) =
        r3Loc cfg (r3LeftSmooth oa ob oc u)) ∧
    (∀ (s : Fin D.crossings → Bool) (oa ob oc : Bool) (u : Fin 12),
      (r3ConjSmooth D cfg (r3StateOf D cfg s oa ob oc)).forward (r3Loc cfg u) =
        r3Loc cfg (r3RightSmooth oa ob oc u)) ∧
    (∀ (s : Fin D.crossings → Bool) (oa ob oc : Bool) (h : Fin (4 * D.crossings)),
      (∀ u, r3Loc cfg u ≠ h) →
      (smoothInv D (r3StateOf D cfg s oa ob oc)).forward h = smoothInvFwd D s h ∧
      ∀ u, r3Loc cfg u ≠ smoothInvFwd D s h) ∧
    (∀ (s : Fin D.crossings → Bool) (oa ob oc : Bool) (h : Fin (4 * D.crossings)),
      (∀ u, r3Loc cfg u ≠ h) →
      (r3ConjSmooth D cfg (r3StateOf D cfg s oa ob oc)).forward h = smoothInvFwd D s h) := by
  let D' := slideR3 D cfg
  let n := D.crossings
  have hab : cfg.a ≠ cfg.b := fun h => cfg.laws.hab (congrArg Fin.val h)
  have hac : cfg.a ≠ cfg.c := fun h => cfg.laws.hac (congrArg Fin.val h)
  have hbc : cfg.b ≠ cfg.c := fun h => cfg.laws.hbc (congrArg Fin.val h)
  let infoToHalf := r3InfoToHalf cfg
  let loc := r3Loc cfg
  let halfBij := r3Half cfg
  have ⟨_, _, hEdgeConj, hR3Half_loc, hNotInLoc_crossing, hR3Half_ext⟩ :=
    r3Half_conj_properties D cfg
  have hOriMk : ∀ o : Bool,
      isOrientedSmoothing cfg.sign (if cfg.sign == .positive then !o else o) = o := by
    intro o; cases cfg.sign <;> cases o <;> rfl
  have hConjOrbit : ∀ (s : Fin n → Bool) (oa ob oc : Bool),
      orbitCount (stateStep D' (r3StateOf D cfg s oa ob oc)) =
        orbitCount (Bijection.comp (r3ConjSmooth D cfg (r3StateOf D cfg s oa ob oc)) (edgeInv D)) := by
    intro s oa ob oc
    symm
    refine orbitCount_conjugate halfBij
      (Bijection.comp (r3ConjSmooth D cfg (r3StateOf D cfg s oa ob oc)) (edgeInv D))
      (stateStep D' (r3StateOf D cfg s oa ob oc)) (fun h => ?_)
    change smoothInvFwd D' (r3StateOf D cfg s oa ob oc) (edgeInvFwd D' (halfBij.forward h)) =
      halfBij.forward (halfBij.backward (smoothInvFwd D' (r3StateOf D cfg s oa ob oc)
        (halfBij.forward (edgeInvFwd D h))))
    rw [hEdgeConj h]
    exact (halfBij.forward_backward
      (smoothInvFwd D' (r3StateOf D cfg s oa ob oc) (halfBij.forward (edgeInvFwd D h)))).symm
  have hLeftSmoothLoc : ∀ (s : Fin n → Bool) (oa ob oc : Bool) (u : Fin 12),
      (smoothInv D (r3StateOf D cfg s oa ob oc)).forward (loc u) =
        loc (r3LeftSmooth oa ob oc u) := by
    intro s oa ob oc u
    have hAt : ∀ ci r (hr : r < 4),
        smoothInvFwd D (r3StateOf D cfg s oa ob oc) (infoToHalf ci r hr) =
          infoToHalf ci (smoothOffset (if ci = 0 then oa else if ci = 1 then ob else oc) r)
            (smoothOffset_lt _ r) := by
      intro ci r hr
      by_cases h0 : ci = 0
      · subst h0; apply Fin.ext
        change (smoothInvFwd D (r3StateOf D cfg s oa ob oc) ⟨4 * cfg.a.val + r, _⟩).val = _
        rw [smoothInvFwd_eval D (r3StateOf D cfg s oa ob oc) cfg.a r hr, cfg.laws.signA]
        have hSa : r3StateOf D cfg s oa ob oc cfg.a =
            (if cfg.sign == .positive then !oa else oa) := ite_eq_left rfl
        rw [hSa, hOriMk oa]; rfl
      · by_cases h1 : ci = 1
        · subst h1; apply Fin.ext
          change (smoothInvFwd D (r3StateOf D cfg s oa ob oc) ⟨4 * cfg.b.val + r, _⟩).val = _
          rw [smoothInvFwd_eval D (r3StateOf D cfg s oa ob oc) cfg.b r hr, cfg.laws.signB]
          have hSb : r3StateOf D cfg s oa ob oc cfg.b =
              (if cfg.sign == .positive then !ob else ob) := by
            unfold r3StateOf setTriple; rw [ite_eq_right hab.symm, ite_eq_left rfl]
          rw [hSb, hOriMk ob]; rfl
        · have hC : infoToHalf ci r hr = ⟨4 * cfg.c.val + r, by have := cfg.c.isLt; omega0⟩ :=
            Fin.ext (by
              unfold infoToHalf r3InfoToHalf; dsimp only; rw [ite_eq_right h0, ite_eq_right h1])
          rw [hC]; apply Fin.ext
          rw [smoothInvFwd_eval D (r3StateOf D cfg s oa ob oc) cfg.c r hr, cfg.laws.signC]
          have hSc : r3StateOf D cfg s oa ob oc cfg.c =
              (if cfg.sign == .positive then !oc else oc) := by
            unfold r3StateOf setTriple
            rw [ite_eq_right hac.symm, ite_eq_right hbc.symm, ite_eq_left rfl]
          rw [hSc, hOriMk oc]
          unfold infoToHalf r3InfoToHalf; dsimp only
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]
    change smoothInvFwd D (r3StateOf D cfg s oa ob oc)
      (infoToHalf (r3LeftSlotInfo u).1 (r3LeftSlotInfo u).2 (r3LeftSlotInfo_snd_lt u)) = _
    rw [hAt]
    let ci := (r3LeftSlotInfo u).1
    let r := (r3LeftSlotInfo u).2
    let ori := if ci = 0 then oa else if ci = 1 then ob else oc
    have hCiLt : ci < 3 := r3LeftSlotInfo_fst_lt u
    have hOffLt : smoothOffset ori r < 4 := smoothOffset_lt ori r
    have hSlotEq : r3LeftSlotInfo (r3LeftSmooth oa ob oc u) = (ci, smoothOffset ori r) :=
      r3LeftSlotInfo_ofInfo ⟨ci, hCiLt⟩ ⟨smoothOffset ori r, hOffLt⟩
    have hFst : (r3LeftSlotInfo (r3LeftSmooth oa ob oc u)).1 = (ci, smoothOffset ori r).1 :=
      congrArg Prod.fst hSlotEq
    have hSnd : (r3LeftSlotInfo (r3LeftSmooth oa ob oc u)).2 = (ci, smoothOffset ori r).2 :=
      congrArg Prod.snd hSlotEq
    apply Fin.ext
    change (infoToHalf ci (smoothOffset ori r) hOffLt).val =
      (infoToHalf (r3LeftSlotInfo (r3LeftSmooth oa ob oc u)).1
        (r3LeftSlotInfo (r3LeftSmooth oa ob oc u)).2
        (r3LeftSlotInfo_snd_lt (r3LeftSmooth oa ob oc u))).val
    unfold infoToHalf r3InfoToHalf; dsimp only
    rw [hFst, hSnd]
  have hRightSmoothLoc : ∀ (s : Fin n → Bool) (oa ob oc : Bool) (u : Fin 12),
      (r3ConjSmooth D cfg (r3StateOf D cfg s oa ob oc)).forward (loc u) =
        loc (r3RightSmooth oa ob oc u) := by
    intro s oa ob oc u
    change halfBij.backward
      (smoothInvFwd D' (r3StateOf D cfg s oa ob oc) (halfBij.forward (loc u))) = _
    rw [hR3Half_loc u]
    have hAt : ∀ ci r (hr : r < 4),
        smoothInvFwd D' (r3StateOf D cfg s oa ob oc) (infoToHalf ci r hr) =
          infoToHalf ci (smoothOffset (if ci = 0 then oa else if ci = 1 then ob else oc) r)
            (smoothOffset_lt _ r) := by
      intro ci r hr
      by_cases h0 : ci = 0
      · subst h0; apply Fin.ext
        change (smoothInvFwd D' (r3StateOf D cfg s oa ob oc) ⟨4 * cfg.a.val + r, _⟩).val = _
        rw [smoothInvFwd_eval D' (r3StateOf D cfg s oa ob oc) cfg.a r hr]
        have hSg : D'.signs cfg.a = cfg.sign := cfg.laws.signA
        have hSa : r3StateOf D cfg s oa ob oc cfg.a =
            (if cfg.sign == .positive then !oa else oa) := ite_eq_left rfl
        rw [hSg, hSa, hOriMk oa]; rfl
      · by_cases h1 : ci = 1
        · subst h1; apply Fin.ext
          change (smoothInvFwd D' (r3StateOf D cfg s oa ob oc) ⟨4 * cfg.b.val + r, _⟩).val = _
          rw [smoothInvFwd_eval D' (r3StateOf D cfg s oa ob oc) cfg.b r hr]
          have hSg : D'.signs cfg.b = cfg.sign := cfg.laws.signB
          have hSb : r3StateOf D cfg s oa ob oc cfg.b =
              (if cfg.sign == .positive then !ob else ob) := by
            unfold r3StateOf setTriple; rw [ite_eq_right hab.symm, ite_eq_left rfl]
          rw [hSg, hSb, hOriMk ob]; rfl
        · have hC : infoToHalf ci r hr = ⟨4 * cfg.c.val + r, by have := cfg.c.isLt; omega0⟩ :=
            Fin.ext (by
              unfold infoToHalf r3InfoToHalf; dsimp only; rw [ite_eq_right h0, ite_eq_right h1])
          rw [hC]; apply Fin.ext
          change (smoothInvFwd D' (r3StateOf D cfg s oa ob oc) ⟨4 * cfg.c.val + r, _⟩).val = _
          rw [smoothInvFwd_eval D' (r3StateOf D cfg s oa ob oc) cfg.c r hr]
          have hSg : D'.signs cfg.c = cfg.sign := cfg.laws.signC
          have hSc : r3StateOf D cfg s oa ob oc cfg.c =
              (if cfg.sign == .positive then !oc else oc) := by
            unfold r3StateOf setTriple
            rw [ite_eq_right hac.symm, ite_eq_right hbc.symm, ite_eq_left rfl]
          rw [hSg, hSc, hOriMk oc]
          unfold infoToHalf r3InfoToHalf; dsimp only
          rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]
    have hBwdEq : ∀ (v : Fin 12) (h : Fin (4 * n)),
        halfBij.forward (loc v) = h → halfBij.backward h = loc v := by
      intro v h hEq; rw [← hEq, halfBij.backward_forward]
    apply hBwdEq
    rw [hR3Half_loc, hAt]
    let ci := (r3RightSlotInfo u).1
    let r := (r3RightSlotInfo u).2
    let ori := if ci = 0 then oa else if ci = 1 then ob else oc
    have hCiLt : ci < 3 := r3RightSlotInfo_fst_lt u
    have hOffLt : smoothOffset ori r < 4 := smoothOffset_lt ori r
    have hSlotEq : r3RightSlotInfo (r3RightSmooth oa ob oc u) = (ci, smoothOffset ori r) :=
      r3RightSlotInfo_ofInfo ⟨ci, hCiLt⟩ ⟨smoothOffset ori r, hOffLt⟩
    have hFst : (r3RightSlotInfo (r3RightSmooth oa ob oc u)).1 = (ci, smoothOffset ori r).1 :=
      congrArg Prod.fst hSlotEq
    have hSnd : (r3RightSlotInfo (r3RightSmooth oa ob oc u)).2 = (ci, smoothOffset ori r).2 :=
      congrArg Prod.snd hSlotEq
    apply Fin.ext
    change (infoToHalf (r3RightSlotInfo (r3RightSmooth oa ob oc u)).1
        (r3RightSlotInfo (r3RightSmooth oa ob oc u)).2
        (r3RightSlotInfo_snd_lt (r3RightSmooth oa ob oc u))).val =
      (infoToHalf ci (smoothOffset ori r) hOffLt).val
    unfold infoToHalf r3InfoToHalf; dsimp only
    rw [hFst, hSnd]
  have hExtSmoothLeft : ∀ (s : Fin n → Bool) (oa ob oc : Bool) (h : Fin (4 * n)),
      (∀ u, loc u ≠ h) →
      (smoothInv D (r3StateOf D cfg s oa ob oc)).forward h = smoothInvFwd D s h ∧
      ∀ u, loc u ≠ smoothInvFwd D s h := by
    intro s oa ob oc h hNotIn
    have ⟨hNeA, hNeB, hNeC⟩ := hNotInLoc_crossing h hNotIn
    let c : Fin n := ⟨h.val / 4, by have := h.isLt; omega0⟩
    let r := h.val % 4
    have hr : r < 4 := by omega0
    have hSub : h = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
      Fin.ext (by change h.val = 4 * (h.val / 4) + h.val % 4; omega0)
    have hEqS : smoothInvFwd D (r3StateOf D cfg s oa ob oc) h = smoothInvFwd D s h := by
      rw [hSub]; apply Fin.ext
      rw [smoothInvFwd_eval D (r3StateOf D cfg s oa ob oc) c r hr, smoothInvFwd_eval D s c r hr]
      have hSc : r3StateOf D cfg s oa ob oc c = s c := by
        unfold r3StateOf setTriple
        rw [ite_eq_right hNeA, ite_eq_right hNeB, ite_eq_right hNeC]
      rw [hSc]
    refine ⟨hEqS, fun u hHit => ?_⟩
    have hDiv : (smoothInvFwd D s h).val / 4 = c.val := by
      rw [hSub, smoothInvFwd_eval D s c r hr]
      have := smoothOffset_lt (isOrientedSmoothing (D.signs c) (s c)) r
      omega0
    have hLocDiv : (loc u).val / 4 = cfg.a.val ∨
        (loc u).val / 4 = cfg.b.val ∨ (loc u).val / 4 = cfg.c.val := by
      have hSnd : (r3LeftSlotInfo u).2 < 4 := r3LeftSlotInfo_snd_lt u
      let cIdx : Fin n := if (r3LeftSlotInfo u).1 = 0 then cfg.a
        else if (r3LeftSlotInfo u).1 = 1 then cfg.b else cfg.c
      have hLv : (loc u).val = 4 * cIdx.val + (r3LeftSlotInfo u).2 := rfl
      have hDivU : (loc u).val / 4 = cIdx.val := by rw [hLv]; omega0
      rw [hDivU]; dsimp only [cIdx]
      by_cases h0 : (r3LeftSlotInfo u).1 = 0
      · rw [ite_eq_left h0]; exact Or.inl rfl
      · rw [ite_eq_right h0]
        by_cases h1 : (r3LeftSlotInfo u).1 = 1
        · rw [ite_eq_left h1]; exact Or.inr (Or.inl rfl)
        · rw [ite_eq_right h1]; exact Or.inr (Or.inr rfl)
    rw [hHit, hDiv] at hLocDiv
    rcases hLocDiv with hA | hB | hC
    · exact hNeA (Fin.ext hA)
    · exact hNeB (Fin.ext hB)
    · exact hNeC (Fin.ext hC)
  have hExtSmoothRight : ∀ (s : Fin n → Bool) (oa ob oc : Bool) (h : Fin (4 * n)),
      (∀ u, loc u ≠ h) →
      (r3ConjSmooth D cfg (r3StateOf D cfg s oa ob oc)).forward h = smoothInvFwd D s h := by
    intro s oa ob oc h hNotIn
    have hFix := (hR3Half_ext h hNotIn).1
    have ⟨hEqL, hOutL⟩ := hExtSmoothLeft s oa ob oc h hNotIn
    have hEqL' : smoothInvFwd D (r3StateOf D cfg s oa ob oc) h = smoothInvFwd D s h := hEqL
    have hSameD' :
        smoothInvFwd D' (r3StateOf D cfg s oa ob oc) h =
          smoothInvFwd D (r3StateOf D cfg s oa ob oc) h := rfl
    change halfBij.backward (smoothInvFwd D' (r3StateOf D cfg s oa ob oc) (halfBij.forward h)) = _
    rw [hFix, hSameD', hEqL', (hR3Half_ext _ hOutL).2]
  exact ⟨hConjOrbit, hLeftSmoothLoc, hRightSmoothLoc, hExtSmoothLeft, hExtSmoothRight⟩

attribute [local irreducible] r3ConjSmooth

/-- Left-to-left circle-count transfer on `D` from a `LocalTangleCert`. -/
private theorem slideR3_stateCircles_LL (D : LinkDiagram) (cfg : R3Config D)
    (s : Fin D.crossings → Bool) (a1 b1 c1 a2 b2 c2 : Bool) (L1 L2 : Nat)
    (cert : LocalTangleCert 6 6 (2 * L1) (2 * L2) r3IntEdge
      (r3LeftSmooth a1 b1 c1) (r3LeftSmooth a2 b2 c2)) :
    stateCircles D (r3StateOf D cfg s a1 b1 c1) + L2 =
      stateCircles D (r3StateOf D cfg s a2 b2 c2) + L1 := by
  have ⟨hLocInj, hIntE, _, _, _, _⟩ := r3Half_conj_properties D cfg
  have ⟨_, hLeftSmoothLoc, _, hExtSmoothLeft, _⟩ := slideR3_smooth_facts D cfg
  have hOrb := orbitCount_of_localTangle (edgeInv D)
    (smoothInv D (r3StateOf D cfg s a1 b1 c1)) (smoothInv D (r3StateOf D cfg s a2 b2 c2))
    (r3Loc cfg) hLocInj r3IntEdge (r3LeftSmooth a1 b1 c1) (r3LeftSmooth a2 b2 c2)
    hIntE (hLeftSmoothLoc s a1 b1 c1) (hLeftSmoothLoc s a2 b2 c2)
    (fun h hNot => (hExtSmoothLeft s a1 b1 c1 h hNot).1.trans (hExtSmoothLeft s a2 b2 c2 h hNot).1.symm)
    cert
  have h1 := two_mul_stateCircles D (r3StateOf D cfg s a1 b1 c1)
  have h2 := two_mul_stateCircles D (r3StateOf D cfg s a2 b2 c2)
  change orbitCount (stateStep D (r3StateOf D cfg s a1 b1 c1)) + 2 * L2 =
    orbitCount (stateStep D (r3StateOf D cfg s a2 b2 c2)) + 2 * L1 at hOrb
  omega0

/-- Right-to-right circle-count transfer on `slideR3 D cfg` from a `LocalTangleCert`. -/
private theorem slideR3_stateCircles_RR (D : LinkDiagram) (cfg : R3Config D)
    (s : Fin D.crossings → Bool) (a1 b1 c1 a2 b2 c2 : Bool) (L1 L2 : Nat)
    (cert : LocalTangleCert 6 6 (2 * L1) (2 * L2) r3IntEdge
      (r3RightSmooth a1 b1 c1) (r3RightSmooth a2 b2 c2)) :
    stateCircles (slideR3 D cfg) (r3StateOf D cfg s a1 b1 c1) + L2 =
      stateCircles (slideR3 D cfg) (r3StateOf D cfg s a2 b2 c2) + L1 := by
  have ⟨hLocInj, hIntE, _, _, _, _⟩ := r3Half_conj_properties D cfg
  have ⟨hConjOrbit, _, hRightSmoothLoc, _, hExtSmoothRight⟩ :=
    slideR3_smooth_facts D cfg
  have hOrb := orbitCount_of_localTangle (edgeInv D)
    (r3ConjSmooth D cfg (r3StateOf D cfg s a1 b1 c1))
    (r3ConjSmooth D cfg (r3StateOf D cfg s a2 b2 c2))
    (r3Loc cfg) hLocInj r3IntEdge (r3RightSmooth a1 b1 c1) (r3RightSmooth a2 b2 c2)
    hIntE (hRightSmoothLoc s a1 b1 c1) (hRightSmoothLoc s a2 b2 c2)
    (fun h hNot => (hExtSmoothRight s a1 b1 c1 h hNot).trans (hExtSmoothRight s a2 b2 c2 h hNot).symm)
    cert
  rw [← hConjOrbit s a1 b1 c1, ← hConjOrbit s a2 b2 c2] at hOrb
  have h1 := two_mul_stateCircles (slideR3 D cfg) (r3StateOf D cfg s a1 b1 c1)
  have h2 := two_mul_stateCircles (slideR3 D cfg) (r3StateOf D cfg s a2 b2 c2)
  change orbitCount (stateStep (slideR3 D cfg) (r3StateOf D cfg s a1 b1 c1)) + 2 * L2 =
    orbitCount (stateStep (slideR3 D cfg) (r3StateOf D cfg s a2 b2 c2)) + 2 * L1 at hOrb
  omega0

/-- Left-to-right circle-count equality between `D` and `slideR3 D cfg`. -/
private theorem slideR3_stateCircles_LR (D : LinkDiagram) (cfg : R3Config D)
    (s : Fin D.crossings → Bool) (a1 b1 c1 a2 b2 c2 : Bool)
    (cert : LocalTangleCert 6 6 0 0 r3IntEdge
      (r3LeftSmooth a1 b1 c1) (r3RightSmooth a2 b2 c2)) :
    stateCircles D (r3StateOf D cfg s a1 b1 c1) =
      stateCircles (slideR3 D cfg) (r3StateOf D cfg s a2 b2 c2) := by
  have ⟨hLocInj, hIntE, _, _, _, _⟩ := r3Half_conj_properties D cfg
  have ⟨hConjOrbit, hLeftSmoothLoc, hRightSmoothLoc, hExtSmoothLeft, hExtSmoothRight⟩ :=
    slideR3_smooth_facts D cfg
  have hOrb := orbitCount_of_localTangle (edgeInv D)
    (smoothInv D (r3StateOf D cfg s a1 b1 c1))
    (r3ConjSmooth D cfg (r3StateOf D cfg s a2 b2 c2))
    (r3Loc cfg) hLocInj r3IntEdge (r3LeftSmooth a1 b1 c1) (r3RightSmooth a2 b2 c2)
    hIntE (hLeftSmoothLoc s a1 b1 c1) (hRightSmoothLoc s a2 b2 c2)
    (fun h hNot => (hExtSmoothLeft s a1 b1 c1 h hNot).1.trans (hExtSmoothRight s a2 b2 c2 h hNot).symm)
    cert
  rw [← hConjOrbit s a2 b2 c2] at hOrb
  have h1 := two_mul_stateCircles D (r3StateOf D cfg s a1 b1 c1)
  have h2 := two_mul_stateCircles (slideR3 D cfg) (r3StateOf D cfg s a2 b2 c2)
  change orbitCount (stateStep D (r3StateOf D cfg s a1 b1 c1)) + 0 =
    orbitCount (stateStep (slideR3 D cfg) (r3StateOf D cfg s a2 b2 c2)) + 0 at hOrb
  omega0

/-- Reidemeister III (`slideR3`) preserves the Kauffman bracket identically. -/
theorem bracket_slideR3 (D : LinkDiagram) (cfg : R3Config D) :
    bracket (slideR3 D cfg) = bracket D := by
  let D' := slideR3 D cfg
  let n := D.crossings
  have hPosC : 0 < n := by have := cfg.a.isLt; omega0
  have hab : cfg.a ≠ cfg.b := fun h => cfg.laws.hab (congrArg Fin.val h)
  have hac : cfg.a ≠ cfg.c := fun h => cfg.laws.hac (congrArg Fin.val h)
  have hbc : cfg.b ≠ cfg.c := fun h => cfg.laws.hbc (congrArg Fin.val h)
  -- Group both brackets by the 8 combinations at `(cfg.a, cfg.b, cfg.c)` and compare term-by-term!
  unfold bracket
  change sumStates n (stateTerm D') = sumStates n (stateTerm D)
  rw [sumStates_group_triple cfg.a cfg.b cfg.c hab hac hbc (fun _ _ hEq => stateTerm_congr D' hEq),
      sumStates_group_triple cfg.a cfg.b cfg.c hab hac hbc (fun _ _ hEq => stateTerm_congr D hEq)]
  refine sumStates_congr (fun s => ?_)
  by_cases hCond : s cfg.a = false ∧ s cfg.b = false ∧ s cfg.c = false
  · rw [ite_eq_left hCond, ite_eq_left hCond]
    -- Compute `stateExp` shift of `setTriple s a b c ba bb bc` relative to `s`:
    have hExpShift : ∀ (m : Nat) (s₁ s₂ : Fin m → Bool) (k : Fin m),
        (∀ i, i ≠ k → s₁ i = s₂ i) →
        stateExp m s₁ + (if s₂ k then -1 else 1) = stateExp m s₂ + (if s₁ k then -1 else 1) := by
      intro m
      induction m with
      | zero => intro _ _ k _; exact False.elim (Nat.not_lt_zero k.val k.isLt)
      | succ m ih =>
          intro s₁ s₂ k hOther
          change (stateExp m (fun i => s₁ i.castSucc) + (if s₁ (Fin.last m) then -1 else 1)) +
              (if s₂ k then -1 else 1) =
            (stateExp m (fun i => s₂ i.castSucc) + (if s₂ (Fin.last m) then -1 else 1)) +
              (if s₁ k then -1 else 1)
          by_cases hk : k.val < m
          · let k' : Fin m := ⟨k.val, hk⟩
            have hkEq : k = k'.castSucc := Fin.ext rfl
            have hLastNe : Fin.last m ≠ k := fun h => by
              have hv := congrArg Fin.val h; change m = k.val at hv; omega0
            have hLastEq := hOther (Fin.last m) hLastNe
            have hRec := ih (fun i => s₁ i.castSucc) (fun i => s₂ i.castSucc) k' (fun i hi =>
              hOther i.castSucc (fun h => hi (Fin.ext (by have hv := congrArg Fin.val h; exact hv))))
            rw [hkEq, hLastEq]; omega0
          · have hkLast : k = Fin.last m :=
              Fin.ext (by have := k.isLt; change k.val = m; omega0)
            subst hkLast
            have hPre : stateExp m (fun i => s₁ i.castSucc) = stateExp m (fun i => s₂ i.castSucc) :=
              stateExp_congr (fun i => hOther i.castSucc (fun h => by
                have hv := congrArg Fin.val h; have := i.isLt; change i.val = m at hv; omega0))
            rw [hPre]; omega0
    let E0 : Int := stateExp n s - 3
    have hFalseW : (if false = true then (-1 : Int) else 1) = 1 := ite_eq_right (by decide)
    have hTrueW : (if true = true then (-1 : Int) else 1) = -1 := ite_eq_left rfl
    have hExpTriple : ∀ ba bb bc : Bool,
        stateExp n (setTriple s cfg.a cfg.b cfg.c ba bb bc) =
          E0 + (if ba then -1 else 1) + (if bb then -1 else 1) + (if bc then -1 else 1) := by
      intro ba bb bc
      let s1 := setTriple s cfg.a cfg.b cfg.c ba false false
      let s2 := setTriple s cfg.a cfg.b cfg.c ba bb false
      let s3 := setTriple s cfg.a cfg.b cfg.c ba bb bc
      have h1 := hExpShift n s1 s cfg.a (fun i hi => by
        unfold s1 setTriple
        rw [ite_eq_right hi]
        by_cases hb : i = cfg.b
        · rw [ite_eq_left hb, hb, hCond.2.1]
        · rw [ite_eq_right hb]
          by_cases hc : i = cfg.c
          · rw [ite_eq_left hc, hc, hCond.2.2]
          · rw [ite_eq_right hc])
      have h2 := hExpShift n s2 s1 cfg.b (fun i hi => by
        unfold s2 s1 setTriple
        by_cases ha : i = cfg.a
        · rw [ite_eq_left ha, ite_eq_left ha]
        · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right hi, ite_eq_right hi])
      have h3 := hExpShift n s3 s2 cfg.c (fun i hi => by
        unfold s3 s2 setTriple
        by_cases ha : i = cfg.a
        · rw [ite_eq_left ha, ite_eq_left ha]
        · rw [ite_eq_right ha, ite_eq_right ha]
          by_cases hb : i = cfg.b
          · rw [ite_eq_left hb, ite_eq_left hb]
          · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hi, ite_eq_right hi])
      have hs1a : s1 cfg.a = ba := ite_eq_left rfl
      have hs1b : s1 cfg.b = false := by
        unfold s1 setTriple; rw [ite_eq_right hab.symm, ite_eq_left rfl]
      have hs2b : s2 cfg.b = bb := by
        unfold s2 setTriple; rw [ite_eq_right hab.symm, ite_eq_left rfl]
      have hs2c : s2 cfg.c = false := by
        unfold s2 setTriple; rw [ite_eq_right hac.symm, ite_eq_right hbc.symm, ite_eq_left rfl]
      have hs3c : s3 cfg.c = bc := by
        unfold s3 setTriple; rw [ite_eq_right hac.symm, ite_eq_right hbc.symm, ite_eq_left rfl]
      rw [hCond.1, hs1a] at h1
      rw [hs1b, hs2b] at h2
      rw [hs2c, hs3c] at h3
      rw [hFalseW] at h1 h2 h3
      dsimp only [s3, E0] at h3 ⊢
      omega0
    have hE_fff : stateExp n (setTriple s cfg.a cfg.b cfg.c false false false) = E0 + 3 := by
      rw [hExpTriple, hFalseW]; omega0
    have hE_fft : stateExp n (setTriple s cfg.a cfg.b cfg.c false false true) = E0 + 1 := by
      rw [hExpTriple, hFalseW, hTrueW]; omega0
    have hE_ftf : stateExp n (setTriple s cfg.a cfg.b cfg.c false true false) = E0 + 1 := by
      rw [hExpTriple, hFalseW, hTrueW]; omega0
    have hE_ftt : stateExp n (setTriple s cfg.a cfg.b cfg.c false true true) = E0 + (-1) := by
      rw [hExpTriple, hFalseW, hTrueW]; omega0
    have hE_tff : stateExp n (setTriple s cfg.a cfg.b cfg.c true false false) = E0 + 1 := by
      rw [hExpTriple, hFalseW, hTrueW]; omega0
    have hE_tft : stateExp n (setTriple s cfg.a cfg.b cfg.c true false true) = E0 + (-1) := by
      rw [hExpTriple, hFalseW, hTrueW]; omega0
    have hE_ttf : stateExp n (setTriple s cfg.a cfg.b cfg.c true true false) = E0 + (-1) := by
      rw [hExpTriple, hFalseW, hTrueW]; omega0
    have hE_ttt : stateExp n (setTriple s cfg.a cfg.b cfg.c true true true) = E0 + (-3) := by
      rw [hExpTriple, hTrueW]; omega0
    -- Collect the 11 exact circle-count equalities from our kernel-checked certificates!
    have eOOO := slideR3_stateCircles_LR D cfg s true true true true true true r3Cert_OOO
    have eOUU := slideR3_stateCircles_LR D cfg s true false false false false true r3Cert_OUU
    have eUUO := slideR3_stateCircles_LR D cfg s false false true true false false r3Cert_UUO
    have eL1 : stateCircles D (r3StateOf D cfg s true true false) =
        stateCircles D (r3StateOf D cfg s false true true) := by
      have h := slideR3_stateCircles_LL D cfg s true true false false true true 0 0
        r3Cert_L_OOU_UOO; omega0
    have eL2 : stateCircles D (r3StateOf D cfg s true true false) =
        stateCircles D (r3StateOf D cfg s false false false) := by
      have h := slideR3_stateCircles_LL D cfg s true true false false false false 0 0
        r3Cert_L_OOU_UUU; omega0
    have eL3 : stateCircles D (r3StateOf D cfg s false true false) =
        stateCircles D (r3StateOf D cfg s true true false) + 1 := by
      have h := slideR3_stateCircles_LL D cfg s true true false false true false 0 1
        r3Cert_L_OOU_UOU; omega0
    have eLR2 := slideR3_stateCircles_LR D cfg s true true false true false true r3Cert_LR_OOU_OUO
    have eR1 : stateCircles (slideR3 D cfg) (r3StateOf D cfg s true true false) =
        stateCircles (slideR3 D cfg) (r3StateOf D cfg s false true true) := by
      have h := slideR3_stateCircles_RR D cfg s true true false false true true 0 0
        r3Cert_R_OOU_UOO; omega0
    have eR2 : stateCircles (slideR3 D cfg) (r3StateOf D cfg s true true false) =
        stateCircles (slideR3 D cfg) (r3StateOf D cfg s false false false) := by
      have h := slideR3_stateCircles_RR D cfg s true true false false false false 0 0
        r3Cert_R_OOU_UUU; omega0
    have eR3 : stateCircles (slideR3 D cfg) (r3StateOf D cfg s false true false) =
        stateCircles (slideR3 D cfg) (r3StateOf D cfg s true true false) + 1 := by
      have h := slideR3_stateCircles_RR D cfg s true true false false true false 0 1
        r3Cert_R_OOU_UOU; omega0
    have eLR3 := slideR3_stateCircles_LR D cfg s true false true true true false r3Cert_LR_OUO_OOU
    have hr2Pos : 0 < D.trivialCircles + stateCircles D (r3StateOf D cfg s true true false) := by
      have := stateCircles_pos_of_crossings_pos D hPosC (r3StateOf D cfg s true true false); omega0
    have hr3Pos : 0 < D.trivialCircles + stateCircles D (r3StateOf D cfg s true false true) := by
      have := stateCircles_pos_of_crossings_pos D hPosC (r3StateOf D cfg s true false true); omega0
    have hTrivEq : (slideR3 D cfg).trivialCircles = D.trivialCircles := rfl
    have hGroup4 : ∀ (k : Int) (r : Nat) (hR : 0 < r),
        (k = 1 ∨ k = -1) →
        add (add (add (mul (varPow (E0 + k)) (pow kauffmanD (r - 1)))
                      (mul (varPow (E0 + k)) (pow kauffmanD (r - 1))))
                 (mul (varPow (E0 + (-k))) (pow kauffmanD (r + 1 - 1))))
            (mul (varPow (E0 + (-3 * k))) (pow kauffmanD (r - 1))) =
          mul (varPow (E0 + k)) (pow kauffmanD (r - 1)) := by
      intro k r hR hk
      have hS : r + 1 - 1 = (r - 1) + 1 := by omega0
      rw [hS, pow_succ, ← varPow_mul E0 k, ← varPow_mul E0 (-k), ← varPow_mul E0 (-3 * k),
          mul_assoc (varPow E0) (varPow k), mul_assoc (varPow E0) (varPow (-k)),
          mul_assoc (varPow E0) (varPow (-3 * k)), ← mul_assoc (varPow (-k)) kauffmanD,
          ← mul_add, ← mul_add, ← mul_add, ← add_mul, ← add_mul, ← add_mul]
      rcases hk with rfl | rfl
      · change mul (varPow E0) (mul
          (add (add (add (varPow 1) (varPow 1)) (mul (varPow (-1)) kauffmanD)) (varPow (-3))) _) = _
        rw [kauffman_r3_pos]
      · change mul (varPow E0) (mul
          (add (add (add (varPow (-1)) (varPow (-1))) (mul (varPow 1) kauffmanD)) (varPow 3)) _) = _
        rw [kauffman_r3_neg]
    have hSide : ∀ (sgn : CrossingSign), cfg.sign = sgn →
        add
          (add (add (stateTerm D' (setTriple s cfg.a cfg.b cfg.c false false false))
                    (stateTerm D' (setTriple s cfg.a cfg.b cfg.c false false true)))
               (add (stateTerm D' (setTriple s cfg.a cfg.b cfg.c false true false))
                    (stateTerm D' (setTriple s cfg.a cfg.b cfg.c false true true))))
          (add (add (stateTerm D' (setTriple s cfg.a cfg.b cfg.c true false false))
                    (stateTerm D' (setTriple s cfg.a cfg.b cfg.c true false true)))
               (add (stateTerm D' (setTriple s cfg.a cfg.b cfg.c true true false))
                    (stateTerm D' (setTriple s cfg.a cfg.b cfg.c true true true)))) =
        add
          (add (add (stateTerm D (setTriple s cfg.a cfg.b cfg.c false false false))
                    (stateTerm D (setTriple s cfg.a cfg.b cfg.c false false true)))
               (add (stateTerm D (setTriple s cfg.a cfg.b cfg.c false true false))
                    (stateTerm D (setTriple s cfg.a cfg.b cfg.c false true true))))
          (add (add (stateTerm D (setTriple s cfg.a cfg.b cfg.c true false false))
                    (stateTerm D (setTriple s cfg.a cfg.b cfg.c true false true)))
               (add (stateTerm D (setTriple s cfg.a cfg.b cfg.c true true false))
                    (stateTerm D (setTriple s cfg.a cfg.b cfg.c true true true)))) := by
      intro sgn hSgn
      let cL (ba bb bc : Bool) : Nat := stateCircles D (setTriple s cfg.a cfg.b cfg.c ba bb bc)
      let cR (ba bb bc : Bool) : Nat :=
        stateCircles (slideR3 D cfg) (setTriple s cfg.a cfg.b cfg.c ba bb bc)
      have hST' : ∀ ba bb bc,
          stateTerm D' (setTriple s cfg.a cfg.b cfg.c ba bb bc) =
            mul (varPow (stateExp n (setTriple s cfg.a cfg.b cfg.c ba bb bc)))
              (pow kauffmanD (D.trivialCircles + cR ba bb bc - 1)) :=
        fun _ _ _ => rfl
      have hSTD : ∀ ba bb bc,
          stateTerm D (setTriple s cfg.a cfg.b cfg.c ba bb bc) =
            mul (varPow (stateExp n (setTriple s cfg.a cfg.b cfg.c ba bb bc)))
              (pow kauffmanD (D.trivialCircles + cL ba bb bc - 1)) :=
        fun _ _ _ => rfl
      rw [hST', hST', hST', hST', hST', hST', hST', hST',
          hSTD, hSTD, hSTD, hSTD, hSTD, hSTD, hSTD, hSTD]
      rw [hE_fff, hE_fft, hE_ftf, hE_ftt, hE_tff, hE_tft, hE_ttf, hE_ttt]
      have hMkEq : ∀ oa ob oc,
          r3StateOf D cfg s oa ob oc = setTriple s cfg.a cfg.b cfg.c
            (if sgn == .positive then !oa else oa)
            (if sgn == .positive then !ob else ob)
            (if sgn == .positive then !oc else oc) := by
        intro oa ob oc; unfold r3StateOf; rw [hSgn]
      cases sgn with
      | positive =>
          have hCL : ∀ oa ob oc,
              stateCircles D (r3StateOf D cfg s oa ob oc) = cL (!oa) (!ob) (!oc) :=
            fun oa ob oc => congrArg (stateCircles D) (hMkEq oa ob oc)
          have hCR : ∀ oa ob oc,
              stateCircles (slideR3 D cfg) (r3StateOf D cfg s oa ob oc) = cR (!oa) (!ob) (!oc) :=
            fun oa ob oc => congrArg (stateCircles (slideR3 D cfg)) (hMkEq oa ob oc)
          have pOOO : cL false false false = cR false false false :=
            (hCL true true true).symm.trans (eOOO.trans (hCR true true true))
          have pOUU : cL false true true = cR true true false :=
            (hCL true false false).symm.trans (eOUU.trans (hCR false false true))
          have pUUO : cL true true false = cR false true true :=
            (hCL false false true).symm.trans (eUUO.trans (hCR true false false))
          have pL1 : cL false false true = cL true false false :=
            (hCL true true false).symm.trans (eL1.trans (hCL false true true))
          have pL2 : cL false false true = cL true true true :=
            (hCL true true false).symm.trans (eL2.trans (hCL false false false))
          have pL3 : cL true false true = cL false false true + 1 :=
            (hCL false true false).symm.trans (eL3.trans (congrArg (· + 1) (hCL true true false)))
          have pLR2 : cL false false true = cR false true false :=
            (hCL true true false).symm.trans (eLR2.trans (hCR true false true))
          have pR1 : cR false false true = cR true false false :=
            (hCR true true false).symm.trans (eR1.trans (hCR false true true))
          have pR2 : cR false false true = cR true true true :=
            (hCR true true false).symm.trans (eR2.trans (hCR false false false))
          have pR3 : cR true false true = cR false false true + 1 :=
            (hCR false true false).symm.trans (eR3.trans (congrArg (· + 1) (hCR true true false)))
          have pLR3 : cL false true false = cR false false true :=
            (hCL true false true).symm.trans (eLR3.trans (hCR true true false))
          have pR2Pos : 0 < D.trivialCircles + cL false false true := by
            have h : stateCircles D (r3StateOf D cfg s true true false) = cL false false true :=
              hCL true true false
            omega0
          have pR3Pos : 0 < D.trivialCircles + cL false true false := by
            have h : stateCircles D (r3StateOf D cfg s true false true) = cL false true false :=
              hCL true false true
            omega0
          rw [← pOOO, ← pLR2, ← pLR3, ← pR1, ← pR2, pR3, ← pLR3,
              ← pUUO, ← pOUU, ← pL1, ← pL2, pL3]
          let t1 := mul (varPow (E0 + 3)) (pow kauffmanD (D.trivialCircles + cL false false false - 1))
          let t2 := mul (varPow (E0 + 1)) (pow kauffmanD (D.trivialCircles + cL false false true - 1))
          let t3 := mul (varPow (E0 + 1)) (pow kauffmanD (D.trivialCircles + cL false true false - 1))
          let t4 := mul (varPow (E0 + (-1))) (pow kauffmanD (D.trivialCircles + cL false true true - 1))
          let t5 := mul (varPow (E0 + (-1))) (pow kauffmanD (D.trivialCircles + cL true true false - 1))
          let g3 := mul (varPow (E0 + (-1)))
            (pow kauffmanD (D.trivialCircles + (cL false true false + 1) - 1))
          let h3 := mul (varPow (E0 + (-3))) (pow kauffmanD (D.trivialCircles + cL false true false - 1))
          let g2 := mul (varPow (E0 + (-1)))
            (pow kauffmanD (D.trivialCircles + (cL false false true + 1) - 1))
          let h2 := mul (varPow (E0 + (-3))) (pow kauffmanD (D.trivialCircles + cL false false true - 1))
          have hRed3 : add (add (add t3 t3) g3) h3 = t3 := by
            have hA : D.trivialCircles + (cL false true false + 1) =
                (D.trivialCircles + cL false true false) + 1 := by omega0
            dsimp only [t3, g3, h3]
            rw [hA]
            exact hGroup4 1 (D.trivialCircles + cL false true false) pR3Pos (Or.inl rfl)
          have hRed2 : add (add (add t2 t2) g2) h2 = t2 := by
            have hA : D.trivialCircles + (cL false false true + 1) =
                (D.trivialCircles + cL false false true) + 1 := by omega0
            dsimp only [t2, g2, h2]
            rw [hA]
            exact hGroup4 1 (D.trivialCircles + cL false false true) pR2Pos (Or.inl rfl)
          change add (add (add t1 t3) (add t2 t5)) (add (add t3 g3) (add t4 h3)) =
            add (add (add t1 t2) (add t3 t4)) (add (add t2 g2) (add t5 h2))
          have hLhs : add (add (add t1 t3) (add t2 t5)) (add (add t3 g3) (add t4 h3)) =
              add (add (add (add t1 t2) t4) t5) (add (add (add t3 t3) g3) h3) := by
            refine ext (fun e => by
              rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
                  coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add]
              omega0)
          have hRhs : add (add (add t1 t2) (add t3 t4)) (add (add t2 g2) (add t5 h2)) =
              add (add (add (add t1 t3) t4) t5) (add (add (add t2 t2) g2) h2) := by
            refine ext (fun e => by
              rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
                  coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add]
              omega0)
          rw [hLhs, hRhs, hRed3, hRed2]
          refine ext (fun e => by
            rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add]
            omega0)
      | negative =>
          have hCL : ∀ oa ob oc,
              stateCircles D (r3StateOf D cfg s oa ob oc) = cL oa ob oc :=
            fun oa ob oc => congrArg (stateCircles D) (hMkEq oa ob oc)
          have hCR : ∀ oa ob oc,
              stateCircles (slideR3 D cfg) (r3StateOf D cfg s oa ob oc) = cR oa ob oc :=
            fun oa ob oc => congrArg (stateCircles (slideR3 D cfg)) (hMkEq oa ob oc)
          have nOOO : cL true true true = cR true true true := by
            rw [← hCL true true true, ← hCR true true true]; exact eOOO
          have nOUU : cL true false false = cR false false true := by
            rw [← hCL true false false, ← hCR false false true]; exact eOUU
          have nUUO : cL false false true = cR true false false := by
            rw [← hCL false false true, ← hCR true false false]; exact eUUO
          have nL1 : cL true true false = cL false true true := by
            rw [← hCL true true false, ← hCL false true true]; exact eL1
          have nL2 : cL true true false = cL false false false := by
            rw [← hCL true true false, ← hCL false false false]; exact eL2
          have nL3 : cL false true false = cL true true false + 1 := by
            rw [← hCL false true false, ← hCL true true false]; exact eL3
          have nLR2 : cL true true false = cR true false true := by
            rw [← hCL true true false, ← hCR true false true]; exact eLR2
          have nR1 : cR true true false = cR false true true := by
            rw [← hCR true true false, ← hCR false true true]; exact eR1
          have nR2 : cR true true false = cR false false false := by
            rw [← hCR true true false, ← hCR false false false]; exact eR2
          have nR3 : cR false true false = cR true true false + 1 := by
            rw [← hCR false true false, ← hCR true true false]; exact eR3
          have nLR3 : cL true false true = cR true true false := by
            rw [← hCL true false true, ← hCR true true false]; exact eLR3
          have nR2Pos : 0 < D.trivialCircles + cL true true false := by
            rw [← hCL true true false]; exact hr2Pos
          have nR3Pos : 0 < D.trivialCircles + cL true false true := by
            rw [← hCL true false true]; exact hr3Pos
          rw [← nOOO, ← nLR2, ← nLR3, ← nR1, ← nR2, nR3, ← nLR3,
              ← nUUO, ← nOUU, ← nL1, ← nL2, nL3]
          let t1 := mul (varPow (E0 + (-3))) (pow kauffmanD (D.trivialCircles + cL true true true - 1))
          let t2 := mul (varPow (E0 + (-1))) (pow kauffmanD (D.trivialCircles + cL true true false - 1))
          let t3 := mul (varPow (E0 + (-1))) (pow kauffmanD (D.trivialCircles + cL true false true - 1))
          let t4 := mul (varPow (E0 + 1)) (pow kauffmanD (D.trivialCircles + cL true false false - 1))
          let t5 := mul (varPow (E0 + 1)) (pow kauffmanD (D.trivialCircles + cL false false true - 1))
          let g3 := mul (varPow (E0 + 1))
            (pow kauffmanD (D.trivialCircles + (cL true false true + 1) - 1))
          let h3 := mul (varPow (E0 + 3)) (pow kauffmanD (D.trivialCircles + cL true false true - 1))
          let g2 := mul (varPow (E0 + 1))
            (pow kauffmanD (D.trivialCircles + (cL true true false + 1) - 1))
          let h2 := mul (varPow (E0 + 3)) (pow kauffmanD (D.trivialCircles + cL true true false - 1))
          have hRed3 : add (add (add t3 t3) g3) h3 = t3 := by
            have hA : D.trivialCircles + (cL true false true + 1) =
                (D.trivialCircles + cL true false true) + 1 := by omega0
            dsimp only [t3, g3, h3]
            rw [hA]
            exact hGroup4 (-1) (D.trivialCircles + cL true false true) nR3Pos (Or.inr rfl)
          have hRed2 : add (add (add t2 t2) g2) h2 = t2 := by
            have hA : D.trivialCircles + (cL true true false + 1) =
                (D.trivialCircles + cL true true false) + 1 := by omega0
            dsimp only [t2, g2, h2]
            rw [hA]
            exact hGroup4 (-1) (D.trivialCircles + cL true true false) nR2Pos (Or.inr rfl)
          change add (add (add h3 t4) (add g3 t3)) (add (add t5 t2) (add t3 t1)) =
            add (add (add h2 t5) (add g2 t2)) (add (add t4 t3) (add t2 t1))
          have hLhs : add (add (add h3 t4) (add g3 t3)) (add (add t5 t2) (add t3 t1)) =
              add (add (add (add t1 t2) t4) t5) (add (add (add t3 t3) g3) h3) := by
            refine ext (fun e => by
              rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
                  coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add]
              omega0)
          have hRhs : add (add (add h2 t5) (add g2 t2)) (add (add t4 t3) (add t2 t1)) =
              add (add (add (add t1 t3) t4) t5) (add (add (add t2 t2) g2) h2) := by
            refine ext (fun e => by
              rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add,
                  coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add]
              omega0)
          rw [hLhs, hRhs, hRed3, hRed2]
          refine ext (fun e => by
            rw [coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add, coeff_add]
            omega0)
    exact hSide cfg.sign rfl
  · rw [ite_eq_right hCond, ite_eq_right hCond]

end

end Purelib.Topology.Knot.Invariants.KauffmanBracket.SlideR3
