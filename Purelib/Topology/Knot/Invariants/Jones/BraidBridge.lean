module

public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Braid.TemperleyLieb
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Invariants.Jones
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.List.Append
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

/-!
# Diagram–Braid Jones bridge (`braidDiagramJones = braidJones`)

Constructs the `HybridGrid` and `FullGrid` orbit-contraction bridges connecting the
Kauffman-bracket diagram Jones polynomial `braidDiagramJones c = jones (ofBraidClosure c)`
to the Temperley–Lieb trace invariant `braidJones c`, proving `braidDiagramJones_eq_braidJones`
and full Markov invariance `braidDiagramJones_markov`.
-/

namespace Purelib.Topology.Knot.Invariants.Jones.BraidBridge

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Braid.TemperleyLieb
open Purelib.Topology.Knot.Braid.TemperleyLieb.Pairings
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.Jones
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

public section

/-! ## Diagram–Braid Jones bridge (`braidDiagramJones = braidJones`) -/

/-! ### Part 1: Euclidean division helpers and state-sum expansion of `TLElem.trace (braidTL w)` -/

private def boolBit : Bool → Nat
  | false => 0
  | true => 1

private theorem boolBit_le (b : Bool) : boolBit b ≤ 1 := by
  cases b with
  | false => exact Nat.zero_le 1
  | true => exact Nat.le_refl 1

private theorem boolBit_div2 (j : Nat) (b : Bool) : (2 * j + boolBit b) / 2 = j := by
  cases b with
  | false => change (2 * j + 0) / 2 = j; omega0
  | true => change (2 * j + 1) / 2 = j; omega0

private theorem euclid_unique {m q₁ r₁ q₂ r₂ : Nat}
    (hr₁ : r₁ < m) (hr₂ : r₂ < m) (hEq : m * q₁ + r₁ = m * q₂ + r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  by_cases hLt : q₁ < q₂
  · have hMul : m * (q₁ + 1) ≤ m * q₂ := Nat.mul_le_mul_left m hLt
    have hStep : m * q₁ + m = m * (q₁ + 1) := by rw [Nat.mul_succ]
    exact False.elim (by omega0)
  · by_cases hGt : q₂ < q₁
    · have hMul : m * (q₂ + 1) ≤ m * q₁ := Nat.mul_le_mul_left m hGt
      have hStep : m * q₂ + m = m * (q₂ + 1) := by rw [Nat.mul_succ]
      exact False.elim (by omega0)
    · have hQ : q₁ = q₂ := by omega0
      subst hQ
      exact ⟨rfl, by omega0⟩

private theorem div_mul_add_eq {m q r : Nat} (hr : r < m) : (m * q + r) / m = q := by
  have hm : 0 < m := by omega0
  have hDM := Division.mod_add_div (m * q + r) m
  have hModLt := Nat.mod_lt (m * q + r) hm
  have hEq : m * ((m * q + r) / m) + (m * q + r) % m = m * q + r := by omega0
  exact (euclid_unique hModLt hr hEq).1

private theorem mod_mul_add_eq {m q r : Nat} (hr : r < m) : (m * q + r) % m = r := by
  have hm : 0 < m := by omega0
  have hDM := Division.mod_add_div (m * q + r) m
  have hModLt := Nat.mod_lt (m * q + r) hm
  have hEq : m * ((m * q + r) / m) + (m * q + r) % m = m * q + r := by omega0
  exact (euclid_unique hModLt hr hEq).2

private theorem mod_self_eq_zero {L : Nat} (hPos : 0 < L) : L % L = 0 := by
  have h := mod_mul_add_eq (m := L) (q := 1) hPos
  rw [Nat.mul_one, Nat.add_zero] at h
  exact h

private theorem div_lt_of_lt_mul_left {x m L : Nat} (h : x < m * L) : x / m < L := by
  have hm : 0 < m := by
    cases m with
    | zero => rw [Nat.zero_mul] at h; exact False.elim (Nat.not_lt_zero _ h)
    | succ _ => exact Nat.zero_lt_succ _
  have hDM := Division.mod_add_div x m
  by_cases hGe : L ≤ x / m
  · have hMul : m * L ≤ m * (x / m) := Nat.mul_le_mul_left m hGe
    exact False.elim (by omega0)
  · omega0

private def consBool {n : Nat} (b : Bool) (s : Fin n → Bool) (i : Fin (n + 1)) : Bool :=
  match i.val, i.isLt with
  | 0, _ => b
  | k + 1, hk => s ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem stateExp_consBool :
    ∀ {n : Nat} (b : Bool) (s : Fin n → Bool),
      stateExp (n + 1) (consBool b s) = (if b then -1 else 1) + stateExp n s
  | 0, b, _ => by
      change (0 : Int) + (if b then -1 else 1) = (if b then -1 else 1) + 0
      omega0
  | n + 1, b, s => by
      change stateExp (n + 1) (fun i => consBool b s i.castSucc) +
          (if consBool b s (Fin.last (n + 1)) then -1 else 1) =
        (if b then -1 else 1) +
          (stateExp n (fun i => s i.castSucc) + (if s (Fin.last n) then -1 else 1))
      have hSub : stateExp (n + 1) (fun i => consBool b s i.castSucc) =
          stateExp (n + 1) (consBool b (fun i => s i.castSucc)) :=
        stateExp_congr (fun i => by
          cases hi : i.val with
          | zero =>
              have h0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
              rw [h0]; rfl
          | succ k =>
              have hk : k < n := by have := i.isLt; omega0
              have hS : i = (⟨k, hk⟩ : Fin n).succ := Fin.ext hi
              rw [hS]; rfl)
      have hLast : consBool b s (Fin.last (n + 1)) = s (Fin.last n) := rfl
      rw [hSub, stateExp_consBool b (fun i => s i.castSucc), hLast]
      omega0

private theorem sumStates_cons :
    ∀ {n : Nat} (f : (Fin (n + 1) → Bool) → LaurentInt),
      (∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → f s₁ = f s₂) →
      sumStates (n + 1) f =
        add (sumStates n (fun s => f (consBool false s)))
            (sumStates n (fun s => f (consBool true s)))
  | 0, f, hCong => by
      change add (f (snocBool _ false)) (f (snocBool _ true)) =
        add (f (consBool false _)) (f (consBool true _))
      have hEq : ∀ b,
          f (snocBool (fun i : Fin 0 => False.elim (Nat.not_lt_zero i.val i.isLt)) b) =
          f (consBool b (fun i : Fin 0 => False.elim (Nat.not_lt_zero i.val i.isLt))) := fun b =>
        hCong _ _ (fun i => by
          have hi0 : i.val = 0 := by have := i.isLt; omega0
          have h0 : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext hi0
          rw [h0]; rfl)
      rw [hEq false, hEq true]
  | n + 1, f, hCong => by
      change add (sumStates (n + 1) (fun s => f (snocBool s false)))
          (sumStates (n + 1) (fun s => f (snocBool s true))) =
        add (add (sumStates n (fun s => f (consBool false (snocBool s false))))
                 (sumStates n (fun s => f (consBool false (snocBool s true)))))
            (add (sumStates n (fun s => f (consBool true (snocBool s false))))
                 (sumStates n (fun s => f (consBool true (snocBool s true)))))
      have hSnocCong : ∀ b, ∀ s₁ s₂ : Fin (n + 1) → Bool,
          (∀ i, s₁ i = s₂ i) → f (snocBool s₁ b) = f (snocBool s₂ b) := fun b s₁ s₂ hS =>
        hCong _ _ (fun i => by
          unfold snocBool
          by_cases hi : i.val < n + 1
          · rw [dite_eq_left hi, dite_eq_left hi]; exact hS ⟨i.val, hi⟩
          · rw [dite_eq_right hi, dite_eq_right hi])
      rw [sumStates_cons (fun s => f (snocBool s false)) (hSnocCong false),
          sumStates_cons (fun s => f (snocBool s true)) (hSnocCong true)]
      have hComm : ∀ b₁ b₂ s, f (snocBool (consBool b₁ s) b₂) = f (consBool b₁ (snocBool s b₂)) :=
        fun b₁ b₂ s => hCong _ _ (fun i => by
          cases hi : i.val with
          | zero =>
              have h0 : i = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hi
              rw [h0]; rfl
          | succ k =>
              have hk : k < n + 1 := by have := i.isLt; omega0
              have hS : i = (⟨k, hk⟩ : Fin (n + 1)).succ := Fin.ext hi
              rw [hS]
              change snocBool (consBool b₁ s) b₂ (⟨k, hk⟩ : Fin (n + 1)).succ =
                snocBool s b₂ ⟨k, hk⟩
              unfold snocBool
              by_cases hkn : k < n
              · rw [dite_eq_left (by change k + 1 < n + 1; omega0), dite_eq_left hkn]; rfl
              · rw [dite_eq_right (by change ¬(k + 1 < n + 1); omega0), dite_eq_right hkn])
      rw [sumStates_congr (hComm false false), sumStates_congr (hComm true false),
          sumStates_congr (hComm false true), sumStates_congr (hComm true true)]
      rw [add_assoc, ← add_assoc (sumStates n (fun s => f (consBool true (snocBool s false)))),
          add_comm (sumStates n (fun s => f (consBool true (snocBool s false)))),
          add_assoc (sumStates n (fun s => f (consBool false (snocBool s true)))), ← add_assoc]

private def tlStateStep {n : Nat} (g : Generator n) (b : Bool) (st : Pairing n × Nat) :
    Pairing n × Nat :=
  if isOrientedSmoothing g.sign b then st
  else
    let r := Pairing.capOp g.index st.1
    (r.1, if r.2 then st.2 + 1 else st.2)

private def tlStateRun {n : Nat} :
    (w : Word n) → (Fin w.length → Bool) → Pairing n × Nat → Pairing n × Nat
  | [], _, st => st
  | g :: rest, s, st =>
      tlStateRun rest (fun i => s i.succ) (tlStateStep g (s ⟨0, Nat.zero_lt_succ _⟩) st)

private theorem tlStateRun_congr {n : Nat} :
    ∀ (w : Word n) {s₁ s₂ : Fin w.length → Bool}, (∀ i, s₁ i = s₂ i) → ∀ st : Pairing n × Nat,
      tlStateRun w s₁ st = tlStateRun w s₂ st
  | [], _, _, _, _ => rfl
  | g :: rest, s₁, s₂, h, st => by
      change tlStateRun rest (fun i => s₁ i.succ) (tlStateStep g (s₁ ⟨0, Nat.zero_lt_succ _⟩) st) =
        tlStateRun rest (fun i => s₂ i.succ) (tlStateStep g (s₂ ⟨0, Nat.zero_lt_succ _⟩) st)
      rw [h ⟨0, Nat.zero_lt_succ _⟩]
      exact tlStateRun_congr rest (fun i => h i.succ) _

private theorem trace_tlWord_single {n : Nat} :
    ∀ (w : Word n) (p : Pairing n) (loops : Nat),
      (0 < n ∨ loops = 0) →
      mul (pow kauffmanD loops) (TLElem.trace (tlWord w (TLElem.single p one))) =
        sumStates w.length (fun s =>
          let r := tlStateRun w s (p, loops)
          mul (varPow (stateExp w.length s)) (pow kauffmanD (r.2 + r.1.loopCount - 1)))
  | [], p, loops, hCond => by
      change mul (pow kauffmanD loops) (TLElem.trace (TLElem.single p one)) =
        mul one (pow kauffmanD (loops + p.loopCount - 1))
      rw [TLElem.trace_single, one_mul, one_mul]
      unfold Pairing.tracePoly
      rcases hCond with hPos | hZ
      · have hLP := Pairing.loopCount_pos hPos p
        rw [← pow_add]
        have hEq : loops + (p.loopCount - 1) = loops + p.loopCount - 1 := by omega0
        rw [hEq]
      · subst hZ
        change mul one (pow kauffmanD (p.loopCount - 1)) = pow kauffmanD (0 + p.loopCount - 1)
        rw [one_mul]
        have hEq : 0 + p.loopCount - 1 = p.loopCount - 1 := by omega0
        rw [hEq]
  | g :: rest, p, loops, _ => by
      have hnPos : 0 < n := by have := g.index.isLt; omega0
      let r := Pairing.capOp g.index p
      have hCapSingle : tlCap g.index (TLElem.single p one) =
          TLElem.scale (if r.2 then kauffmanD else one) (TLElem.single r.1 one) := by
        unfold tlCap liftPairOp
        rw [TLElem.linExt_single, TLElem.scale_single, TLElem.scale_single, one_mul, mul_one]
      have hCapTrace :
          mul (pow kauffmanD loops)
              (TLElem.trace (tlWord rest (tlCap g.index (TLElem.single p one)))) =
            mul (pow kauffmanD (if r.2 then loops + 1 else loops))
              (TLElem.trace (tlWord rest (TLElem.single r.1 one))) := by
        rw [hCapSingle, tlWord_scale, TLElem.trace_scale, ← mul_assoc]
        cases hr2 : r.2 with
        | true =>
            rw [ite_eq_left rfl, ite_eq_left rfl, pow_succ, mul_comm kauffmanD (pow kauffmanD loops)]
        | false =>
            rw [ite_eq_right (by decide : false ≠ true),
                ite_eq_right (by decide : false ≠ true), mul_one]
      have hBranch : ∀ (b : Bool),
          let st := tlStateStep g b (p, loops)
          mul (varPow (if b then -1 else 1))
              (mul (pow kauffmanD st.2) (TLElem.trace (tlWord rest (TLElem.single st.1 one)))) =
            sumStates rest.length (fun s =>
              let res := tlStateRun (g :: rest) (consBool b s) (p, loops)
              mul (varPow (stateExp (rest.length + 1) (consBool b s)))
                  (pow kauffmanD (res.2 + res.1.loopCount - 1))) := by
        intro b
        dsimp only
        rw [trace_tlWord_single rest (tlStateStep g b (p, loops)).1 (tlStateStep g b (p, loops)).2
              (Or.inl hnPos),
            ← sumStates_mul_left]
        refine sumStates_congr (fun s => ?_)
        dsimp only
        rw [stateExp_consBool, ← varPow_mul, mul_assoc]
        rfl
      have hCong : ∀ s₁ s₂ : Fin (rest.length + 1) → Bool, (∀ i, s₁ i = s₂ i) →
          (let res := tlStateRun (g :: rest) s₁ (p, loops)
           mul (varPow (stateExp (rest.length + 1) s₁))
               (pow kauffmanD (res.2 + res.1.loopCount - 1))) =
          (let res := tlStateRun (g :: rest) s₂ (p, loops)
           mul (varPow (stateExp (rest.length + 1) s₂))
               (pow kauffmanD (res.2 + res.1.loopCount - 1))) := by
        intro s₁ s₂ hEq
        dsimp only
        rw [stateExp_congr hEq, tlStateRun_congr (g :: rest) hEq]
      change mul (pow kauffmanD loops)
          (TLElem.trace (tlWord rest (tlGen g (TLElem.single p one)))) =
        sumStates (rest.length + 1) (fun s =>
          let res := tlStateRun (g :: rest) s (p, loops)
          mul (varPow (stateExp (rest.length + 1) s))
              (pow kauffmanD (res.2 + res.1.loopCount - 1)))
      rw [sumStates_cons _ hCong, ← hBranch false, ← hBranch true]
      unfold tlGen
      cases hg : g.sign with
      | positive =>
          dsimp only
          rw [tlWord_add, tlWord_scale, tlWord_scale, TLElem.trace_add,
              TLElem.trace_scale, TLElem.trace_scale, mul_add,
              ← mul_assoc (pow kauffmanD loops) (varPow 1),
              mul_comm (pow kauffmanD loops) (varPow 1),
              mul_assoc (varPow 1),
              ← mul_assoc (pow kauffmanD loops) (varPow (-1)),
              mul_comm (pow kauffmanD loops) (varPow (-1)),
              mul_assoc (varPow (-1)), hCapTrace]
          have hStF : tlStateStep g false (p, loops) = (p, loops) := by
            unfold tlStateStep; rw [hg]; rfl
          have hStT : tlStateStep g true (p, loops) = (r.1, if r.2 then loops + 1 else loops) := by
            unfold tlStateStep; rw [hg]; rfl
          rw [hStF, hStT, ite_eq_right (by decide : false ≠ true), ite_eq_left rfl]
      | negative =>
          dsimp only
          rw [tlWord_add, tlWord_scale, tlWord_scale, TLElem.trace_add,
              TLElem.trace_scale, TLElem.trace_scale, mul_add,
              ← mul_assoc (pow kauffmanD loops) (varPow (-1)),
              mul_comm (pow kauffmanD loops) (varPow (-1)),
              mul_assoc (varPow (-1)),
              ← mul_assoc (pow kauffmanD loops) (varPow 1),
              mul_comm (pow kauffmanD loops) (varPow 1),
              mul_assoc (varPow 1), hCapTrace, add_comm]
          have hStF : tlStateStep g false (p, loops) = (r.1, if r.2 then loops + 1 else loops) := by
            unfold tlStateStep; rw [hg]; rfl
          have hStT : tlStateStep g true (p, loops) = (p, loops) := by
            unfold tlStateStep; rw [hg]; rfl
          rw [hStF, hStT, ite_eq_right (by decide : false ≠ true), ite_eq_left rfl]

private theorem trace_braidTL_eq_sumStates {n : Nat} (w : Word n) :
    TLElem.trace (braidTL w) =
      sumStates w.length (fun s =>
        let r := tlStateRun w s (Pairing.idPairing n, 0)
        mul (varPow (stateExp w.length s)) (pow kauffmanD (r.2 + r.1.loopCount - 1))) := by
  have h := trace_tlWord_single w (Pairing.idPairing n) 0 (Or.inr rfl)
  change mul one (TLElem.trace (braidTL w)) = _ at h
  rw [one_mul] at h
  exact h

/-! ### Part 2: `HybridGrid` — pairing box `p` stacked below braid layers `w` -/

private def pNode {n L : Nat} (k : Fin (2 * n)) : Fin (2 * n + 2 * n * L) :=
  ⟨k.val, by have := k.isLt; omega0⟩

private def lNode {n L : Nat} (t : Fin L) (j : Fin n) (side : Bool) : Fin (2 * n + 2 * n * L) :=
  ⟨2 * n + 2 * n * t.val + 2 * j.val + boolBit side, by
    have hMul : 2 * n * (t.val + 1) ≤ 2 * n * L := Nat.mul_le_mul_left (2 * n) t.isLt
    have hSucc : 2 * n * (t.val + 1) = 2 * n * t.val + 2 * n := Nat.mul_succ (2 * n) t.val
    have hj := j.isLt
    have hb := boolBit_le side
    omega0⟩

private def hybridElim {n L : Nat} {α : Type}
    (onP : Fin (2 * n) → α)
    (onL : Fin L → Fin n → Bool → α)
    (x : Fin (2 * n + 2 * n * L)) : α :=
  if hx : x.val < 2 * n then
    onP ⟨x.val, hx⟩
  else
    let rem := x.val - 2 * n
    have hRemLt : rem < 2 * n * L := by have := x.isLt; omega0
    have hnPos : 0 < 2 * n := by
      cases n with
      | zero =>
          have h0 : rem < 0 * L := hRemLt
          rw [Nat.zero_mul] at h0
          exact False.elim (Nat.not_lt_zero _ h0)
      | succ _ => omega0
    let t : Fin L := ⟨rem / (2 * n), div_lt_of_lt_mul_left hRemLt⟩
    have hModLt : rem % (2 * n) < 2 * n := Nat.mod_lt rem hnPos
    let j : Fin n := ⟨(rem % (2 * n)) / 2, by omega0⟩
    let side : Bool := if (rem % (2 * n)) % 2 = 1 then true else false
    onL t j side

private theorem hybridElim_pNode {n L : Nat} {α : Type}
    (onP : Fin (2 * n) → α) (onL : Fin L → Fin n → Bool → α) (k : Fin (2 * n)) :
    hybridElim onP onL (pNode k) = onP k := by
  unfold hybridElim pNode
  rw [dite_eq_left k.isLt]

private theorem hybridElim_lNode {n L : Nat} {α : Type}
    (onP : Fin (2 * n) → α) (onL : Fin L → Fin n → Bool → α)
    (t : Fin L) (j : Fin n) (side : Bool) :
    hybridElim onP onL (lNode t j side) = onL t j side := by
  unfold hybridElim
  have hNot : ¬ ((lNode t j side).val < 2 * n) := by
    change ¬ (2 * n + 2 * n * t.val + 2 * j.val + boolBit side < 2 * n)
    omega0
  rw [dite_eq_right hNot]
  dsimp only
  have hBnd : 2 * j.val + boolBit side < 2 * n := by
    have := j.isLt; have := boolBit_le side; omega0
  have hRem : (lNode t j side).val - 2 * n = 2 * n * t.val + (2 * j.val + boolBit side) := by
    change 2 * n + 2 * n * t.val + 2 * j.val + boolBit side - 2 * n = _; omega0
  have hDiv : ((lNode t j side).val - 2 * n) / (2 * n) = t.val := by
    rw [hRem]; exact div_mul_add_eq hBnd
  have hMod : ((lNode t j side).val - 2 * n) % (2 * n) = 2 * j.val + boolBit side := by
    rw [hRem]; exact mod_mul_add_eq hBnd
  have hT : (⟨((lNode t j side).val - 2 * n) / (2 * n),
      div_lt_of_lt_mul_left (by have := (lNode t j side).isLt; omega0)⟩ : Fin L) = t :=
    Fin.ext hDiv
  have hJ : (⟨(((lNode t j side).val - 2 * n) % (2 * n)) / 2, by
      have : ((lNode t j side).val - 2 * n) % (2 * n) < 2 * n := by rw [hMod]; exact hBnd
      omega0⟩ : Fin n) = j := Fin.ext (by
    change (((lNode t j side).val - 2 * n) % (2 * n)) / 2 = j.val
    rw [hMod]; exact boolBit_div2 j.val side)
  have hSide :
      (if (((lNode t j side).val - 2 * n) % (2 * n)) % 2 = 1 then true else false) = side := by
    rw [hMod]
    cases side with
    | true => exact ite_eq_left (by change (2 * j.val + 1) % 2 = 1; omega0)
    | false => exact ite_eq_right (by change (2 * j.val + 0) % 2 ≠ 1; omega0)
  rw [hT, hJ, hSide]

private theorem hybridNode_cases {n L : Nat} (x : Fin (2 * n + 2 * n * L)) :
    (∃ k : Fin (2 * n), x = pNode k) ∨
    (∃ (t : Fin L) (j : Fin n) (side : Bool), x = lNode t j side) := by
  by_cases hx : x.val < 2 * n
  · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
  · right
    let rem := x.val - 2 * n
    have hRemLt : rem < 2 * n * L := by have := x.isLt; omega0
    have hnPos : 0 < 2 * n := by
      cases n with
      | zero =>
          have h0 : rem < 0 * L := hRemLt
          rw [Nat.zero_mul] at h0
          exact False.elim (Nat.not_lt_zero _ h0)
      | succ _ => omega0
    let t : Fin L := ⟨rem / (2 * n), div_lt_of_lt_mul_left hRemLt⟩
    have hModLt : rem % (2 * n) < 2 * n := Nat.mod_lt rem hnPos
    let j : Fin n := ⟨(rem % (2 * n)) / 2, by omega0⟩
    let side : Bool := if (rem % (2 * n)) % 2 = 1 then true else false
    refine ⟨t, j, side, Fin.ext ?_⟩
    have hDM := Division.mod_add_div rem (2 * n)
    change x.val = 2 * n + 2 * n * (rem / (2 * n)) + 2 * ((rem % (2 * n)) / 2) + boolBit side
    by_cases hOdd : (rem % (2 * n)) % 2 = 1
    · have hS : side = true := ite_eq_left hOdd
      rw [hS]; change x.val = 2 * n + 2 * n * (rem / (2 * n)) + 2 * ((rem % (2 * n)) / 2) + 1
      omega0
    · have hS : side = false := ite_eq_right hOdd
      rw [hS]; change x.val = 2 * n + 2 * n * (rem / (2 * n)) + 2 * ((rem % (2 * n)) / 2) + 0
      omega0

private def layerSmooth {n : Nat} (g : Generator n) (b : Bool) (j : Fin n) (side : Bool) :
    Fin n × Bool :=
  if isOrientedSmoothing g.sign b then (j, !side)
  else if j.val = g.index.val then (⟨g.index.val + 1, by have := g.index.isLt; omega0⟩, side)
  else if j.val = g.index.val + 1 then (⟨g.index.val, by have := g.index.isLt; omega0⟩, side)
  else (j, !side)

private theorem layerSmooth_invol {n : Nat} (g : Generator n) (b : Bool) (j : Fin n) (side : Bool) :
    let r := layerSmooth g b j side
    layerSmooth g b r.1 r.2 = (j, side) := by
  dsimp only; unfold layerSmooth
  cases hOri : isOrientedSmoothing g.sign b with
  | true => rw [ite_eq_left rfl, ite_eq_left rfl]; cases side <;> rfl
  | false =>
      rw [ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true)]
      by_cases h0 : j.val = g.index.val
      · rw [ite_eq_left h0]; dsimp only
        rw [ite_eq_right (by omega0 : g.index.val + 1 ≠ g.index.val), ite_eq_left rfl]
        exact Prod.ext (Fin.ext h0.symm) rfl
      · rw [ite_eq_right h0]
        by_cases h1 : j.val = g.index.val + 1
        · rw [ite_eq_left h1]; dsimp only; rw [ite_eq_left rfl]
          exact Prod.ext (Fin.ext h1.symm) rfl
        · rw [ite_eq_right h1]; dsimp only
          rw [ite_eq_right h0, ite_eq_right h1]; cases side <;> rfl

private theorem layerSmooth_ne {n : Nat} (g : Generator n) (b : Bool) (j : Fin n) (side : Bool) :
    layerSmooth g b j side ≠ (j, side) := by
  unfold layerSmooth
  cases hOri : isOrientedSmoothing g.sign b with
  | true =>
      rw [ite_eq_left rfl]
      intro h; have hs := congrArg Prod.snd h; cases side <;> cases hs
  | false =>
      rw [ite_eq_right (by decide : false ≠ true)]
      by_cases h0 : j.val = g.index.val
      · rw [ite_eq_left h0]
        intro h; have hv := congrArg (fun x => x.1.val) h; dsimp only at hv; omega0
      · rw [ite_eq_right h0]
        by_cases h1 : j.val = g.index.val + 1
        · rw [ite_eq_left h1]
          intro h; have hv := congrArg (fun x => x.1.val) h; dsimp only at hv; omega0
        · rw [ite_eq_right h1]
          intro h; have hs := congrArg Prod.snd h; cases side <;> cases hs

private def hybridSmoothFwd {n : Nat} (p : Pairing n) (w : Word n) (s : Fin w.length → Bool) :
    Fin (2 * n + 2 * n * w.length) → Fin (2 * n + 2 * n * w.length) :=
  hybridElim
    (fun k => pNode (p.apply k))
    (fun t j side =>
      let r := layerSmooth (w[t.val]'t.isLt) (s t) j side
      lNode t r.1 r.2)

private theorem hybridSmoothFwd_pNode {n : Nat} (p : Pairing n) (w : Word n)
    (s : Fin w.length → Bool) (k : Fin (2 * n)) :
    hybridSmoothFwd p w s (pNode k) = pNode (p.apply k) :=
  hybridElim_pNode _ _ k

private theorem hybridSmoothFwd_lNode {n : Nat} (p : Pairing n) (w : Word n)
    (s : Fin w.length → Bool) (t : Fin w.length) (j : Fin n) (side : Bool) :
    hybridSmoothFwd p w s (lNode t j side) =
      let r := layerSmooth (w[t.val]'t.isLt) (s t) j side
      lNode t r.1 r.2 :=
  hybridElim_lNode _ _ t j side

private theorem hybridSmoothFwd_inv {n : Nat} (p : Pairing n) (w : Word n)
    (s : Fin w.length → Bool) (x : Fin (2 * n + 2 * n * w.length)) :
    hybridSmoothFwd p w s (hybridSmoothFwd p w s x) = x := by
  rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
  · rw [hybridSmoothFwd_pNode, hybridSmoothFwd_pNode, p.apply_invol]
  · rw [hybridSmoothFwd_lNode, hybridSmoothFwd_lNode]
    dsimp only; rw [layerSmooth_invol]

private theorem hybridSmoothFwd_fpf {n : Nat} (p : Pairing n) (w : Word n)
    (s : Fin w.length → Bool) (x : Fin (2 * n + 2 * n * w.length)) :
    hybridSmoothFwd p w s x ≠ x := by
  rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
  · rw [hybridSmoothFwd_pNode]
    intro h; exact p.apply_ne k (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
  · rw [hybridSmoothFwd_lNode]
    intro h
    have hv := congrArg Fin.val h
    let r := layerSmooth (w[t.val]'t.isLt) (s t) j side
    change 2 * n + 2 * n * t.val + 2 * r.1.val + boolBit r.2 =
      2 * n + 2 * n * t.val + 2 * j.val + boolBit side at hv
    have hJ : r.1 = j := Fin.ext (by
      have hrB := boolBit_le r.2
      have hsB := boolBit_le side
      omega0)
    have hS : r.2 = side := by
      cases hr2 : r.2 <;> cases hside : side
      · rfl
      · rw [hr2, hside] at hv
        change 2 * n + 2 * n * t.val + 2 * r.1.val + 0 = 2 * n + 2 * n * t.val + 2 * j.val + 1 at hv
        exact False.elim (by omega0)
      · rw [hr2, hside] at hv
        change 2 * n + 2 * n * t.val + 2 * r.1.val + 1 = 2 * n + 2 * n * t.val + 2 * j.val + 0 at hv
        exact False.elim (by omega0)
      · rfl
    exact layerSmooth_ne (w[t.val]'t.isLt) (s t) j side (Prod.ext hJ hS)

private def hybridSmooth {n : Nat} (p : Pairing n) (w : Word n) (s : Fin w.length → Bool) :
    Bijection (2 * n + 2 * n * w.length) (2 * n + 2 * n * w.length) where
  forward := hybridSmoothFwd p w s
  backward := hybridSmoothFwd p w s
  backward_forward := hybridSmoothFwd_inv p w s
  forward_backward := hybridSmoothFwd_inv p w s

private def hybridEdgeFwd (n L : Nat) :
    Fin (2 * n + 2 * n * L) → Fin (2 * n + 2 * n * L) :=
  hybridElim
    (fun k =>
      if hL : L = 0 then pNode (Pairing.flipBit k)
      else
        let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
        if k.val % 2 = 0 then lNode ⟨L - 1, by omega0⟩ j true
        else lNode ⟨0, by omega0⟩ j false)
    (fun t j side =>
      if side then
        if ht : t.val + 1 < L then lNode ⟨t.val + 1, ht⟩ j false
        else pNode ⟨2 * j.val, by have := j.isLt; omega0⟩
      else
        if ht : t.val = 0 then pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩
        else lNode ⟨t.val - 1, by have := t.isLt; omega0⟩ j true)

private theorem hybridEdgeFwd_pNode_zero {n L : Nat} (hL : L = 0) (k : Fin (2 * n)) :
    hybridEdgeFwd n L (pNode k) = pNode (Pairing.flipBit k) := by
  unfold hybridEdgeFwd; rw [hybridElim_pNode, dite_eq_left hL]

private theorem hybridEdgeFwd_pNode_even {n L : Nat} (hL : L ≠ 0) (j : Fin n) :
    hybridEdgeFwd n L (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
      lNode ⟨L - 1, by omega0⟩ j true := by
  unfold hybridEdgeFwd
  rw [hybridElim_pNode, dite_eq_right hL, ite_eq_left (by change (2 * j.val) % 2 = 0; omega0)]
  congr 1; exact Fin.ext (by change (2 * j.val) / 2 = j.val; omega0)

private theorem hybridEdgeFwd_pNode_odd {n L : Nat} (hL : L ≠ 0) (j : Fin n) :
    hybridEdgeFwd n L (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) =
      lNode ⟨0, by omega0⟩ j false := by
  unfold hybridEdgeFwd
  rw [hybridElim_pNode, dite_eq_right hL, ite_eq_right (by change (2 * j.val + 1) % 2 ≠ 0; omega0)]
  congr 1; exact Fin.ext (by change (2 * j.val + 1) / 2 = j.val; omega0)

private theorem hybridEdgeFwd_lNode_false_zero {n L : Nat} (hPos : 0 < L) (j : Fin n) :
    hybridEdgeFwd n L (lNode ⟨0, hPos⟩ j false) =
      pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ := by
  unfold hybridEdgeFwd
  rw [hybridElim_lNode, ite_eq_right (by decide : false ≠ true), dite_eq_left rfl]

private theorem hybridEdgeFwd_lNode_false_pos {n L : Nat} (t : Fin L) (ht : t.val ≠ 0) (j : Fin n) :
    hybridEdgeFwd n L (lNode t j false) = lNode ⟨t.val - 1, by have := t.isLt; omega0⟩ j true := by
  unfold hybridEdgeFwd
  rw [hybridElim_lNode, ite_eq_right (by decide : false ≠ true), dite_eq_right ht]

private theorem hybridEdgeFwd_lNode_true_lt {n L : Nat} (t : Fin L) (ht : t.val + 1 < L) (j : Fin n) :
    hybridEdgeFwd n L (lNode t j true) = lNode ⟨t.val + 1, ht⟩ j false := by
  unfold hybridEdgeFwd
  rw [hybridElim_lNode, ite_eq_left rfl, dite_eq_left ht]

private theorem hybridEdgeFwd_lNode_true_last {n L : Nat} (t : Fin L) (ht : ¬(t.val + 1 < L)) (j : Fin n) :
    hybridEdgeFwd n L (lNode t j true) = pNode ⟨2 * j.val, by have := j.isLt; omega0⟩ := by
  unfold hybridEdgeFwd
  rw [hybridElim_lNode, ite_eq_left rfl, dite_eq_right ht]

private theorem hybridEdgeFwd_inv (n L : Nat) (x : Fin (2 * n + 2 * n * L)) :
    hybridEdgeFwd n L (hybridEdgeFwd n L x) = x := by
  by_cases hL : L = 0
  · rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, _, _, _⟩
    · rw [hybridEdgeFwd_pNode_zero hL, hybridEdgeFwd_pNode_zero hL, Pairing.flipBit_invol]
    · have := t.isLt; exact False.elim (by omega0)
  · rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
      by_cases hEven : k.val % 2 = 0
      · have hK : k = ⟨2 * j.val, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2); omega0)
        rw [hK, hybridEdgeFwd_pNode_even hL j,
            hybridEdgeFwd_lNode_true_last ⟨L - 1, by omega0⟩ (by change ¬(L - 1 + 1 < L); omega0) j]
      · have hK : k = ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega0)
        rw [hK, hybridEdgeFwd_pNode_odd hL j, hybridEdgeFwd_lNode_false_zero (by omega0) j]
    · cases side with
      | false =>
          by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, by omega0⟩ := Fin.ext ht0
            rw [hT, hybridEdgeFwd_lNode_false_zero (by omega0) j, hybridEdgeFwd_pNode_odd hL j]
          · rw [hybridEdgeFwd_lNode_false_pos t ht0 j,
                hybridEdgeFwd_lNode_true_lt ⟨t.val - 1, by have := t.isLt; omega0⟩
                  (by change t.val - 1 + 1 < L; have := t.isLt; omega0) j]
            congr 1; exact Fin.ext (by change t.val - 1 + 1 = t.val; omega0)
      | true =>
          by_cases ht : t.val + 1 < L
          · rw [hybridEdgeFwd_lNode_true_lt t ht j,
                hybridEdgeFwd_lNode_false_pos ⟨t.val + 1, ht⟩ (by change t.val + 1 ≠ 0; omega0) j]
            rfl
          · rw [hybridEdgeFwd_lNode_true_last t ht j, hybridEdgeFwd_pNode_even hL j]
            congr 1; exact Fin.ext (by change L - 1 = t.val; have := t.isLt; omega0)

private theorem hybridEdgeFwd_fpf (n L : Nat) (x : Fin (2 * n + 2 * n * L)) :
    hybridEdgeFwd n L x ≠ x := by
  by_cases hL : L = 0
  · rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, _, _, _⟩
    · rw [hybridEdgeFwd_pNode_zero hL]
      intro h; exact Pairing.flipBit_ne k (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
    · have := t.isLt; exact False.elim (by omega0)
  · rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
      by_cases hEven : k.val % 2 = 0
      · have hK : k = ⟨2 * j.val, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2); omega0)
        rw [hK, hybridEdgeFwd_pNode_even hL j]
        intro h; have hv := congrArg Fin.val h
        change 2 * n + 2 * n * (L - 1) + 2 * j.val + 1 = 2 * j.val at hv; omega0
      · have hK : k = ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega0)
        rw [hK, hybridEdgeFwd_pNode_odd hL j]
        intro h; have hv := congrArg Fin.val h
        change 2 * n + 2 * n * 0 + 2 * j.val + 0 = 2 * j.val + 1 at hv; omega0
    · cases side with
      | false =>
          by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, by omega0⟩ := Fin.ext ht0
            rw [hT, hybridEdgeFwd_lNode_false_zero (by omega0) j]
            intro h; have hv := congrArg Fin.val h
            change 2 * j.val + 1 = 2 * n + 2 * n * 0 + 2 * j.val + 0 at hv; omega0
          · rw [hybridEdgeFwd_lNode_false_pos t ht0 j]
            intro h; have hv := congrArg Fin.val h
            change 2 * n + 2 * n * (t.val - 1) + 2 * j.val + 1 =
              2 * n + 2 * n * t.val + 2 * j.val + 0 at hv
            have hL1 : (2 * n + 2 * n * (t.val - 1) + 2 * j.val + 1) % 2 = 1 := by
              have hE : 2 * n + 2 * n * (t.val - 1) + 2 * j.val + 1 =
                  2 * (n + n * (t.val - 1) + j.val) + 1 := by rw [Nat.mul_assoc]; omega0
              rw [hE]; omega0
            have hR1 : (2 * n + 2 * n * t.val + 2 * j.val + 0) % 2 = 0 := by
              have hE : 2 * n + 2 * n * t.val + 2 * j.val + 0 =
                  2 * (n + n * t.val + j.val) := by rw [Nat.mul_assoc]; omega0
              rw [hE]; omega0
            rw [hv] at hL1; omega0
      | true =>
          by_cases ht : t.val + 1 < L
          · rw [hybridEdgeFwd_lNode_true_lt t ht j]
            intro h; have hv := congrArg Fin.val h
            change 2 * n + 2 * n * (t.val + 1) + 2 * j.val + 0 =
              2 * n + 2 * n * t.val + 2 * j.val + 1 at hv
            have hL1 : (2 * n + 2 * n * (t.val + 1) + 2 * j.val + 0) % 2 = 0 := by
              have hE : 2 * n + 2 * n * (t.val + 1) + 2 * j.val + 0 =
                  2 * (n + n * (t.val + 1) + j.val) := by rw [Nat.mul_assoc]; omega0
              rw [hE]; omega0
            have hR1 : (2 * n + 2 * n * t.val + 2 * j.val + 1) % 2 = 1 := by
              have hE : 2 * n + 2 * n * t.val + 2 * j.val + 1 =
                  2 * (n + n * t.val + j.val) + 1 := by rw [Nat.mul_assoc]; omega0
              rw [hE]; omega0
            rw [hv] at hL1; omega0
          · rw [hybridEdgeFwd_lNode_true_last t ht j]
            intro h; have hv := congrArg Fin.val h
            change 2 * j.val = 2 * n + 2 * n * t.val + 2 * j.val + 1 at hv; omega0

private def hybridEdge (n L : Nat) : Bijection (2 * n + 2 * n * L) (2 * n + 2 * n * L) where
  forward := hybridEdgeFwd n L
  backward := hybridEdgeFwd n L
  backward_forward := hybridEdgeFwd_inv n L
  forward_backward := hybridEdgeFwd_inv n L

private def hybridStep {n : Nat} (p : Pairing n) (w : Word n) (s : Fin w.length → Bool) :
    Bijection (2 * n + 2 * n * w.length) (2 * n + 2 * n * w.length) :=
  Bijection.comp (hybridSmooth p w s) (hybridEdge n w.length)

private def hybridCircles {n : Nat} (p : Pairing n) (w : Word n) (s : Fin w.length → Bool) : Nat :=
  orbitCount (hybridStep p w s) / 2

private theorem two_mul_hybridCircles {n : Nat} (p : Pairing n) (w : Word n)
    (s : Fin w.length → Bool) :
    2 * hybridCircles p w s = orbitCount (hybridStep p w s) := by
  have hEven := involutions_orbitCount_even (hybridSmooth p w s) (hybridEdge n w.length)
    (hybridSmoothFwd_inv p w s) (hybridEdgeFwd_inv n w.length)
    (hybridSmoothFwd_fpf p w s) (hybridEdgeFwd_fpf n w.length)
  change orbitCount (hybridStep p w s) % 2 = 0 at hEven
  unfold hybridCircles
  have hDM := Division.mod_add_div (orbitCount (hybridStep p w s)) 2
  omega0

private theorem hybridCircles_nil {n : Nat} (p : Pairing n) (s : Fin 0 → Bool) :
    hybridCircles p [] s = p.loopCount := by
  let castN : Bijection (2 * n + 2 * n * 0) (2 * n) :=
    { forward := fun x => Pairing.flipBit ⟨x.val, by have := x.isLt; omega0⟩
      backward := fun y => pNode (Pairing.flipBit y)
      backward_forward := fun x => Fin.ext (by
        change (Pairing.flipBit (Pairing.flipBit ⟨x.val, _⟩)).val = x.val
        rw [Pairing.flipBit_invol])
      forward_backward := fun y => by
        change Pairing.flipBit (Pairing.flipBit y) = y
        exact Pairing.flipBit_invol y }
  have hOrb : orbitCount (hybridStep p [] s) =
      orbitCount (Bijection.comp (Pairing.closeBij n) p.toBijection) := by
    refine orbitCount_conjugate castN (hybridStep p [] s)
      (Bijection.comp (Pairing.closeBij n) p.toBijection) (fun x => ?_)
    rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, _, _, _⟩
    · change Pairing.flipBit (p.apply (Pairing.flipBit k)) =
        Pairing.flipBit ⟨(hybridSmoothFwd p [] s (hybridEdgeFwd n 0 (pNode k))).val, _⟩
      have hStep : hybridSmoothFwd p [] s (hybridEdgeFwd n 0 (pNode k)) =
          pNode (p.apply (Pairing.flipBit k)) := by
        rw [hybridEdgeFwd_pNode_zero rfl, hybridSmoothFwd_pNode]
      have hVal : (⟨(hybridSmoothFwd p [] s (hybridEdgeFwd n 0 (pNode k))).val,
          by have hLt := (hybridSmoothFwd p [] s (hybridEdgeFwd n 0 (pNode k))).isLt
             change _ < 2 * n + 2 * n * 0 at hLt; omega0⟩ : Fin (2 * n)) =
          p.apply (Pairing.flipBit k) := Fin.ext (congrArg Fin.val hStep)
      rw [hVal]
    · exact False.elim (Nat.not_lt_zero t.val t.isLt)
  have h1 := two_mul_hybridCircles p [] s
  have h2 := Pairing.two_mul_loopCount p
  omega0

private def shiftUp {n L : Nat} : Fin (2 * n + 2 * n * L) → Fin (2 * n + 2 * n * (L + 1)) :=
  hybridElim pNode (fun t j side => lNode t.succ j side)

private theorem shiftUp_pNode {n L : Nat} (k : Fin (2 * n)) :
    shiftUp (L := L) (pNode k) = pNode k :=
  hybridElim_pNode _ _ k

private theorem shiftUp_lNode {n L : Nat} (t : Fin L) (j : Fin n) (side : Bool) :
    shiftUp (lNode t j side) = lNode t.succ j side :=
  hybridElim_lNode _ _ t j side

private theorem hybridEdge_l0_true_eq_shiftUp {n L : Nat} (j : Fin n) :
    hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j true) =
      shiftUp (hybridEdgeFwd n L (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) := by
  by_cases hL : L = 0
  · rw [hybridEdgeFwd_lNode_true_last ⟨0, Nat.zero_lt_succ L⟩ (by change ¬(0 + 1 < L + 1); omega0) j,
        hybridEdgeFwd_pNode_zero hL, shiftUp_pNode]
    congr 1; apply Fin.ext
    change 2 * j.val = (Pairing.flipBit ⟨2 * j.val + 1, _⟩).val
    unfold Pairing.flipBit
    rw [dite_eq_right (by change ¬((2 * j.val + 1) % 2 = 0); omega0)]
    change 2 * j.val = 2 * j.val + 1 - 1; omega0
  · rw [hybridEdgeFwd_lNode_true_lt ⟨0, Nat.zero_lt_succ L⟩ (by change 0 + 1 < L + 1; omega0) j,
        hybridEdgeFwd_pNode_odd hL j, shiftUp_lNode]
    rfl

private theorem hybridSmooth_shiftUp_lNode {n : Nat} (p p' : Pairing n)
    (g : Generator n) (rest : Word n) (s : Fin (rest.length + 1) → Bool)
    (t : Fin rest.length) (j : Fin n) (side : Bool) :
    hybridSmoothFwd p (g :: rest) s (shiftUp (lNode t j side)) =
      shiftUp (hybridSmoothFwd p' rest (fun i => s i.succ) (lNode t j side)) := by
  rw [shiftUp_lNode, hybridSmoothFwd_lNode, hybridSmoothFwd_lNode]
  dsimp only; rw [shiftUp_lNode]; rfl

private theorem reach_back_one {N : Nat} (f : Bijection N N) {x y : Fin N}
    (h : f.forward x = y) : ∃ m, iterateForward f m y = x := by
  let orb := Orbit.ofPermutation f x
  have hPos := orb.positive
  have hRet := orb.returned
  refine ⟨orb.length - 1, ?_⟩
  have hSplit : orb.length = 1 + (orb.length - 1) := by omega0
  rw [hSplit, iterateForward_add] at hRet
  change iterateForward f (orb.length - 1) (f.forward x) = x at hRet
  rw [h] at hRet; exact hRet

private theorem flipBit_even {n : Nat} (j : Fin n) :
    Pairing.flipBit (n := n) ⟨2 * j.val, by have := j.isLt; omega0⟩ =
      ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ := by
  apply Fin.ext; unfold Pairing.flipBit
  rw [dite_eq_left (by change (2 * j.val) % 2 = 0; omega0)]

private theorem flipBit_odd {n : Nat} (j : Fin n) :
    Pairing.flipBit (n := n) ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ =
      ⟨2 * j.val, by have := j.isLt; omega0⟩ := by
  apply Fin.ext; unfold Pairing.flipBit
  rw [dite_eq_right (by change ¬((2 * j.val + 1) % 2 = 0); omega0)]
  change 2 * j.val + 1 - 1 = 2 * j.val; omega0

/-- Peeling step (Case 2a): oriented smoothing at head generator `g` contracts layer `0`
without changing `hybridCircles`. -/
private theorem hybridCircles_cons_oriented {n : Nat} (p : Pairing n)
    (g : Generator n) (rest : Word n) (s : Fin (rest.length + 1) → Bool)
    (hOri : isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ _⟩) = true) :
    hybridCircles p (g :: rest) s = hybridCircles p rest (fun i => s i.succ) := by
  let L := rest.length
  let sTail : Fin L → Bool := fun i => s i.succ
  let f₁ := hybridStep p (g :: rest) s
  let f₂ := hybridStep p rest sTail
  have hLayer0 : ∀ (j : Fin n) (side : Bool),
      hybridSmoothFwd p (g :: rest) s (lNode ⟨0, Nat.zero_lt_succ L⟩ j side) =
        lNode ⟨0, Nat.zero_lt_succ L⟩ j (!side) := fun j side => by
    rw [hybridSmoothFwd_lNode]; dsimp only; unfold layerSmooth
    change lNode ⟨0, Nat.zero_lt_succ L⟩
        (if isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ L⟩) then (j, !side) else _).1
        (if isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ L⟩) then (j, !side) else _).2 = _
    rw [hOri, ite_eq_left rfl]
  have hSmoothShift : ∀ y : Fin (2 * n + 2 * n * L),
      hybridSmoothFwd p (g :: rest) s (shiftUp y) = shiftUp (hybridSmoothFwd p rest sTail y) := fun y => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · rw [shiftUp_pNode, hybridSmoothFwd_pNode, hybridSmoothFwd_pNode, shiftUp_pNode]
    · exact hybridSmooth_shiftUp_lNode p p g rest s t j side
  let toTwoVal : Fin (2 * n + 2 * n * (L + 1)) → Fin (2 * n + 2 * n * L) :=
    hybridElim pNode (fun t j side =>
      if ht0 : t.val = 0 then
        if side then pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩
        else pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)
      else lNode ⟨t.val - 1, by have := t.isLt; omega0⟩ j side)
  have hToTwo_pNode : ∀ k : Fin (2 * n), toTwoVal (pNode k) = pNode k := fun k =>
    hybridElim_pNode _ _ k
  have hToTwo_l0_true : ∀ j : Fin n,
      toTwoVal (lNode ⟨0, Nat.zero_lt_succ L⟩ j true) =
        pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ := fun j => by
    unfold toTwoVal; rw [hybridElim_lNode, dite_eq_left rfl, ite_eq_left rfl]
  have hToTwo_l0_false : ∀ j : Fin n,
      toTwoVal (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) =
        pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := fun j => by
    unfold toTwoVal
    rw [hybridElim_lNode, dite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
  have hToTwo_lSucc : ∀ (t : Fin L) (j : Fin n) (side : Bool),
      toTwoVal (lNode t.succ j side) = lNode t j side := fun t j side => by
    unfold toTwoVal
    rw [hybridElim_lNode, dite_eq_right (by change t.val + 1 ≠ 0; omega0)]
    rfl
  have hToTwo_shiftUp : ∀ y : Fin (2 * n + 2 * n * L), toTwoVal (shiftUp y) = y := fun y => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · rw [shiftUp_pNode, hToTwo_pNode]
    · rw [shiftUp_lNode, hToTwo_lSucc]
  have hStepEven : ∀ j : Fin n,
      ∃ m, iterateForward f₁ m (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
        shiftUp (f₂.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) := fun j => by
    by_cases hL0 : L = 0
    · refine ⟨2, ?_⟩
      have h1 : f₁.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
          lNode ⟨0, Nat.zero_lt_succ L⟩ j false := by
        change hybridSmoothFwd p (g :: rest) s
            (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) = _
        rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j]
        have hLast : (⟨L + 1 - 1, by omega0⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ :=
          Fin.ext (by change L + 1 - 1 = 0; omega0)
        rw [hLast, hLayer0]; rfl
      change f₁.forward (f₁.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) = _
      rw [h1]
      change hybridSmoothFwd p (g :: rest) s
          (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) =
        shiftUp (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (pNode ⟨2 * j.val, _⟩)))
      rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode,
          hybridEdgeFwd_pNode_zero hL0, flipBit_even j, hybridSmoothFwd_pNode, shiftUp_pNode]
    · refine ⟨1, ?_⟩
      change hybridSmoothFwd p (g :: rest) s
          (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) =
        shiftUp (hybridSmoothFwd p rest sTail
          (hybridEdgeFwd n L (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)))
      rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j, hybridEdgeFwd_pNode_even hL0 j,
          ← hSmoothShift, shiftUp_lNode]
      congr 1; congr 1; exact Fin.ext (by change L + 1 - 1 = L - 1 + 1; omega0)
  have hStepShift : ∀ y : Fin (2 * n + 2 * n * L),
      ∃ m, iterateForward f₁ m (shiftUp y) = shiftUp (f₂.forward y) := fun y => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
      by_cases hEven : k.val % 2 = 0
      · have hK : k = ⟨2 * j.val, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2); omega0)
        rw [hK, shiftUp_pNode]; exact hStepEven j
      · have hK : k = ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega0)
        rw [hK, shiftUp_pNode]
        refine ⟨2, ?_⟩
        change f₁.forward (f₁.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) = _
        have h1 : f₁.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) =
            lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
          change hybridSmoothFwd p (g :: rest) s
              (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) = _
          rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hLayer0]; rfl
        rw [h1]
        change hybridSmoothFwd p (g :: rest) s
            (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j true)) = _
        rw [hybridEdge_l0_true_eq_shiftUp j, hSmoothShift]; rfl
    · cases side with
      | false =>
          by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, by have := t.isLt; omega0⟩ := Fin.ext ht0
            rw [hT, shiftUp_lNode]
            refine ⟨2, ?_⟩
            change f₁.forward (f₁.forward
                (lNode (⟨0, by have := t.isLt; omega0⟩ : Fin L).succ j false)) = _
            have h1 : f₁.forward (lNode (⟨0, by have := t.isLt; omega0⟩ : Fin L).succ j false) =
                lNode ⟨0, Nat.zero_lt_succ L⟩ j false := by
              change hybridSmoothFwd p (g :: rest) s
                  (hybridEdgeFwd n (L + 1)
                    (lNode (⟨0, by have := t.isLt; omega0⟩ : Fin L).succ j false)) = _
              rw [hybridEdgeFwd_lNode_false_pos _ (by change 1 ≠ 0; omega0) j]
              have hZ : (⟨(⟨0, by have := t.isLt; omega0⟩ : Fin L).succ.val - 1,
                  by have := t.isLt; omega0⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext rfl
              rw [hZ, hLayer0]; rfl
            rw [h1]
            change hybridSmoothFwd p (g :: rest) s
                (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) =
              shiftUp (hybridSmoothFwd p rest sTail
                (hybridEdgeFwd n L (lNode ⟨0, by have := t.isLt; omega0⟩ j false)))
            rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode,
                hybridEdgeFwd_lNode_false_zero (by have := t.isLt; omega0) j,
                hybridSmoothFwd_pNode, shiftUp_pNode]
          · rw [shiftUp_lNode]; refine ⟨1, ?_⟩
            change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t.succ j false)) =
              shiftUp (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t j false)))
            rw [hybridEdgeFwd_lNode_false_pos t.succ (by change t.val + 1 ≠ 0; omega0) j,
                hybridEdgeFwd_lNode_false_pos t ht0 j, ← hSmoothShift, shiftUp_lNode]
            congr 1; congr 1; exact Fin.ext (by change t.val + 1 - 1 = t.val - 1 + 1; omega0)
      | true =>
          rw [shiftUp_lNode]; refine ⟨1, ?_⟩
          by_cases ht : t.val + 1 < L
          · change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t.succ j true)) =
              shiftUp (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t j true)))
            rw [hybridEdgeFwd_lNode_true_lt t.succ (by change t.val + 1 + 1 < L + 1; omega0) j,
                hybridEdgeFwd_lNode_true_lt t ht j, ← hSmoothShift, shiftUp_lNode]; rfl
          · change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t.succ j true)) =
              shiftUp (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t j true)))
            rw [hybridEdgeFwd_lNode_true_last t.succ (by change ¬(t.val + 1 + 1 < L + 1); omega0) j,
                hybridEdgeFwd_lNode_true_last t ht j, ← hSmoothShift, shiftUp_pNode]
  let B : OrbitBridge f₁ f₂ 0 0 :=
    { toTwo := fun x => Sum.inl (toTwoVal x)
      toOne := fun y => Sum.inl (shiftUp y)
      rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      toTwo_rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      toOne_rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      step₁ := fun x => by
        dsimp only
        rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
        · let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
          rw [hToTwo_pNode]
          by_cases hEven : k.val % 2 = 0
          · have hK : k = ⟨2 * j.val, by have := j.isLt; omega0⟩ :=
              Fin.ext (by change k.val = 2 * (k.val / 2); omega0)
            rw [hK]
            by_cases hL0 : L = 0
            · have hF1 : f₁.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
                  lNode ⟨0, Nat.zero_lt_succ L⟩ j false := by
                change hybridSmoothFwd p (g :: rest) s
                    (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) = _
                rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j]
                have hLast : (⟨L + 1 - 1, by omega0⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ :=
                  Fin.ext (by change L + 1 - 1 = 0; omega0)
                rw [hLast, hLayer0]; rfl
              refine ⟨pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩), ?_, 1, ?_⟩
              · rw [hF1, hToTwo_l0_false]
              · change hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (pNode ⟨2 * j.val, _⟩)) = _
                rw [hybridEdgeFwd_pNode_zero hL0, flipBit_even j, hybridSmoothFwd_pNode]
            · have hF1 : f₁.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
                  shiftUp (f₂.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) := by
                change hybridSmoothFwd p (g :: rest) s
                    (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) =
                  shiftUp (hybridSmoothFwd p rest sTail
                    (hybridEdgeFwd n L (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)))
                rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j, hybridEdgeFwd_pNode_even hL0 j,
                    ← hSmoothShift, shiftUp_lNode]
                congr 1; congr 1; exact Fin.ext (by change L + 1 - 1 = L - 1 + 1; omega0)
              refine ⟨f₂.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩), ?_, 1, rfl⟩
              rw [hF1, hToTwo_shiftUp]
          · have hK : k = ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ :=
              Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega0)
            rw [hK]
            have hF1 : f₁.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) =
                lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
              change hybridSmoothFwd p (g :: rest) s
                  (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) = _
              rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hLayer0]; rfl
            refine ⟨pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩, ?_, 0, rfl⟩
            rw [hF1, hToTwo_l0_true]
        · by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext ht0
            rw [hT]
            cases side with
            | true =>
                rw [hToTwo_l0_true]
                have hF1 : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ j true) =
                    shiftUp (f₂.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) := by
                  change hybridSmoothFwd p (g :: rest) s
                      (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j true)) = _
                  rw [hybridEdge_l0_true_eq_shiftUp j, hSmoothShift]; rfl
                refine ⟨f₂.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩), ?_, 1, rfl⟩
                rw [hF1, hToTwo_shiftUp]
            | false =>
                rw [hToTwo_l0_false]
                have hF1 : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) =
                    pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := by
                  change hybridSmoothFwd p (g :: rest) s
                      (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
                  rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode]
                refine ⟨pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩), ?_, 0, rfl⟩
                rw [hF1, hToTwo_pNode]
          · let t' : Fin L := ⟨t.val - 1, by have htLt : t.val < L + 1 := t.isLt; omega0⟩
            have hT : t = t'.succ := Fin.ext (by change t.val = t.val - 1 + 1; omega0)
            rw [hT, hToTwo_lSucc]
            cases side with
            | false =>
                by_cases ht'0 : t'.val = 0
                · have hT' : t' = ⟨0, by have := t'.isLt; omega0⟩ := Fin.ext ht'0
                  rw [hT']
                  have hF1 : f₁.forward (lNode (⟨0, by have := t'.isLt; omega0⟩ : Fin L).succ j false) =
                      lNode ⟨0, Nat.zero_lt_succ L⟩ j false := by
                    change hybridSmoothFwd p (g :: rest) s
                        (hybridEdgeFwd n (L + 1)
                          (lNode (⟨0, by have := t'.isLt; omega0⟩ : Fin L).succ j false)) = _
                    rw [hybridEdgeFwd_lNode_false_pos _ (by change 1 ≠ 0; omega0) j]
                    have hZ : (⟨(⟨0, by have := t'.isLt; omega0⟩ : Fin L).succ.val - 1,
                        by have := t'.isLt; omega0⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext rfl
                    rw [hZ, hLayer0]; rfl
                  refine ⟨pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩), ?_, 1, ?_⟩
                  · rw [hF1, hToTwo_l0_false]
                  · change hybridSmoothFwd p rest sTail
                        (hybridEdgeFwd n L (lNode ⟨0, by have := t'.isLt; omega0⟩ j false)) = _
                    rw [hybridEdgeFwd_lNode_false_zero (by have := t'.isLt; omega0) j, hybridSmoothFwd_pNode]
                · have hF1 : f₁.forward (lNode t'.succ j false) = shiftUp (f₂.forward (lNode t' j false)) := by
                    change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t'.succ j false)) =
                      shiftUp (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t' j false)))
                    rw [hybridEdgeFwd_lNode_false_pos t'.succ (by change t'.val + 1 ≠ 0; omega0) j,
                        hybridEdgeFwd_lNode_false_pos t' ht'0 j, ← hSmoothShift, shiftUp_lNode]
                    congr 1; congr 1; exact Fin.ext (by change t'.val + 1 - 1 = t'.val - 1 + 1; omega0)
                  refine ⟨f₂.forward (lNode t' j false), ?_, 1, rfl⟩
                  rw [hF1, hToTwo_shiftUp]
            | true =>
                have hF1 : f₁.forward (lNode t'.succ j true) = shiftUp (f₂.forward (lNode t' j true)) := by
                  change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t'.succ j true)) =
                    shiftUp (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t' j true)))
                  by_cases ht' : t'.val + 1 < L
                  · rw [hybridEdgeFwd_lNode_true_lt t'.succ (by change t'.val + 1 + 1 < L + 1; omega0) j,
                        hybridEdgeFwd_lNode_true_lt t' ht' j, ← hSmoothShift, shiftUp_lNode]; rfl
                  · rw [hybridEdgeFwd_lNode_true_last t'.succ (by change ¬(t'.val + 1 + 1 < L + 1); omega0) j,
                        hybridEdgeFwd_lNode_true_last t' ht' j, ← hSmoothShift, shiftUp_pNode]
                refine ⟨f₂.forward (lNode t' j true), ?_, 1, rfl⟩
                rw [hF1, hToTwo_shiftUp]
      step₂ := fun y => by
        dsimp only
        rcases hStepShift y with ⟨m, hm⟩
        exact ⟨shiftUp (f₂.forward y), rfl, m, hm⟩
      round₁ := fun x => by
        dsimp only
        rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
        · rw [hToTwo_pNode, shiftUp_pNode]; exact ⟨pNode k, rfl, 0, rfl⟩
        · by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext ht0
            rw [hT]
            cases side with
            | true =>
                rw [hToTwo_l0_true, shiftUp_pNode]
                have h1 : f₁.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) =
                    lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                  change hybridSmoothFwd p (g :: rest) s
                      (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) = _
                  rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hLayer0]; rfl
                rcases reach_back_one f₁ h1 with ⟨m, hm⟩
                exact ⟨pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩, rfl, m, hm⟩
            | false =>
                rw [hToTwo_l0_false, shiftUp_pNode]
                refine ⟨pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩), rfl, 1, ?_⟩
                change hybridSmoothFwd p (g :: rest) s
                    (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
                rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode]
          · let t' : Fin L := ⟨t.val - 1, by have htLt : t.val < L + 1 := t.isLt; omega0⟩
            have hT : t = t'.succ := Fin.ext (by change t.val = t.val - 1 + 1; omega0)
            rw [hT, hToTwo_lSucc, shiftUp_lNode]
            exact ⟨lNode t'.succ j side, rfl, 0, rfl⟩
      round₂ := fun y => by
        dsimp only; rw [hToTwo_shiftUp]; exact ⟨y, rfl, 0, rfl⟩ }
  have hOrb := orbitCount_of_bridge B
  change orbitCount (hybridStep p (g :: rest) s) + 0 =
    orbitCount (hybridStep p rest sTail) + 0 at hOrb
  have h1 := two_mul_hybridCircles p (g :: rest) s
  have h2 := two_mul_hybridCircles p rest sTail
  change hybridCircles p (g :: rest) s = hybridCircles p rest sTail
  omega0

private theorem layer0_unoriented_left {n : Nat} (p : Pairing n) (g : Generator n) (rest : Word n)
    (s : Fin (rest.length + 1) → Bool)
    (hOri : isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ _⟩) = false) (side : Bool) :
    hybridSmoothFwd p (g :: rest) s
        (lNode ⟨0, Nat.zero_lt_succ _⟩ ⟨g.index.val, by have := g.index.isLt; omega0⟩ side) =
      lNode ⟨0, Nat.zero_lt_succ _⟩ ⟨g.index.val + 1, by have := g.index.isLt; omega0⟩ side := by
  rw [hybridSmoothFwd_lNode]; dsimp only
  have hSm : layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩)
      ⟨g.index.val, by have := g.index.isLt; omega0⟩ side =
      (⟨g.index.val + 1, by have := g.index.isLt; omega0⟩, side) := by
    unfold layerSmooth
    rw [hOri, ite_eq_right (by decide : false ≠ true), ite_eq_left rfl]
  change lNode ⟨0, Nat.zero_lt_succ _⟩
      (layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩) ⟨g.index.val, _⟩ side).1
      (layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩) ⟨g.index.val, _⟩ side).2 = _
  rw [hSm]

private theorem layer0_unoriented_right {n : Nat} (p : Pairing n) (g : Generator n) (rest : Word n)
    (s : Fin (rest.length + 1) → Bool)
    (hOri : isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ _⟩) = false) (side : Bool) :
    hybridSmoothFwd p (g :: rest) s
        (lNode ⟨0, Nat.zero_lt_succ _⟩ ⟨g.index.val + 1, by have := g.index.isLt; omega0⟩ side) =
      lNode ⟨0, Nat.zero_lt_succ _⟩ ⟨g.index.val, by have := g.index.isLt; omega0⟩ side := by
  rw [hybridSmoothFwd_lNode]; dsimp only
  have hSm : layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩)
      ⟨g.index.val + 1, by have := g.index.isLt; omega0⟩ side =
      (⟨g.index.val, by have := g.index.isLt; omega0⟩, side) := by
    unfold layerSmooth
    rw [hOri, ite_eq_right (by decide : false ≠ true),
        ite_eq_right (by change g.index.val + 1 ≠ g.index.val; omega0), ite_eq_left rfl]
  change lNode ⟨0, Nat.zero_lt_succ _⟩
      (layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩) ⟨g.index.val + 1, _⟩ side).1
      (layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩) ⟨g.index.val + 1, _⟩ side).2 = _
  rw [hSm]

private theorem layer0_unoriented_other {n : Nat} (p : Pairing n) (g : Generator n) (rest : Word n)
    (s : Fin (rest.length + 1) → Bool)
    (hOri : isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ _⟩) = false)
    (j : Fin n) (h0 : j.val ≠ g.index.val) (h1 : j.val ≠ g.index.val + 1) (side : Bool) :
    hybridSmoothFwd p (g :: rest) s (lNode ⟨0, Nat.zero_lt_succ _⟩ j side) =
      lNode ⟨0, Nat.zero_lt_succ _⟩ j (!side) := by
  rw [hybridSmoothFwd_lNode]; dsimp only
  have hSm : layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩) j side = (j, !side) := by
    unfold layerSmooth
    rw [hOri, ite_eq_right (by decide : false ≠ true), ite_eq_right h0, ite_eq_right h1]
  change lNode ⟨0, Nat.zero_lt_succ _⟩
      (layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩) j side).1
      (layerSmooth g (s ⟨0, Nat.zero_lt_succ _⟩) j side).2 = _
  rw [hSm]

private theorem two_mul_lt {n : Nat} (j : Fin n) : 2 * j.val < 2 * n := by
  have := j.isLt; omega0

private theorem two_mul_add_one_lt {n : Nat} (j : Fin n) : 2 * j.val + 1 < 2 * n := by
  have := j.isLt; omega0

private theorem div_two_lt {n : Nat} (k : Fin (2 * n)) : k.val / 2 < n := by
  have := k.isLt; omega0

private theorem eq_two_mul_div_two {k : Nat} (h : k % 2 = 0) : k = 2 * (k / 2) := by
  omega0

private theorem eq_two_mul_div_two_add_one {k : Nat} (h : k % 2 ≠ 0) : k = 2 * (k / 2) + 1 := by
  omega0

private theorem nat_eq_two_mul_add_one {x y z : Nat} (h1 : x = 2 * y + 1) (h2 : y = z) :
    x = 2 * z + 1 := by
  omega0

private theorem nat_eq_two_mul_add_three {x y z : Nat} (h1 : x = 2 * y + 1) (h2 : y = z + 1) :
    x = 2 * z + 3 := by
  omega0

private theorem two_mul_add_one_ne_of_ne {x y : Nat} (h : x ≠ y) :
    2 * x + 1 ≠ 2 * y + 1 := by
  omega0

private theorem two_mul_add_one_ne_add_three_of_ne {x y : Nat} (h : x ≠ y + 1) :
    2 * x + 1 ≠ 2 * y + 3 := by
  omega0

private theorem two_mul_ne_add_one (x y : Nat) : 2 * x ≠ 2 * y + 1 := by
  omega0

private theorem two_mul_ne_add_three (x y : Nat) : 2 * x ≠ 2 * y + 3 := by
  omega0

private theorem even_ne_two_mul_add_one {k m : Nat} (h : k % 2 = 0) : k ≠ 2 * m + 1 := by
  omega0

private theorem even_ne_two_mul_add_three {k m : Nat} (h : k % 2 = 0) : k ≠ 2 * m + 3 := by
  omega0

private theorem two_mul_add_three_ne_one (m : Nat) : 2 * m + 3 ≠ 2 * m + 1 := by
  omega0

private theorem two_mul_succ_add_one (m : Nat) : 2 * (m + 1) + 1 = 2 * m + 3 := by
  omega0

private theorem succ_ne_self_nat (m : Nat) : m + 1 ≠ m := by
  omega0

private theorem lt_of_lt_pred_nat {i n : Nat} (h : i < n - 1) : i < n := by
  omega0

private theorem succ_lt_of_lt_pred_nat {i n : Nat} (h : i < n - 1) : i + 1 < n := by
  omega0

private theorem two_mul_add_one_lt_of_lt_pred {i n : Nat} (h : i < n - 1) :
    2 * i + 1 < 2 * n := by
  omega0

private theorem two_mul_add_three_lt_of_lt_pred {i n : Nat} (h : i < n - 1) :
    2 * i + 3 < 2 * n := by
  omega0

private theorem add_one_sub_one_eq_zero {L : Nat} (h : L = 0) : L + 1 - 1 = 0 := by
  omega0

private theorem add_one_sub_one_lt (L : Nat) : L + 1 - 1 < L + 1 := by
  omega0

private theorem sub_one_lt_of_ne_zero {L : Nat} (h : L ≠ 0) : L - 1 < L := by
  omega0

private theorem add_one_sub_one_eq_sub_one_add_one {L : Nat} (h : L ≠ 0) :
    L + 1 - 1 = L - 1 + 1 := by
  omega0

private theorem not_lNode_eq_pNode_nat {n a b c d : Nat} (hd : d < 2 * n)
    (h : 2 * n + a + b + c = d) : False := by
  omega0

/-- Peeling step (Case 2b): unoriented smoothing at head generator `g` when `p.apply a = b`
closes 1 loop (`K₁ = 2` orbits) and leaves `p` unchanged. -/
private theorem hybridCircles_cons_close {n : Nat} (p : Pairing n)
    (g : Generator n) (rest : Word n) (s : Fin (rest.length + 1) → Bool)
    (hOri : isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ _⟩) = false)
    (hClose : p.apply ⟨2 * g.index.val + 1, by have := g.index.isLt; omega0⟩ =
              ⟨2 * g.index.val + 3, by have := g.index.isLt; omega0⟩) :
    hybridCircles p (g :: rest) s = 1 + hybridCircles p rest (fun i => s i.succ) := by
  let L := rest.length
  let sTail : Fin L → Bool := fun i => s i.succ
  let f₁ := hybridStep p (g :: rest) s
  let f₂ := hybridStep p rest sTail
  let iL : Fin n := ⟨g.index.val, by have := g.index.isLt; omega0⟩
  let iR : Fin n := ⟨g.index.val + 1, by have := g.index.isLt; omega0⟩
  let a : Fin (2 * n) := ⟨2 * g.index.val + 1, by have := g.index.isLt; omega0⟩
  let b : Fin (2 * n) := ⟨2 * g.index.val + 3, by have := g.index.isLt; omega0⟩
  have hCloseB : p.apply b = a := by
    have := congrArg p.apply hClose; rw [p.apply_invol] at this; exact this.symm
  have hNotAB : ∀ k : Fin (2 * n), k ≠ a → k ≠ b → p.apply k ≠ a ∧ p.apply k ≠ b := fun k hka hkb =>
    ⟨fun h => hkb (by have := congrArg p.apply h; rw [p.apply_invol, hClose] at this; exact this),
     fun h => hka (by have := congrArg p.apply h; rw [p.apply_invol, hCloseB] at this; exact this)⟩
  have hL0L := layer0_unoriented_left p g rest s hOri
  have hL0R := layer0_unoriented_right p g rest s hOri
  have hL0O := layer0_unoriented_other p g rest s hOri
  have hEqB : (⟨2 * iR.val + 1, two_mul_add_one_lt iR⟩ : Fin (2 * n)) = b :=
    Fin.ext (two_mul_succ_add_one g.index.val)
  have hCyc0a : f₁.forward (pNode a) = lNode ⟨0, Nat.zero_lt_succ L⟩ iR false := by
    change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (pNode a)) = _
    rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) iL, hL0L]
  have hCyc0b : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ iR false) = pNode a := by
    change hybridSmoothFwd p (g :: rest) s
        (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ iR false)) = _
    rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) iR, hybridSmoothFwd_pNode, hEqB, hCloseB]
  have hCyc1a : f₁.forward (pNode b) = lNode ⟨0, Nat.zero_lt_succ L⟩ iL false := by
    change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (pNode b)) = _
    rw [← hEqB, hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) iR, hL0R]
  have hCyc1b : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ iL false) = pNode b := by
    change hybridSmoothFwd p (g :: rest) s
        (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ iL false)) = _
    rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) iL, hybridSmoothFwd_pNode, hClose]
  let toOneVal : Fin (2 * n + 2 * n * L) → Fin (2 * n + 2 * n * (L + 1)) :=
    hybridElim
      (fun k =>
        if k.val = a.val then lNode ⟨0, Nat.zero_lt_succ L⟩ iL true
        else if k.val = b.val then lNode ⟨0, Nat.zero_lt_succ L⟩ iR true
        else pNode k)
      (fun t j side => lNode t.succ j side)
  have hToOne_a : toOneVal (pNode a) = lNode ⟨0, Nat.zero_lt_succ L⟩ iL true := by
    unfold toOneVal; rw [hybridElim_pNode, ite_eq_left rfl]
  have hToOne_b : toOneVal (pNode b) = lNode ⟨0, Nat.zero_lt_succ L⟩ iR true := by
    unfold toOneVal
    rw [hybridElim_pNode, ite_eq_right (two_mul_add_three_ne_one g.index.val),
        ite_eq_left rfl]
  have hToOne_other : ∀ k : Fin (2 * n), k ≠ a → k ≠ b → toOneVal (pNode k) = pNode k := fun k h1 h2 => by
    unfold toOneVal
    rw [hybridElim_pNode, ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h))]
  have hToOne_lNode : ∀ (t : Fin L) (j : Fin n) (side : Bool),
      toOneVal (lNode t j side) = lNode t.succ j side := fun t j side =>
    hybridElim_lNode _ _ t j side
  have hSmoothToOne : ∀ y : Fin (2 * n + 2 * n * L),
      (∀ k : Fin (2 * n), y = pNode k → k ≠ a ∧ k ≠ b) →
      hybridSmoothFwd p (g :: rest) s (shiftUp y) = toOneVal (hybridSmoothFwd p rest sTail y) := by
    intro y hNot
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · have ⟨hka, hkb⟩ := hNot k rfl
      have ⟨hpka, hpkb⟩ := hNotAB k hka hkb
      rw [shiftUp_pNode, hybridSmoothFwd_pNode, hybridSmoothFwd_pNode, hToOne_other _ hpka hpkb]
    · rw [hybridSmooth_shiftUp_lNode p p g rest s t j side, hybridSmoothFwd_lNode,
          shiftUp_lNode, hToOne_lNode]
  let toTwo : Fin (2 * n + 2 * n * (L + 1)) → Sum (Fin (2 * n + 2 * n * L)) (Fin 2) :=
    hybridElim
      (fun k =>
        if k.val = a.val then Sum.inr ⟨0, by omega0⟩
        else if k.val = b.val then Sum.inr ⟨1, by omega0⟩
        else Sum.inl (pNode k))
      (fun t j side =>
        if ht0 : t.val = 0 then
          if side then Sum.inl (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)
          else if j.val = g.index.val then Sum.inr ⟨1, by omega0⟩
          else if j.val = g.index.val + 1 then Sum.inr ⟨0, by omega0⟩
          else Sum.inl (pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩))
        else Sum.inl (lNode ⟨t.val - 1, by have := t.isLt; omega0⟩ j side))
  have hToTwo_a : toTwo (pNode a) = Sum.inr ⟨0, by omega0⟩ := by
    unfold toTwo; rw [hybridElim_pNode, ite_eq_left rfl]
  have hToTwo_b : toTwo (pNode b) = Sum.inr ⟨1, by omega0⟩ := by
    unfold toTwo
    rw [hybridElim_pNode, ite_eq_right (two_mul_add_three_ne_one g.index.val),
        ite_eq_left rfl]
  have hToTwo_pOther : ∀ k : Fin (2 * n), k ≠ a → k ≠ b → toTwo (pNode k) = Sum.inl (pNode k) :=
    fun k h1 h2 => by
      unfold toTwo
      rw [hybridElim_pNode, ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h))]
  have hToTwo_l0_true : ∀ j : Fin n,
      toTwo (lNode ⟨0, Nat.zero_lt_succ L⟩ j true) =
        Sum.inl (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := fun j => by
    unfold toTwo; rw [hybridElim_lNode, dite_eq_left rfl, ite_eq_left rfl]
  have hToTwo_l0_false : ∀ j : Fin n,
      toTwo (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) =
        if j.val = g.index.val then Sum.inr ⟨1, by omega0⟩
        else if j.val = g.index.val + 1 then Sum.inr ⟨0, by omega0⟩
        else Sum.inl (pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) := fun j => by
    unfold toTwo; rw [hybridElim_lNode, dite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
  have hToTwo_lSucc : ∀ (t : Fin L) (j : Fin n) (side : Bool),
      toTwo (lNode t.succ j side) = Sum.inl (lNode t j side) := fun t j side => by
    unfold toTwo; rw [hybridElim_lNode, dite_eq_right (by change t.val + 1 ≠ 0; omega0)]
    rfl
  have hToTwo_toOne : ∀ y : Fin (2 * n + 2 * n * L), toTwo (toOneVal y) = Sum.inl y := fun y => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · by_cases h1 : k = a
      · subst h1; rw [hToOne_a, hToTwo_l0_true]
      · by_cases h2 : k = b
        · subst h2; rw [hToOne_b, hToTwo_l0_true, hEqB]
        · rw [hToOne_other k h1 h2, hToTwo_pOther k h1 h2]
    · rw [hToOne_lNode, hToTwo_lSucc]
  have hStepNext : ∀ (j : Fin n) (x₁ : Fin (2 * n + 2 * n * (L + 1))),
      hybridEdgeFwd n (L + 1) x₁ = lNode ⟨0, Nat.zero_lt_succ L⟩ j true →
      ∃ m, iterateForward f₁ m x₁ =
        toOneVal (pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) := fun j x₁ hE => by
    by_cases h0 : j.val = g.index.val
    · have hJ : j = iL := Fin.ext h0; rw [hJ] at hE ⊢
      refine ⟨1, ?_⟩
      change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) x₁) = _
      rw [hE, hL0L, hClose, hToOne_b]
    · by_cases h1 : j.val = g.index.val + 1
      · have hJ : j = iR := Fin.ext h1; rw [hJ] at hE ⊢
        refine ⟨1, ?_⟩
        change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) x₁) = _
        rw [hE, hL0R, hEqB, hCloseB, hToOne_a]
      · refine ⟨2, ?_⟩
        change f₁.forward (f₁.forward x₁) = _
        have hS1 : f₁.forward x₁ = lNode ⟨0, Nat.zero_lt_succ L⟩ j false := by
          change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) x₁) = _
          rw [hE, hL0O j h0 h1 true]; rfl
        rw [hS1]
        change hybridSmoothFwd p (g :: rest) s
            (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
        rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode]
        have hNeA : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ a := fun h =>
          two_mul_add_one_ne_of_ne h0 (congrArg Fin.val h)
        have hNeB : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ b := fun h =>
          two_mul_add_one_ne_add_three_of_ne h1 (congrArg Fin.val h)
        have ⟨hpa, hpb⟩ := hNotAB _ hNeA hNeB
        rw [hToOne_other _ hpa hpb]
  have hToTwoNext : ∀ (j : Fin n) (x₁ : Fin (2 * n + 2 * n * (L + 1))),
      hybridEdgeFwd n (L + 1) x₁ = lNode ⟨0, Nat.zero_lt_succ L⟩ j true →
      toTwo (f₁.forward x₁) =
        Sum.inl (pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) := fun j x₁ hE => by
    change toTwo (hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) x₁)) = _
    rw [hE]
    by_cases h0 : j.val = g.index.val
    · have hJ : j = iL := Fin.ext h0; rw [hJ, hL0L, hToTwo_l0_true, hEqB, hClose]
    · by_cases h1 : j.val = g.index.val + 1
      · have hJ : j = iR := Fin.ext h1; rw [hJ, hL0R, hToTwo_l0_true, hEqB, hCloseB]
      · rw [hL0O j h0 h1 true]
        change toTwo (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) = _
        rw [hToTwo_l0_false, ite_eq_right h0, ite_eq_right h1]
  have hStepL0True : ∀ j : Fin n,
      f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ j true) =
        toOneVal (f₂.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) := fun j => by
    change hybridSmoothFwd p (g :: rest) s
        (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j true)) =
      toOneVal (hybridSmoothFwd p rest sTail
        (hybridEdgeFwd n L (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)))
    rw [hybridEdge_l0_true_eq_shiftUp j]
    refine hSmoothToOne _ (fun k hk => ?_)
    by_cases hL0 : L = 0
    · rw [hybridEdgeFwd_pNode_zero hL0, flipBit_odd j] at hk
      have hkv : k.val = 2 * j.val := by have := congrArg Fin.val hk; exact this.symm
      exact ⟨fun h => two_mul_ne_add_one j.val g.index.val (hkv.symm.trans (congrArg Fin.val h)),
             fun h => two_mul_ne_add_three j.val g.index.val (hkv.symm.trans (congrArg Fin.val h))⟩
    · rw [hybridEdgeFwd_pNode_odd hL0 j] at hk
      have hv := congrArg Fin.val hk; have := k.isLt
      change 2 * n + 2 * n * 0 + 2 * j.val + 0 = k.val at hv; exact False.elim (by omega0)
  have hStepToOne : ∀ y : Fin (2 * n + 2 * n * L),
      ∃ m, iterateForward f₁ m (toOneVal y) = toOneVal (f₂.forward y) := fun y => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
      by_cases hEven : k.val % 2 = 0
      · have hK : k = ⟨2 * j.val, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2); omega0)
        have hNeA : k ≠ a := fun h =>
          even_ne_two_mul_add_one hEven (congrArg Fin.val h)
        have hNeB : k ≠ b := fun h =>
          even_ne_two_mul_add_three hEven (congrArg Fin.val h)
        rw [hToOne_other k hNeA hNeB, hK]
        clear hNeA hNeB
        by_cases hL0 : L = 0
        · have hE : hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
              lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
            rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j]
            congr 1; exact Fin.ext (by change L + 1 - 1 = 0; omega0)
          have hF2 : f₂.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
              pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := by
            change hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (pNode ⟨2 * j.val, _⟩)) = _
            rw [hybridEdgeFwd_pNode_zero hL0, flipBit_even j, hybridSmoothFwd_pNode]
          rw [hF2]; exact hStepNext j _ hE
        · refine ⟨1, ?_⟩
          change hybridSmoothFwd p (g :: rest) s
              (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) =
            toOneVal (hybridSmoothFwd p rest sTail
              (hybridEdgeFwd n L (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)))
          rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j, hybridEdgeFwd_pNode_even hL0 j]
          have hShift : (lNode ⟨L + 1 - 1, by omega0⟩ j true : Fin (2 * n + 2 * n * (L + 1))) =
              shiftUp (lNode ⟨L - 1, by omega0⟩ j true) := by
            rw [shiftUp_lNode]; congr 1; exact Fin.ext (by change L + 1 - 1 = L - 1 + 1; omega0)
          rw [hShift]
          exact hSmoothToOne _ (fun m hm => by
            have hv := congrArg Fin.val hm; have := m.isLt
            change 2 * n + 2 * n * (L - 1) + 2 * j.val + 1 = m.val at hv; exact False.elim (by omega0))
      · have hK : k = ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega0)
        by_cases h1 : k = a
        · rw [h1, hToOne_a]; exact ⟨1, hStepL0True iL⟩
        · by_cases h2 : k = b
          · rw [h2, hToOne_b, ← hEqB]; exact ⟨1, hStepL0True iR⟩
          · rw [hToOne_other k h1 h2, hK]
            have hj0 : j.val ≠ g.index.val := fun h =>
              h1 (Fin.ext (nat_eq_two_mul_add_one (congrArg Fin.val hK) h))
            have hj1 : j.val ≠ g.index.val + 1 := fun h =>
              h2 (Fin.ext (nat_eq_two_mul_add_three (congrArg Fin.val hK) h))
            refine ⟨2, ?_⟩
            change f₁.forward (f₁.forward (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)) = _
            have hS1 : f₁.forward (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) =
                lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
              change hybridSmoothFwd p (g :: rest) s
                  (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)) = _
              rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hL0O j hj0 hj1 false]; rfl
            rw [hS1]; exact hStepL0True j
    · rw [hToOne_lNode]
      cases side with
      | false =>
          by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, by have := t.isLt; omega0⟩ := Fin.ext ht0
            rw [hT]
            have hE : hybridEdgeFwd n (L + 1)
                (lNode (⟨0, by have := t.isLt; omega0⟩ : Fin L).succ j false) =
                lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
              rw [hybridEdgeFwd_lNode_false_pos _ (by change 1 ≠ 0; omega0) j]; rfl
            have hF2 : f₂.forward (lNode ⟨0, by have := t.isLt; omega0⟩ j false) =
                pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := by
              change hybridSmoothFwd p rest sTail
                  (hybridEdgeFwd n L (lNode ⟨0, by have := t.isLt; omega0⟩ j false)) = _
              rw [hybridEdgeFwd_lNode_false_zero (by have := t.isLt; omega0) j, hybridSmoothFwd_pNode]
            rw [hF2]; exact hStepNext j _ hE
          · refine ⟨1, ?_⟩
            change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t.succ j false)) =
              toOneVal (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t j false)))
            rw [hybridEdgeFwd_lNode_false_pos t.succ (by change t.val + 1 ≠ 0; omega0) j,
                hybridEdgeFwd_lNode_false_pos t ht0 j]
            have hShift : (lNode ⟨t.succ.val - 1, by have := t.isLt; omega0⟩ j true :
                Fin (2 * n + 2 * n * (L + 1))) =
                shiftUp (lNode ⟨t.val - 1, by have := t.isLt; omega0⟩ j true) := by
              rw [shiftUp_lNode]; congr 1
              exact Fin.ext (by change t.val + 1 - 1 = t.val - 1 + 1; omega0)
            rw [hShift]
            exact hSmoothToOne _ (fun m hm => by
              have hv := congrArg Fin.val hm; have := m.isLt
              change 2 * n + 2 * n * (t.val - 1) + 2 * j.val + 1 = m.val at hv; exact False.elim (by omega0))
      | true =>
          refine ⟨1, ?_⟩
          change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t.succ j true)) =
            toOneVal (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t j true)))
          by_cases ht : t.val + 1 < L
          · rw [hybridEdgeFwd_lNode_true_lt t.succ (by change t.val + 1 + 1 < L + 1; omega0) j,
                hybridEdgeFwd_lNode_true_lt t ht j]
            have hShift : (lNode ⟨t.succ.val + 1, by change t.val + 1 + 1 < L + 1; omega0⟩ j false :
                Fin (2 * n + 2 * n * (L + 1))) =
                shiftUp (lNode ⟨t.val + 1, ht⟩ j false) := by rw [shiftUp_lNode]; rfl
            rw [hShift]
            exact hSmoothToOne _ (fun m hm => by
              have hv := congrArg Fin.val hm; have := m.isLt
              change 2 * n + 2 * n * (t.val + 1) + 2 * j.val + 0 = m.val at hv; exact False.elim (by omega0))
          · rw [hybridEdgeFwd_lNode_true_last t.succ (by change ¬(t.val + 1 + 1 < L + 1); omega0) j,
                hybridEdgeFwd_lNode_true_last t ht j, ← shiftUp_pNode]
            exact hSmoothToOne _ (fun m hm => by
              have hmv : m.val = 2 * j.val := by have := congrArg Fin.val hm; exact this.symm
              exact ⟨fun h => two_mul_ne_add_one j.val g.index.val (hmv.symm.trans (congrArg Fin.val h)),
                     fun h => two_mul_ne_add_three j.val g.index.val (hmv.symm.trans (congrArg Fin.val h))⟩)
  let B : OrbitBridge f₁ f₂ 2 0 :=
    { toTwo := toTwo
      toOne := fun y => Sum.inl (toOneVal y)
      rep₁ := fun k => if k.val = 0 then pNode a else pNode b
      rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      toTwo_rep₁ := fun k => by
        by_cases hk : k.val = 0
        · rw [ite_eq_left hk, hToTwo_a]; congr 1; exact Fin.ext hk.symm
        · have hk1 : k.val = 1 := by have := k.isLt; omega0
          rw [ite_eq_right hk, hToTwo_b]; congr 1; exact Fin.ext hk1.symm
      toOne_rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      step₁ := fun x => by
        rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
        · by_cases h1 : k = a
          · subst h1; rw [hToTwo_a, hCyc0a, hToTwo_l0_false]
            rw [ite_eq_right (by change g.index.val + 1 ≠ g.index.val; omega0), ite_eq_left rfl]
          · by_cases h2 : k = b
            · subst h2; rw [hToTwo_b, hCyc1a, hToTwo_l0_false, ite_eq_left rfl]
            · rw [hToTwo_pOther k h1 h2]
              let j : Fin n := ⟨k.val / 2, div_two_lt k⟩
              by_cases hEven : k.val % 2 = 0
              · have hK : k = ⟨2 * j.val, two_mul_lt j⟩ :=
                  Fin.ext (eq_two_mul_div_two hEven)
                rw [hK]
                by_cases hL0 : L = 0
                · have hE : hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, two_mul_lt j⟩) =
                      lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                    rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j]
                    congr 1; exact Fin.ext (by clear h1 h2; change L + 1 - 1 = 0; omega0)
                  refine ⟨pNode (p.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩),
                      hToTwoNext j _ hE, 1, ?_⟩
                  change hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (pNode ⟨2 * j.val, _⟩)) = _
                  rw [hybridEdgeFwd_pNode_zero hL0, flipBit_even j, hybridSmoothFwd_pNode]
                · have hF1 : f₁.forward (pNode ⟨2 * j.val, two_mul_lt j⟩) =
                      toOneVal (f₂.forward (pNode ⟨2 * j.val, two_mul_lt j⟩)) := by
                    change hybridSmoothFwd p (g :: rest) s
                        (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, two_mul_lt j⟩)) =
                      toOneVal (hybridSmoothFwd p rest sTail
                        (hybridEdgeFwd n L (pNode ⟨2 * j.val, two_mul_lt j⟩)))
                    rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j, hybridEdgeFwd_pNode_even hL0 j]
                    have hShift : (lNode ⟨L + 1 - 1, by clear h1 h2; omega0⟩ j true :
                        Fin (2 * n + 2 * n * (L + 1))) =
                        shiftUp (lNode ⟨L - 1, by clear h1 h2; omega0⟩ j true) := by
                      rw [shiftUp_lNode]; congr 1
                      exact Fin.ext (by clear h1 h2; change L + 1 - 1 = L - 1 + 1; omega0)
                    rw [hShift]
                    exact hSmoothToOne _ (fun m hm => by
                      clear h1 h2
                      have hv := congrArg Fin.val hm; have := m.isLt
                      change 2 * n + 2 * n * (L - 1) + 2 * j.val + 1 = m.val at hv
                      exact False.elim (by omega0))
                  refine ⟨f₂.forward (pNode ⟨2 * j.val, two_mul_lt j⟩), ?_, 1, rfl⟩
                  rw [hF1, hToTwo_toOne]
              · have hK : k = ⟨2 * j.val + 1, two_mul_add_one_lt j⟩ :=
                  Fin.ext (eq_two_mul_div_two_add_one hEven)
                have hj0 : j.val ≠ g.index.val := fun h =>
                  h1 (Fin.ext (nat_eq_two_mul_add_one (congrArg Fin.val hK) h))
                have hj1 : j.val ≠ g.index.val + 1 := fun h =>
                  h2 (Fin.ext (nat_eq_two_mul_add_three (congrArg Fin.val hK) h))
                rw [hK]
                have hF1 : f₁.forward (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) =
                    lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                  change hybridSmoothFwd p (g :: rest) s
                      (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)) = _
                  rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hL0O j hj0 hj1 false]; rfl
                refine ⟨pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩, ?_, 0, rfl⟩
                rw [hF1, hToTwo_l0_true]
        · by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext ht0
            rw [hT]
            cases side with
            | true =>
                rw [hToTwo_l0_true]
                refine ⟨f₂.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩), ?_, 1, rfl⟩
                rw [hStepL0True j, hToTwo_toOne]
            | false =>
                rw [hToTwo_l0_false]
                by_cases h0 : j.val = g.index.val
                · have hJ : j = iL := Fin.ext h0
                  rw [ite_eq_left h0, hJ, hCyc1b, hToTwo_b]
                · rw [ite_eq_right h0]
                  by_cases h1 : j.val = g.index.val + 1
                  · have hJ : j = iR := Fin.ext h1
                    rw [ite_eq_left h1, hJ, hCyc0b, hToTwo_a]
                  · rw [ite_eq_right h1]
                    have hNeA : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ a := fun h =>
                      two_mul_add_one_ne_of_ne h0 (congrArg Fin.val h)
                    have hNeB : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ b := fun h =>
                      two_mul_add_one_ne_add_three_of_ne h1 (congrArg Fin.val h)
                    have ⟨hpa, hpb⟩ := hNotAB _ hNeA hNeB
                    have hF1 : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) =
                        pNode (p.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) := by
                      change hybridSmoothFwd p (g :: rest) s
                          (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
                      rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode]
                    refine ⟨pNode (p.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩), ?_, 0, rfl⟩
                    rw [hF1, hToTwo_pOther _ hpa hpb]
          · let t' : Fin L := ⟨t.val - 1, by have htLt : t.val < L + 1 := t.isLt; omega0⟩
            have hT : t = t'.succ := Fin.ext (by change t.val = t.val - 1 + 1; omega0)
            rw [hT, hToTwo_lSucc]
            cases side with
            | false =>
                by_cases ht'0 : t'.val = 0
                · have hT' : t' = ⟨0, by have := t'.isLt; omega0⟩ := Fin.ext ht'0
                  rw [hT']
                  have hE : hybridEdgeFwd n (L + 1)
                      (lNode (⟨0, by have := t'.isLt; omega0⟩ : Fin L).succ j false) =
                      lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                    rw [hybridEdgeFwd_lNode_false_pos _ (by change 1 ≠ 0; omega0) j]; rfl
                  refine ⟨pNode (p.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩),
                      hToTwoNext j _ hE, 1, ?_⟩
                  change hybridSmoothFwd p rest sTail
                      (hybridEdgeFwd n L (lNode ⟨0, by have := t'.isLt; omega0⟩ j false)) = _
                  rw [hybridEdgeFwd_lNode_false_zero (by have := t'.isLt; omega0) j, hybridSmoothFwd_pNode]
                · have hF1 : f₁.forward (lNode t'.succ j false) = toOneVal (f₂.forward (lNode t' j false)) := by
                    change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t'.succ j false)) =
                      toOneVal (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t' j false)))
                    rw [hybridEdgeFwd_lNode_false_pos t'.succ (by change t'.val + 1 ≠ 0; omega0) j,
                        hybridEdgeFwd_lNode_false_pos t' ht'0 j]
                    have hShift : (lNode ⟨t'.succ.val - 1,
                        by change t'.val + 1 - 1 < L + 1; have := t'.isLt; omega0⟩ j true :
                        Fin (2 * n + 2 * n * (L + 1))) =
                        shiftUp (lNode ⟨t'.val - 1, by have := t'.isLt; omega0⟩ j true) := by
                      rw [shiftUp_lNode]; congr 1
                      exact Fin.ext (by change t'.val + 1 - 1 = t'.val - 1 + 1; omega0)
                    rw [hShift]
                    exact hSmoothToOne _ (fun m hm => by
                      have hv := congrArg Fin.val hm; have := m.isLt
                      change 2 * n + 2 * n * (t'.val - 1) + 2 * j.val + 1 = m.val at hv
                      exact False.elim (by omega0))
                  refine ⟨f₂.forward (lNode t' j false), ?_, 1, rfl⟩
                  rw [hF1, hToTwo_toOne]
            | true =>
                have hF1 : f₁.forward (lNode t'.succ j true) = toOneVal (f₂.forward (lNode t' j true)) := by
                  change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (lNode t'.succ j true)) =
                    toOneVal (hybridSmoothFwd p rest sTail (hybridEdgeFwd n L (lNode t' j true)))
                  by_cases ht' : t'.val + 1 < L
                  · rw [hybridEdgeFwd_lNode_true_lt t'.succ (by change t'.val + 1 + 1 < L + 1; omega0) j,
                        hybridEdgeFwd_lNode_true_lt t' ht' j]
                    have hShift : (lNode ⟨t'.succ.val + 1, by change t'.val + 1 + 1 < L + 1; omega0⟩ j false :
                        Fin (2 * n + 2 * n * (L + 1))) =
                        shiftUp (lNode ⟨t'.val + 1, ht'⟩ j false) := by rw [shiftUp_lNode]; rfl
                    rw [hShift]
                    exact hSmoothToOne _ (fun m hm => by
                      have hv := congrArg Fin.val hm; have := m.isLt
                      change 2 * n + 2 * n * (t'.val + 1) + 2 * j.val + 0 = m.val at hv
                      exact False.elim (by omega0))
                  · rw [hybridEdgeFwd_lNode_true_last t'.succ (by change ¬(t'.val + 1 + 1 < L + 1); omega0) j,
                        hybridEdgeFwd_lNode_true_last t' ht' j, ← shiftUp_pNode]
                    exact hSmoothToOne _ (fun m hm => by
                      have hmv : m.val = 2 * j.val := by have := congrArg Fin.val hm; exact this.symm
                      exact ⟨fun h => two_mul_ne_add_one j.val g.index.val (hmv.symm.trans (congrArg Fin.val h)),
                             fun h => two_mul_ne_add_three j.val g.index.val (hmv.symm.trans (congrArg Fin.val h))⟩)
                refine ⟨f₂.forward (lNode t' j true), ?_, 1, rfl⟩
                rw [hF1, hToTwo_toOne]
      step₂ := fun y => by
        dsimp only; rcases hStepToOne y with ⟨m, hm⟩
        exact ⟨toOneVal (f₂.forward y), rfl, m, hm⟩
      round₁ := fun x => by
        rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
        · by_cases h1 : k = a
          · subst h1; rw [hToTwo_a]; exact ⟨0, rfl⟩
          · by_cases h2 : k = b
            · subst h2; rw [hToTwo_b]; exact ⟨0, rfl⟩
            · rw [hToTwo_pOther k h1 h2]
              exact ⟨toOneVal (pNode k), rfl, 0, (hToOne_other k h1 h2).symm⟩
        · by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext ht0
            rw [hT]
            cases side with
            | true =>
                rw [hToTwo_l0_true]
                by_cases h0 : j.val = g.index.val
                · have hJ : j = iL := Fin.ext h0; rw [hJ]
                  exact ⟨toOneVal (pNode a), rfl, 0, hToOne_a.symm⟩
                · by_cases h1 : j.val = g.index.val + 1
                  · have hJ : j = iR := Fin.ext h1; rw [hJ, hEqB]
                    exact ⟨toOneVal (pNode b), rfl, 0, hToOne_b.symm⟩
                  · have hNeA : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ a := fun h =>
                      two_mul_add_one_ne_of_ne h0 (congrArg Fin.val h)
                    have hNeB : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ b := fun h =>
                      two_mul_add_one_ne_add_three_of_ne h1 (congrArg Fin.val h)
                    have h1Step : f₁.forward (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) =
                        lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                      change hybridSmoothFwd p (g :: rest) s
                          (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)) = _
                      rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hL0O j h0 h1 false]; rfl
                    rcases reach_back_one f₁ h1Step with ⟨m, hm⟩
                    refine ⟨toOneVal (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩), rfl, m, ?_⟩
                    rw [hToOne_other _ hNeA hNeB]; exact hm
            | false =>
                rw [hToTwo_l0_false]
                by_cases h0 : j.val = g.index.val
                · have hJ : j = iL := Fin.ext h0; rw [ite_eq_left h0, hJ]; exact ⟨1, hCyc1b⟩
                · rw [ite_eq_right h0]
                  by_cases h1 : j.val = g.index.val + 1
                  · have hJ : j = iR := Fin.ext h1; rw [ite_eq_left h1, hJ]; exact ⟨1, hCyc0b⟩
                  · rw [ite_eq_right h1]
                    have hNeA : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ a := fun h =>
                      two_mul_add_one_ne_of_ne h0 (congrArg Fin.val h)
                    have hNeB : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ b := fun h =>
                      two_mul_add_one_ne_add_three_of_ne h1 (congrArg Fin.val h)
                    have ⟨hpa, hpb⟩ := hNotAB _ hNeA hNeB
                    refine ⟨toOneVal (pNode (p.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)), rfl, 1, ?_⟩
                    rw [hToOne_other _ hpa hpb]
                    change hybridSmoothFwd p (g :: rest) s
                        (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
                    rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode]
          · let t' : Fin L := ⟨t.val - 1, by have htLt : t.val < L + 1 := t.isLt; omega0⟩
            have hT : t = t'.succ := Fin.ext (by change t.val = t.val - 1 + 1; omega0)
            rw [hT, hToTwo_lSucc]
            exact ⟨toOneVal (lNode t' j side), rfl, 0, (hToOne_lNode t' j side).symm⟩
      round₂ := fun y => by
        dsimp only; rw [hToTwo_toOne]; exact ⟨y, rfl, 0, rfl⟩ }
  have hOrb := orbitCount_of_bridge B
  change orbitCount (hybridStep p (g :: rest) s) + 0 =
    orbitCount (hybridStep p rest sTail) + 2 at hOrb
  have h1 := two_mul_hybridCircles p (g :: rest) s
  have h2 := two_mul_hybridCircles p rest sTail
  change hybridCircles p (g :: rest) s = 1 + hybridCircles p rest sTail
  omega0

/-- Peeling step (Case 2c): unoriented smoothing at head generator `g` when `p.apply a ≠ b`
splices `p` into `p.splice a b` and preserves `hybridCircles`. -/
private theorem hybridCircles_cons_splice {n : Nat} (p : Pairing n)
    (g : Generator n) (rest : Word n) (s : Fin (rest.length + 1) → Bool)
    (hOri : isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ _⟩) = false)
    (hab : (⟨2 * g.index.val + 1, two_mul_add_one_lt_of_lt_pred g.index.isLt⟩ : Fin (2 * n)) ≠
           ⟨2 * g.index.val + 3, two_mul_add_three_lt_of_lt_pred g.index.isLt⟩)
    (hNe : p.apply ⟨2 * g.index.val + 1, two_mul_add_one_lt_of_lt_pred g.index.isLt⟩ ≠
           ⟨2 * g.index.val + 3, two_mul_add_three_lt_of_lt_pred g.index.isLt⟩) :
    hybridCircles p (g :: rest) s =
      hybridCircles (p.splice ⟨2 * g.index.val + 1, two_mul_add_one_lt_of_lt_pred g.index.isLt⟩
        ⟨2 * g.index.val + 3, two_mul_add_three_lt_of_lt_pred g.index.isLt⟩ hab hNe)
        rest (fun i => s i.succ) := by
  let L := rest.length
  let sTail : Fin L → Bool := fun i => s i.succ
  let iL : Fin n := ⟨g.index.val, lt_of_lt_pred_nat g.index.isLt⟩
  let iR : Fin n := ⟨g.index.val + 1, succ_lt_of_lt_pred_nat g.index.isLt⟩
  let a : Fin (2 * n) := ⟨2 * g.index.val + 1, two_mul_add_one_lt_of_lt_pred g.index.isLt⟩
  let b : Fin (2 * n) := ⟨2 * g.index.val + 3, two_mul_add_three_lt_of_lt_pred g.index.isLt⟩
  let xA : Fin (2 * n) := p.apply a
  let yB : Fin (2 * n) := p.apply b
  let p' : Pairing n := p.splice a b hab hNe
  let f₁ := hybridStep p (g :: rest) s
  let f₂ := hybridStep p' rest sTail
  have hxA_ne_a : xA ≠ a := p.apply_ne a
  have hxA_ne_b : xA ≠ b := hNe
  have hyB_ne_a : yB ≠ a := fun h => hNe (by
    have := congrArg p.apply h; rw [p.apply_invol] at this; exact this.symm)
  have hyB_ne_b : yB ≠ b := p.apply_ne b
  have hL0L := layer0_unoriented_left p g rest s hOri
  have hL0R := layer0_unoriented_right p g rest s hOri
  have hL0O := layer0_unoriented_other p g rest s hOri
  have hEqB : (⟨2 * iR.val + 1, two_mul_add_one_lt iR⟩ : Fin (2 * n)) = b :=
    Fin.ext (two_mul_succ_add_one g.index.val)
  have hChainA1 : f₁.forward (pNode a) = lNode ⟨0, Nat.zero_lt_succ L⟩ iR false := by
    change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (pNode a)) = _
    rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) iL, hL0L]
  have hChainA2 : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ iR false) = pNode yB := by
    change hybridSmoothFwd p (g :: rest) s
        (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ iR false)) = _
    rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) iR, hybridSmoothFwd_pNode, hEqB]
  have hChainB1 : f₁.forward (pNode b) = lNode ⟨0, Nat.zero_lt_succ L⟩ iL false := by
    change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) (pNode b)) = _
    rw [← hEqB, hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) iR, hL0R]
  have hChainB2 : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ iL false) = pNode xA := by
    change hybridSmoothFwd p (g :: rest) s
        (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ iL false)) = _
    rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) iL, hybridSmoothFwd_pNode]
  let toOneVal : Fin (2 * n + 2 * n * L) → Fin (2 * n + 2 * n * (L + 1)) :=
    hybridElim
      (fun k =>
        if k.val = a.val then lNode ⟨0, Nat.zero_lt_succ L⟩ iL true
        else if k.val = b.val then lNode ⟨0, Nat.zero_lt_succ L⟩ iR true
        else pNode k)
      (fun t j side => lNode t.succ j side)
  have hToOne_a : toOneVal (pNode a) = lNode ⟨0, Nat.zero_lt_succ L⟩ iL true := by
    unfold toOneVal; rw [hybridElim_pNode, ite_eq_left rfl]
  have hToOne_b : toOneVal (pNode b) = lNode ⟨0, Nat.zero_lt_succ L⟩ iR true := by
    unfold toOneVal
    rw [hybridElim_pNode, ite_eq_right (two_mul_add_three_ne_one g.index.val),
        ite_eq_left rfl]
  have hToOne_other : ∀ k : Fin (2 * n), k ≠ a → k ≠ b → toOneVal (pNode k) = pNode k := fun k h1 h2 => by
    unfold toOneVal
    rw [hybridElim_pNode, ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h))]
  have hToOne_lNode : ∀ (t : Fin L) (j : Fin n) (side : Bool),
      toOneVal (lNode t j side) = lNode t.succ j side := fun t j side =>
    hybridElim_lNode _ _ t j side
  let toTwoVal : Fin (2 * n + 2 * n * (L + 1)) → Fin (2 * n + 2 * n * L) :=
    hybridElim
      (fun k =>
        if k.val = a.val then pNode yB
        else if k.val = b.val then pNode xA
        else pNode k)
      (fun t j side =>
        if ht0 : t.val = 0 then
          if side then pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩
          else if j.val = g.index.val then pNode xA
          else if j.val = g.index.val + 1 then pNode yB
          else pNode (p'.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)
        else lNode ⟨t.val - 1, by have := t.isLt; omega0⟩ j side)
  have hToTwo_a : toTwoVal (pNode a) = pNode yB := by
    unfold toTwoVal; rw [hybridElim_pNode, ite_eq_left rfl]
  have hToTwo_b : toTwoVal (pNode b) = pNode xA := by
    unfold toTwoVal
    rw [hybridElim_pNode, ite_eq_right (two_mul_add_three_ne_one g.index.val),
        ite_eq_left rfl]
  have hToTwo_pOther : ∀ k : Fin (2 * n), k ≠ a → k ≠ b → toTwoVal (pNode k) = pNode k := fun k h1 h2 => by
    unfold toTwoVal
    rw [hybridElim_pNode, ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h))]
  have hToTwo_l0_true : ∀ j : Fin n,
      toTwoVal (lNode ⟨0, Nat.zero_lt_succ L⟩ j true) =
        pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ := fun j => by
    unfold toTwoVal; rw [hybridElim_lNode, dite_eq_left rfl, ite_eq_left rfl]
  have hToTwo_l0_false : ∀ j : Fin n,
      toTwoVal (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) =
        if j.val = g.index.val then pNode xA
        else if j.val = g.index.val + 1 then pNode yB
        else pNode (p'.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := fun j => by
    unfold toTwoVal; rw [hybridElim_lNode, dite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
  have hToTwo_lSucc : ∀ (t : Fin L) (j : Fin n) (side : Bool),
      toTwoVal (lNode t.succ j side) = lNode t j side := fun t j side => by
    unfold toTwoVal; rw [hybridElim_lNode, dite_eq_right (by change t.val + 1 ≠ 0; omega0)]
    rfl
  have hToTwo_toOne : ∀ y : Fin (2 * n + 2 * n * L), toTwoVal (toOneVal y) = y := fun y => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · by_cases h1 : k = a
      · subst h1; rw [hToOne_a, hToTwo_l0_true]
      · by_cases h2 : k = b
        · subst h2; rw [hToOne_b, hToTwo_l0_true, hEqB]
        · rw [hToOne_other k h1 h2, hToTwo_pOther k h1 h2]
    · rw [hToOne_lNode, hToTwo_lSucc]
  have hSpliceReach : ∀ k : Fin (2 * n), k ≠ a → k ≠ b →
      ∃ m, iterateForward f₁ m (pNode (p.apply k)) = toOneVal (pNode (p'.apply k)) := fun k hka hkb => by
    by_cases hkx : k = xA
    · subst hkx
      rw [p.apply_invol a, Pairing.splice_pa p a b hab hNe, hToOne_other yB hyB_ne_a hyB_ne_b]
      refine ⟨2, ?_⟩
      change f₁.forward (f₁.forward (pNode a)) = pNode yB
      rw [hChainA1, hChainA2]
    · by_cases hky : k = yB
      · subst hky
        rw [p.apply_invol b, Pairing.splice_pb p a b hab hNe, hToOne_other xA hxA_ne_a hxA_ne_b]
        refine ⟨2, ?_⟩
        change f₁.forward (f₁.forward (pNode b)) = pNode xA
        rw [hChainB1, hChainB2]
      · have hp'k : p'.apply k = p.apply k := Pairing.splice_other p a b hab hNe hka hkb hkx hky
        have hpka : p.apply k ≠ a := fun h => hkx (by
          have := congrArg p.apply h; rw [p.apply_invol] at this; exact this)
        have hpkb : p.apply k ≠ b := fun h => hky (by
          have := congrArg p.apply h; rw [p.apply_invol] at this; exact this)
        rw [hp'k, hToOne_other (p.apply k) hpka hpkb]; exact ⟨0, rfl⟩
  have hSpliceToTwo : ∀ k : Fin (2 * n), k ≠ a → k ≠ b →
      toTwoVal (pNode (p.apply k)) = pNode (p'.apply k) := fun k hka hkb => by
    by_cases hkx : k = xA
    · subst hkx; rw [p.apply_invol a, Pairing.splice_pa p a b hab hNe, hToTwo_a]
    · by_cases hky : k = yB
      · subst hky; rw [p.apply_invol b, Pairing.splice_pb p a b hab hNe, hToTwo_b]
      · have hp'k : p'.apply k = p.apply k := Pairing.splice_other p a b hab hNe hka hkb hkx hky
        have hpka : p.apply k ≠ a := fun h => hkx (by
          have := congrArg p.apply h; rw [p.apply_invol] at this; exact this)
        have hpkb : p.apply k ≠ b := fun h => hky (by
          have := congrArg p.apply h; rw [p.apply_invol] at this; exact this)
        rw [hp'k, hToTwo_pOther (p.apply k) hpka hpkb]
  have hSmoothSpliceReach : ∀ y : Fin (2 * n + 2 * n * L),
      (∀ k : Fin (2 * n), y = pNode k → k ≠ a ∧ k ≠ b) →
      ∃ m, iterateForward f₁ m (hybridSmoothFwd p (g :: rest) s (shiftUp y)) =
        toOneVal (hybridSmoothFwd p' rest sTail y) := fun y hNot => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · have ⟨hka, hkb⟩ := hNot k rfl
      rw [shiftUp_pNode, hybridSmoothFwd_pNode, hybridSmoothFwd_pNode]
      exact hSpliceReach k hka hkb
    · rw [hybridSmooth_shiftUp_lNode p p' g rest s t j side, hybridSmoothFwd_lNode,
          shiftUp_lNode, hToOne_lNode]
      exact ⟨0, rfl⟩
  have hSmoothSpliceToTwo : ∀ y : Fin (2 * n + 2 * n * L),
      (∀ k : Fin (2 * n), y = pNode k → k ≠ a ∧ k ≠ b) →
      toTwoVal (hybridSmoothFwd p (g :: rest) s (shiftUp y)) =
        hybridSmoothFwd p' rest sTail y := fun y hNot => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · have ⟨hka, hkb⟩ := hNot k rfl
      rw [shiftUp_pNode, hybridSmoothFwd_pNode, hybridSmoothFwd_pNode]
      exact hSpliceToTwo k hka hkb
    · rw [hybridSmooth_shiftUp_lNode p p' g rest s t j side, hybridSmoothFwd_lNode,
          shiftUp_lNode, hToTwo_lSucc]
  have hNotAB_edgeOdd : ∀ (j : Fin n) (k : Fin (2 * n)),
      hybridEdgeFwd n L (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) = pNode k →
      k ≠ a ∧ k ≠ b := fun j k hk => by
    by_cases hL0 : L = 0
    · rw [hybridEdgeFwd_pNode_zero hL0, flipBit_odd j] at hk
      have hkv : k.val = 2 * j.val := by have := congrArg Fin.val hk; exact this.symm
      exact ⟨fun h => two_mul_ne_add_one j.val g.index.val (hkv.symm.trans (congrArg Fin.val h)),
             fun h => two_mul_ne_add_three j.val g.index.val (hkv.symm.trans (congrArg Fin.val h))⟩
    · rw [hybridEdgeFwd_pNode_odd hL0 j] at hk
      have hv := congrArg Fin.val hk; have := k.isLt
      change 2 * n + 2 * n * 0 + 2 * j.val + 0 = k.val at hv; exact False.elim (by omega0)
  have hStepL0True : ∀ j : Fin n,
      ∃ m, iterateForward f₁ (1 + m) (lNode ⟨0, Nat.zero_lt_succ L⟩ j true) =
        toOneVal (f₂.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) := fun j => by
    rcases hSmoothSpliceReach
        (hybridEdgeFwd n L (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩))
        (hNotAB_edgeOdd j) with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [iterateForward_add]
    change iterateForward f₁ m (hybridSmoothFwd p (g :: rest) s
        (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j true))) = _
    rw [hybridEdge_l0_true_eq_shiftUp j]; exact hm
  have hToTwoL0True : ∀ j : Fin n,
      toTwoVal (f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ j true)) =
        f₂.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := fun j => by
    change toTwoVal (hybridSmoothFwd p (g :: rest) s
        (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j true))) = _
    rw [hybridEdge_l0_true_eq_shiftUp j]
    exact hSmoothSpliceToTwo _ (hNotAB_edgeOdd j)
  have hStepNext : ∀ (j : Fin n) (x₁ : Fin (2 * n + 2 * n * (L + 1))),
      hybridEdgeFwd n (L + 1) x₁ = lNode ⟨0, Nat.zero_lt_succ L⟩ j true →
      ∃ m, iterateForward f₁ m x₁ =
        toOneVal (pNode (p'.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) := fun j x₁ hE => by
    by_cases h0 : j.val = g.index.val
    · have hJ : j = iL := Fin.ext h0; rw [hJ] at hE ⊢
      refine ⟨1, ?_⟩
      change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) x₁) = _
      rw [hE, hL0L, Pairing.splice_a p a b hab hNe, hToOne_b]
    · by_cases h1 : j.val = g.index.val + 1
      · have hJ : j = iR := Fin.ext h1; rw [hJ] at hE ⊢
        refine ⟨1, ?_⟩
        change hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) x₁) = _
        rw [hE, hL0R, hEqB, Pairing.splice_b p a b hab hNe, hToOne_a]
      · have hNeA : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ a := fun h =>
          two_mul_add_one_ne_of_ne h0 (congrArg Fin.val h)
        have hNeB : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ b := fun h =>
          two_mul_add_one_ne_add_three_of_ne h1 (congrArg Fin.val h)
        rcases hSpliceReach _ hNeA hNeB with ⟨m, hm⟩
        refine ⟨2 + m, ?_⟩
        rw [iterateForward_add]
        have hS2 : iterateForward f₁ 2 x₁ =
            pNode (p.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) := by
          change f₁.forward (hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) x₁)) = _
          rw [hE, hL0O j h0 h1 true]
          change hybridSmoothFwd p (g :: rest) s
              (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
          rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode]
        rw [hS2]; exact hm
  have hToTwoNext : ∀ (j : Fin n) (x₁ : Fin (2 * n + 2 * n * (L + 1))),
      hybridEdgeFwd n (L + 1) x₁ = lNode ⟨0, Nat.zero_lt_succ L⟩ j true →
      toTwoVal (f₁.forward x₁) =
        pNode (p'.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := fun j x₁ hE => by
    change toTwoVal (hybridSmoothFwd p (g :: rest) s (hybridEdgeFwd n (L + 1) x₁)) = _
    rw [hE]
    by_cases h0 : j.val = g.index.val
    · have hJ : j = iL := Fin.ext h0; rw [hJ, hL0L, hToTwo_l0_true, hEqB, Pairing.splice_a p a b hab hNe]
    · by_cases h1 : j.val = g.index.val + 1
      · have hJ : j = iR := Fin.ext h1; rw [hJ, hL0R, hToTwo_l0_true, hEqB, Pairing.splice_b p a b hab hNe]
      · rw [hL0O j h0 h1 true]
        change toTwoVal (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) = _
        rw [hToTwo_l0_false, ite_eq_right h0, ite_eq_right h1]
  have hStepToOne : ∀ y : Fin (2 * n + 2 * n * L),
      ∃ m, iterateForward f₁ m (toOneVal y) = toOneVal (f₂.forward y) := fun y => by
    rcases hybridNode_cases y with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
    · let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
      by_cases hEven : k.val % 2 = 0
      · have hK : k = ⟨2 * j.val, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2); omega0)
        have hNeA : k ≠ a := fun h =>
          even_ne_two_mul_add_one hEven (congrArg Fin.val h)
        have hNeB : k ≠ b := fun h =>
          even_ne_two_mul_add_three hEven (congrArg Fin.val h)
        rw [hToOne_other k hNeA hNeB, hK]
        clear hNeA hNeB
        by_cases hL0 : L = 0
        · have hE : hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
              lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
            rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j]
            congr 1; exact Fin.ext (by change L + 1 - 1 = 0; omega0)
          have hF2 : f₂.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
              pNode (p'.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := by
            change hybridSmoothFwd p' rest sTail (hybridEdgeFwd n L (pNode ⟨2 * j.val, _⟩)) = _
            rw [hybridEdgeFwd_pNode_zero hL0, flipBit_even j, hybridSmoothFwd_pNode]
          rw [hF2]; exact hStepNext j _ hE
        · have hR := hSmoothSpliceReach (lNode ⟨L - 1, by omega0⟩ j true) (fun m hm => by
            have hv := congrArg Fin.val hm; have := m.isLt
            change 2 * n + 2 * n * (L - 1) + 2 * j.val + 1 = m.val at hv; exact False.elim (by omega0))
          rcases hR with ⟨m, hm⟩
          refine ⟨1 + m, ?_⟩
          rw [iterateForward_add]
          change iterateForward f₁ m (hybridSmoothFwd p (g :: rest) s
              (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩))) =
            toOneVal (hybridSmoothFwd p' rest sTail
              (hybridEdgeFwd n L (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)))
          rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j, hybridEdgeFwd_pNode_even hL0 j]
          have hShift : (lNode ⟨L + 1 - 1, by omega0⟩ j true : Fin (2 * n + 2 * n * (L + 1))) =
              shiftUp (lNode ⟨L - 1, by omega0⟩ j true) := by
            rw [shiftUp_lNode]; congr 1; exact Fin.ext (by change L + 1 - 1 = L - 1 + 1; omega0)
          rw [hShift]; exact hm
      · have hK : k = ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ :=
          Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega0)
        by_cases h1 : k = a
        · rw [h1, hToOne_a]; rcases hStepL0True iL with ⟨m, hm⟩; exact ⟨1 + m, hm⟩
        · by_cases h2 : k = b
          · rw [h2, hToOne_b, ← hEqB]; rcases hStepL0True iR with ⟨m, hm⟩; exact ⟨1 + m, hm⟩
          · rw [hToOne_other k h1 h2, hK]
            have hj0 : j.val ≠ g.index.val := fun h =>
              h1 (Fin.ext (nat_eq_two_mul_add_one (congrArg Fin.val hK) h))
            have hj1 : j.val ≠ g.index.val + 1 := fun h =>
              h2 (Fin.ext (nat_eq_two_mul_add_three (congrArg Fin.val hK) h))
            rcases hStepL0True j with ⟨m, hm⟩
            refine ⟨1 + (1 + m), ?_⟩
            rw [iterateForward_add]
            have hS1 : f₁.forward (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) =
                lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
              change hybridSmoothFwd p (g :: rest) s
                  (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)) = _
              rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hL0O j hj0 hj1 false]; rfl
            change iterateForward f₁ (1 + m) (f₁.forward (pNode ⟨2 * j.val + 1, _⟩)) = _
            rw [hS1]; exact hm
    · rw [hToOne_lNode]
      cases side with
      | false =>
          by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, by have := t.isLt; omega0⟩ := Fin.ext ht0
            rw [hT]
            have hE : hybridEdgeFwd n (L + 1)
                (lNode (⟨0, by have := t.isLt; omega0⟩ : Fin L).succ j false) =
                lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
              rw [hybridEdgeFwd_lNode_false_pos _ (by change 1 ≠ 0; omega0) j]; rfl
            have hF2 : f₂.forward (lNode ⟨0, by have := t.isLt; omega0⟩ j false) =
                pNode (p'.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) := by
              change hybridSmoothFwd p' rest sTail
                  (hybridEdgeFwd n L (lNode ⟨0, by have := t.isLt; omega0⟩ j false)) = _
              rw [hybridEdgeFwd_lNode_false_zero (by have := t.isLt; omega0) j, hybridSmoothFwd_pNode]
            rw [hF2]; exact hStepNext j _ hE
          · have hR := hSmoothSpliceReach (lNode ⟨t.val - 1, by have := t.isLt; omega0⟩ j true) (fun m hm => by
              have hv := congrArg Fin.val hm; have := m.isLt
              change 2 * n + 2 * n * (t.val - 1) + 2 * j.val + 1 = m.val at hv; exact False.elim (by omega0))
            rcases hR with ⟨m, hm⟩
            refine ⟨1 + m, ?_⟩
            rw [iterateForward_add]
            change iterateForward f₁ m (hybridSmoothFwd p (g :: rest) s
                (hybridEdgeFwd n (L + 1) (lNode t.succ j false))) =
              toOneVal (hybridSmoothFwd p' rest sTail (hybridEdgeFwd n L (lNode t j false)))
            rw [hybridEdgeFwd_lNode_false_pos t.succ (by change t.val + 1 ≠ 0; omega0) j,
                hybridEdgeFwd_lNode_false_pos t ht0 j]
            have hShift : (lNode ⟨t.succ.val - 1, by have := t.isLt; omega0⟩ j true :
                Fin (2 * n + 2 * n * (L + 1))) =
                shiftUp (lNode ⟨t.val - 1, by have := t.isLt; omega0⟩ j true) := by
              rw [shiftUp_lNode]; congr 1
              exact Fin.ext (by change t.val + 1 - 1 = t.val - 1 + 1; omega0)
            rw [hShift]; exact hm
      | true =>
          by_cases ht : t.val + 1 < L
          · have hR := hSmoothSpliceReach (lNode ⟨t.val + 1, ht⟩ j false) (fun m hm => by
              have hv := congrArg Fin.val hm; have := m.isLt
              change 2 * n + 2 * n * (t.val + 1) + 2 * j.val + 0 = m.val at hv; exact False.elim (by omega0))
            rcases hR with ⟨m, hm⟩
            refine ⟨1 + m, ?_⟩
            rw [iterateForward_add]
            change iterateForward f₁ m (hybridSmoothFwd p (g :: rest) s
                (hybridEdgeFwd n (L + 1) (lNode t.succ j true))) =
              toOneVal (hybridSmoothFwd p' rest sTail (hybridEdgeFwd n L (lNode t j true)))
            rw [hybridEdgeFwd_lNode_true_lt t.succ (by change t.val + 1 + 1 < L + 1; omega0) j,
                hybridEdgeFwd_lNode_true_lt t ht j]
            have hShift : (lNode ⟨t.succ.val + 1, by change t.val + 1 + 1 < L + 1; omega0⟩ j false :
                Fin (2 * n + 2 * n * (L + 1))) =
                shiftUp (lNode ⟨t.val + 1, ht⟩ j false) := by rw [shiftUp_lNode]; rfl
            rw [hShift]; exact hm
          · have hR := hSmoothSpliceReach (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) (fun m hm => by
              have hmv : m.val = 2 * j.val := by have := congrArg Fin.val hm; exact this.symm
              exact ⟨fun h => two_mul_ne_add_one j.val g.index.val (hmv.symm.trans (congrArg Fin.val h)),
                     fun h => two_mul_ne_add_three j.val g.index.val (hmv.symm.trans (congrArg Fin.val h))⟩)
            rcases hR with ⟨m, hm⟩
            refine ⟨1 + m, ?_⟩
            rw [iterateForward_add]
            change iterateForward f₁ m (hybridSmoothFwd p (g :: rest) s
                (hybridEdgeFwd n (L + 1) (lNode t.succ j true))) =
              toOneVal (hybridSmoothFwd p' rest sTail (hybridEdgeFwd n L (lNode t j true)))
            rw [hybridEdgeFwd_lNode_true_last t.succ (by change ¬(t.val + 1 + 1 < L + 1); omega0) j,
                hybridEdgeFwd_lNode_true_last t ht j, ← shiftUp_pNode]
            exact hm
  let B : OrbitBridge f₁ f₂ 0 0 :=
    { toTwo := fun x => Sum.inl (toTwoVal x)
      toOne := fun y => Sum.inl (toOneVal y)
      rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      toTwo_rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      toOne_rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      step₁ := fun x => by
        dsimp only
        rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
        · by_cases h1 : k = a
          · subst h1; rw [hToTwo_a, hChainA1]
            refine ⟨pNode yB, ?_, 0, rfl⟩
            rw [hToTwo_l0_false, ite_eq_right (succ_ne_self_nat g.index.val), ite_eq_left rfl]
          · by_cases h2 : k = b
            · subst h2; rw [hToTwo_b, hChainB1]
              refine ⟨pNode xA, ?_, 0, rfl⟩
              rw [hToTwo_l0_false, ite_eq_left rfl]
            · rw [hToTwo_pOther k h1 h2]
              let j : Fin n := ⟨k.val / 2, div_two_lt k⟩
              by_cases hEven : k.val % 2 = 0
              · have hK : k = ⟨2 * j.val, two_mul_lt j⟩ :=
                  Fin.ext (eq_two_mul_div_two hEven)
                rw [hK]
                by_cases hL0 : L = 0
                · have hE : hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, two_mul_lt j⟩) =
                      lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                    rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j]
                    congr 1; exact Fin.ext (add_one_sub_one_eq_zero hL0)
                  refine ⟨pNode (p'.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩),
                      congrArg Sum.inl (hToTwoNext j _ hE), 1, ?_⟩
                  change hybridSmoothFwd p' rest sTail (hybridEdgeFwd n L (pNode ⟨2 * j.val, _⟩)) = _
                  rw [hybridEdgeFwd_pNode_zero hL0, flipBit_even j, hybridSmoothFwd_pNode]
                · refine ⟨f₂.forward (pNode ⟨2 * j.val, two_mul_lt j⟩), ?_, 1, rfl⟩
                  congr 1
                  change toTwoVal (hybridSmoothFwd p (g :: rest) s
                      (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val, two_mul_lt j⟩))) =
                    hybridSmoothFwd p' rest sTail
                      (hybridEdgeFwd n L (pNode ⟨2 * j.val, two_mul_lt j⟩))
                  rw [hybridEdgeFwd_pNode_even (Nat.succ_ne_zero L) j, hybridEdgeFwd_pNode_even hL0 j]
                  have hShift :
                      (lNode ⟨L + 1 - 1, add_one_sub_one_lt L⟩ j true :
                      Fin (2 * n + 2 * n * (L + 1))) =
                      shiftUp (lNode ⟨L - 1, sub_one_lt_of_ne_zero hL0⟩ j true) := by
                    rw [shiftUp_lNode]; congr 1
                    exact Fin.ext (add_one_sub_one_eq_sub_one_add_one hL0)
                  rw [hShift]
                  exact hSmoothSpliceToTwo _ (fun m hm => by
                    have hv := congrArg Fin.val hm
                    change 2 * n + 2 * n * (L - 1) + 2 * j.val + 1 = m.val at hv
                    exact False.elim (not_lNode_eq_pNode_nat m.isLt hv))
              · have hK : k = ⟨2 * j.val + 1, two_mul_add_one_lt j⟩ :=
                  Fin.ext (eq_two_mul_div_two_add_one hEven)
                have hj0 : j.val ≠ g.index.val := fun h =>
                  h1 (Fin.ext (nat_eq_two_mul_add_one (congrArg Fin.val hK) h))
                have hj1 : j.val ≠ g.index.val + 1 := fun h =>
                  h2 (Fin.ext (nat_eq_two_mul_add_three (congrArg Fin.val hK) h))
                rw [hK]
                have hF1 : f₁.forward (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) =
                    lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                  change hybridSmoothFwd p (g :: rest) s
                      (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)) = _
                  rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hL0O j hj0 hj1 false]; rfl
                refine ⟨pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩, ?_, 0, rfl⟩
                rw [hF1, hToTwo_l0_true]
        · by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext ht0
            rw [hT]
            cases side with
            | true =>
                rw [hToTwo_l0_true]
                exact ⟨f₂.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩),
                  congrArg Sum.inl (hToTwoL0True j), 1, rfl⟩
            | false =>
                rw [hToTwo_l0_false]
                by_cases h0 : j.val = g.index.val
                · have hJ : j = iL := Fin.ext h0; rw [ite_eq_left h0, hJ, hChainB2]
                  exact ⟨pNode xA, congrArg Sum.inl (hToTwo_pOther xA hxA_ne_a hxA_ne_b), 0, rfl⟩
                · rw [ite_eq_right h0]
                  by_cases h1 : j.val = g.index.val + 1
                  · have hJ : j = iR := Fin.ext h1; rw [ite_eq_left h1, hJ, hChainA2]
                    exact ⟨pNode yB, congrArg Sum.inl (hToTwo_pOther yB hyB_ne_a hyB_ne_b), 0, rfl⟩
                  · rw [ite_eq_right h1]
                    have hNeA : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ a := fun h =>
                      two_mul_add_one_ne_of_ne h0 (congrArg Fin.val h)
                    have hNeB : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ b := fun h =>
                      two_mul_add_one_ne_add_three_of_ne h1 (congrArg Fin.val h)
                    have hF1 : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) =
                        pNode (p.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) := by
                      change hybridSmoothFwd p (g :: rest) s
                          (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
                      rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode]
                    refine ⟨pNode (p'.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩), ?_, 0, rfl⟩
                    rw [hF1, hSpliceToTwo _ hNeA hNeB]
          · let t' : Fin L := ⟨t.val - 1, by have htLt : t.val < L + 1 := t.isLt; omega0⟩
            have hT : t = t'.succ := Fin.ext (by change t.val = t.val - 1 + 1; omega0)
            rw [hT, hToTwo_lSucc]
            cases side with
            | false =>
                by_cases ht'0 : t'.val = 0
                · have hT' : t' = ⟨0, by have := t'.isLt; omega0⟩ := Fin.ext ht'0
                  rw [hT']
                  have hE : hybridEdgeFwd n (L + 1)
                      (lNode (⟨0, by have := t'.isLt; omega0⟩ : Fin L).succ j false) =
                      lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                    rw [hybridEdgeFwd_lNode_false_pos _ (by change 1 ≠ 0; omega0) j]; rfl
                  refine ⟨pNode (p'.apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩),
                      congrArg Sum.inl (hToTwoNext j _ hE), 1, ?_⟩
                  change hybridSmoothFwd p' rest sTail
                      (hybridEdgeFwd n L (lNode ⟨0, by have := t'.isLt; omega0⟩ j false)) = _
                  rw [hybridEdgeFwd_lNode_false_zero (by have := t'.isLt; omega0) j, hybridSmoothFwd_pNode]
                · refine ⟨f₂.forward (lNode t' j false), ?_, 1, rfl⟩
                  congr 1
                  change toTwoVal (hybridSmoothFwd p (g :: rest) s
                      (hybridEdgeFwd n (L + 1) (lNode t'.succ j false))) =
                    hybridSmoothFwd p' rest sTail (hybridEdgeFwd n L (lNode t' j false))
                  rw [hybridEdgeFwd_lNode_false_pos t'.succ (by change t'.val + 1 ≠ 0; omega0) j,
                      hybridEdgeFwd_lNode_false_pos t' ht'0 j]
                  have hShift : (lNode ⟨t'.succ.val - 1,
                      by change t'.val + 1 - 1 < L + 1; have := t'.isLt; omega0⟩ j true :
                      Fin (2 * n + 2 * n * (L + 1))) =
                      shiftUp (lNode ⟨t'.val - 1, by have := t'.isLt; omega0⟩ j true) := by
                    rw [shiftUp_lNode]; congr 1
                    exact Fin.ext (by change t'.val + 1 - 1 = t'.val - 1 + 1; omega0)
                  rw [hShift]
                  exact hSmoothSpliceToTwo _ (fun m hm => by
                    have hv := congrArg Fin.val hm; have := m.isLt
                    change 2 * n + 2 * n * (t'.val - 1) + 2 * j.val + 1 = m.val at hv
                    exact False.elim (by omega0))
            | true =>
                refine ⟨f₂.forward (lNode t' j true), ?_, 1, rfl⟩
                congr 1
                change toTwoVal (hybridSmoothFwd p (g :: rest) s
                    (hybridEdgeFwd n (L + 1) (lNode t'.succ j true))) =
                  hybridSmoothFwd p' rest sTail (hybridEdgeFwd n L (lNode t' j true))
                by_cases ht' : t'.val + 1 < L
                · rw [hybridEdgeFwd_lNode_true_lt t'.succ (by change t'.val + 1 + 1 < L + 1; omega0) j,
                      hybridEdgeFwd_lNode_true_lt t' ht' j]
                  have hShift : (lNode ⟨t'.succ.val + 1, by change t'.val + 1 + 1 < L + 1; omega0⟩ j false :
                      Fin (2 * n + 2 * n * (L + 1))) =
                      shiftUp (lNode ⟨t'.val + 1, ht'⟩ j false) := by rw [shiftUp_lNode]; rfl
                  rw [hShift]
                  exact hSmoothSpliceToTwo _ (fun m hm => by
                    have hv := congrArg Fin.val hm; have := m.isLt
                    change 2 * n + 2 * n * (t'.val + 1) + 2 * j.val + 0 = m.val at hv
                    exact False.elim (by omega0))
                · rw [hybridEdgeFwd_lNode_true_last t'.succ (by change ¬(t'.val + 1 + 1 < L + 1); omega0) j,
                      hybridEdgeFwd_lNode_true_last t' ht' j, ← shiftUp_pNode]
                  exact hSmoothSpliceToTwo _ (fun m hm => by
                    have hmv : m.val = 2 * j.val := by have := congrArg Fin.val hm; exact this.symm
                    exact ⟨fun h => two_mul_ne_add_one j.val g.index.val (hmv.symm.trans (congrArg Fin.val h)),
                           fun h => two_mul_ne_add_three j.val g.index.val (hmv.symm.trans (congrArg Fin.val h))⟩)
      step₂ := fun y => by
        dsimp only; rcases hStepToOne y with ⟨m, hm⟩
        exact ⟨toOneVal (f₂.forward y), rfl, m, hm⟩
      round₁ := fun x => by
        dsimp only
        rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
        · by_cases h1 : k = a
          · subst h1; rw [hToTwo_a, hToOne_other yB hyB_ne_a hyB_ne_b]
            refine ⟨pNode yB, rfl, 2, ?_⟩
            change f₁.forward (f₁.forward (pNode a)) = pNode yB
            rw [hChainA1, hChainA2]
          · by_cases h2 : k = b
            · subst h2; rw [hToTwo_b, hToOne_other xA hxA_ne_a hxA_ne_b]
              refine ⟨pNode xA, rfl, 2, ?_⟩
              change f₁.forward (f₁.forward (pNode b)) = pNode xA
              rw [hChainB1, hChainB2]
            · rw [hToTwo_pOther k h1 h2, hToOne_other k h1 h2]
              exact ⟨pNode k, rfl, 0, rfl⟩
        · by_cases ht0 : t.val = 0
          · have hT : t = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext ht0
            rw [hT]
            cases side with
            | true =>
                rw [hToTwo_l0_true]
                by_cases h0 : j.val = g.index.val
                · have hJ : j = iL := Fin.ext h0; rw [hJ]
                  exact ⟨toOneVal (pNode a), rfl, 0, hToOne_a.symm⟩
                · by_cases h1 : j.val = g.index.val + 1
                  · have hJ : j = iR := Fin.ext h1; rw [hJ, hEqB]
                    exact ⟨toOneVal (pNode b), rfl, 0, hToOne_b.symm⟩
                  · have hNeA : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ a := fun h =>
                      two_mul_add_one_ne_of_ne h0 (congrArg Fin.val h)
                    have hNeB : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ b := fun h =>
                      two_mul_add_one_ne_add_three_of_ne h1 (congrArg Fin.val h)
                    have h1Step : f₁.forward (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) =
                        lNode ⟨0, Nat.zero_lt_succ L⟩ j true := by
                      change hybridSmoothFwd p (g :: rest) s
                          (hybridEdgeFwd n (L + 1) (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)) = _
                      rw [hybridEdgeFwd_pNode_odd (Nat.succ_ne_zero L) j, hL0O j h0 h1 false]; rfl
                    rcases reach_back_one f₁ h1Step with ⟨m, hm⟩
                    refine ⟨toOneVal (pNode ⟨2 * j.val + 1, two_mul_add_one_lt j⟩), rfl, m, ?_⟩
                    rw [hToOne_other _ hNeA hNeB]; exact hm
            | false =>
                rw [hToTwo_l0_false]
                by_cases h0 : j.val = g.index.val
                · have hJ : j = iL := Fin.ext h0
                  rw [ite_eq_left h0, hJ, hToOne_other xA hxA_ne_a hxA_ne_b]
                  exact ⟨pNode xA, rfl, 1, hChainB2⟩
                · rw [ite_eq_right h0]
                  by_cases h1 : j.val = g.index.val + 1
                  · have hJ : j = iR := Fin.ext h1
                    rw [ite_eq_left h1, hJ, hToOne_other yB hyB_ne_a hyB_ne_b]
                    exact ⟨pNode yB, rfl, 1, hChainA2⟩
                  · rw [ite_eq_right h1]
                    have hNeA : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ a := fun h =>
                      two_mul_add_one_ne_of_ne h0 (congrArg Fin.val h)
                    have hNeB : (⟨2 * j.val + 1, two_mul_add_one_lt j⟩ : Fin (2 * n)) ≠ b := fun h =>
                      two_mul_add_one_ne_add_three_of_ne h1 (congrArg Fin.val h)
                    rcases hSpliceReach _ hNeA hNeB with ⟨m, hm⟩
                    refine ⟨toOneVal (pNode (p'.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩)), rfl, 1 + m, ?_⟩
                    rw [iterateForward_add]
                    have hS1 : f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ j false) =
                        pNode (p.apply ⟨2 * j.val + 1, two_mul_add_one_lt j⟩) := by
                      change hybridSmoothFwd p (g :: rest) s
                          (hybridEdgeFwd n (L + 1) (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
                      rw [hybridEdgeFwd_lNode_false_zero (Nat.zero_lt_succ L) j, hybridSmoothFwd_pNode]
                    change iterateForward f₁ m (f₁.forward (lNode ⟨0, Nat.zero_lt_succ L⟩ j false)) = _
                    rw [hS1]; exact hm
          · let t' : Fin L := ⟨t.val - 1, by have htLt : t.val < L + 1 := t.isLt; omega0⟩
            have hT : t = t'.succ := Fin.ext (by change t.val = t.val - 1 + 1; omega0)
            rw [hT, hToTwo_lSucc]
            exact ⟨toOneVal (lNode t' j side), rfl, 0, (hToOne_lNode t' j side).symm⟩
      round₂ := fun y => by
        dsimp only; rw [hToTwo_toOne]; exact ⟨y, rfl, 0, rfl⟩ }
  have hOrb := orbitCount_of_bridge B
  change orbitCount (hybridStep p (g :: rest) s) + 0 =
    orbitCount (hybridStep p' rest sTail) + 0 at hOrb
  have h1 := two_mul_hybridCircles p (g :: rest) s
  have h2 := two_mul_hybridCircles p' rest sTail
  change hybridCircles p (g :: rest) s = hybridCircles p' rest sTail
  omega0

private theorem hybridCircles_eq_tlStateRun {n : Nat} :
    ∀ (w : Word n) (s : Fin w.length → Bool) (p : Pairing n) (loops : Nat),
      loops + hybridCircles p w s =
        (tlStateRun w s (p, loops)).2 + (tlStateRun w s (p, loops)).1.loopCount
  | [], s, p, loops => by
      change loops + hybridCircles p [] s = loops + p.loopCount
      rw [hybridCircles_nil]
  | g :: rest, s, p, loops => by
      change loops + hybridCircles p (g :: rest) s =
        (tlStateRun rest (fun i => s i.succ) (tlStateStep g (s ⟨0, Nat.zero_lt_succ _⟩) (p, loops))).2 +
        (tlStateRun rest (fun i => s i.succ) (tlStateStep g (s ⟨0, Nat.zero_lt_succ _⟩) (p, loops))).1.loopCount
      cases hOri : isOrientedSmoothing g.sign (s ⟨0, Nat.zero_lt_succ _⟩) with
      | true =>
          have hSt : tlStateStep g (s ⟨0, Nat.zero_lt_succ _⟩) (p, loops) = (p, loops) := by
            unfold tlStateStep; rw [hOri, ite_eq_left rfl]
          rw [hSt, hybridCircles_cons_oriented p g rest s hOri]
          exact hybridCircles_eq_tlStateRun rest (fun i => s i.succ) p loops
      | false =>
          let a : Fin (2 * n) := ⟨2 * g.index.val + 1, by have := g.index.isLt; omega0⟩
          let b : Fin (2 * n) := ⟨2 * g.index.val + 3, by have := g.index.isLt; omega0⟩
          have hab : a ≠ b := fun h => by
            have hv := congrArg Fin.val h; change 2 * g.index.val + 1 = 2 * g.index.val + 3 at hv; omega0
          by_cases hClose : p.apply a = b
          · have hCap : Pairing.capOp g.index p = (p, true) := by
              unfold Pairing.capOp Pairing.pairOp; rw [dite_eq_left hClose]
            have hSt : tlStateStep g (s ⟨0, Nat.zero_lt_succ _⟩) (p, loops) = (p, loops + 1) := by
              unfold tlStateStep; rw [hOri, ite_eq_right (by decide : false ≠ true), hCap]; rfl
            rw [hSt, hybridCircles_cons_close p g rest s hOri hClose]
            have hRec := hybridCircles_eq_tlStateRun rest (fun i => s i.succ) p (loops + 1)
            omega0
          · have hCap : Pairing.capOp g.index p = (p.splice a b hab hClose, false) := by
              unfold Pairing.capOp Pairing.pairOp; rw [dite_eq_right hClose]
            have hSt : tlStateStep g (s ⟨0, Nat.zero_lt_succ _⟩) (p, loops) =
                (p.splice a b hab hClose, loops) := by
              unfold tlStateStep; rw [hOri, ite_eq_right (by decide : false ≠ true), hCap]; rfl
            rw [hSt, hybridCircles_cons_splice p g rest s hOri hab hClose]
            exact hybridCircles_eq_tlStateRun rest (fun i => s i.succ) (p.splice a b hab hClose) loops

/-! ### Part 3: `FullGrid` (`2 * n * w.length` nodes) and contraction from `HybridGrid` -/

private def fNode {n L : Nat} (t : Fin L) (j : Fin n) (side : Bool) : Fin (2 * n * L) :=
  ⟨2 * n * t.val + 2 * j.val + boolBit side, by
    have hMul : 2 * n * (t.val + 1) ≤ 2 * n * L := Nat.mul_le_mul_left (2 * n) t.isLt
    have hSucc : 2 * n * (t.val + 1) = 2 * n * t.val + 2 * n := Nat.mul_succ (2 * n) t.val
    have hj := j.isLt
    have hb := boolBit_le side
    omega0⟩

private def fullElim {n L : Nat} {α : Type}
    (onF : Fin L → Fin n → Bool → α)
    (x : Fin (2 * n * L)) : α :=
  have hnPos : 0 < 2 * n := by
    cases n with
    | zero =>
        have hx : x.val < 0 * L := x.isLt
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq hx (Nat.zero_mul L)))
    | succ _ => omega0
  let t : Fin L := ⟨x.val / (2 * n), div_lt_of_lt_mul_left x.isLt⟩
  have hModLt : x.val % (2 * n) < 2 * n := Nat.mod_lt x.val hnPos
  let j : Fin n := ⟨(x.val % (2 * n)) / 2, by omega0⟩
  let side : Bool := if (x.val % (2 * n)) % 2 = 1 then true else false
  onF t j side

private theorem fullElim_fNode {n L : Nat} {α : Type}
    (onF : Fin L → Fin n → Bool → α) (t : Fin L) (j : Fin n) (side : Bool) :
    fullElim onF (fNode t j side) = onF t j side := by
  unfold fullElim; dsimp only
  have hBnd : 2 * j.val + boolBit side < 2 * n := by
    have := j.isLt; have := boolBit_le side; omega0
  have hVal : (fNode t j side).val = 2 * n * t.val + (2 * j.val + boolBit side) := by
    change 2 * n * t.val + 2 * j.val + boolBit side = _; omega0
  have hDiv : (fNode t j side).val / (2 * n) = t.val := by rw [hVal]; exact div_mul_add_eq hBnd
  have hMod : (fNode t j side).val % (2 * n) = 2 * j.val + boolBit side := by
    rw [hVal]; exact mod_mul_add_eq hBnd
  have hT : (⟨(fNode t j side).val / (2 * n), div_lt_of_lt_mul_left (fNode t j side).isLt⟩ : Fin L) = t :=
    Fin.ext hDiv
  have hJ : (⟨((fNode t j side).val % (2 * n)) / 2, by
      have : (fNode t j side).val % (2 * n) < 2 * n := by rw [hMod]; exact hBnd
      omega0⟩ : Fin n) = j := Fin.ext (by
    change ((fNode t j side).val % (2 * n)) / 2 = j.val
    rw [hMod]; exact boolBit_div2 j.val side)
  have hSide : (if ((fNode t j side).val % (2 * n)) % 2 = 1 then true else false) = side := by
    rw [hMod]
    cases side with
    | true => exact ite_eq_left (by change (2 * j.val + 1) % 2 = 1; omega0)
    | false => exact ite_eq_right (by change (2 * j.val + 0) % 2 ≠ 1; omega0)
  rw [hT, hJ, hSide]

private theorem fullNode_cases {n L : Nat} (x : Fin (2 * n * L)) :
    ∃ (t : Fin L) (j : Fin n) (side : Bool), x = fNode t j side := by
  have hnPos : 0 < 2 * n := by
    cases n with
    | zero =>
        have hx : x.val < 0 * L := x.isLt
        exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq hx (Nat.zero_mul L)))
    | succ _ => omega0
  let t : Fin L := ⟨x.val / (2 * n), div_lt_of_lt_mul_left x.isLt⟩
  have hModLt : x.val % (2 * n) < 2 * n := Nat.mod_lt x.val hnPos
  let j : Fin n := ⟨(x.val % (2 * n)) / 2, by omega0⟩
  let side : Bool := if (x.val % (2 * n)) % 2 = 1 then true else false
  refine ⟨t, j, side, Fin.ext ?_⟩
  have hDM := Division.mod_add_div x.val (2 * n)
  change x.val = 2 * n * (x.val / (2 * n)) + 2 * ((x.val % (2 * n)) / 2) + boolBit side
  by_cases hOdd : (x.val % (2 * n)) % 2 = 1
  · have hS : side = true := ite_eq_left hOdd
    rw [hS]; change x.val = 2 * n * (x.val / (2 * n)) + 2 * ((x.val % (2 * n)) / 2) + 1; omega0
  · have hS : side = false := ite_eq_right hOdd
    rw [hS]; change x.val = 2 * n * (x.val / (2 * n)) + 2 * ((x.val % (2 * n)) / 2) + 0; omega0

private def fullSmoothFwd {n : Nat} (w : Word n) (s : Fin w.length → Bool) :
    Fin (2 * n * w.length) → Fin (2 * n * w.length) :=
  fullElim (fun t j side =>
    let r := layerSmooth (w[t.val]'t.isLt) (s t) j side
    fNode t r.1 r.2)

private theorem fullSmoothFwd_fNode {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (t : Fin w.length) (j : Fin n) (side : Bool) :
    fullSmoothFwd w s (fNode t j side) =
      let r := layerSmooth (w[t.val]'t.isLt) (s t) j side
      fNode t r.1 r.2 :=
  fullElim_fNode _ t j side

private theorem fullSmoothFwd_inv {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (x : Fin (2 * n * w.length)) :
    fullSmoothFwd w s (fullSmoothFwd w s x) = x := by
  rcases fullNode_cases x with ⟨t, j, side, rfl⟩
  rw [fullSmoothFwd_fNode, fullSmoothFwd_fNode]
  dsimp only; rw [layerSmooth_invol]

private theorem fullSmoothFwd_fpf {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (x : Fin (2 * n * w.length)) :
    fullSmoothFwd w s x ≠ x := by
  rcases fullNode_cases x with ⟨t, j, side, rfl⟩
  rw [fullSmoothFwd_fNode]
  intro h
  have hv := congrArg Fin.val h
  let r := layerSmooth (w[t.val]'t.isLt) (s t) j side
  change 2 * n * t.val + 2 * r.1.val + boolBit r.2 = 2 * n * t.val + 2 * j.val + boolBit side at hv
  have hJ : r.1 = j := Fin.ext (by
    have hrB := boolBit_le r.2
    have hsB := boolBit_le side
    omega0)
  have hS : r.2 = side := by
    cases hr2 : r.2 <;> cases hside : side
    · rfl
    · rw [hr2, hside] at hv
      change 2 * n * t.val + 2 * r.1.val + 0 = 2 * n * t.val + 2 * j.val + 1 at hv
      exact False.elim (by omega0)
    · rw [hr2, hside] at hv
      change 2 * n * t.val + 2 * r.1.val + 1 = 2 * n * t.val + 2 * j.val + 0 at hv
      exact False.elim (by omega0)
    · rfl
  exact layerSmooth_ne (w[t.val]'t.isLt) (s t) j side (Prod.ext hJ hS)

private def fullSmooth {n : Nat} (w : Word n) (s : Fin w.length → Bool) :
    Bijection (2 * n * w.length) (2 * n * w.length) where
  forward := fullSmoothFwd w s
  backward := fullSmoothFwd w s
  backward_forward := fullSmoothFwd_inv w s
  forward_backward := fullSmoothFwd_inv w s

private def fullEdgeFwd (n L : Nat) : Fin (2 * n * L) → Fin (2 * n * L) :=
  fullElim (fun t j side =>
    have hPosL : 0 < L := by have := t.isLt; omega0
    if side then fNode ⟨(t.val + 1) % L, Nat.mod_lt _ hPosL⟩ j false
    else fNode ⟨(t.val + L - 1) % L, Nat.mod_lt _ hPosL⟩ j true)

private theorem fullEdgeFwd_fNode_true {n L : Nat} (t : Fin L) (j : Fin n) :
    fullEdgeFwd n L (fNode t j true) =
      fNode ⟨(t.val + 1) % L, Nat.mod_lt _ (by have := t.isLt; omega0)⟩ j false := by
  unfold fullEdgeFwd; rw [fullElim_fNode, ite_eq_left rfl]

private theorem fullEdgeFwd_fNode_false {n L : Nat} (t : Fin L) (j : Fin n) :
    fullEdgeFwd n L (fNode t j false) =
      fNode ⟨(t.val + L - 1) % L, Nat.mod_lt _ (by have := t.isLt; omega0)⟩ j true := by
  unfold fullEdgeFwd; rw [fullElim_fNode, ite_eq_right (by decide : false ≠ true)]

private theorem mod_add_one_sub_one {L a : Nat} (ha : a < L) :
    ((a + 1) % L + L - 1) % L = a := by
  by_cases hLt : a + 1 < L
  · rw [Remainder.mod_eq_of_lt hLt]
    have hEq : a + 1 + L - 1 = L * 1 + a := by omega0
    rw [hEq]; exact mod_mul_add_eq ha
  · have hEq : a + 1 = L := by omega0
    rw [hEq, mod_self_eq_zero (by omega0 : 0 < L)]
    have hSub : 0 + L - 1 = a := by omega0
    rw [hSub]; exact Remainder.mod_eq_of_lt ha

private theorem mod_sub_one_add_one {L a : Nat} (ha : a < L) :
    ((a + L - 1) % L + 1) % L = a := by
  by_cases ha0 : a = 0
  · subst ha0
    have hSub : 0 + L - 1 < L := by omega0
    rw [Remainder.mod_eq_of_lt hSub]
    have hEq : 0 + L - 1 + 1 = L * 1 + 0 := by omega0
    rw [hEq]; exact mod_mul_add_eq (by omega0 : 0 < L)
  · have hEq : a + L - 1 = L * 1 + (a - 1) := by omega0
    rw [hEq, mod_mul_add_eq (by omega0 : a - 1 < L)]
    have hSum : a - 1 + 1 = a := by omega0
    rw [hSum]; exact Remainder.mod_eq_of_lt ha

private theorem fullEdgeFwd_inv (n L : Nat) (x : Fin (2 * n * L)) :
    fullEdgeFwd n L (fullEdgeFwd n L x) = x := by
  rcases fullNode_cases x with ⟨t, j, side, rfl⟩
  cases side with
  | true =>
      rw [fullEdgeFwd_fNode_true, fullEdgeFwd_fNode_false]
      congr 1; exact Fin.ext (mod_add_one_sub_one t.isLt)
  | false =>
      rw [fullEdgeFwd_fNode_false, fullEdgeFwd_fNode_true]
      congr 1; exact Fin.ext (mod_sub_one_add_one t.isLt)

private theorem fullEdgeFwd_fpf (n L : Nat) (x : Fin (2 * n * L)) :
    fullEdgeFwd n L x ≠ x := by
  rcases fullNode_cases x with ⟨t, j, side, rfl⟩
  cases side with
  | true =>
      rw [fullEdgeFwd_fNode_true]
      intro h; have hv := congrArg Fin.val h
      change 2 * n * ((t.val + 1) % L) + 2 * j.val + 0 = 2 * n * t.val + 2 * j.val + 1 at hv
      have h0 : (2 * n * ((t.val + 1) % L) + 2 * j.val + 0) % 2 = 0 := by
        have hE : 2 * n * ((t.val + 1) % L) + 2 * j.val + 0 = 2 * (n * ((t.val + 1) % L) + j.val) := by
          rw [Nat.mul_assoc]; omega0
        rw [hE]; omega0
      have h1 : (2 * n * t.val + 2 * j.val + 1) % 2 = 1 := by
        have hE : 2 * n * t.val + 2 * j.val + 1 = 2 * (n * t.val + j.val) + 1 := by
          rw [Nat.mul_assoc]; omega0
        rw [hE]; omega0
      rw [hv] at h0; omega0
  | false =>
      rw [fullEdgeFwd_fNode_false]
      intro h; have hv := congrArg Fin.val h
      change 2 * n * ((t.val + L - 1) % L) + 2 * j.val + 1 = 2 * n * t.val + 2 * j.val + 0 at hv
      have h0 : (2 * n * ((t.val + L - 1) % L) + 2 * j.val + 1) % 2 = 1 := by
        have hE : 2 * n * ((t.val + L - 1) % L) + 2 * j.val + 1 =
            2 * (n * ((t.val + L - 1) % L) + j.val) + 1 := by
          rw [Nat.mul_assoc]; omega0
        rw [hE]; omega0
      have h1 : (2 * n * t.val + 2 * j.val + 0) % 2 = 0 := by
        have hE : 2 * n * t.val + 2 * j.val + 0 = 2 * (n * t.val + j.val) := by
          rw [Nat.mul_assoc]; omega0
        rw [hE]; omega0
      rw [hv] at h0; omega0

private def fullEdge (n L : Nat) : Bijection (2 * n * L) (2 * n * L) where
  forward := fullEdgeFwd n L
  backward := fullEdgeFwd n L
  backward_forward := fullEdgeFwd_inv n L
  forward_backward := fullEdgeFwd_inv n L

private def fullStep {n : Nat} (w : Word n) (s : Fin w.length → Bool) :
    Bijection (2 * n * w.length) (2 * n * w.length) :=
  Bijection.comp (fullSmooth w s) (fullEdge n w.length)

private def fullCircles {n : Nat} (w : Word n) (s : Fin w.length → Bool) : Nat :=
  orbitCount (fullStep w s) / 2

private theorem two_mul_fullCircles {n : Nat} (w : Word n) (s : Fin w.length → Bool) :
    2 * fullCircles w s = orbitCount (fullStep w s) := by
  have hEven := involutions_orbitCount_even (fullSmooth w s) (fullEdge n w.length)
    (fullSmoothFwd_inv w s) (fullEdgeFwd_inv n w.length)
    (fullSmoothFwd_fpf w s) (fullEdgeFwd_fpf n w.length)
  change orbitCount (fullStep w s) % 2 = 0 at hEven
  unfold fullCircles
  have hDM := Division.mod_add_div (orbitCount (fullStep w s)) 2
  omega0

/-- Step 3a: for any nonempty word `w`, contracting `idPairing n` from `HybridGrid (idPairing n) w s`
gives `FullGrid w s` with the exact same circle count. -/
private theorem hybridCircles_id_eq_fullCircles {n : Nat} (w : Word n) (hPos : 0 < w.length)
    (s : Fin w.length → Bool) :
    hybridCircles (Pairing.idPairing n) w s = fullCircles w s := by
  let L := w.length
  have hLNe : L ≠ 0 := by omega0
  let f₁ := hybridStep (Pairing.idPairing n) w s
  let f₂ := fullStep w s
  let liftF : Fin (2 * n * L) → Fin (2 * n + 2 * n * L) :=
    fullElim lNode
  have hLift_fNode : ∀ (t : Fin L) (j : Fin n) (side : Bool),
      liftF (fNode t j side) = lNode t j side := fun t j side =>
    fullElim_fNode lNode t j side
  have hSmoothLift : ∀ y : Fin (2 * n * L),
      hybridSmoothFwd (Pairing.idPairing n) w s (liftF y) = liftF (fullSmoothFwd w s y) := fun y => by
    rcases fullNode_cases y with ⟨t, j, side, rfl⟩
    rw [hLift_fNode, hybridSmoothFwd_lNode, fullSmoothFwd_fNode, hLift_fNode]
  have hIdEven : ∀ j : Fin n,
      (Pairing.idPairing n).apply ⟨2 * j.val, by have := j.isLt; omega0⟩ =
        ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ := fun j => by
    unfold Pairing.idPairing; rw [Pairing.apply_ofFn]; exact flipBit_even j
  have hIdOdd : ∀ j : Fin n,
      (Pairing.idPairing n).apply ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ =
        ⟨2 * j.val, by have := j.isLt; omega0⟩ := fun j => by
    unfold Pairing.idPairing; rw [Pairing.apply_ofFn]; exact flipBit_odd j
  let toTwoVal : Fin (2 * n + 2 * n * L) → Fin (2 * n * L) :=
    hybridElim
      (fun k =>
        let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
        if k.val % 2 = 0 then fullSmoothFwd w s (fNode ⟨L - 1, by omega0⟩ j true)
        else fullSmoothFwd w s (fNode ⟨0, hPos⟩ j false))
      fNode
  have hToTwo_lNode : ∀ (t : Fin L) (j : Fin n) (side : Bool),
      toTwoVal (lNode t j side) = fNode t j side := fun t j side =>
    hybridElim_lNode _ _ t j side
  have hToTwo_lift : ∀ y : Fin (2 * n * L), toTwoVal (liftF y) = y := fun y => by
    rcases fullNode_cases y with ⟨t, j, side, rfl⟩
    rw [hLift_fNode, hToTwo_lNode]
  have hToTwo_even : ∀ j : Fin n,
      toTwoVal (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
        fullSmoothFwd w s (fNode ⟨L - 1, by omega0⟩ j true) := fun j => by
    unfold toTwoVal
    rw [hybridElim_pNode, ite_eq_left (by change (2 * j.val) % 2 = 0; omega0)]
    congr 1; congr 1; exact Fin.ext (by change (2 * j.val) / 2 = j.val; omega0)
  have hToTwo_odd : ∀ j : Fin n,
      toTwoVal (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) =
        fullSmoothFwd w s (fNode ⟨0, hPos⟩ j false) := fun j => by
    unfold toTwoVal
    rw [hybridElim_pNode, ite_eq_right (by change (2 * j.val + 1) % 2 ≠ 0; omega0)]
    congr 1; congr 1; exact Fin.ext (by change (2 * j.val + 1) / 2 = j.val; omega0)
  have hF2_zero_false : ∀ j : Fin n,
      f₂.forward (fNode ⟨0, hPos⟩ j false) = fullSmoothFwd w s (fNode ⟨L - 1, by omega0⟩ j true) := fun j => by
    change fullSmoothFwd w s (fullEdgeFwd n L (fNode ⟨0, hPos⟩ j false)) = _
    rw [fullEdgeFwd_fNode_false]; congr 1; congr 1
    exact Fin.ext (by
      change (0 + L - 1) % L = L - 1
      have hSub : 0 + L - 1 = L - 1 := by omega0
      rw [hSub]; exact Remainder.mod_eq_of_lt (by omega0 : L - 1 < L))
  have hF2_last_true : ∀ j : Fin n,
      f₂.forward (fNode ⟨L - 1, by omega0⟩ j true) = fullSmoothFwd w s (fNode ⟨0, hPos⟩ j false) := fun j => by
    change fullSmoothFwd w s (fullEdgeFwd n L (fNode ⟨L - 1, by omega0⟩ j true)) = _
    rw [fullEdgeFwd_fNode_true]; congr 1; congr 1
    apply Fin.ext; change (L - 1 + 1) % L = 0
    have hEq : L - 1 + 1 = L * 1 + 0 := by omega0
    rw [hEq]; exact mod_mul_add_eq hPos
  let B : OrbitBridge f₁ f₂ 0 0 :=
    { toTwo := fun x => Sum.inl (toTwoVal x)
      toOne := fun y => Sum.inl (liftF y)
      rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      toTwo_rep₁ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      toOne_rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      step₁ := fun x => by
        dsimp only
        rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
        · let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
          by_cases hEven : k.val % 2 = 0
          · have hK : k = ⟨2 * j.val, by have := j.isLt; omega0⟩ :=
              Fin.ext (by change k.val = 2 * (k.val / 2); omega0)
            rw [hK, hToTwo_even]
            have hF1 : f₁.forward (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩) =
                liftF (fullSmoothFwd w s (fNode ⟨L - 1, by omega0⟩ j true)) := by
              change hybridSmoothFwd (Pairing.idPairing n) w s
                  (hybridEdgeFwd n L (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) = _
              rw [hybridEdgeFwd_pNode_even hLNe j, ← hLift_fNode, hSmoothLift]
            refine ⟨fullSmoothFwd w s (fNode ⟨L - 1, by omega0⟩ j true), ?_, 0, rfl⟩
            rw [hF1, hToTwo_lift]
          · have hK : k = ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ :=
              Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega0)
            rw [hK, hToTwo_odd]
            have hF1 : f₁.forward (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩) =
                liftF (fullSmoothFwd w s (fNode ⟨0, hPos⟩ j false)) := by
              change hybridSmoothFwd (Pairing.idPairing n) w s
                  (hybridEdgeFwd n L (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) = _
              rw [hybridEdgeFwd_pNode_odd hLNe j, ← hLift_fNode, hSmoothLift]
            refine ⟨fullSmoothFwd w s (fNode ⟨0, hPos⟩ j false), ?_, 0, rfl⟩
            rw [hF1, hToTwo_lift]
        · rw [hToTwo_lNode]
          cases side with
          | false =>
              by_cases ht0 : t.val = 0
              · have hT : t = ⟨0, hPos⟩ := Fin.ext ht0
                rw [hT]
                have hF1 : f₁.forward (lNode ⟨0, hPos⟩ j false) =
                    pNode ⟨2 * j.val, by have := j.isLt; omega0⟩ := by
                  change hybridSmoothFwd (Pairing.idPairing n) w s
                      (hybridEdgeFwd n L (lNode ⟨0, hPos⟩ j false)) = _
                  rw [hybridEdgeFwd_lNode_false_zero hPos j, hybridSmoothFwd_pNode, hIdOdd]
                refine ⟨f₂.forward (fNode ⟨0, hPos⟩ j false), ?_, 1, rfl⟩
                rw [hF1, hToTwo_even, hF2_zero_false]
              · have hF1 : f₁.forward (lNode t j false) = liftF (f₂.forward (fNode t j false)) := by
                  change hybridSmoothFwd (Pairing.idPairing n) w s (hybridEdgeFwd n L (lNode t j false)) =
                    liftF (fullSmoothFwd w s (fullEdgeFwd n L (fNode t j false)))
                  rw [hybridEdgeFwd_lNode_false_pos t ht0 j, fullEdgeFwd_fNode_false, ← hLift_fNode, hSmoothLift]
                  congr 1; congr 1; congr 1; apply Fin.ext
                  change t.val - 1 = (t.val + L - 1) % L
                  have hEq : t.val + L - 1 = L * 1 + (t.val - 1) := by have := t.isLt; omega0
                  rw [hEq, mod_mul_add_eq (by have := t.isLt; omega0)]
                refine ⟨f₂.forward (fNode t j false), ?_, 1, rfl⟩
                rw [hF1, hToTwo_lift]
          | true =>
              by_cases ht : t.val + 1 < L
              · have hF1 : f₁.forward (lNode t j true) = liftF (f₂.forward (fNode t j true)) := by
                  change hybridSmoothFwd (Pairing.idPairing n) w s (hybridEdgeFwd n L (lNode t j true)) =
                    liftF (fullSmoothFwd w s (fullEdgeFwd n L (fNode t j true)))
                  rw [hybridEdgeFwd_lNode_true_lt t ht j, fullEdgeFwd_fNode_true, ← hLift_fNode, hSmoothLift]
                  congr 1; congr 1; congr 1; apply Fin.ext
                  change t.val + 1 = (t.val + 1) % L
                  exact (Remainder.mod_eq_of_lt ht).symm
                refine ⟨f₂.forward (fNode t j true), ?_, 1, rfl⟩
                rw [hF1, hToTwo_lift]
              · have hT : t = ⟨L - 1, by omega0⟩ := Fin.ext (by change t.val = L - 1; have := t.isLt; omega0)
                rw [hT]
                have hF1 : f₁.forward (lNode ⟨L - 1, by omega0⟩ j true) =
                    pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ := by
                  change hybridSmoothFwd (Pairing.idPairing n) w s
                      (hybridEdgeFwd n L (lNode ⟨L - 1, by omega0⟩ j true)) = _
                  rw [hybridEdgeFwd_lNode_true_last ⟨L - 1, by omega0⟩
                        (by change ¬(L - 1 + 1 < L); omega0) j,
                      hybridSmoothFwd_pNode, hIdEven]
                refine ⟨f₂.forward (fNode ⟨L - 1, by omega0⟩ j true), ?_, 1, rfl⟩
                rw [hF1, hToTwo_odd, hF2_last_true]
      step₂ := fun y => by
        dsimp only
        rcases fullNode_cases y with ⟨t, j, side, rfl⟩
        rw [hLift_fNode]
        cases side with
        | false =>
            by_cases ht0 : t.val = 0
            · have hT : t = ⟨0, hPos⟩ := Fin.ext ht0
              rw [hT]
              refine ⟨liftF (f₂.forward (fNode ⟨0, hPos⟩ j false)), rfl, 2, ?_⟩
              change f₁.forward (f₁.forward (lNode ⟨0, hPos⟩ j false)) = _
              have h1 : f₁.forward (lNode ⟨0, hPos⟩ j false) =
                  pNode ⟨2 * j.val, by have := j.isLt; omega0⟩ := by
                change hybridSmoothFwd (Pairing.idPairing n) w s
                    (hybridEdgeFwd n L (lNode ⟨0, hPos⟩ j false)) = _
                rw [hybridEdgeFwd_lNode_false_zero hPos j, hybridSmoothFwd_pNode, hIdOdd]
              rw [h1, hF2_zero_false]
              change hybridSmoothFwd (Pairing.idPairing n) w s
                  (hybridEdgeFwd n L (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) = _
              rw [hybridEdgeFwd_pNode_even hLNe j, ← hLift_fNode, hSmoothLift]
            · refine ⟨liftF (f₂.forward (fNode t j false)), rfl, 1, ?_⟩
              change hybridSmoothFwd (Pairing.idPairing n) w s (hybridEdgeFwd n L (lNode t j false)) =
                liftF (fullSmoothFwd w s (fullEdgeFwd n L (fNode t j false)))
              rw [hybridEdgeFwd_lNode_false_pos t ht0 j, fullEdgeFwd_fNode_false, ← hLift_fNode, hSmoothLift]
              congr 1; congr 1; congr 1; apply Fin.ext
              change t.val - 1 = (t.val + L - 1) % L
              have hEq : t.val + L - 1 = L * 1 + (t.val - 1) := by have := t.isLt; omega0
              rw [hEq, mod_mul_add_eq (by have := t.isLt; omega0)]
        | true =>
            by_cases ht : t.val + 1 < L
            · refine ⟨liftF (f₂.forward (fNode t j true)), rfl, 1, ?_⟩
              change hybridSmoothFwd (Pairing.idPairing n) w s (hybridEdgeFwd n L (lNode t j true)) =
                liftF (fullSmoothFwd w s (fullEdgeFwd n L (fNode t j true)))
              rw [hybridEdgeFwd_lNode_true_lt t ht j, fullEdgeFwd_fNode_true, ← hLift_fNode, hSmoothLift]
              congr 1; congr 1; congr 1; apply Fin.ext
              change t.val + 1 = (t.val + 1) % L
              exact (Remainder.mod_eq_of_lt ht).symm
            · have hT : t = ⟨L - 1, by omega0⟩ := Fin.ext (by change t.val = L - 1; have := t.isLt; omega0)
              rw [hT]
              refine ⟨liftF (f₂.forward (fNode ⟨L - 1, by omega0⟩ j true)), rfl, 2, ?_⟩
              change f₁.forward (f₁.forward (lNode ⟨L - 1, by omega0⟩ j true)) = _
              have h1 : f₁.forward (lNode ⟨L - 1, by omega0⟩ j true) =
                  pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ := by
                change hybridSmoothFwd (Pairing.idPairing n) w s
                    (hybridEdgeFwd n L (lNode ⟨L - 1, by omega0⟩ j true)) = _
                rw [hybridEdgeFwd_lNode_true_last ⟨L - 1, by omega0⟩
                      (by change ¬(L - 1 + 1 < L); omega0) j,
                    hybridSmoothFwd_pNode, hIdEven]
              rw [h1, hF2_last_true]
              change hybridSmoothFwd (Pairing.idPairing n) w s
                  (hybridEdgeFwd n L (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) = _
              rw [hybridEdgeFwd_pNode_odd hLNe j, ← hLift_fNode, hSmoothLift]
      round₁ := fun x => by
        dsimp only
        rcases hybridNode_cases x with ⟨k, rfl⟩ | ⟨t, j, side, rfl⟩
        · let j : Fin n := ⟨k.val / 2, by have := k.isLt; omega0⟩
          by_cases hEven : k.val % 2 = 0
          · have hK : k = ⟨2 * j.val, by have := j.isLt; omega0⟩ :=
              Fin.ext (by change k.val = 2 * (k.val / 2); omega0)
            rw [hK, hToTwo_even]
            refine ⟨liftF (fullSmoothFwd w s (fNode ⟨L - 1, by omega0⟩ j true)), rfl, 1, ?_⟩
            change hybridSmoothFwd (Pairing.idPairing n) w s
                (hybridEdgeFwd n L (pNode ⟨2 * j.val, by have := j.isLt; omega0⟩)) = _
            rw [hybridEdgeFwd_pNode_even hLNe j, ← hLift_fNode, hSmoothLift]
          · have hK : k = ⟨2 * j.val + 1, by have := j.isLt; omega0⟩ :=
              Fin.ext (by change k.val = 2 * (k.val / 2) + 1; omega0)
            rw [hK, hToTwo_odd]
            refine ⟨liftF (fullSmoothFwd w s (fNode ⟨0, hPos⟩ j false)), rfl, 1, ?_⟩
            change hybridSmoothFwd (Pairing.idPairing n) w s
                (hybridEdgeFwd n L (pNode ⟨2 * j.val + 1, by have := j.isLt; omega0⟩)) = _
            rw [hybridEdgeFwd_pNode_odd hLNe j, ← hLift_fNode, hSmoothLift]
        · rw [hToTwo_lNode, hLift_fNode]; exact ⟨lNode t j side, rfl, 0, rfl⟩
      round₂ := fun y => by
        dsimp only; rw [hToTwo_lift]; exact ⟨y, rfl, 0, rfl⟩ }
  have hOrb := orbitCount_of_bridge B
  change orbitCount (hybridStep (Pairing.idPairing n) w s) + 0 =
    orbitCount (fullStep w s) + 0 at hOrb
  have h1 := two_mul_hybridCircles (Pairing.idPairing n) w s
  have h2 := two_mul_fullCircles w s
  omega0

/-! ### Part 4: Contracting `FullGrid w s` to `stateStep (ofBraidClosure ⟨n, w⟩) s` -/

private theorem fullSmooth_of_entryPortAt_none {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (t : Fin w.length) (j : Fin n) (hNone : entryPortAt w t j = none) (side : Bool) :
    fullSmoothFwd w s (fNode t j side) = fNode t j (!side) := by
  have hNeOver : portEnterStrand w (overPort t) ≠ j := by
    intro hEq; unfold entryPortAt at hNone; rw [ite_eq_left hEq] at hNone; cases hNone
  have hNeUnder : portEnterStrand w (underPort t) ≠ j := by
    intro hEq; unfold entryPortAt at hNone
    rw [ite_eq_right hNeOver, ite_eq_left hEq] at hNone; cases hNone
  rw [portEnterStrand_over] at hNeOver
  rw [portEnterStrand_under] at hNeUnder
  have hj0 : j.val ≠ (w[t.val]'t.isLt).index.val := by
    intro hEq
    have hL : (w[t.val]'t.isLt).left = j := Fin.ext hEq.symm
    cases hSign : (w[t.val]'t.isLt).sign with
    | positive => rw [hSign] at hNeOver; exact hNeOver hL
    | negative => rw [hSign] at hNeUnder; exact hNeUnder hL
  have hj1 : j.val ≠ (w[t.val]'t.isLt).index.val + 1 := by
    intro hEq
    have hR : (w[t.val]'t.isLt).right = j := Fin.ext hEq.symm
    cases hSign : (w[t.val]'t.isLt).sign with
    | positive => rw [hSign] at hNeUnder; exact hNeUnder hR
    | negative => rw [hSign] at hNeOver; exact hNeOver hR
  rw [fullSmoothFwd_fNode]; dsimp only; unfold layerSmooth
  cases isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
  | true => rw [ite_eq_left rfl]
  | false => rw [ite_eq_right (by decide : false ≠ true), ite_eq_right hj0, ite_eq_right hj1]

private def halfToFull {n : Nat} (w : Word n) (h : Fin (4 * w.length)) : Fin (2 * n * w.length) :=
  let p : Fin (2 * w.length) := ⟨h.val / 2, by have := h.isLt; omega0⟩
  if h.val % 2 = 0 then fNode (portCrossing p) (portEnterStrand w p) false
  else fNode (portCrossing p) (portExitStrand w p) true

private theorem halfToFull_in {n : Nat} (w : Word n) (p : Fin (2 * w.length)) :
    halfToFull w (inHalf p) = fNode (portCrossing p) (portEnterStrand w p) false := by
  unfold halfToFull inHalf
  have hMod : (2 * p.val) % 2 = 0 := by omega0
  have hDiv : (⟨(2 * p.val) / 2, by have := p.isLt; omega0⟩ : Fin (2 * w.length)) = p :=
    Fin.ext (by change (2 * p.val) / 2 = p.val; omega0)
  dsimp only; rw [ite_eq_left hMod, hDiv]

private theorem halfToFull_out {n : Nat} (w : Word n) (p : Fin (2 * w.length)) :
    halfToFull w (outHalf p) = fNode (portCrossing p) (portExitStrand w p) true := by
  unfold halfToFull outHalf
  have hMod : (2 * p.val + 1) % 2 ≠ 0 := by omega0
  have hDiv : (⟨(2 * p.val + 1) / 2, by have := p.isLt; omega0⟩ : Fin (2 * w.length)) = p :=
    Fin.ext (by change (2 * p.val + 1) / 2 = p.val; omega0)
  dsimp only; rw [ite_eq_right hMod, hDiv]

private theorem smoothInvFwd_ofBraid_inOver {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (t : Fin w.length) :
    smoothInvFwd (ofBraidClosure ⟨n, w⟩) s (inHalf (overPort t)) =
      if isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) then outHalf (underPort t)
      else inHalf (underPort t) := by
  apply Fin.ext
  have hIn : (inHalf (overPort t) : Fin (4 * (ofBraidClosure ⟨n, w⟩).crossings)) =
      ⟨4 * t.val + 0, by change 4 * t.val + 0 < 4 * w.length; have := t.isLt; omega0⟩ :=
    Fin.ext (by change 2 * (2 * t.val) = 4 * t.val + 0; omega0)
  have h1 := (congrArg (fun z => (smoothInvFwd (ofBraidClosure ⟨n, w⟩) s z).val) hIn).trans
    (smoothInvFwd_eval (ofBraidClosure ⟨n, w⟩) s t 0 (by omega0))
  refine h1.trans ?_
  cases hOri : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
  | true =>
      change 4 * t.val + smoothOffset (isOrientedSmoothing (w[t.val]'t.isLt).sign (s t)) 0 = _
      rw [hOri, ite_eq_left rfl]; change 4 * t.val + 3 = 2 * (2 * t.val + 1) + 1; omega0
  | false =>
      change 4 * t.val + smoothOffset (isOrientedSmoothing (w[t.val]'t.isLt).sign (s t)) 0 = _
      rw [hOri, ite_eq_right (by decide : false ≠ true)]
      change 4 * t.val + 2 = 2 * (2 * t.val + 1); omega0

private theorem smoothInvFwd_ofBraid_outOver {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (t : Fin w.length) :
    smoothInvFwd (ofBraidClosure ⟨n, w⟩) s (outHalf (overPort t)) =
      if isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) then inHalf (underPort t)
      else outHalf (underPort t) := by
  apply Fin.ext
  have hOut : (outHalf (overPort t) : Fin (4 * (ofBraidClosure ⟨n, w⟩).crossings)) =
      ⟨4 * t.val + 1, by change 4 * t.val + 1 < 4 * w.length; have := t.isLt; omega0⟩ :=
    Fin.ext (by change 2 * (2 * t.val) + 1 = 4 * t.val + 1; omega0)
  have h1 := (congrArg (fun z => (smoothInvFwd (ofBraidClosure ⟨n, w⟩) s z).val) hOut).trans
    (smoothInvFwd_eval (ofBraidClosure ⟨n, w⟩) s t 1 (by omega0))
  refine h1.trans ?_
  cases hOri : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
  | true =>
      change 4 * t.val + smoothOffset (isOrientedSmoothing (w[t.val]'t.isLt).sign (s t)) 1 = _
      rw [hOri, ite_eq_left rfl]; change 4 * t.val + 2 = 2 * (2 * t.val + 1); omega0
  | false =>
      change 4 * t.val + smoothOffset (isOrientedSmoothing (w[t.val]'t.isLt).sign (s t)) 1 = _
      rw [hOri, ite_eq_right (by decide : false ≠ true)]
      change 4 * t.val + 3 = 2 * (2 * t.val + 1) + 1; omega0

private theorem smoothInvFwd_ofBraid_inUnder {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (t : Fin w.length) :
    smoothInvFwd (ofBraidClosure ⟨n, w⟩) s (inHalf (underPort t)) =
      if isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) then outHalf (overPort t)
      else inHalf (overPort t) := by
  apply Fin.ext
  have hIn : (inHalf (underPort t) : Fin (4 * (ofBraidClosure ⟨n, w⟩).crossings)) =
      ⟨4 * t.val + 2, by change 4 * t.val + 2 < 4 * w.length; have := t.isLt; omega0⟩ :=
    Fin.ext (by change 2 * (2 * t.val + 1) = 4 * t.val + 2; omega0)
  have h1 := (congrArg (fun z => (smoothInvFwd (ofBraidClosure ⟨n, w⟩) s z).val) hIn).trans
    (smoothInvFwd_eval (ofBraidClosure ⟨n, w⟩) s t 2 (by omega0))
  refine h1.trans ?_
  cases hOri : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
  | true =>
      change 4 * t.val + smoothOffset (isOrientedSmoothing (w[t.val]'t.isLt).sign (s t)) 2 = _
      rw [hOri, ite_eq_left rfl]; change 4 * t.val + 1 = 2 * (2 * t.val) + 1; omega0
  | false =>
      change 4 * t.val + smoothOffset (isOrientedSmoothing (w[t.val]'t.isLt).sign (s t)) 2 = _
      rw [hOri, ite_eq_right (by decide : false ≠ true)]
      change 4 * t.val + 0 = 2 * (2 * t.val); omega0

private theorem smoothInvFwd_ofBraid_outUnder {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (t : Fin w.length) :
    smoothInvFwd (ofBraidClosure ⟨n, w⟩) s (outHalf (underPort t)) =
      if isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) then inHalf (overPort t)
      else outHalf (overPort t) := by
  apply Fin.ext
  have hOut : (outHalf (underPort t) : Fin (4 * (ofBraidClosure ⟨n, w⟩).crossings)) =
      ⟨4 * t.val + 3, by change 4 * t.val + 3 < 4 * w.length; have := t.isLt; omega0⟩ :=
    Fin.ext (by change 2 * (2 * t.val + 1) + 1 = 4 * t.val + 3; omega0)
  have h1 := (congrArg (fun z => (smoothInvFwd (ofBraidClosure ⟨n, w⟩) s z).val) hOut).trans
    (smoothInvFwd_eval (ofBraidClosure ⟨n, w⟩) s t 3 (by omega0))
  refine h1.trans ?_
  cases hOri : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
  | true =>
      change 4 * t.val + smoothOffset (isOrientedSmoothing (w[t.val]'t.isLt).sign (s t)) 3 = _
      rw [hOri, ite_eq_left rfl]; change 4 * t.val + 0 = 2 * (2 * t.val); omega0
  | false =>
      change 4 * t.val + smoothOffset (isOrientedSmoothing (w[t.val]'t.isLt).sign (s t)) 3 = _
      rw [hOri, ite_eq_right (by decide : false ≠ true)]
      change 4 * t.val + 1 = 2 * (2 * t.val) + 1; omega0

private theorem layerSmooth_unoriented_left {n : Nat} (g : Generator n) (b : Bool)
    (hOri : isOrientedSmoothing g.sign b = false) (side : Bool) :
    layerSmooth g b g.left side = (g.right, side) := by
  unfold layerSmooth
  have hL : g.left.val = g.index.val := rfl
  rw [hOri, ite_eq_right (by decide : false ≠ true), ite_eq_left hL]; rfl

private theorem layerSmooth_unoriented_right {n : Nat} (g : Generator n) (b : Bool)
    (hOri : isOrientedSmoothing g.sign b = false) (side : Bool) :
    layerSmooth g b g.right side = (g.left, side) := by
  unfold layerSmooth
  have hNe : g.right.val ≠ g.index.val := by change g.index.val + 1 ≠ g.index.val; omega0
  have hR : g.right.val = g.index.val + 1 := rfl
  rw [hOri, ite_eq_right (by decide : false ≠ true), ite_eq_right hNe, ite_eq_left hR]; rfl

private theorem fullSmooth_halfToFull {n : Nat} (w : Word n) (s : Fin w.length → Bool)
    (h : Fin (4 * w.length)) :
    fullSmoothFwd w s (halfToFull w h) = halfToFull w (smoothInvFwd (ofBraidClosure ⟨n, w⟩) s h) := by
  have hCases : ∃ t : Fin w.length, h = inHalf (overPort t) ∨ h = outHalf (overPort t) ∨
      h = inHalf (underPort t) ∨ h = outHalf (underPort t) := by
    let t : Fin w.length := ⟨h.val / 4, by have := h.isLt; omega0⟩
    have hRem : h.val % 4 = 0 ∨ h.val % 4 = 1 ∨ h.val % 4 = 2 ∨ h.val % 4 = 3 := by omega0
    rcases hRem with h0 | h1 | h2 | h3
    · exact ⟨t, Or.inl (Fin.ext (by change h.val = 2 * (2 * (h.val / 4)); omega0))⟩
    · exact ⟨t, Or.inr (Or.inl (Fin.ext (by change h.val = 2 * (2 * (h.val / 4)) + 1; omega0)))⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inl (Fin.ext (by change h.val = 2 * (2 * (h.val / 4) + 1); omega0))))⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inr (Fin.ext (by change h.val = 2 * (2 * (h.val / 4) + 1) + 1; omega0))))⟩
  rcases hCases with ⟨t, rfl | rfl | rfl | rfl⟩
  · refine Eq.trans ?_ (congrArg (halfToFull w) (smoothInvFwd_ofBraid_inOver w s t)).symm
    rw [halfToFull_in, portCrossing_over, portEnterStrand_over, fullSmoothFwd_fNode]
    dsimp only
    cases hOri : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
    | true =>
        rw [ite_eq_left rfl, halfToFull_out, portCrossing_under, portExitStrand_under]
        unfold layerSmooth; rw [hOri, ite_eq_left rfl]
        cases (w[t.val]'t.isLt).sign <;> rfl
    | false =>
        rw [ite_eq_right (by decide : false ≠ true), halfToFull_in, portCrossing_under, portEnterStrand_under]
        cases hgs : (w[t.val]'t.isLt).sign with
        | positive =>
            have hO : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) = false := hOri
            rw [layerSmooth_unoriented_left _ _ hO false]
        | negative =>
            have hO : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) = false := hOri
            rw [layerSmooth_unoriented_right _ _ hO false]
  · refine Eq.trans ?_ (congrArg (halfToFull w) (smoothInvFwd_ofBraid_outOver w s t)).symm
    rw [halfToFull_out, portCrossing_over, portExitStrand_over, fullSmoothFwd_fNode]
    dsimp only
    cases hOri : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
    | true =>
        rw [ite_eq_left rfl, halfToFull_in, portCrossing_under, portEnterStrand_under]
        unfold layerSmooth; rw [hOri, ite_eq_left rfl]
        cases (w[t.val]'t.isLt).sign <;> rfl
    | false =>
        rw [ite_eq_right (by decide : false ≠ true), halfToFull_out, portCrossing_under, portExitStrand_under]
        cases hgs : (w[t.val]'t.isLt).sign with
        | positive =>
            have hO : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) = false := hOri
            rw [layerSmooth_unoriented_right _ _ hO true]
        | negative =>
            have hO : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) = false := hOri
            rw [layerSmooth_unoriented_left _ _ hO true]
  · refine Eq.trans ?_ (congrArg (halfToFull w) (smoothInvFwd_ofBraid_inUnder w s t)).symm
    rw [halfToFull_in, portCrossing_under, portEnterStrand_under, fullSmoothFwd_fNode]
    dsimp only
    cases hOri : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
    | true =>
        rw [ite_eq_left rfl, halfToFull_out, portCrossing_over, portExitStrand_over]
        unfold layerSmooth; rw [hOri, ite_eq_left rfl]
        cases (w[t.val]'t.isLt).sign <;> rfl
    | false =>
        rw [ite_eq_right (by decide : false ≠ true), halfToFull_in, portCrossing_over, portEnterStrand_over]
        cases hgs : (w[t.val]'t.isLt).sign with
        | positive =>
            have hO : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) = false := hOri
            rw [layerSmooth_unoriented_right _ _ hO false]
        | negative =>
            have hO : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) = false := hOri
            rw [layerSmooth_unoriented_left _ _ hO false]
  · refine Eq.trans ?_ (congrArg (halfToFull w) (smoothInvFwd_ofBraid_outUnder w s t)).symm
    rw [halfToFull_out, portCrossing_under, portExitStrand_under, fullSmoothFwd_fNode]
    dsimp only
    cases hOri : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) with
    | true =>
        rw [ite_eq_left rfl, halfToFull_in, portCrossing_over, portEnterStrand_over]
        unfold layerSmooth; rw [hOri, ite_eq_left rfl]
        cases (w[t.val]'t.isLt).sign <;> rfl
    | false =>
        rw [ite_eq_right (by decide : false ≠ true), halfToFull_out, portCrossing_over, portExitStrand_over]
        cases hgs : (w[t.val]'t.isLt).sign with
        | positive =>
            have hO : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) = false := hOri
            rw [layerSmooth_unoriented_left _ _ hO true]
        | negative =>
            have hO : isOrientedSmoothing (w[t.val]'t.isLt).sign (s t) = false := hOri
            rw [layerSmooth_unoriented_right _ _ hO true]

private theorem mod_add_assoc_step {L t k : Nat} (ht : t < L) :
    ((t + 1) % L + (1 + k)) % L = (t + (1 + (k + 1))) % L := by
  by_cases hLt : t + 1 < L
  · rw [Remainder.mod_eq_of_lt hLt]
    have hEq : t + 1 + (1 + k) = t + (1 + (k + 1)) := by omega0
    rw [hEq]
  · have hEq : t + 1 = L := by omega0
    have hPos : 0 < L := by omega0
    rw [hEq, mod_self_eq_zero hPos]
    have hR : t + (1 + (k + 1)) = L + (1 + k) := by omega0
    rw [hR]
    have hDM := Division.mod_add_div (1 + k) L
    have hEq2 : L + (1 + k) = L * ((1 + k) / L + 1) + (1 + k) % L := by
      rw [Nat.mul_succ]; omega0
    rw [hEq2, mod_mul_add_eq (Nat.mod_lt _ hPos), Nat.zero_add]

private theorem mod_sub_assoc_step {L t k : Nat} (ht : t < L) (hk : k + 1 < L) :
    ((t + L - 1) % L + L - (1 + k) % L) % L = (t + L - (1 + (k + 1)) % L) % L := by
  have hPos : 0 < L := by omega0
  have hK1 : 1 + k < L := by omega0
  rw [Remainder.mod_eq_of_lt hK1]
  by_cases hFull : 1 + (k + 1) = L
  · rw [hFull, mod_self_eq_zero hPos, Nat.sub_zero]
    have hR : (t + L) % L = t := by
      have : t + L = L * 1 + t := by omega0
      rw [this]; exact mod_mul_add_eq ht
    rw [hR]
    by_cases ht0 : t = 0
    · subst ht0
      rw [Remainder.mod_eq_of_lt (by omega0 : 0 + L - 1 < L)]
      have hL : 0 + L - 1 + L - (1 + k) = L * 1 + 0 := by omega0
      rw [hL]; exact mod_mul_add_eq hPos
    · have hEq : t + L - 1 = L * 1 + (t - 1) := by omega0
      rw [hEq, mod_mul_add_eq (by omega0 : t - 1 < L)]
      have hL : t - 1 + L - (1 + k) = t := by omega0
      rw [hL]; exact Remainder.mod_eq_of_lt ht
  · have hK2 : 1 + (k + 1) < L := by omega0
    rw [Remainder.mod_eq_of_lt hK2]
    by_cases ht0 : t = 0
    · subst ht0
      rw [Remainder.mod_eq_of_lt (by omega0 : 0 + L - 1 < L)]
      have hEq : 0 + L - 1 + L - (1 + k) = L * 1 + (0 + L - (1 + (k + 1))) := by omega0
      rw [hEq, mod_mul_add_eq (by omega0 : 0 + L - (1 + (k + 1)) < L),
          Remainder.mod_eq_of_lt (by omega0 : 0 + L - (1 + (k + 1)) < L)]
    · have hEq : t + L - 1 = L * 1 + (t - 1) := by omega0
      rw [hEq, mod_mul_add_eq (by omega0 : t - 1 < L)]
      have hEq2 : t - 1 + L - (1 + k) = t + L - (1 + (k + 1)) := by omega0
      rw [hEq2]

private theorem fullStep_iter_forward {n : Nat} (w : Word n) (hPos : 0 < w.length)
    (s : Fin w.length → Bool) (t : Fin w.length) (j : Fin n) :
    ∀ (m : Nat),
      (∀ r, r < m → entryPortAt w ⟨(t.val + (1 + r)) % w.length, Nat.mod_lt _ hPos⟩ j = none) →
      iterateForward (fullStep w s) m (fNode t j true) =
        fNode ⟨(t.val + m) % w.length, Nat.mod_lt _ hPos⟩ j true
  | 0, _ => by
      change fNode t j true = fNode ⟨(t.val + 0) % w.length, _⟩ j true
      congr 1; exact Fin.ext (by
        change t.val = (t.val + 0) % w.length; rw [Nat.add_zero, Remainder.mod_eq_of_lt t.isLt])
  | m + 1, hNone => by
      rw [iterateForward_succ,
          fullStep_iter_forward w hPos s t j m (fun r hr => hNone r (Nat.lt_succ_of_lt hr))]
      change fullSmoothFwd w s (fullEdgeFwd n w.length
          (fNode ⟨(t.val + m) % w.length, Nat.mod_lt _ hPos⟩ j true)) = _
      rw [fullEdgeFwd_fNode_true]
      have hIdx : ((t.val + m) % w.length + 1) % w.length = (t.val + (m + 1)) % w.length := by
        have hDM := Division.mod_add_div (t.val + m) w.length
        have hModLt := Nat.mod_lt (t.val + m) hPos
        by_cases hLt : (t.val + m) % w.length + 1 < w.length
        · rw [Remainder.mod_eq_of_lt hLt]
          have hEq : t.val + (m + 1) =
              w.length * ((t.val + m) / w.length) + ((t.val + m) % w.length + 1) := by omega0
          rw [hEq, mod_mul_add_eq hLt]
        · have hEq1 : (t.val + m) % w.length + 1 = w.length := by omega0
          have hEq2 : t.val + (m + 1) = w.length * ((t.val + m) / w.length + 1) + 0 := by
            rw [Nat.mul_succ]; omega0
          rw [hEq1, hEq2, mod_mul_add_eq hPos, mod_self_eq_zero hPos]
      have hFin : (⟨((t.val + m) % w.length + 1) % w.length, Nat.mod_lt _ hPos⟩ : Fin w.length) =
          ⟨(t.val + (1 + m)) % w.length, Nat.mod_lt _ hPos⟩ :=
        Fin.ext (by
          change ((t.val + m) % w.length + 1) % w.length = (t.val + (1 + m)) % w.length
          rw [hIdx]; congr 1; omega0)
      rw [hFin, fullSmooth_of_entryPortAt_none w s _ j (hNone m (Nat.lt_succ_self m)) false]
      congr 1; exact Fin.ext (by
        change (t.val + (1 + m)) % w.length = (t.val + (m + 1)) % w.length; congr 1; omega0)

private theorem fullStep_iter_backward {n : Nat} (w : Word n) (hPos : 0 < w.length)
    (s : Fin w.length → Bool) (t : Fin w.length) (j : Fin n) :
    ∀ (m : Nat), m < w.length →
      (∀ r, r < m → exitPortAt w
          ⟨(t.val + w.length - (1 + r) % w.length) % w.length, Nat.mod_lt _ hPos⟩ j = none) →
      iterateForward (fullStep w s) m (fNode t j false) =
        fNode ⟨(t.val + w.length - m % w.length) % w.length, Nat.mod_lt _ hPos⟩ j false
  | 0, _, _ => by
      change fNode t j false = fNode ⟨(t.val + w.length - 0 % w.length) % w.length, _⟩ j false
      congr 1; apply Fin.ext
      change t.val = (t.val + w.length - 0 % w.length) % w.length
      have hZ : 0 % w.length = 0 := Remainder.mod_eq_of_lt hPos
      rw [hZ, Nat.sub_zero]
      have hEq : t.val + w.length = w.length * 1 + t.val := by omega0
      rw [hEq, mod_mul_add_eq t.isLt]
  | m + 1, hm, hNone => by
      rw [iterateForward_succ,
          fullStep_iter_backward w hPos s t j m (by omega0) (fun r hr => hNone r (Nat.lt_succ_of_lt hr))]
      change fullSmoothFwd w s (fullEdgeFwd n w.length
          (fNode ⟨(t.val + w.length - m % w.length) % w.length, Nat.mod_lt _ hPos⟩ j false)) = _
      rw [fullEdgeFwd_fNode_false]
      have hmLt : m < w.length := by omega0
      have hIdx : ((t.val + w.length - m % w.length) % w.length + w.length - 1) % w.length =
          (t.val + w.length - (m + 1) % w.length) % w.length := by
        rw [Remainder.mod_eq_of_lt hmLt, Remainder.mod_eq_of_lt hm]
        by_cases hGe : m ≤ t.val
        · have h1 : t.val + w.length - m = w.length * 1 + (t.val - m) := by omega0
          rw [h1, mod_mul_add_eq (by have := t.isLt; omega0)]
          have h2 : t.val - m + w.length - 1 = t.val + w.length - (m + 1) := by omega0
          rw [h2]
        · have hLt : t.val + w.length - m < w.length := by omega0
          rw [Remainder.mod_eq_of_lt hLt]
          have h2 : t.val + w.length - m + w.length - 1 =
              w.length * 1 + (t.val + w.length - (m + 1)) := by omega0
          rw [h2, mod_mul_add_eq (by omega0 : t.val + w.length - (m + 1) < w.length),
              Remainder.mod_eq_of_lt (by omega0 : t.val + w.length - (m + 1) < w.length)]
      have hFin : (⟨((t.val + w.length - m % w.length) % w.length + w.length - 1) % w.length,
          Nat.mod_lt _ hPos⟩ : Fin w.length) =
          ⟨(t.val + w.length - (1 + m) % w.length) % w.length, Nat.mod_lt _ hPos⟩ :=
        Fin.ext (by
          change ((t.val + w.length - m % w.length) % w.length + w.length - 1) % w.length =
            (t.val + w.length - (1 + m) % w.length) % w.length
          rw [hIdx]; congr 1; congr 1; congr 1; omega0)
      rw [hFin, fullSmooth_of_entryPortAt_none w s _ j
            (entryPortAt_none_of_exitPortAt_none w _ j (hNone m (Nat.lt_succ_self m))) true]
      congr 1; exact Fin.ext (by
        change (t.val + w.length - (1 + m) % w.length) % w.length =
          (t.val + w.length - (m + 1) % w.length) % w.length
        congr 1; congr 1; congr 1; omega0)

private theorem scanForwardAux_some_of_touched {n : Nat} (w : Word n) (hPos : 0 < w.length)
    (t : Fin w.length) (j : Fin n) (hTouched : isUntouchedStrand w j = false) :
    ∃ q, scanForwardAux w hPos t.val j 1 w.length = some q := by
  cases hFE : firstEntryPort w j with
  | none =>
      unfold isUntouchedStrand at hTouched; rw [hFE] at hTouched; cases hTouched
  | some p₀ =>
      have ⟨hHit₀, _, _⟩ := firstEntryPort_some_spec w j p₀ hFE
      let t₀ := portCrossing p₀
      by_cases hLt : t.val < t₀.val
      · refine scanForwardAux_some_of_hit w hPos t.val j 1 w.length (t₀.val - t.val - 1)
          (by have := t₀.isLt; omega0) ?_
        have hIdx : (⟨(t.val + (1 + (t₀.val - t.val - 1))) % w.length,
            Nat.mod_lt _ hPos⟩ : Fin w.length) = t₀ :=
          Fin.ext (by
            change (t.val + (1 + (t₀.val - t.val - 1))) % w.length = t₀.val
            have hEq : t.val + (1 + (t₀.val - t.val - 1)) = t₀.val := by omega0
            rw [hEq, Remainder.mod_eq_of_lt t₀.isLt])
        rw [hIdx, hHit₀]; rfl
      · refine scanForwardAux_some_of_hit w hPos t.val j 1 w.length (w.length + t₀.val - t.val - 1)
          (by have := t.isLt; omega0) ?_
        have hIdx : (⟨(t.val + (1 + (w.length + t₀.val - t.val - 1))) % w.length,
            Nat.mod_lt _ hPos⟩ : Fin w.length) = t₀ :=
          Fin.ext (by
            change (t.val + (1 + (w.length + t₀.val - t.val - 1))) % w.length = t₀.val
            have hEq : t.val + (1 + (w.length + t₀.val - t.val - 1)) = w.length * 1 + t₀.val := by
              have := t.isLt; omega0
            rw [hEq, mod_mul_add_eq t₀.isLt])
        rw [hIdx, hHit₀]; rfl

private theorem scanBackwardAux_some_of_touched {n : Nat} (w : Word n) (hPos : 0 < w.length)
    (t : Fin w.length) (j : Fin n) (hTouched : isUntouchedStrand w j = false) :
    ∃ p, scanBackwardAux w hPos t.val j 1 w.length = some p := by
  cases hFE : firstEntryPort w j with
  | none =>
      unfold isUntouchedStrand at hTouched; rw [hFE] at hTouched; cases hTouched
  | some p₀ =>
      have ⟨hHit₀, _, _⟩ := firstEntryPort_some_spec w j p₀ hFE
      let t₀ := portCrossing p₀
      have hEx₀ : (exitPortAt w t₀ j).isSome = true := by
        rw [← entryPortAt_isSome_iff_exit, hHit₀]; rfl
      by_cases hLt : t₀.val < t.val
      · refine scanBackwardAux_some_of_hit w hPos t.val j 1 w.length (t.val - t₀.val - 1)
          (by have := t.isLt; omega0) ?_
        have hIdx : (⟨(t.val + w.length - (1 + (t.val - t₀.val - 1)) % w.length) % w.length,
            Nat.mod_lt _ hPos⟩ : Fin w.length) = t₀ :=
          Fin.ext (by
            change (t.val + w.length - (1 + (t.val - t₀.val - 1)) % w.length) % w.length = t₀.val
            rw [Remainder.mod_eq_of_lt (by have := t.isLt; omega0 : 1 + (t.val - t₀.val - 1) < w.length)]
            have hEq : t.val + w.length - (1 + (t.val - t₀.val - 1)) = w.length * 1 + t₀.val := by omega0
            rw [hEq, mod_mul_add_eq t₀.isLt])
        rw [hIdx]; exact hEx₀
      · refine scanBackwardAux_some_of_hit w hPos t.val j 1 w.length (t.val + w.length - t₀.val - 1)
          (by have := t₀.isLt; omega0) ?_
        have hIdx : (⟨(t.val + w.length - (1 + (t.val + w.length - t₀.val - 1)) % w.length) % w.length,
            Nat.mod_lt _ hPos⟩ : Fin w.length) = t₀ :=
          Fin.ext (by
            change (t.val + w.length - (1 + (t.val + w.length - t₀.val - 1)) % w.length) % w.length = t₀.val
            by_cases hEqT : t.val = t₀.val
            · have hFull : 1 + (t.val + w.length - t₀.val - 1) = w.length * 1 + 0 := by omega0
              rw [hFull, mod_mul_add_eq hPos, Nat.sub_zero]
              have hEq2 : t.val + w.length = w.length * 1 + t₀.val := by omega0
              rw [hEq2, mod_mul_add_eq t₀.isLt]
            · rw [Remainder.mod_eq_of_lt (by omega0 : 1 + (t.val + w.length - t₀.val - 1) < w.length)]
              have hEq2 : t.val + w.length - (1 + (t.val + w.length - t₀.val - 1)) = t₀.val := by omega0
              rw [hEq2, Remainder.mod_eq_of_lt t₀.isLt])
        rw [hIdx]; exact hEx₀

private def pickUntouchedStrand (c : Closure) (r : Fin (untouchedStrandCount c)) : Fin c.strands :=
  let rec go : (k : Nat) → k ≤ c.strands →
      (∃ s : Fin c.strands, s.val < k ∧ isUntouchedStrand c.word s = true ∧
        untouchedStrandCount.go c s.val = r.val) → Fin c.strands
    | 0, _, h => False.elim (by rcases h with ⟨s, hs, _, _⟩; exact Nat.not_lt_zero s.val hs)
    | k + 1, hk, h =>
        let sK : Fin c.strands := ⟨k, hk⟩
        if hMatch : isUntouchedStrand c.word sK = true ∧ untouchedStrandCount.go c k = r.val then sK
        else go k (Nat.le_of_succ_le hk) (by
          rcases h with ⟨s, hs, hU, hR⟩
          by_cases hEq : s.val = k
          · have hSK : s = sK := Fin.ext hEq
            subst hSK; exact False.elim (hMatch ⟨hU, hR⟩)
          · exact ⟨s, by omega0, hU, hR⟩)
  go c.strands (Nat.le_refl _) (by
    rcases untouchedCount_surj c c.strands (Nat.le_refl _) r.val r.isLt with ⟨s, hU, hR⟩
    exact ⟨s, s.isLt, hU, hR⟩)

private theorem pickUntouchedStrand_spec (c : Closure) (r : Fin (untouchedStrandCount c)) :
    isUntouchedStrand c.word (pickUntouchedStrand c r) = true ∧
    untouchedStrandCount.go c (pickUntouchedStrand c r).val = r.val := by
  unfold pickUntouchedStrand
  suffices ∀ (k : Nat) (hk : k ≤ c.strands)
      (h : ∃ s : Fin c.strands, s.val < k ∧ isUntouchedStrand c.word s = true ∧
        untouchedStrandCount.go c s.val = r.val),
      isUntouchedStrand c.word (pickUntouchedStrand.go c r k hk h) = true ∧
      untouchedStrandCount.go c (pickUntouchedStrand.go c r k hk h).val = r.val from this _ _ _
  intro k
  induction k with
  | zero => intro _ h; rcases h with ⟨s, hs, _, _⟩; exact False.elim (Nat.not_lt_zero s.val hs)
  | succ k ih =>
      intro hk h
      let sK : Fin c.strands := ⟨k, hk⟩
      change isUntouchedStrand c.word
          (if hMatch : isUntouchedStrand c.word sK = true ∧ untouchedStrandCount.go c k = r.val
            then sK else pickUntouchedStrand.go c r k (Nat.le_of_succ_le hk) _) = true ∧
        untouchedStrandCount.go c
          (if hMatch : isUntouchedStrand c.word sK = true ∧ untouchedStrandCount.go c k = r.val
            then sK else pickUntouchedStrand.go c r k (Nat.le_of_succ_le hk) _).val = r.val
      by_cases hMatch : isUntouchedStrand c.word sK = true ∧ untouchedStrandCount.go c k = r.val
      · rw [dite_eq_left hMatch]; exact hMatch
      · rw [dite_eq_right hMatch]; exact ih _ _

/-- Step 3b: for any nonempty word `w`,
`fullCircles w s = untouchedStrandCount ⟨n, w⟩ + stateCircles (ofBraidClosure ⟨n, w⟩) s`. -/
private theorem fullCircles_eq_totalCircles {n : Nat} (w : Word n) (hPos : 0 < w.length)
    (s : Fin w.length → Bool) :
    fullCircles w s = untouchedStrandCount ⟨n, w⟩ + stateCircles (ofBraidClosure ⟨n, w⟩) s := by
  let c : Closure := ⟨n, w⟩
  let D := ofBraidClosure c
  let L := w.length
  let u := untouchedStrandCount c
  let f₁ := fullStep w s
  let f₂ := stateStep D s
  have hForwardReach : ∀ (t : Fin L) (j : Fin n) (q : Fin (2 * L)),
      scanForwardAux w hPos t.val j 1 L = some q →
      ∃ m, iterateForward f₁ (m + 1) (fNode t j true) =
        halfToFull w (smoothInvFwd D s (inHalf q)) := by
    intro t j q hScan
    rcases scanForwardAux_spec w hPos t.val j 1 L q hScan with ⟨k, hk, hHit, hNone⟩
    refine ⟨k, ?_⟩
    rw [iterateForward_succ, fullStep_iter_forward w hPos s t j k hNone]
    change fullSmoothFwd w s (fullEdgeFwd n L
        (fNode ⟨(t.val + k) % L, Nat.mod_lt _ hPos⟩ j true)) = _
    rw [fullEdgeFwd_fNode_true]
    have hIdx : ((t.val + k) % L + 1) % L = (t.val + (1 + k)) % L := by
      have hDM := Division.mod_add_div (t.val + k) L
      have hModLt : (t.val + k) % L < L := Nat.mod_lt (t.val + k) hPos
      by_cases hLt : (t.val + k) % L + 1 < L
      · rw [Remainder.mod_eq_of_lt hLt]
        have hEq : t.val + (1 + k) = L * ((t.val + k) / L) + ((t.val + k) % L + 1) := by omega0
        rw [hEq, mod_mul_add_eq hLt]
      · have hEq1 : (t.val + k) % L + 1 = L := by omega0
        have hEq2 : t.val + (1 + k) = L * ((t.val + k) / L + 1) + 0 := by rw [Nat.mul_succ]; omega0
        rw [hEq1, hEq2, mod_mul_add_eq hPos, mod_self_eq_zero hPos]
    have ⟨hqCross, hqEnter⟩ := entryPortAt_some_spec w _ j q hHit
    have hNode : fNode ⟨((t.val + k) % L + 1) % L, Nat.mod_lt _ hPos⟩ j false =
        halfToFull w (inHalf q) := by
      rw [halfToFull_in, hqCross, hqEnter]; congr 1; exact Fin.ext hIdx
    rw [hNode]; exact fullSmooth_halfToFull w s (inHalf q)
  have hBackwardReach : ∀ (t : Fin L) (j : Fin n) (p : Fin (2 * L)),
      scanBackwardAux w hPos t.val j 1 L = some p →
      ∃ m, iterateForward f₁ (m + 1) (fNode t j false) =
        halfToFull w (smoothInvFwd D s (outHalf p)) := by
    intro t j p hScan
    rcases scanBackwardAux_spec w hPos t.val j 1 L p hScan with ⟨k, hk, hHit, hNone⟩
    refine ⟨k, ?_⟩
    rw [iterateForward_succ, fullStep_iter_backward w hPos s t j k hk hNone]
    change fullSmoothFwd w s (fullEdgeFwd n L
        (fNode ⟨(t.val + L - k % L) % L, Nat.mod_lt _ hPos⟩ j false)) = _
    rw [fullEdgeFwd_fNode_false]
    have hIdx : ((t.val + L - k % L) % L + L - 1) % L = (t.val + L - (1 + k) % L) % L := by
      rw [Remainder.mod_eq_of_lt hk]
      by_cases hFull : 1 + k = L
      · rw [hFull, mod_self_eq_zero hPos, Nat.sub_zero]
        have hR : (t.val + L) % L = t.val := by
          have : t.val + L = L * 1 + t.val := by omega0
          rw [this]; exact mod_mul_add_eq t.isLt
        rw [hR]
        by_cases hGe : k ≤ t.val
        · have h1 : t.val + L - k = L * 1 + (t.val - k) := by omega0
          rw [h1, mod_mul_add_eq (by have := t.isLt; omega0)]
          have h2 : t.val - k + L - 1 = t.val := by omega0
          rw [h2, Remainder.mod_eq_of_lt t.isLt]
        · have hLt : t.val + L - k < L := by omega0
          rw [Remainder.mod_eq_of_lt hLt]
          have h2 : t.val + L - k + L - 1 = L * 1 + t.val := by omega0
          rw [h2, mod_mul_add_eq t.isLt]
      · have hK1 : 1 + k < L := by omega0
        rw [Remainder.mod_eq_of_lt hK1]
        by_cases hGe : k ≤ t.val
        · have h1 : t.val + L - k = L * 1 + (t.val - k) := by omega0
          rw [h1, mod_mul_add_eq (by have := t.isLt; omega0)]
          have h2 : t.val - k + L - 1 = t.val + L - (1 + k) := by omega0
          rw [h2]
        · have hLt : t.val + L - k < L := by omega0
          rw [Remainder.mod_eq_of_lt hLt]
          have h2 : t.val + L - k + L - 1 = L * 1 + (t.val + L - (1 + k)) := by omega0
          rw [h2, mod_mul_add_eq (by omega0 : t.val + L - (1 + k) < L),
              Remainder.mod_eq_of_lt (by omega0 : t.val + L - (1 + k) < L)]
    have ⟨hpCross, hpExit⟩ := exitPortAt_some_spec w _ j p hHit
    have hNode : fNode ⟨((t.val + L - k % L) % L + L - 1) % L, Nat.mod_lt _ hPos⟩ j true =
        halfToFull w (outHalf p) := by
      rw [halfToFull_out, hpCross, hpExit]; congr 1; exact Fin.ext hIdx
    rw [hNode]; exact fullSmooth_halfToFull w s (outHalf p)
  let toTwo : Fin (2 * n * L) → Sum (Fin (4 * L)) (Fin (2 * u)) :=
    fullElim (fun t j side =>
      if hU : isUntouchedStrand w j = true then
        let r := untouchedStrandCount.go c j.val
        have hr : r < u := untouchedCount_lt_of_untouched c j hU
        Sum.inr ⟨2 * r + boolBit side, by have := boolBit_le side; omega0⟩
      else if side then
        match exitPortAt w t j with
        | some p => Sum.inl (outHalf p)
        | none =>
            match hScan : scanForwardAux w hPos t.val j 1 L with
            | some q => Sum.inl (smoothInvFwd D s (inHalf q))
            | none =>
                False.elim (by
                  have hF : isUntouchedStrand w j = false := by
                    cases hB : isUntouchedStrand w j with
                    | true => exact False.elim (hU hB)
                    | false => rfl
                  rcases scanForwardAux_some_of_touched w hPos t j hF with ⟨q, hq⟩
                  rw [hScan] at hq; cases hq)
      else
        match entryPortAt w t j with
        | some q => Sum.inl (inHalf q)
        | none =>
            match hScan : scanBackwardAux w hPos t.val j 1 L with
            | some p => Sum.inl (smoothInvFwd D s (outHalf p))
            | none =>
                False.elim (by
                  have hF : isUntouchedStrand w j = false := by
                    cases hB : isUntouchedStrand w j with
                    | true => exact False.elim (hU hB)
                    | false => rfl
                  rcases scanBackwardAux_some_of_touched w hPos t j hF with ⟨p, hp⟩
                  rw [hScan] at hp; cases hp))
  have hToTwo_untouched : ∀ (t : Fin L) (j : Fin n) (side : Bool) (hU : isUntouchedStrand w j = true),
      toTwo (fNode t j side) =
        Sum.inr ⟨2 * untouchedStrandCount.go c j.val + boolBit side,
          by have := untouchedCount_lt_of_untouched c j hU; have := boolBit_le side; omega0⟩ := by
    intro t j side hU; unfold toTwo; rw [fullElim_fNode, dite_eq_left hU]
  have hToTwo_true_some : ∀ (t : Fin L) (j : Fin n) (p : Fin (2 * L)),
      exitPortAt w t j = some p → toTwo (fNode t j true) = Sum.inl (outHalf p) := by
    intro t j p hEx
    have hNotU : ¬ (isUntouchedStrand w j = true) := by
      intro hU; unfold isUntouchedStrand at hU
      cases hFE : firstEntryPort w j with
      | none =>
          have hExN := exitPortAt_none_of_entryPortAt_none w t j (firstEntryPort_none_spec w j hFE t)
          rw [hEx] at hExN; cases hExN
      | some _ => rw [hFE] at hU; cases hU
    unfold toTwo; rw [fullElim_fNode, dite_eq_right hNotU, ite_eq_left rfl, hEx]
  have hToTwo_true_none : ∀ (t : Fin L) (j : Fin n) (q : Fin (2 * L)),
      isUntouchedStrand w j = false → exitPortAt w t j = none →
      scanForwardAux w hPos t.val j 1 L = some q →
      toTwo (fNode t j true) = Sum.inl (smoothInvFwd D s (inHalf q)) := by
    intro t j q hF hEx hScan
    have hNotU : ¬ (isUntouchedStrand w j = true) := by rw [hF]; decide
    unfold toTwo; rw [fullElim_fNode, dite_eq_right hNotU, ite_eq_left rfl, hEx]
    dsimp only
    split
    · rename_i q' hq'
      have hEq : some q' = some q := hq'.symm.trans hScan
      exact congrArg (fun z => Sum.inl (smoothInvFwd D s (inHalf z))) (Option.some.inj hEq)
    · rename_i hN
      have hContra : none = some q := hN.symm.trans hScan
      cases hContra
  have hToTwo_false_some : ∀ (t : Fin L) (j : Fin n) (q : Fin (2 * L)),
      entryPortAt w t j = some q → toTwo (fNode t j false) = Sum.inl (inHalf q) := by
    intro t j q hEn
    have hNotU : ¬ (isUntouchedStrand w j = true) := by
      intro hU; unfold isUntouchedStrand at hU
      cases hFE : firstEntryPort w j with
      | none =>
          have hEnN := firstEntryPort_none_spec w j hFE t
          rw [hEn] at hEnN; cases hEnN
      | some _ => rw [hFE] at hU; cases hU
    unfold toTwo
    rw [fullElim_fNode, dite_eq_right hNotU, ite_eq_right (by decide : false ≠ true), hEn]
  have hToTwo_false_none : ∀ (t : Fin L) (j : Fin n) (p : Fin (2 * L)),
      isUntouchedStrand w j = false → entryPortAt w t j = none →
      scanBackwardAux w hPos t.val j 1 L = some p →
      toTwo (fNode t j false) = Sum.inl (smoothInvFwd D s (outHalf p)) := by
    intro t j p hF hEn hScan
    have hNotU : ¬ (isUntouchedStrand w j = true) := by rw [hF]; decide
    unfold toTwo
    rw [fullElim_fNode, dite_eq_right hNotU, ite_eq_right (by decide : false ≠ true), hEn]
    dsimp only
    split
    · rename_i p' hp'
      have hEq : some p' = some p := hp'.symm.trans hScan
      exact congrArg (fun z => Sum.inl (smoothInvFwd D s (outHalf z))) (Option.some.inj hEq)
    · rename_i hN
      have hContra : none = some p := hN.symm.trans hScan
      cases hContra
  have hToTwo_halfToFull : ∀ h : Fin (4 * D.crossings), toTwo (halfToFull w h) = Sum.inl h := by
    intro h
    let p : Fin (2 * L) := ⟨h.val / 2, by have hLt : h.val < 4 * L := h.isLt; omega0⟩
    by_cases hEven : h.val % 2 = 0
    · have hEq : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
      rw [hEq, halfToFull_in, hToTwo_false_some _ _ p (entryPortAt_self w p)]; rfl
    · have hEq : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
      rw [hEq, halfToFull_out, hToTwo_true_some _ _ p (exitPortAt_self w p)]; rfl
  have hForwardStep : ∀ (t : Fin L) (j : Fin n) (q : Fin (2 * L)),
      isUntouchedStrand w j = false →
      scanForwardAux w hPos t.val j 1 L = some q →
      toTwo (f₁.forward (fNode t j true)) = Sum.inl (smoothInvFwd D s (inHalf q)) := by
    intro t j q hF hScan
    rcases scanForwardAux_spec w hPos t.val j 1 L q hScan with ⟨k, hk, hHit, hNone⟩
    let t₁ : Fin L := ⟨(t.val + 1) % L, Nat.mod_lt _ hPos⟩
    change toTwo (fullSmoothFwd w s (fullEdgeFwd n L (fNode t j true))) = _
    rw [fullEdgeFwd_fNode_true]
    cases k with
    | zero =>
        have hHit1 : entryPortAt w t₁ j = some q := by
          have hIdx : (⟨(t.val + (1 + 0)) % L, Nat.mod_lt _ hPos⟩ : Fin L) = t₁ :=
            Fin.ext (by change (t.val + (1 + 0)) % L = (t.val + 1) % L; congr 1)
          rw [hIdx] at hHit; exact hHit
        have ⟨hqC, hqE⟩ := entryPortAt_some_spec w t₁ j q hHit1
        have hNode : fNode t₁ j false = halfToFull w (inHalf q) := by
          rw [halfToFull_in, hqC, hqE]
        rw [hNode, fullSmooth_halfToFull, hToTwo_halfToFull]; rfl
    | succ k' =>
        have hNone1 : entryPortAt w t₁ j = none := by
          have h0 := hNone 0 (Nat.zero_lt_succ k')
          have hIdx : (⟨(t.val + (1 + 0)) % L, Nat.mod_lt _ hPos⟩ : Fin L) = t₁ :=
            Fin.ext (by change (t.val + (1 + 0)) % L = (t.val + 1) % L; congr 1)
          rw [hIdx] at h0; exact h0
        rw [fullSmooth_of_entryPortAt_none w s t₁ j hNone1 false]
        have hEx1 : exitPortAt w t₁ j = none := exitPortAt_none_of_entryPortAt_none w t₁ j hNone1
        have hScan1 : scanForwardAux w hPos t₁.val j 1 L = some q := by
          refine scanForwardAux_eq_at w hPos t₁.val j 1 L k' q (by omega0) ?_ ?_
          · have hIdx : (⟨(t₁.val + (1 + k')) % L, Nat.mod_lt _ hPos⟩ : Fin L) =
                ⟨(t.val + (1 + (k' + 1))) % L, Nat.mod_lt _ hPos⟩ :=
              Fin.ext (mod_add_assoc_step t.isLt)
            rw [hIdx]; exact hHit
          · intro r hr
            have hIdx : (⟨(t₁.val + (1 + r)) % L, Nat.mod_lt _ hPos⟩ : Fin L) =
                ⟨(t.val + (1 + (r + 1))) % L, Nat.mod_lt _ hPos⟩ :=
              Fin.ext (mod_add_assoc_step t.isLt)
            rw [hIdx]; exact hNone (r + 1) (Nat.succ_lt_succ hr)
        exact hToTwo_true_none t₁ j q hF hEx1 hScan1
  have hBackwardStep : ∀ (t : Fin L) (j : Fin n) (p : Fin (2 * L)),
      isUntouchedStrand w j = false →
      scanBackwardAux w hPos t.val j 1 L = some p →
      toTwo (f₁.forward (fNode t j false)) = Sum.inl (smoothInvFwd D s (outHalf p)) := by
    intro t j p hF hScan
    rcases scanBackwardAux_spec w hPos t.val j 1 L p hScan with ⟨k, hk, hHit, hNone⟩
    let t₁ : Fin L := ⟨(t.val + L - 1) % L, Nat.mod_lt _ hPos⟩
    change toTwo (fullSmoothFwd w s (fullEdgeFwd n L (fNode t j false))) = _
    rw [fullEdgeFwd_fNode_false]
    cases k with
    | zero =>
        have hHit1 : exitPortAt w t₁ j = some p := by
          have hIdx : (⟨(t.val + L - (1 + 0) % L) % L, Nat.mod_lt _ hPos⟩ : Fin L) = t₁ := by
            apply Fin.ext
            change (t.val + L - (1 + 0) % L) % L = (t.val + L - 1) % L
            by_cases hL1 : L = 1
            · have hT0 : t.val = 0 := by have := t.isLt; omega0
              rw [hT0]
              have hEq1 : (0 + L - (1 + 0) % L) % L = 0 := by
                have hM : (1 + 0) % L = 0 := by rw [hL1]
                rw [hM, Nat.sub_zero, Nat.zero_add, mod_self_eq_zero hPos]
              have hEq2 : (0 + L - 1) % L = 0 := by
                have hZ : 0 + L - 1 = 0 := by omega0
                rw [hZ]; exact Remainder.mod_eq_of_lt hPos
              exact hEq1.trans hEq2.symm
            · rw [Remainder.mod_eq_of_lt (by omega0 : 1 + 0 < L)]
          rw [hIdx] at hHit; exact hHit
        have ⟨hpC, hpE⟩ := exitPortAt_some_spec w t₁ j p hHit1
        have hNode : fNode t₁ j true = halfToFull w (outHalf p) := by
          rw [halfToFull_out, hpC, hpE]
        rw [hNode, fullSmooth_halfToFull, hToTwo_halfToFull]; rfl
    | succ k' =>
        have hNone1 : exitPortAt w t₁ j = none := by
          have h0 := hNone 0 (Nat.zero_lt_succ k')
          have hIdx : (⟨(t.val + L - (1 + 0) % L) % L, Nat.mod_lt _ hPos⟩ : Fin L) = t₁ := by
            apply Fin.ext
            change (t.val + L - (1 + 0) % L) % L = (t.val + L - 1) % L
            by_cases hL1 : L = 1
            · have hT0 : t.val = 0 := by have := t.isLt; omega0
              rw [hT0]
              have hEq1 : (0 + L - (1 + 0) % L) % L = 0 := by
                have hM : (1 + 0) % L = 0 := by rw [hL1]
                rw [hM, Nat.sub_zero, Nat.zero_add, mod_self_eq_zero hPos]
              have hEq2 : (0 + L - 1) % L = 0 := by
                have hZ : 0 + L - 1 = 0 := by omega0
                rw [hZ]; exact Remainder.mod_eq_of_lt hPos
              exact hEq1.trans hEq2.symm
            · rw [Remainder.mod_eq_of_lt (by omega0 : 1 + 0 < L)]
          rw [hIdx] at h0; exact h0
        have hEn1 : entryPortAt w t₁ j = none := entryPortAt_none_of_exitPortAt_none w t₁ j hNone1
        rw [fullSmooth_of_entryPortAt_none w s t₁ j hEn1 true]
        have hScan1 : scanBackwardAux w hPos t₁.val j 1 L = some p := by
          refine scanBackwardAux_eq_at w hPos t₁.val j 1 L k' p (by omega0) ?_ ?_
          · have hIdx : (⟨(t₁.val + L - (1 + k') % L) % L, Nat.mod_lt _ hPos⟩ : Fin L) =
                ⟨(t.val + L - (1 + (k' + 1)) % L) % L, Nat.mod_lt _ hPos⟩ :=
              Fin.ext (mod_sub_assoc_step t.isLt hk)
            rw [hIdx]; exact hHit
          · intro r hr
            have hIdx : (⟨(t₁.val + L - (1 + r) % L) % L, Nat.mod_lt _ hPos⟩ : Fin L) =
                ⟨(t.val + L - (1 + (r + 1)) % L) % L, Nat.mod_lt _ hPos⟩ :=
              Fin.ext (mod_sub_assoc_step t.isLt (by omega0))
            rw [hIdx]; exact hNone (r + 1) (Nat.succ_lt_succ hr)
        exact hToTwo_false_none t₁ j p hF hEn1 hScan1
  let rep1 (k : Fin (2 * u)) : Fin (2 * n * L) :=
    let j := pickUntouchedStrand c ⟨k.val / 2, by have := k.isLt; omega0⟩
    fNode ⟨0, hPos⟩ j (if k.val % 2 = 1 then true else false)
  let B : OrbitBridge f₁ f₂ (2 * u) 0 :=
    { toTwo := toTwo
      toOne := fun h => Sum.inl (halfToFull w h)
      rep₁ := rep1
      rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      toTwo_rep₁ := fun k => by
        let r : Fin u := ⟨k.val / 2, by have := k.isLt; omega0⟩
        have ⟨hU, hR⟩ := pickUntouchedStrand_spec c r
        unfold rep1
        rw [hToTwo_untouched ⟨0, hPos⟩ (pickUntouchedStrand c r) _ hU]
        congr 1; apply Fin.ext
        change 2 * untouchedStrandCount.go c (pickUntouchedStrand c r).val +
            boolBit (if k.val % 2 = 1 then true else false) = k.val
        rw [hR]
        by_cases hOdd : k.val % 2 = 1
        · rw [ite_eq_left hOdd]; change 2 * (k.val / 2) + 1 = k.val; omega0
        · rw [ite_eq_right hOdd]; change 2 * (k.val / 2) + 0 = k.val; omega0
      toOne_rep₂ := fun k => False.elim (Nat.not_lt_zero k.val k.isLt)
      step₁ := fun x => by
        rcases fullNode_cases x with ⟨t, j, side, rfl⟩
        cases hU : isUntouchedStrand w j with
        | true =>
            rw [hToTwo_untouched t j side hU]
            have hFE : firstEntryPort w j = none := by
              unfold isUntouchedStrand at hU
              cases hF : firstEntryPort w j with
              | none => rfl
              | some _ => rw [hF] at hU; cases hU
            cases side with
            | true =>
                change toTwo (fullSmoothFwd w s (fullEdgeFwd n L (fNode t j true))) = _
                rw [fullEdgeFwd_fNode_true,
                    fullSmooth_of_entryPortAt_none w s _ j (firstEntryPort_none_spec w j hFE _) false]
                exact hToTwo_untouched _ j true hU
            | false =>
                change toTwo (fullSmoothFwd w s (fullEdgeFwd n L (fNode t j false))) = _
                rw [fullEdgeFwd_fNode_false,
                    fullSmooth_of_entryPortAt_none w s _ j (firstEntryPort_none_spec w j hFE _) true]
                exact hToTwo_untouched _ j false hU
        | false =>
            cases side with
            | true =>
                cases hEx : exitPortAt w t j with
                | some p =>
                    rw [hToTwo_true_some t j p hEx]
                    have ⟨hpC, hpE⟩ := exitPortAt_some_spec w t j p hEx
                    have hScan : scanForwardAux w hPos t.val j 1 L = some (braidGlueForward w p) := by
                      rw [← hpC, ← hpE]; exact braidGlueForward_spec w p
                    refine ⟨smoothInvFwd D s (inHalf (braidGlueForward w p)),
                        hForwardStep t j (braidGlueForward w p) hU hScan, 1, ?_⟩
                    change smoothInvFwd D s (edgeInvFwd D (outHalf (c := D.crossings) p)) = _
                    rw [edgeInvFwd_out D p]; rfl
                | none =>
                    rcases scanForwardAux_some_of_touched w hPos t j hU with ⟨q, hScan⟩
                    rw [hToTwo_true_none t j q hU hEx hScan]
                    exact ⟨smoothInvFwd D s (inHalf q), hForwardStep t j q hU hScan, 0, rfl⟩
            | false =>
                cases hEn : entryPortAt w t j with
                | some q =>
                    rw [hToTwo_false_some t j q hEn]
                    have ⟨hqC, hqE⟩ := entryPortAt_some_spec w t j q hEn
                    have hScan : scanBackwardAux w hPos t.val j 1 L = some (braidGlueBackward w q) := by
                      rw [← hqC, ← hqE]; exact braidGlueBackward_spec w q
                    refine ⟨smoothInvFwd D s (outHalf (braidGlueBackward w q)),
                        hBackwardStep t j (braidGlueBackward w q) hU hScan, 1, ?_⟩
                    change smoothInvFwd D s (edgeInvFwd D (inHalf (c := D.crossings) q)) = _
                    rw [edgeInvFwd_in D q]; rfl
                | none =>
                    rcases scanBackwardAux_some_of_touched w hPos t j hU with ⟨p, hScan⟩
                    rw [hToTwo_false_none t j p hU hEn hScan]
                    exact ⟨smoothInvFwd D s (outHalf p), hBackwardStep t j p hU hScan, 0, rfl⟩
      step₂ := fun h => by
        dsimp only
        let p : Fin (2 * L) := ⟨h.val / 2, by have hLt : h.val < 4 * L := h.isLt; omega0⟩
        by_cases hEven : h.val % 2 = 0
        · have hEq : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
          rw [hEq, halfToFull_in]
          rcases hBackwardReach (portCrossing p) (portEnterStrand w p) (braidGlueBackward w p)
            (braidGlueBackward_spec w p) with ⟨m, hm⟩
          refine ⟨halfToFull w (f₂.forward (inHalf p)), rfl, m + 1, ?_⟩
          have hF2 : f₂.forward (inHalf p) = smoothInvFwd D s (outHalf (braidGlueBackward w p)) := by
            change smoothInvFwd D s (edgeInvFwd D (inHalf (c := D.crossings) p)) = _
            rw [edgeInvFwd_in D p]; rfl
          rw [hF2]; exact hm
        · have hEq : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
          rw [hEq, halfToFull_out]
          rcases hForwardReach (portCrossing p) (portExitStrand w p) (braidGlueForward w p)
            (braidGlueForward_spec w p) with ⟨m, hm⟩
          refine ⟨halfToFull w (f₂.forward (outHalf p)), rfl, m + 1, ?_⟩
          have hF2 : f₂.forward (outHalf p) = smoothInvFwd D s (inHalf (braidGlueForward w p)) := by
            change smoothInvFwd D s (edgeInvFwd D (outHalf (c := D.crossings) p)) = _
            rw [edgeInvFwd_out D p]; rfl
          rw [hF2]; exact hm
      round₁ := fun x => by
        rcases fullNode_cases x with ⟨t, j, side, rfl⟩
        cases hU : isUntouchedStrand w j with
        | true =>
            rw [hToTwo_untouched t j side hU]
            have hFE : firstEntryPort w j = none := by
              unfold isUntouchedStrand at hU
              cases hF : firstEntryPort w j with
              | none => rfl
              | some _ => rw [hF] at hU; cases hU
            let r : Fin u := ⟨untouchedStrandCount.go c j.val, untouchedCount_lt_of_untouched c j hU⟩
            have hPickEq : pickUntouchedStrand c r = j := by
              have ⟨hPU, hPR⟩ := pickUntouchedStrand_spec c r
              by_cases hLt : (pickUntouchedStrand c r).val < j.val
              · have hSt := untouchedCount_strict_mono c hLt hPU
                rw [hPR] at hSt; change r.val < r.val at hSt; exact False.elim (by omega0)
              · by_cases hGt : j.val < (pickUntouchedStrand c r).val
                · have hSt := untouchedCount_strict_mono c hGt hU
                  rw [hPR] at hSt; change r.val < r.val at hSt; exact False.elim (by omega0)
                · exact Fin.ext (by omega0)
            cases side with
            | true =>
                have hRep : rep1 ⟨2 * untouchedStrandCount.go c j.val + 1,
                    by have := untouchedCount_lt_of_untouched c j hU; omega0⟩ =
                    fNode ⟨0, hPos⟩ j true := by
                  unfold rep1; dsimp only
                  have hDiv : (⟨(2 * untouchedStrandCount.go c j.val + 1) / 2,
                      by have := untouchedCount_lt_of_untouched c j hU; omega0⟩ : Fin u) = r :=
                    Fin.ext (by
                      change (2 * untouchedStrandCount.go c j.val + 1) / 2 =
                        untouchedStrandCount.go c j.val; omega0)
                  rw [hDiv, hPickEq,
                      ite_eq_left (by omega0 : (2 * untouchedStrandCount.go c j.val + 1) % 2 = 1)]
                change ∃ m, iterateForward f₁ m (fNode t j true) =
                  rep1 ⟨2 * untouchedStrandCount.go c j.val + 1, _⟩
                rw [hRep]
                refine ⟨L - t.val, ?_⟩
                rw [fullStep_iter_forward w hPos s t j (L - t.val)
                    (fun _ _ => firstEntryPort_none_spec w j hFE _)]
                congr 1; apply Fin.ext
                change (t.val + (L - t.val)) % L = 0
                have hEq : t.val + (L - t.val) = L * 1 + 0 := by have := t.isLt; omega0
                rw [hEq, mod_mul_add_eq hPos]
            | false =>
                have hRep : rep1 ⟨2 * untouchedStrandCount.go c j.val + 0,
                    by have := untouchedCount_lt_of_untouched c j hU; omega0⟩ =
                    fNode ⟨0, hPos⟩ j false := by
                  unfold rep1; dsimp only
                  have hDiv : (⟨(2 * untouchedStrandCount.go c j.val + 0) / 2,
                      by have := untouchedCount_lt_of_untouched c j hU; omega0⟩ : Fin u) = r :=
                    Fin.ext (by
                      change (2 * untouchedStrandCount.go c j.val + 0) / 2 =
                        untouchedStrandCount.go c j.val; omega0)
                  rw [hDiv, hPickEq,
                      ite_eq_right (by omega0 : (2 * untouchedStrandCount.go c j.val + 0) % 2 ≠ 1)]
                change ∃ m, iterateForward f₁ m (fNode t j false) =
                  rep1 ⟨2 * untouchedStrandCount.go c j.val + 0, _⟩
                rw [hRep]
                refine ⟨t.val, ?_⟩
                rw [fullStep_iter_backward w hPos s t j t.val t.isLt
                    (fun _ _ => exitPortAt_none_of_entryPortAt_none w _ j
                      (firstEntryPort_none_spec w j hFE _))]
                congr 1; apply Fin.ext
                change (t.val + L - t.val % L) % L = 0
                rw [Remainder.mod_eq_of_lt t.isLt]
                have hEq : t.val + L - t.val = L * 1 + 0 := by omega0
                rw [hEq, mod_mul_add_eq hPos]
        | false =>
            cases side with
            | true =>
                cases hEx : exitPortAt w t j with
                | some p =>
                    rw [hToTwo_true_some t j p hEx]
                    have ⟨hpC, hpE⟩ := exitPortAt_some_spec w t j p hEx
                    refine ⟨halfToFull w (outHalf p), rfl, 0, ?_⟩
                    rw [halfToFull_out, hpC, hpE]; rfl
                | none =>
                    rcases scanForwardAux_some_of_touched w hPos t j hU with ⟨q, hScan⟩
                    rw [hToTwo_true_none t j q hU hEx hScan]
                    rcases hForwardReach t j q hScan with ⟨m, hm⟩
                    exact ⟨halfToFull w (smoothInvFwd D s (inHalf q)), rfl, m + 1, hm⟩
            | false =>
                cases hEn : entryPortAt w t j with
                | some q =>
                    rw [hToTwo_false_some t j q hEn]
                    have ⟨hqC, hqE⟩ := entryPortAt_some_spec w t j q hEn
                    refine ⟨halfToFull w (inHalf q), rfl, 0, ?_⟩
                    rw [halfToFull_in, hqC, hqE]; rfl
                | none =>
                    rcases scanBackwardAux_some_of_touched w hPos t j hU with ⟨p, hScan⟩
                    rw [hToTwo_false_none t j p hU hEn hScan]
                    rcases hBackwardReach t j p hScan with ⟨m, hm⟩
                    exact ⟨halfToFull w (smoothInvFwd D s (outHalf p)), rfl, m + 1, hm⟩
      round₂ := fun h => by
        dsimp only; rw [hToTwo_halfToFull]; exact ⟨h, rfl, 0, rfl⟩ }
  have hOrb := orbitCount_of_bridge B
  change orbitCount (fullStep w s) + 0 = orbitCount (stateStep D s) + 2 * u at hOrb
  have h1 := two_mul_fullCircles w s
  have h2 := two_mul_stateCircles D s
  change fullCircles w s = u + stateCircles D s
  omega0

/-! ### Part 5: Final assembly (`braidDiagramJones = braidJones` and Markov invariance) -/

private theorem untouchedStrandCount_nil (n : Nat) :
    untouchedStrandCount ⟨n, []⟩ = n := by
  unfold untouchedStrandCount
  suffices ∀ k : Nat, k ≤ n → untouchedStrandCount.go ⟨n, []⟩ k = k from this n (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      change (if h : k < n then if isUntouchedStrand ([] : Word n) ⟨k, h⟩ then 1 else 0 else 0) +
          untouchedStrandCount.go ⟨n, []⟩ k = k + 1
      have hkLt : k < n := hk
      rw [dite_eq_left hkLt]
      have hU : isUntouchedStrand ([] : Word n) ⟨k, hkLt⟩ = true := rfl
      rw [hU, ite_eq_left rfl, ih (Nat.le_of_succ_le hk)]
      omega0

private theorem idPairing_loopCount (n : Nat) : (Pairing.idPairing n).loopCount = n := by
  have h2 := Pairing.two_mul_loopCount (Pairing.idPairing n)
  have hId : ∀ x : Fin (2 * n),
      (Bijection.comp (Pairing.closeBij n) (Pairing.idPairing n).toBijection).forward x =
        (identity (2 * n)).forward x := fun x => by
    change Pairing.flipBit ((Pairing.idPairing n).apply x) = x
    unfold Pairing.idPairing
    rw [Pairing.apply_ofFn, Pairing.flipBit_invol]
  have hOrb :
      orbitCount (Bijection.comp (Pairing.closeBij n) (Pairing.idPairing n).toBijection) = 2 * n := by
    rw [orbitCount_same hId]
    let L : OrbitLabeling (identity (2 * n)) (2 * n) :=
      { label := fun x => x
        preserved := fun _ => rfl
        represented := fun c => ⟨c, rfl⟩
        separated := fun _ _ h => ⟨0, h⟩ }
    exact (orbitCount_eq_of_labeling L).symm
  omega0

/-- Exact Kauffman-bracket equivalence between the canonical planar diagram `ofBraidClosure c`
and the Temperley–Lieb Markov trace `TLElem.trace (braidTL c.word)`. -/
theorem bracket_ofBraidClosure_eq_trace_braidTL (c : Closure) :
    bracket (ofBraidClosure c) = TLElem.trace (braidTL c.word) := by
  cases c with
  | mk n w =>
      rw [trace_braidTL_eq_sumStates]
      unfold bracket
      cases w with
      | nil =>
          change stateTerm (ofBraidClosure ⟨n, []⟩) _ =
            mul (varPow 0) (pow kauffmanD (0 + (Pairing.idPairing n).loopCount - 1))
          unfold stateTerm totalCircles
          change mul (varPow 0)
              (pow kauffmanD (untouchedStrandCount ⟨n, []⟩ +
                stateCircles (ofBraidClosure ⟨n, []⟩) _ - 1)) = _
          have hZero : stateCircles (ofBraidClosure ⟨n, []⟩)
              (fun i : Fin 0 => False.elim (Nat.not_lt_zero i.val i.isLt)) = 0 := by
            have := stateCircles_le (ofBraidClosure ⟨n, []⟩)
              (fun i : Fin 0 => False.elim (Nat.not_lt_zero i.val i.isLt))
            change stateCircles (ofBraidClosure ⟨n, []⟩) _ ≤ 2 * 0 at this
            omega0
          rw [untouchedStrandCount_nil, hZero, idPairing_loopCount]
          have hEq : n + 0 - 1 = 0 + n - 1 := by omega0
          rw [hEq]
      | cons g rest =>
          refine sumStates_congr (fun s => ?_)
          unfold stateTerm totalCircles
          dsimp only
          have hPos : 0 < (g :: rest).length := Nat.zero_lt_succ rest.length
          have h1 := hybridCircles_eq_tlStateRun (g :: rest) s (Pairing.idPairing n) 0
          have h2 := hybridCircles_id_eq_fullCircles (g :: rest) hPos s
          have h3 := fullCircles_eq_totalCircles (g :: rest) hPos s
          have hCirc : untouchedStrandCount ⟨n, g :: rest⟩ +
              stateCircles (ofBraidClosure ⟨n, g :: rest⟩) s =
              (tlStateRun (g :: rest) s (Pairing.idPairing n, 0)).2 +
              (tlStateRun (g :: rest) s (Pairing.idPairing n, 0)).1.loopCount := by
            omega0
          change mul (varPow (stateExp (rest.length + 1) s))
              (pow kauffmanD (untouchedStrandCount ⟨n, g :: rest⟩ +
                stateCircles (ofBraidClosure ⟨n, g :: rest⟩) s - 1)) = _
          rw [hCirc]; rfl

/-- **Diagram–Braid Jones bridge**: evaluating the planar-diagram Jones polynomial on
`ofBraidClosure c` agrees identically with the Temperley–Lieb Markov trace `braidJones c`. -/
theorem braidDiagramJones_eq_braidJones (c : Closure) :
    braidDiagramJones c = braidJones c := by
  unfold braidDiagramJones jones braidJones
  rw [ofBraidClosure_writhe, bracket_ofBraidClosure_eq_trace_braidTL]

/-- **Full Markov invariance of `braidDiagramJones`**: Markov-equivalent braid closures have
identical planar-diagram Jones polynomials. -/
theorem braidDiagramJones_markov {c₁ c₂ : Closure} (hEq : Markov.Equivalent c₁ c₂) :
    braidDiagramJones c₁ = braidDiagramJones c₂ := by
  rw [braidDiagramJones_eq_braidJones, braidDiagramJones_eq_braidJones]
  exact braidJones_markov hEq

end

end Purelib.Topology.Knot.Invariants.Jones.BraidBridge
