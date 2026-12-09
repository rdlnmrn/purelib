module

public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Burau
public import Purelib.Topology.Knot.Braid.Word.Basic
public import Purelib.Topology.Knot.Braid.Word.Writhe
public import Purelib.Topology.Knot.Invariants.Homfly
public import Purelib.Topology.Knot.Invariants.Homfly.Hecke
import Purelib.Data.List.Append
import Purelib.Data.List.Reverse
import Purelib.Polynomial.Laurent.IntegerMatrix
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive braid word problem via Dehornoy handle reduction

Implements Dehornoy's leftmost-endpoint handle reduction on finite braid words `Word n`,
proves full Artin-equivalence soundness `handleReduce_artin : Artin.Equivalent w (handleReduce fuel w)`
constructively with zero axioms, exposes Dehornoy's `σ`-positivity and `σ`-negativity linear
order signs, and packages a constructive decision certificate `checkBraidEqual` producing either
an explicit `Artin.Equivalent w₁ w₂` proof, a certified refutation `¬ Artin.Equivalent w₁ w₂`
(via writhe, strand permutation, reduced Burau matrix, or Iwahori–Hecke algebra), or an explicit
inconclusive residual.
-/

namespace Purelib.Topology.Knot.Braid.WordProblem

open Purelib.Data.List
open Purelib.Polynomial.Laurent.IntegerMatrix
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Burau
open Purelib.Topology.Knot.Invariants.Homfly
open Purelib.Topology.Knot.Invariants.Homfly.Hecke

public section

/-! ## Handle replacement and leftmost-endpoint handle finder -/

/-- Replace one interior generator `h` inside a `σ_i^ε`-handle (where `i < h.index`):
generators at `i + 1` become `[σ_{i+1}^{-ε}, σ_i^{h.sign}, σ_{i+1}^{ε}]`; generators with
index `> i + 1` commute past `σ_i` unchanged. -/
@[expose] def replaceHandleLetter {n : Nat} (i : Fin (n - 1)) (s : CrossingSign)
    (h : Generator n) : Word n :=
  if h.index.val = i.val + 1 then
    [⟨h.index, s.reverse⟩, ⟨i, h.sign⟩, ⟨h.index, s⟩]
  else
    [h]

/-- Replace every interior generator of a `σ_i^ε`-handle word `u`. -/
@[expose] def replaceHandleWord {n : Nat} (i : Fin (n - 1)) (s : CrossingSign) :
    Word n → Word n
  | [] => []
  | h :: rest => replaceHandleLetter i s h ++ replaceHandleWord i s rest

/-- Scan the reversed prefix `revPre` backward from closing letter `x` to find the nearest
matching opener `x.reverse` with all intermediate letters having index strictly greater than
`x.index`. Returns `some (pre, mid)` with `revPre.reverse ++ midAcc = pre ++ [x.reverse] ++ mid`. -/
@[expose] def scanRev {n : Nat} (x : Generator n) :
    Word n → Word n → Option (Word n × Word n)
  | [], _ => none
  | y :: ys, midAcc =>
      if y = x.reverse then
        some (ys.reverse, midAcc)
      else if x.index.val < y.index.val then
        scanRev x ys (y :: midAcc)
      else
        none

/-- Scan `rest` left-to-right carrying the reversed prefix `revPre` to find the leftmost handle
with minimal right endpoint. Returns `some (pre, opener, mid, suf)` with
`revPre.reverse ++ rest = pre ++ [opener] ++ mid ++ [opener.reverse] ++ suf`. -/
@[expose] def findHandleAux {n : Nat} :
    Word n → Word n → Option (Word n × Generator n × Word n × Word n)
  | _, [] => none
  | revPre, x :: suf =>
      match scanRev x revPre [] with
      | some (pre, mid) => some (pre, x.reverse, mid, suf)
      | none => findHandleAux (x :: revPre) suf

/-- Find the leftmost permitted Dehornoy handle `(pre, g, mid, suf)` in `w`, where
`w = pre ++ [g] ++ mid ++ [g.reverse] ++ suf` and every letter in `mid` has index `> g.index`. -/
@[expose] def findHandle {n : Nat} (w : Word n) :
    Option (Word n × Generator n × Word n × Word n) :=
  findHandleAux [] w

/-- Perform one Dehornoy handle reduction step if a handle exists. -/
@[expose] def handleReduceStep {n : Nat} (w : Word n) : Option (Word n) :=
  match findHandle w with
  | none => none
  | some (pre, g, mid, suf) =>
      some (pre ++ replaceHandleWord g.index g.sign mid ++ suf)

/-- Iterate Dehornoy handle reduction up to `fuel` steps, stopping early when handle-free. -/
@[expose] def handleReduce {n : Nat} : Nat → Word n → Word n
  | 0, w => w
  | fuel + 1, w =>
      match handleReduceStep w with
      | none => w
      | some w' => handleReduce fuel w'

/-! ## Constructive zero-axiom soundness proofs -/

/-- Reverse-sign cancellation `[g.reverse, g] ≡ []`. -/
theorem cancel_rev_left {n : Nat} (g : Generator n) :
    Artin.Equivalent [g.reverse, g] [] := by
  have h := Artin.Equivalent.step (Artin.Rewrite.cancel [] [] g.reverse)
  rw [Generator.reverse_reverse] at h
  exact h

/-- Adjacent Dehornoy conjugation identity: for any adjacent pair `(lower idx ε, upper idx δ)`,
`[σ_i^ε, σ_{i+1}^δ] ≡ [σ_{i+1}^{-ε}, σ_i^δ, σ_{i+1}^ε, σ_i^ε]`. -/
theorem adjacent_conj {n : Nat} (idx : Fin (n - 2)) (s1 s2 : CrossingSign) :
    Artin.Equivalent
      [Artin.Generator.lower idx s1, Artin.Generator.upper idx s2]
      [Artin.Generator.upper idx s1.reverse, Artin.Generator.lower idx s2,
       Artin.Generator.upper idx s1, Artin.Generator.lower idx s1] := by
  let a := Artin.Generator.lower idx s1
  let b := Artin.Generator.upper idx s1
  have hbRev : Artin.Generator.upper idx s1.reverse = b.reverse := rfl
  have hSameOrOpp : s2 = s1 ∨ s2 = s1.reverse := by
    cases s1 <;> cases s2
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases hSameOrOpp with hEqSign | hEqSign
  · -- Case s2 = s1: [a, b] ≡ [b⁻¹, b, a, b] ≡ [b⁻¹, a, b, a]
    rw [hEqSign]
    have hIns : Artin.Equivalent [a, b] ([b.reverse, b] ++ [a, b]) := by
      have hC := (cancel_rev_left b).append_right [a, b]
      exact Artin.Equivalent.symm hC
    have hBraid : Artin.Equivalent ([b.reverse] ++ [b, a, b] ++ [])
        ([b.reverse] ++ [a, b, a] ++ []) :=
      Artin.Equivalent.symm (Artin.Equivalent.step (Artin.Rewrite.artin [b.reverse] [] idx s1))
    rw [hbRev]
    exact Artin.Equivalent.trans hIns hBraid
  · -- Case s2 = s1.reverse: [b⁻¹, a⁻¹, b, a] ≡ [b⁻¹, a⁻¹, b, a, b, b⁻¹]
    --   ≡ [b⁻¹, a⁻¹, a, b, a, b⁻¹] ≡ [b⁻¹, b, a, b⁻¹] ≡ [a, b⁻¹]
    rw [hEqSign]
    have haRev : Artin.Generator.lower idx s1.reverse = a.reverse := rfl
    have h1 : Artin.Equivalent [b.reverse, a.reverse, b, a]
        ([b.reverse, a.reverse, b, a] ++ [b, b.reverse]) := by
      have hC := (Artin.Equivalent.step (Artin.Rewrite.cancel [] [] b)).append_left
        [b.reverse, a.reverse, b, a]
      rw [Append.append_nil] at hC
      exact Artin.Equivalent.symm hC
    have h2 : Artin.Equivalent
        ([b.reverse, a.reverse] ++ [b, a, b] ++ [b.reverse])
        ([b.reverse, a.reverse] ++ [a, b, a] ++ [b.reverse]) :=
      Artin.Equivalent.symm
        (Artin.Equivalent.step (Artin.Rewrite.artin [b.reverse, a.reverse] [b.reverse] idx s1))
    have h3 : Artin.Equivalent
        ([b.reverse] ++ [a.reverse, a] ++ [b, a, b.reverse])
        ([b.reverse] ++ [] ++ [b, a, b.reverse]) := by
      have hC := Artin.Equivalent.step (Artin.Rewrite.cancel [b.reverse] [b, a, b.reverse] a.reverse)
      rw [Generator.reverse_reverse] at hC
      exact hC
    have h4 : Artin.Equivalent
        ([] ++ [b.reverse, b] ++ [a, b.reverse])
        ([] ++ [] ++ [a, b.reverse]) := by
      have hC := Artin.Equivalent.step (Artin.Rewrite.cancel [] [a, b.reverse] b.reverse)
      rw [Generator.reverse_reverse] at hC
      exact hC
    have hBack : Artin.Equivalent [b.reverse, a.reverse, b, a] [a, b.reverse] :=
      Artin.Equivalent.trans h1
        (Artin.Equivalent.trans h2
          (Artin.Equivalent.trans h3 h4))
    rw [hbRev, haRev]
    exact Artin.Equivalent.symm hBack

/-- Pushing a single generator `g` rightwards past one letter `h` with `g.index < h.index`
replaces `h` by `replaceHandleLetter g.index g.sign h`. -/
theorem push_handle_letter {n : Nat} (g h : Generator n)
    (hLt : g.index.val < h.index.val) :
    Artin.Equivalent [g, h] (replaceHandleLetter g.index g.sign h ++ [g]) := by
  unfold replaceHandleLetter
  by_cases hAdj : h.index.val = g.index.val + 1
  · have hIdxLt : g.index.val < n - 2 := by
      have hh := h.index.isLt
      omega0
    let idx : Fin (n - 2) := ⟨g.index.val, hIdxLt⟩
    have hgEq : g = Artin.Generator.lower idx g.sign := by
      cases g with
      | mk gi gs =>
          cases gi with
          | mk gv gLt => rfl
    have hhEq : h = Artin.Generator.upper idx h.sign := by
      cases h with
      | mk hi hs =>
          cases hi with
          | mk hv hLt' =>
              have hEqV : hv = g.index.val + 1 := hAdj
              subst hEqV
              rfl
    have hStep := adjacent_conj idx g.sign h.sign
    rw [← hgEq, ← hhEq] at hStep
    rw [ite_eq_left hAdj]
    have hU1 : (⟨h.index, g.sign.reverse⟩ : Generator n) =
        Artin.Generator.upper idx g.sign.reverse := by
      cases h with
      | mk hi hs =>
          cases hi with
          | mk hv hLt' =>
              have hEqV : hv = g.index.val + 1 := hAdj
              subst hEqV
              rfl
    have hL2 : (⟨g.index, h.sign⟩ : Generator n) =
        Artin.Generator.lower idx h.sign := by
      cases g with
      | mk gi gs =>
          cases gi with
          | mk gv gLt => rfl
    have hU3 : (⟨h.index, g.sign⟩ : Generator n) =
        Artin.Generator.upper idx g.sign := by
      cases h with
      | mk hi hs =>
          cases hi with
          | mk hv hLt' =>
              have hEqV : hv = g.index.val + 1 := hAdj
              subst hEqV
              rfl
    rw [hU1, hL2, hU3]
    exact hStep
  · rw [ite_eq_right hAdj]
    have hFar : g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val :=
      Or.inl (by omega0)
    exact Artin.Equivalent.step (Artin.Rewrite.far [] [] g h hFar)

/-- Pushing `g` rightwards across an entire interior word `u` whose letters all have index
strictly greater than `g.index`. -/
theorem push_handle_word {n : Nat} (g : Generator n) :
    ∀ (u : Word n), (∀ h ∈ u, g.index.val < h.index.val) →
      Artin.Equivalent (g :: u) (replaceHandleWord g.index g.sign u ++ [g])
  | [], _ => Artin.Equivalent.refl [g]
  | h :: rest, hAll => by
      have hHead : g.index.val < h.index.val := hAll h List.mem_cons_self
      have hTail : ∀ x ∈ rest, g.index.val < x.index.val :=
        fun x hx => hAll x (List.mem_cons_of_mem h hx)
      have hStep1 : Artin.Equivalent ([g, h] ++ rest)
          ((replaceHandleLetter g.index g.sign h ++ [g]) ++ rest) :=
        (push_handle_letter g h hHead).append_right rest
      have hStep2 : Artin.Equivalent
          (replaceHandleLetter g.index g.sign h ++ (g :: rest))
          (replaceHandleLetter g.index g.sign h ++ (replaceHandleWord g.index g.sign rest ++ [g])) :=
        (push_handle_word g rest hTail).append_left (replaceHandleLetter g.index g.sign h)
      have hAssoc1 : (replaceHandleLetter g.index g.sign h ++ [g]) ++ rest =
          replaceHandleLetter g.index g.sign h ++ (g :: rest) :=
        Append.append_assoc (replaceHandleLetter g.index g.sign h) [g] rest
      have hAssoc2 :
          replaceHandleLetter g.index g.sign h ++ (replaceHandleWord g.index g.sign rest ++ [g]) =
          (replaceHandleLetter g.index g.sign h ++ replaceHandleWord g.index g.sign rest) ++ [g] :=
        (Append.append_assoc (replaceHandleLetter g.index g.sign h)
          (replaceHandleWord g.index g.sign rest) [g]).symm
      change Artin.Equivalent ([g, h] ++ rest)
        ((replaceHandleLetter g.index g.sign h ++ replaceHandleWord g.index g.sign rest) ++ [g])
      rw [hAssoc1] at hStep1
      rw [hAssoc2] at hStep2
      exact Artin.Equivalent.trans hStep1 hStep2

/-- Soundness of replacing one full Dehornoy handle `[g] ++ u ++ [g.reverse]`. -/
theorem handle_replace_artin {n : Nat} (g : Generator n) (u : Word n)
    (hAll : ∀ h ∈ u, g.index.val < h.index.val) :
    Artin.Equivalent ([g] ++ u ++ [g.reverse]) (replaceHandleWord g.index g.sign u) := by
  have hPush : Artin.Equivalent ((g :: u) ++ [g.reverse])
      ((replaceHandleWord g.index g.sign u ++ [g]) ++ [g.reverse]) :=
    (push_handle_word g u hAll).append_right [g.reverse]
  have hAssoc : (replaceHandleWord g.index g.sign u ++ [g]) ++ [g.reverse] =
      replaceHandleWord g.index g.sign u ++ [g, g.reverse] := by
    rw [Append.append_assoc]
    rfl
  have hCancel : Artin.Equivalent
      (replaceHandleWord g.index g.sign u ++ [g, g.reverse])
      (replaceHandleWord g.index g.sign u) := by
    have hC := Artin.Equivalent.step (Artin.Rewrite.cancel (replaceHandleWord g.index g.sign u) [] g)
    rw [Append.append_nil, Append.append_nil] at hC
    exact hC
  rw [hAssoc] at hPush
  exact Artin.Equivalent.trans hPush hCancel

/-- Structural invariant of `scanRev`. -/
private theorem scanRev_sound {n : Nat} (x : Generator n) :
    ∀ (revPre midAcc pre mid : Word n),
      (∀ h ∈ midAcc, x.index.val < h.index.val) →
      scanRev x revPre midAcc = some (pre, mid) →
      revPre.reverse ++ midAcc = pre ++ [x.reverse] ++ mid ∧
        (∀ h ∈ mid, x.index.val < h.index.val)
  | [], _, _, _, _, hEq => by cases hEq
  | y :: ys, midAcc, pre, mid, hAcc, hEq => by
      change (if y = x.reverse then some (ys.reverse, midAcc)
              else if x.index.val < y.index.val then scanRev x ys (y :: midAcc)
              else none) = some (pre, mid) at hEq
      by_cases hy : y = x.reverse
      · rw [ite_eq_left hy] at hEq
        cases hEq
        constructor
        · rw [Reverse.reverse_cons, hy]
        · exact hAcc
      · rw [ite_eq_right hy] at hEq
        by_cases hLt : x.index.val < y.index.val
        · rw [ite_eq_left hLt] at hEq
          have hAcc' : ∀ h ∈ y :: midAcc, x.index.val < h.index.val := by
            intro h hm
            cases hm with
            | head => exact hLt
            | tail _ ht => exact hAcc h ht
          obtain ⟨hSplit, hMid⟩ := scanRev_sound x ys (y :: midAcc) pre mid hAcc' hEq
          constructor
          · rw [Reverse.reverse_cons, Append.append_assoc]
            exact hSplit
          · exact hMid
        · rw [ite_eq_right hLt] at hEq
          cases hEq

/-- Structural invariant of `findHandleAux`. -/
private theorem findHandleAux_sound {n : Nat} :
    ∀ (revPre rest pre : Word n) (g : Generator n) (mid suf : Word n),
      findHandleAux revPre rest = some (pre, g, mid, suf) →
      revPre.reverse ++ rest = pre ++ [g] ++ mid ++ [g.reverse] ++ suf ∧
        (∀ h ∈ mid, g.index.val < h.index.val)
  | _, [], _, _, _, _, hEq => by cases hEq
  | revPre, x :: rest, pre, g, mid, suf, hEq => by
      change (match scanRev x revPre [] with
              | some (p, m) => some (p, x.reverse, m, rest)
              | none => findHandleAux (x :: revPre) rest) = some (pre, g, mid, suf) at hEq
      cases hScan : scanRev x revPre [] with
      | some pm =>
          rw [hScan] at hEq
          cases pm with
          | mk p m =>
              cases hEq
              obtain ⟨hSplit, hMid⟩ :=
                scanRev_sound x revPre [] pre mid (fun _ hm => by cases hm) hScan
              rw [Append.append_nil] at hSplit
              constructor
              · rw [hSplit, Generator.reverse_reverse]
                exact (Append.append_assoc (pre ++ [x.reverse] ++ mid) [x] rest).symm
              · exact hMid
      | none =>
          rw [hScan] at hEq
          obtain ⟨hSplit, hMid⟩ := findHandleAux_sound (x :: revPre) rest pre g mid suf hEq
          rw [Reverse.reverse_cons, Append.append_assoc] at hSplit
          exact ⟨hSplit, hMid⟩

/-- Every handle returned by `findHandle w` decomposes `w` validly with all interior indices
strictly larger than the handle's index. -/
theorem findHandle_sound {n : Nat} {w pre : Word n} {g : Generator n} {mid suf : Word n}
    (hFind : findHandle w = some (pre, g, mid, suf)) :
    w = pre ++ [g] ++ mid ++ [g.reverse] ++ suf ∧ (∀ h ∈ mid, g.index.val < h.index.val) :=
  findHandleAux_sound [] w pre g mid suf hFind

/-- Every single Dehornoy handle reduction step preserves Artin equivalence. -/
theorem handleReduceStep_artin {n : Nat} {w w' : Word n}
    (hStep : handleReduceStep w = some w') :
    Artin.Equivalent w w' := by
  unfold handleReduceStep at hStep
  cases hFind : findHandle w with
  | none => rw [hFind] at hStep; cases hStep
  | some quad =>
      rw [hFind] at hStep
      rcases quad with ⟨pre, g, mid, suf⟩
      cases hStep
      obtain ⟨hEq, hAll⟩ := findHandle_sound hFind
      rw [hEq]
      have hMid := handle_replace_artin g mid hAll
      have hCtx := (hMid.append_left pre).append_right suf
      have hL : (pre ++ ([g] ++ mid ++ [g.reverse])) ++ suf =
          pre ++ [g] ++ mid ++ [g.reverse] ++ suf := by
        rw [← Append.append_assoc, ← Append.append_assoc]
      rw [hL] at hCtx
      exact hCtx

/-- Full soundness of iterated Dehornoy handle reduction: for every `fuel` and `w`,
`Artin.Equivalent w (handleReduce fuel w)` holds constructively with zero axioms. -/
theorem handleReduce_artin {n : Nat} :
    ∀ (fuel : Nat) (w : Word n), Artin.Equivalent w (handleReduce fuel w)
  | 0, w => Artin.Equivalent.refl w
  | fuel + 1, w => by
      change Artin.Equivalent w (match handleReduceStep w with
        | none => w
        | some w' => handleReduce fuel w')
      cases hStep : handleReduceStep w with
      | none => exact Artin.Equivalent.refl w
      | some w' =>
          exact Artin.Equivalent.trans
            (handleReduceStep_artin hStep)
            (handleReduce_artin fuel w')

/-- If `w₁ ++ w₂.inverse` is Artin-equivalent to `[]`, then `w₁` is Artin-equivalent to `w₂`. -/
theorem artin_of_diff_empty {n : Nat} {w₁ w₂ : Word n}
    (hDiff : Artin.Equivalent (w₁ ++ Word.inverse w₂) []) :
    Artin.Equivalent w₁ w₂ := by
  have hInv : Artin.Equivalent (Word.inverse w₂ ++ w₂) [] := by
    have h := Artin.Equivalent.append_inverse (Word.inverse w₂)
    rw [Word.inverse_inverse] at h
    exact h
  have h1 : Artin.Equivalent w₁ (w₁ ++ (Word.inverse w₂ ++ w₂)) := by
    have hR := (Artin.Equivalent.symm hInv).append_left w₁
    rw [Append.append_nil] at hR
    exact hR
  have h2 : Artin.Equivalent ((w₁ ++ Word.inverse w₂) ++ w₂) ([] ++ w₂) :=
    hDiff.append_right w₂
  rw [← Append.append_assoc] at h1
  exact Artin.Equivalent.trans h1 h2

/-- Bidirectional word-problem reduction: `w₁ ≡ w₂` iff `w₁ ++ w₂.inverse ≡ []`. -/
theorem artin_iff_diff_empty {n : Nat} {w₁ w₂ : Word n} :
    Artin.Equivalent w₁ w₂ ↔ Artin.Equivalent (w₁ ++ Word.inverse w₂) [] := by
  constructor
  · intro hEq
    exact Artin.Equivalent.trans (hEq.append_right w₂.inverse) (Artin.Equivalent.append_inverse w₂)
  · exact artin_of_diff_empty

/-- If two braid words reduce under `handleReduce` to the same word, they are Artin-equivalent. -/
theorem artin_of_handleReduce_eq {n : Nat} {f₁ f₂ : Nat} {w₁ w₂ : Word n}
    (hEq : handleReduce f₁ w₁ = handleReduce f₂ w₂) :
    Artin.Equivalent w₁ w₂ := by
  have h1 := handleReduce_artin f₁ w₁
  have h2 := handleReduce_artin f₂ w₂
  rw [hEq] at h1
  exact Artin.Equivalent.trans h1 (Artin.Equivalent.symm h2)

/-- Kernel-checkable sufficiency theorem: if `handleReduce fuel (w₁ ++ w₂.inverse) = []`,
then `Artin.Equivalent w₁ w₂`. -/
theorem artin_of_handleReduce_empty {n : Nat} {fuel : Nat} {w₁ w₂ : Word n}
    (hZero : handleReduce fuel (w₁ ++ Word.inverse w₂) = []) :
    Artin.Equivalent w₁ w₂ := by
  have hRed := handleReduce_artin fuel (w₁ ++ Word.inverse w₂)
  rw [hZero] at hRed
  exact artin_of_diff_empty hRed

/-! ## Dehornoy linear order (`σ`-positive and `σ`-negative handle-free words) -/

/-- Check whether `w` is handle-free (no Dehornoy handle exists). -/
@[expose] def isHandleFree {n : Nat} (w : Word n) : Bool :=
  match findHandle w with
  | none => true
  | some _ => false

/-- Minimum generator index occurring in a nonempty braid word `w`. -/
@[expose] def minIndexAux {n : Nat} : Word n → Nat → Nat
  | [], cur => cur
  | g :: rest, cur => minIndexAux rest (if g.index.val < cur then g.index.val else cur)

/-- Minimum generator index occurring in `w` (`none` if `w = []`). -/
@[expose] def minGenIndex {n : Nat} : Word n → Option Nat
  | [] => none
  | g :: rest => some (minIndexAux rest g.index.val)

/-- Check whether every occurrence of the minimum generator index `m` in `w` has sign `s`. -/
@[expose] def allMinSign {n : Nat} (m : Nat) (s : CrossingSign) : Word n → Bool
  | [] => true
  | g :: rest =>
      (if g.index.val = m then decide (g.sign = s) else true) && allMinSign m s rest

/-- Check whether `w` is `σ`-positive: nonempty, and its smallest generator index appears
exclusively with `.positive` sign. -/
@[expose] def isSigmaPositive {n : Nat} (w : Word n) : Bool :=
  match minGenIndex w with
  | none => false
  | some m => allMinSign m .positive w

/-- Check whether `w` is `σ`-negative: nonempty, and its smallest generator index appears
exclusively with `.negative` sign. -/
@[expose] def isSigmaNegative {n : Nat} (w : Word n) : Bool :=
  match minGenIndex w with
  | none => false
  | some m => allMinSign m .negative w

/-- Compute the Dehornoy linear-order sign of `w` (`some 0` if trivial, `some 1` if `1 <_D w`,
`some (-1)` if `w <_D 1`, or `none` if `fuel` steps did not reach a handle-free form). -/
@[expose] def dehornoySign {n : Nat} (fuel : Nat) (w : Word n) : Option Int :=
  let r := handleReduce fuel w
  if r.isEmpty then some 0
  else if isHandleFree r then
    if isSigmaPositive r then some 1
    else if isSigmaNegative r then some (-1)
    else none
  else none

private theorem minIndexAux_le_cur {n : Nat} :
    ∀ (w : Word n) (cur : Nat), minIndexAux w cur ≤ cur
  | [], cur => Nat.le_refl cur
  | g :: rest, cur => by
      unfold minIndexAux
      have hRec := minIndexAux_le_cur rest (if g.index.val < cur then g.index.val else cur)
      by_cases hLt : g.index.val < cur
      · rw [ite_eq_left hLt] at hRec ⊢; omega0
      · rw [ite_eq_right hLt] at hRec ⊢; exact hRec

private theorem minIndexAux_le_mem {n : Nat} :
    ∀ (w : Word n) (cur : Nat) (x : Generator n), x ∈ w → minIndexAux w cur ≤ x.index.val
  | [], _, _, hMem => by cases hMem
  | g :: rest, cur, x, hMem => by
      unfold minIndexAux
      cases hMem with
      | head =>
          have hRec := minIndexAux_le_cur rest (if g.index.val < cur then g.index.val else cur)
          by_cases hLt : g.index.val < cur
          · rw [ite_eq_left hLt] at hRec ⊢; exact hRec
          · rw [ite_eq_right hLt] at hRec ⊢; omega0
      | tail _ hIn =>
          exact minIndexAux_le_mem rest _ x hIn

private def firstMinSign {n : Nat} (m : Nat) : Word n → Option CrossingSign
  | [] => none
  | y :: ys => if y.index.val = m then some y.sign else firstMinSign m ys

private theorem scanRev_isSome_of_opp_sign {n : Nat} (m : Nat) (x : Generator n) (hx : x.index.val = m) :
    ∀ (revPre midAcc : Word n),
      (∀ y, y ∈ revPre → m ≤ y.index.val) →
      firstMinSign m revPre = some x.sign.reverse →
      ∃ res, scanRev x revPre midAcc = some res
  | [], _, _, hFirst => by cases hFirst
  | y :: ys, midAcc, hGe, hFirst => by
      change (if y.index.val = m then some y.sign else firstMinSign m ys) = some x.sign.reverse at hFirst
      change ∃ res, (if y = x.reverse then some (ys.reverse, midAcc)
        else if x.index.val < y.index.val then scanRev x ys (y :: midAcc)
        else none) = some res
      by_cases hyM : y.index.val = m
      · rw [ite_eq_left hyM] at hFirst
        have hSign : y.sign = x.sign.reverse := Option.some.inj hFirst
        have hEq : y = x.reverse := by
          cases y with
          | mk yi ys' =>
              cases x with
              | mk xi xs' =>
                  dsimp only at hyM hx hSign
                  have hIdx : yi = xi := Fin.ext (hyM.trans hx.symm)
                  rw [hIdx, hSign]; rfl
        rw [ite_eq_left hEq]
        exact ⟨(ys.reverse, midAcc), rfl⟩
      · rw [ite_eq_right hyM] at hFirst
        have hNe : y ≠ x.reverse := fun hEq => hyM (by rw [hEq]; exact hx)
        have hGt : x.index.val < y.index.val := by
          rw [hx]
          rcases Nat.eq_or_lt_of_le (hGe y (.head ys)) with hE | hL
          · exact False.elim (hyM hE.symm)
          · exact hL
        rw [ite_eq_right hNe, ite_eq_left hGt]
        exact scanRev_isSome_of_opp_sign m x hx ys (y :: midAcc)
          (fun z hz => hGe z (.tail y hz)) hFirst

private theorem allMinSign_of_findHandleAux_none {n : Nat} (m : Nat) (s : CrossingSign) :
    ∀ (suf revPre : Word n),
      findHandleAux revPre suf = none →
      (∀ y, y ∈ revPre → m ≤ y.index.val) →
      (∀ y, y ∈ suf → m ≤ y.index.val) →
      firstMinSign m revPre = some s →
      allMinSign m s suf = true
  | [], _, _, _, _, _ => rfl
  | x :: rest, revPre, hNone, hPreGe, hSufGe, hFirst => by
      change (match scanRev x revPre [] with
        | some (pre, mid) => some (pre, x.reverse, mid, rest)
        | none => findHandleAux (x :: revPre) rest) = none at hNone
      cases hScan : scanRev x revPre [] with
      | some p => rw [hScan] at hNone; cases hNone
      | none =>
          rw [hScan] at hNone
          have hPreGe' : ∀ y, y ∈ x :: revPre → m ≤ y.index.val := fun y hy => by
            cases hy with
            | head => exact hSufGe x (.head rest)
            | tail _ hIn => exact hPreGe y hIn
          have hSufGe' : ∀ y, y ∈ rest → m ≤ y.index.val := fun y hy => hSufGe y (.tail x hy)
          change ((if x.index.val = m then decide (x.sign = s) else true) && allMinSign m s rest) = true
          by_cases hxM : x.index.val = m
          · rw [ite_eq_left hxM]
            have hSignEq : x.sign = s := by
              cases hxs : x.sign <;> cases hs : s
              · rfl
              · rw [hs] at hFirst
                have hRev : x.sign.reverse = .negative := by rw [hxs]; rfl
                rw [← hRev] at hFirst
                rcases scanRev_isSome_of_opp_sign m x hxM revPre [] hPreGe hFirst with ⟨res, hSome⟩
                rw [hScan] at hSome; cases hSome
              · rw [hs] at hFirst
                have hRev : x.sign.reverse = .positive := by rw [hxs]; rfl
                rw [← hRev] at hFirst
                rcases scanRev_isSome_of_opp_sign m x hxM revPre [] hPreGe hFirst with ⟨res, hSome⟩
                rw [hScan] at hSome; cases hSome
              · rfl
            have hFirst' : firstMinSign m (x :: revPre) = some s := by
              change (if x.index.val = m then some x.sign else firstMinSign m revPre) = some s
              rw [ite_eq_left hxM, hSignEq]
            have hRec := allMinSign_of_findHandleAux_none m s rest (x :: revPre) hNone hPreGe' hSufGe' hFirst'
            rw [decide_eq_true hSignEq, hRec]; rfl
          · rw [ite_eq_right hxM]
            have hFirst' : firstMinSign m (x :: revPre) = some s := by
              change (if x.index.val = m then some x.sign else firstMinSign m revPre) = some s
              rw [ite_eq_right hxM]; exact hFirst
            exact allMinSign_of_findHandleAux_none m s rest (x :: revPre) hNone hPreGe' hSufGe' hFirst'

private theorem allMinSign_dichotomy_aux {n : Nat} (m : Nat) :
    ∀ (suf revPre : Word n),
      findHandleAux revPre suf = none →
      (∀ y, y ∈ revPre → m ≤ y.index.val) →
      (∀ y, y ∈ suf → m ≤ y.index.val) →
      firstMinSign m revPre = none →
      allMinSign m .positive suf = true ∨ allMinSign m .negative suf = true
  | [], _, _, _, _, _ => Or.inl rfl
  | x :: rest, revPre, hNone, hPreGe, hSufGe, hFirst => by
      change (match scanRev x revPre [] with
        | some (pre, mid) => some (pre, x.reverse, mid, rest)
        | none => findHandleAux (x :: revPre) rest) = none at hNone
      cases hScan : scanRev x revPre [] with
      | some p => rw [hScan] at hNone; cases hNone
      | none =>
          rw [hScan] at hNone
          have hPreGe' : ∀ y, y ∈ x :: revPre → m ≤ y.index.val := fun y hy => by
            cases hy with
            | head => exact hSufGe x (.head rest)
            | tail _ hIn => exact hPreGe y hIn
          have hSufGe' : ∀ y, y ∈ rest → m ≤ y.index.val := fun y hy => hSufGe y (.tail x hy)
          by_cases hxM : x.index.val = m
          · have hFirst' : firstMinSign m (x :: revPre) = some x.sign := by
              change (if x.index.val = m then some x.sign else firstMinSign m revPre) = some x.sign
              rw [ite_eq_left hxM]
            have hAll := allMinSign_of_findHandleAux_none m x.sign rest (x :: revPre) hNone hPreGe' hSufGe' hFirst'
            cases hxs : x.sign with
            | positive =>
                left
                rw [hxs] at hAll
                change ((if x.index.val = m then decide (x.sign = .positive) else true) &&
                  allMinSign m .positive rest) = true
                rw [ite_eq_left hxM, hxs, decide_eq_true rfl, hAll]; rfl
            | negative =>
                right
                rw [hxs] at hAll
                change ((if x.index.val = m then decide (x.sign = .negative) else true) &&
                  allMinSign m .negative rest) = true
                rw [ite_eq_left hxM, hxs, decide_eq_true rfl, hAll]; rfl
          · have hFirst' : firstMinSign m (x :: revPre) = none := by
              change (if x.index.val = m then some x.sign else firstMinSign m revPre) = none
              rw [ite_eq_right hxM]; exact hFirst
            rcases allMinSign_dichotomy_aux m rest (x :: revPre) hNone hPreGe' hSufGe' hFirst' with hP | hN
            · left
              change ((if x.index.val = m then decide (x.sign = .positive) else true) &&
                allMinSign m .positive rest) = true
              rw [ite_eq_right hxM]; exact hP
            · right
              change ((if x.index.val = m then decide (x.sign = .negative) else true) &&
                allMinSign m .negative rest) = true
              rw [ite_eq_right hxM]; exact hN

/-- **Dehornoy handle-free trichotomy**: every handle-free braid word is empty, `σ`-positive,
or `σ`-negative. -/
theorem isHandleFree_trichotomy {n : Nat} {w : Word n} (hFree : isHandleFree w = true) :
    w = [] ∨ isSigmaPositive w = true ∨ isSigmaNegative w = true := by
  cases w with
  | nil => exact Or.inl rfl
  | cons g rest =>
      right
      have hNone : findHandleAux [] (g :: rest) = none := by
        unfold isHandleFree findHandle at hFree
        cases hF : findHandleAux [] (g :: rest) with
        | none => rfl
        | some _ => rw [hF] at hFree; cases hFree
      let m := minIndexAux rest g.index.val
      have hAllGe : ∀ y, y ∈ g :: rest → m ≤ y.index.val := fun y hy => by
        cases hy with
        | head => exact minIndexAux_le_cur rest g.index.val
        | tail _ hIn => exact minIndexAux_le_mem rest g.index.val y hIn
      have hDich := allMinSign_dichotomy_aux m (g :: rest) [] hNone (fun _ h => by cases h) hAllGe rfl
      exact hDich

/-- Whenever `handleReduce fuel w` is handle-free, `dehornoySign fuel w` always returns a
definite sign (`some 0`, `some 1`, or `some (-1)`). -/
theorem dehornoySign_isSome_of_handleFree {n : Nat} (fuel : Nat) (w : Word n)
    (hFree : isHandleFree (handleReduce fuel w) = true) :
    (dehornoySign fuel w).isSome = true := by
  unfold dehornoySign
  dsimp only
  rcases isHandleFree_trichotomy hFree with hNil | hPos | hNeg
  · rw [hNil]; rfl
  · by_cases hEmp : (handleReduce fuel w).isEmpty = true
    · rw [ite_eq_left hEmp]; rfl
    · rw [ite_eq_right hEmp, ite_eq_left hFree, ite_eq_left hPos]; rfl
  · by_cases hEmp : (handleReduce fuel w).isEmpty = true
    · rw [ite_eq_left hEmp]; rfl
    · rw [ite_eq_right hEmp, ite_eq_left hFree]
      by_cases hPos : isSigmaPositive (handleReduce fuel w) = true
      · rw [ite_eq_left hPos]; rfl
      · rw [ite_eq_right hPos, ite_eq_left hNeg]; rfl

/-! ## Constructive decision certificate for the braid word problem -/

set_option genInjectivity false in
/-- Typed obstruction witness explaining why two braid words are not Artin-equivalent. -/
inductive BraidObstruction (n : Nat) where
  /-- The two words have distinct integer writhes. -/
  | writhe (w1 w2 : Int)
  /-- The two words send strand `strand` to distinct images under their endpoint permutations. -/
  | permutation (strand : Fin n) (img1 img2 : Fin n)
  /-- The two words have distinct reduced Burau representation matrices. -/
  | reducedBurau
  /-- The two words have distinct images in the Iwahori–Hecke algebra `H_n(v, z)`. -/
  | heckeAlgebra

set_option genInjectivity false in
/-- Constructive decision certificate for the braid word problem `Artin.Equivalent w₁ w₂`. -/
inductive BraidWordCert {n : Nat} (w₁ w₂ : Word n) where
  /-- Certified Artin equivalence witness from handle reduction. -/
  | equal (proof : Artin.Equivalent w₁ w₂)
  /-- Certified non-equivalence proof paired with its separating invariant witness. -/
  | notEqual (refutation : ¬ Artin.Equivalent w₁ w₂) (obstruction : BraidObstruction n)
  /-- Neither equivalence nor separation was proved within the finite step budget. -/
  | inconclusive (fuel : Nat) (residual : Word n)

/-- Search `0 .. k - 1` for a strand `i : Fin n` where `w₁` and `w₂` induce distinct images. -/
@[expose] def findPermDiffAux {n : Nat} (w₁ w₂ : Word n) :
    (k : Nat) → k ≤ n → Option { i : Fin n // w₁.permutation.forward i ≠ w₂.permutation.forward i }
  | 0, _ => none
  | k + 1, hk =>
      let i : Fin n := ⟨k, hk⟩
      if hNe : w₁.permutation.forward i ≠ w₂.permutation.forward i then
        some ⟨i, hNe⟩
      else
        findPermDiffAux w₁ w₂ k (Nat.le_of_succ_le hk)

/-- Executable constructive braid word problem checker:
1. Checks fast complete Artin obstructions (writhe, strand permutation, reduced Burau matrix,
   Iwahori–Hecke algebra) to produce certified `notEqual` proofs immediately.
2. Runs Dehornoy handle reduction on `w₁ ++ w₂.inverse` up to `fuel` steps to produce a
   certified `Artin.Equivalent w₁ w₂` proof whenever reduction reaches `[]`.
3. Otherwise returns an honest `inconclusive` certificate retaining the reduced residual. -/
@[expose] def checkBraidEqual {n : Nat} (fuel : Nat) (w₁ w₂ : Word n) : BraidWordCert w₁ w₂ :=
  if hWr : w₁.writhe ≠ w₂.writhe then
    .notEqual (fun hEq => hWr (Artin.Equivalent.writhe_eq hEq))
      (.writhe w₁.writhe w₂.writhe)
  else
    match findPermDiffAux w₁ w₂ n (Nat.le_refl n) with
    | some ⟨i, hNe⟩ =>
        .notEqual (fun hEq => hNe (Artin.Equivalent.permutationSame hEq i))
          (.permutation i (w₁.permutation.forward i) (w₂.permutation.forward i))
    | none =>
        if hBur : (reducedBurau w₁).rows ≠ (reducedBurau w₂).rows then
          .notEqual (fun hEq => hBur (congrArg Mat.rows (reducedBurau_artin hEq)))
            .reducedBurau
        else if hHec : (braidHecke w₁).terms ≠ (braidHecke w₂).terms then
          .notEqual (fun hEq => hHec (congrArg HeckeElem.terms (braidHecke_artin hEq)))
            .heckeAlgebra
        else
          let r := handleReduce fuel (w₁ ++ Word.inverse w₂)
          if hEmpty : r = [] then
            .equal (artin_of_handleReduce_empty hEmpty)
          else
            .inconclusive fuel r

end

end Purelib.Topology.Knot.Braid.WordProblem
