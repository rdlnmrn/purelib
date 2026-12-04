module

public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.PositiveBand.Basic
public import Purelib.Topology.Knot.Braid.Word.Basic
public import Purelib.Topology.Knot.Braid.Word.Power
public import Purelib.Topology.Knot.Braid.Word.Writhe
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Append
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Garside fundamental braid `Δ_n` and centrality of the full twist `Δ_n² ∈ Z(B_n)`

Constructs Garside's half-twist fundamental braid `halfTwist n : Word n` (`Δ_n`) and full twist
`fullTwist n : Word n` (`Δ_n²`) for arbitrary strand count `n : Nat`, together with the `180°`
braid-flip involution `garsideFlip : Generator n → Generator n` (`σ_i^ε ↦ σ_{n-2-i}^ε`).

Proves constructively with zero axioms, for **every** `n : Nat`:
- `halfTwist_conj`: `Artin.Equivalent (halfTwist n ++ [g]) ([garsideFlip g] ++ halfTwist n)`
  for every signed generator `g : Generator n`,
- `fullTwist_central`: `Artin.Equivalent (fullTwist n ++ w) (w ++ fullTwist n)`
  for every braid word `w : Word n` (`Δ_n² ∈ Z(B_n)`),
- `halfTwist_permutation`: `halfTwist n` induces the order-reversing involution `i ↦ n - 1 - i`,
- `fullTwist_isPure`: `fullTwist n` induces the identity permutation (`Δ_n² ∈ P_n`).
-/

namespace Purelib.Topology.Knot.Braid.Garside

open Purelib.Data.List
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin

public section

/-! ## Elementary sweeps, `garsideFlip`, `halfTwist`, and `fullTwist` -/

/-- `180°` braid-diagram flip involution `σ_i^ε ↦ σ_{n - 2 - i}^ε`. -/
@[expose] def garsideFlip {n : Nat} (g : Generator n) : Generator n :=
  ⟨⟨n - 2 - g.index.val, by have := g.index.isLt; omega0⟩, g.sign⟩

/-- `garsideFlip` is an involution on `Generator n`. -/
theorem garsideFlip_involutive {n : Nat} (g : Generator n) :
    garsideFlip (garsideFlip g) = g := by
  cases g with
  | mk idx s =>
      cases idx with
      | mk v hv =>
          unfold garsideFlip
          dsimp only
          have hEq : n - 2 - (n - 2 - v) = v := by omega0
          congr 1
          exact Fin.ext hEq

/-- Shift a generator's index up by `+1` when `g.index + 1 < n - 1`. -/
private def shiftGenUp {n : Nat} (g : Generator n) (h : g.index.val + 1 < n - 1) : Generator n :=
  ⟨⟨g.index.val + 1, h⟩, g.sign⟩

/-- Ascending sweep `[σ_{start}, σ_{start+1}, ..., σ_{start + len - 1}]` (positive crossings). -/
@[expose] def sweepUpFrom {n : Nat} : (start len : Nat) → start + len ≤ n - 1 → Word n
  | _, 0, _ => []
  | start, len + 1, h =>
      ⟨⟨start, by omega0⟩, .positive⟩ :: sweepUpFrom (start + 1) len (by omega0)

/-- Partial Garside half-twist `Δ_m` embedded on the first `m` strands of `Word n` (`m ≤ n`),
starting at strand offset `off` (`off + m ≤ n`). -/
@[expose] def halfTwistAt {n : Nat} (off : Nat) : (m : Nat) → off + m ≤ n → Word n
  | 0, _ => []
  | 1, _ => []
  | m + 2, h =>
      sweepUpFrom off (m + 1) (by omega0) ++ halfTwistAt off (m + 1) (by omega0)

/-- **Garside fundamental half-twist braid `Δ_n`** on `n` strands. -/
@[expose] def halfTwist (n : Nat) : Word n :=
  halfTwistAt 0 n (by omega0)

/-- **Garside full twist braid `Δ_n² = Δ_n · Δ_n`** on `n` strands. -/
@[expose] def fullTwist (n : Nat) : Word n :=
  halfTwist n ++ halfTwist n

/-! ## Signed adjacent Artin conjugation lemma -/

/-- For ANY crossing sign `ε`, `[σ_i, σ_{i+1}, σ_i^ε] ≡ [σ_{i+1}^ε, σ_i, σ_{i+1}]`. -/
private theorem pos_pos_signed_artin {n : Nat} (idx : Fin (n - 2)) (s : CrossingSign) :
    Artin.Equivalent
      [Artin.Generator.lower idx .positive, Artin.Generator.upper idx .positive,
       Artin.Generator.lower idx s]
      [Artin.Generator.upper idx s, Artin.Generator.lower idx .positive,
       Artin.Generator.upper idx .positive] := by
  cases s with
  | positive =>
      exact Artin.Equivalent.step (Artin.Rewrite.artin [] [] idx .positive)
  | negative =>
      let a := Artin.Generator.lower idx .positive
      let b := Artin.Generator.upper idx .positive
      have haRev : Artin.Generator.lower idx .negative = a.reverse := rfl
      have hbRev : Artin.Generator.upper idx .negative = b.reverse := rfl
      rw [haRev, hbRev]
      -- [a, b, a⁻¹] ≡ [b⁻¹, b, a, b, a⁻¹] ≡ [b⁻¹, a, b, a, a⁻¹] ≡ [b⁻¹, a, b]
      have hCancelB : Artin.Equivalent [] [b.reverse, b] := by
        have h := Artin.Equivalent.step (Artin.Rewrite.cancel [] [] b.reverse)
        rw [Generator.reverse_reverse] at h
        exact Artin.Equivalent.symm h
      have h1 : Artin.Equivalent [a, b, a.reverse] ([b.reverse, b] ++ [a, b, a.reverse]) :=
        hCancelB.append_right [a, b, a.reverse]
      have h2 : Artin.Equivalent ([b.reverse] ++ [b, a, b] ++ [a.reverse])
          ([b.reverse] ++ [a, b, a] ++ [a.reverse]) :=
        Artin.Equivalent.symm
          (Artin.Equivalent.step (Artin.Rewrite.artin [b.reverse] [a.reverse] idx .positive))
      have h3 : Artin.Equivalent ([b.reverse, a, b] ++ [a, a.reverse] ++ [])
          ([b.reverse, a, b] ++ []) :=
        Artin.Equivalent.step (Artin.Rewrite.cancel [b.reverse, a, b] [] a)
      rw [Append.append_nil, Append.append_nil] at h3
      exact Artin.Equivalent.trans h1 (Artin.Equivalent.trans h2 h3)

/-- For ANY crossing sign `ε`, `[σ_{i+1}, σ_i, σ_{i+1}^ε] ≡ [σ_i^ε, σ_{i+1}, σ_i]`. -/
private theorem pos_pos_signed_artin_down {n : Nat} (idx : Fin (n - 2)) (s : CrossingSign) :
    Artin.Equivalent
      [Artin.Generator.upper idx .positive, Artin.Generator.lower idx .positive,
       Artin.Generator.upper idx s]
      [Artin.Generator.lower idx s, Artin.Generator.upper idx .positive,
       Artin.Generator.lower idx .positive] := by
  cases s with
  | positive =>
      exact Artin.Equivalent.symm (Artin.Equivalent.step (Artin.Rewrite.artin [] [] idx .positive))
  | negative =>
      let a := Artin.Generator.lower idx .positive
      let b := Artin.Generator.upper idx .positive
      have haRev : Artin.Generator.lower idx .negative = a.reverse := rfl
      have hbRev : Artin.Generator.upper idx .negative = b.reverse := rfl
      rw [haRev, hbRev]
      -- [b, a, b⁻¹] ≡ [a⁻¹, a, b, a, b⁻¹] ≡ [a⁻¹, b, a, b, b⁻¹] ≡ [a⁻¹, b, a]
      have hCancelA : Artin.Equivalent [] [a.reverse, a] := by
        have h := Artin.Equivalent.step (Artin.Rewrite.cancel [] [] a.reverse)
        rw [Generator.reverse_reverse] at h
        exact Artin.Equivalent.symm h
      have h1 : Artin.Equivalent [b, a, b.reverse] ([a.reverse, a] ++ [b, a, b.reverse]) :=
        hCancelA.append_right [b, a, b.reverse]
      have h2 : Artin.Equivalent ([a.reverse] ++ [a, b, a] ++ [b.reverse])
          ([a.reverse] ++ [b, a, b] ++ [b.reverse]) :=
        Artin.Equivalent.step (Artin.Rewrite.artin [a.reverse] [b.reverse] idx .positive)
      have h3 : Artin.Equivalent ([a.reverse, b, a] ++ [b, b.reverse] ++ [])
          ([a.reverse, b, a] ++ []) :=
        Artin.Equivalent.step (Artin.Rewrite.cancel [a.reverse, b, a] [] b)
      rw [Append.append_nil, Append.append_nil] at h3
      exact Artin.Equivalent.trans h1 (Artin.Equivalent.trans h2 h3)

/-! ## Far-commutation and sweep-pushing lemmas -/

/-- A generator `g` commutes past `sweepUpFrom start len` whenever `g.index + 1 < start` or
`start + len < g.index`. -/
private theorem sweepUpFrom_far {n : Nat} (g : Generator n) :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1),
      (g.index.val + 1 < start ∨ start + len < g.index.val) →
      Artin.Equivalent (sweepUpFrom start len hB ++ [g]) ([g] ++ sweepUpFrom start len hB)
  | _, 0, _, _ => Artin.Equivalent.refl [g]
  | start, len + 1, hB, hFar => by
      let head : Generator n := ⟨⟨start, by omega0⟩, .positive⟩
      have hFarRest : g.index.val + 1 < start + 1 ∨ (start + 1) + len < g.index.val := by
        rcases hFar with h1 | h2
        · exact Or.inl (by omega0)
        · exact Or.inr (by omega0)
      have ih := sweepUpFrom_far g (start + 1) len (by omega0) hFarRest
      have hStep1 : Artin.Equivalent ([head] ++ (sweepUpFrom (start + 1) len (by omega0) ++ [g]))
          ([head] ++ ([g] ++ sweepUpFrom (start + 1) len (by omega0))) :=
        ih.append_left [head]
      have hHeadFar : head.index.val + 1 < g.index.val ∨ g.index.val + 1 < head.index.val := by
        rcases hFar with h1 | h2
        · exact Or.inr (by change g.index.val + 1 < start; exact h1)
        · exact Or.inl (by change start + 1 < g.index.val; omega0)
      have hStep2 : Artin.Equivalent ([head, g] ++ sweepUpFrom (start + 1) len (by omega0))
          ([g, head] ++ sweepUpFrom (start + 1) len (by omega0)) :=
        (Artin.Equivalent.step (Artin.Rewrite.far [] [] head g hHeadFar)).append_right _
      exact Artin.Equivalent.trans hStep1 hStep2

/-- Ascending sweep push: for `start ≤ g.index` and `g.index + 1 < start + len`, pushing `g`
leftwards across `sweepUpFrom start len` shifts `g`'s index up by `+1`. -/
private theorem sweepUpFrom_push {n : Nat} :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1) (g : Generator n)
      (_hLo : start ≤ g.index.val) (hHi : g.index.val + 1 < start + len),
      Artin.Equivalent
        (sweepUpFrom start len hB ++ [g])
        ([shiftGenUp g (by omega0)] ++ sweepUpFrom start len hB)
  | _, 0, _, _, _, hHi => False.elim (by omega0)
  | _, 1, _, _, hLo, hHi => False.elim (by omega0)
  | start, len + 2, hB, g, hLo, hHi => by
      by_cases hEq : g.index.val = start
      · -- g is at `start`: push g left past tail (indices ≥ start + 2), then apply Artin at (start, start+1)
        have hTailFar : g.index.val + 1 < start + 2 ∨ (start + 2) + len < g.index.val :=
          Or.inl (by omega0)
        have hFarStep := sweepUpFrom_far g (start + 2) len (by omega0) hTailFar
        let idx : Fin (n - 2) := ⟨start, by omega0⟩
        have hHeadEq : (⟨⟨start, by omega0⟩, .positive⟩ : Generator n) =
            Artin.Generator.lower idx .positive := rfl
        have hNextEq : (⟨⟨start + 1, by omega0⟩, .positive⟩ : Generator n) =
            Artin.Generator.upper idx .positive := rfl
        have hgEq : g = Artin.Generator.lower idx g.sign := by
          cases g with
          | mk gi gs =>
              cases gi with
              | mk gv hgv =>
                  have hv : gv = start := hEq
                  subst hv
                  rfl
        have hShiftEq : shiftGenUp g (by omega0) = Artin.Generator.upper idx g.sign := by
          cases g with
          | mk gi gs =>
              cases gi with
              | mk gv hgv =>
                  have hv : gv = start := hEq
                  subst hv
                  rfl
        have h1 : Artin.Equivalent
            ([Artin.Generator.lower idx .positive, Artin.Generator.upper idx .positive] ++
              (sweepUpFrom (start + 2) len (by omega0) ++ [g]))
            ([Artin.Generator.lower idx .positive, Artin.Generator.upper idx .positive] ++
              ([g] ++ sweepUpFrom (start + 2) len (by omega0))) :=
          hFarStep.append_left _
        let s := g.sign
        have h2 : Artin.Equivalent
            ([Artin.Generator.lower idx .positive, Artin.Generator.upper idx .positive, g] ++
              sweepUpFrom (start + 2) len (by omega0))
            ([shiftGenUp g (by omega0), Artin.Generator.lower idx .positive,
              Artin.Generator.upper idx .positive] ++
              sweepUpFrom (start + 2) len (by omega0)) := by
          have hStep := (pos_pos_signed_artin idx s).append_right
            (sweepUpFrom (start + 2) len (by omega0))
          rw [← hgEq, ← hShiftEq] at hStep
          exact hStep
        exact Artin.Equivalent.trans h1 h2
      · -- g.index > start: recurse on tail `sweepUpFrom (start + 1) (len + 1)`, commute `shiftGenUp g` past `σ_start`
        have ih := sweepUpFrom_push (start + 1) (len + 1) (by omega0) g (by omega0) (by omega0)
        let head : Generator n := ⟨⟨start, by omega0⟩, .positive⟩
        have h1 : Artin.Equivalent
            ([head] ++ (sweepUpFrom (start + 1) (len + 1) (by omega0) ++ [g]))
            ([head] ++ ([shiftGenUp g (by omega0)] ++ sweepUpFrom (start + 1) (len + 1) (by omega0))) :=
          ih.append_left [head]
        have hFarHead : head.index.val + 1 < (shiftGenUp g (by omega0)).index.val ∨
            (shiftGenUp g (by omega0)).index.val + 1 < head.index.val :=
          Or.inl (by change start + 1 < g.index.val + 1; omega0)
        have h2 : Artin.Equivalent
            ([head, shiftGenUp g (by omega0)] ++ sweepUpFrom (start + 1) (len + 1) (by omega0))
            ([shiftGenUp g (by omega0), head] ++ sweepUpFrom (start + 1) (len + 1) (by omega0)) :=
          (Artin.Equivalent.step (Artin.Rewrite.far [] [] head _ hFarHead)).append_right _
        exact Artin.Equivalent.trans h1 h2

/-- Descending sweep `[σ_{off + len - 1}, ..., σ_{off}]` starting at offset `off`. -/
private def sweepDownAt {n : Nat} (off : Nat) : (len : Nat) → off + len ≤ n - 1 → Word n
  | 0, _ => []
  | len + 1, h =>
      ⟨⟨off + len, by omega0⟩, .positive⟩ :: sweepDownAt off len (by omega0)

/-- A generator `g` commutes past `sweepDownAt off len` whenever `g.index + 1 < off` or
`off + len < g.index`. -/
private theorem sweepDownAt_far {n : Nat} (g : Generator n) (off : Nat) :
    ∀ (len : Nat) (hB : off + len ≤ n - 1),
      (g.index.val + 1 < off ∨ off + len < g.index.val) →
      Artin.Equivalent (sweepDownAt off len hB ++ [g]) ([g] ++ sweepDownAt off len hB)
  | 0, _, _ => Artin.Equivalent.refl [g]
  | len + 1, hB, hFar => by
      let head : Generator n := ⟨⟨off + len, by omega0⟩, .positive⟩
      have hFarRest : g.index.val + 1 < off ∨ off + len < g.index.val := by
        rcases hFar with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by omega0)
      have ih := sweepDownAt_far g off len (by omega0) hFarRest
      have h1 := ih.append_left [head]
      have hHeadFar : head.index.val + 1 < g.index.val ∨ g.index.val + 1 < head.index.val := by
        rcases hFar with h1 | h2
        · exact Or.inr (by change g.index.val + 1 < off + len; omega0)
        · exact Or.inl (by change off + len + 1 < g.index.val; omega0)
      have h2 := (Artin.Equivalent.step (Artin.Rewrite.far [] [] head g hHeadFar)).append_right
        (sweepDownAt off len (by omega0))
      exact Artin.Equivalent.trans h1 h2

/-- Shift a generator's index down by `-1` when `0 < g.index`. -/
private def shiftGenDown {n : Nat} (g : Generator n) (h : 0 < g.index.val) : Generator n :=
  ⟨⟨g.index.val - 1, by have := g.index.isLt; omega0⟩, g.sign⟩

/-- Descending sweep push: for `off < g.index` and `g.index < off + len`, pushing `g` leftwards
across `sweepDownAt off len` shifts `g`'s index down by `-1`. -/
private theorem sweepDownAt_push {n : Nat} (off : Nat) :
    ∀ (len : Nat) (hB : off + len ≤ n - 1) (g : Generator n)
      (hLo : off < g.index.val) (_hHi : g.index.val < off + len),
      Artin.Equivalent
        (sweepDownAt off len hB ++ [g])
        ([shiftGenDown g (by omega0)] ++ sweepDownAt off len hB)
  | 0, _, _, _, hHi => False.elim (by omega0)
  | 1, _, _, hLo, hHi => False.elim (by omega0)
  | len + 2, hB, g, hLo, hHi => by
      by_cases hTop : g.index.val = off + len + 1
      · -- g is at top `off + len + 1`: push left past tail `sweepDownAt off len`, apply Artin at top pair
        have hTailFar : g.index.val + 1 < off ∨ off + len < g.index.val :=
          Or.inr (by omega0)
        have hFarStep := sweepDownAt_far g off len (by omega0) hTailFar
        let idx : Fin (n - 2) := ⟨off + len, by omega0⟩
        have hgEq : g = Artin.Generator.upper idx g.sign := by
          cases g with
          | mk gi gs =>
              cases gi with
              | mk gv hgv =>
                  have hv : gv = off + len + 1 := hTop
                  subst hv
                  rfl
        have hShiftEq : shiftGenDown g (by omega0) = Artin.Generator.lower idx g.sign := by
          cases g with
          | mk gi gs =>
              cases gi with
              | mk gv hgv =>
                  have hv : gv = off + len + 1 := hTop
                  subst hv
                  rfl
        have h1 : Artin.Equivalent
            ([Artin.Generator.upper idx .positive, Artin.Generator.lower idx .positive] ++
              (sweepDownAt off len (by omega0) ++ [g]))
            ([Artin.Generator.upper idx .positive, Artin.Generator.lower idx .positive] ++
              ([g] ++ sweepDownAt off len (by omega0))) :=
          hFarStep.append_left _
        let s := g.sign
        have h2 : Artin.Equivalent
            ([Artin.Generator.upper idx .positive, Artin.Generator.lower idx .positive, g] ++
              sweepDownAt off len (by omega0))
            ([shiftGenDown g (by omega0), Artin.Generator.upper idx .positive,
              Artin.Generator.lower idx .positive] ++
              sweepDownAt off len (by omega0)) := by
          have hStep := (pos_pos_signed_artin_down idx s).append_right
            (sweepDownAt off len (by omega0))
          rw [← hgEq, ← hShiftEq] at hStep
          exact hStep
        exact Artin.Equivalent.trans h1 h2
      · -- g.index < off + len + 1: recurse on tail `sweepDownAt off (len + 1)`, commute past top generator
        have ih := sweepDownAt_push off (len + 1) (by omega0) g hLo (by omega0)
        let head : Generator n := ⟨⟨off + len + 1, by omega0⟩, .positive⟩
        have h1 := ih.append_left [head]
        have hFarHead : head.index.val + 1 < (shiftGenDown g (by omega0)).index.val ∨
            (shiftGenDown g (by omega0)).index.val + 1 < head.index.val :=
          Or.inr (by change g.index.val - 1 + 1 < off + len + 1; omega0)
        have h2 := (Artin.Equivalent.step (Artin.Rewrite.far [] [] head _ hFarHead)).append_right
          (sweepDownAt off (len + 1) (by omega0))
        exact Artin.Equivalent.trans h1 h2

/-! ## Pushing words across sweeps and the dual factorization of `halfTwistAt` -/

/-- Shift every generator in a word up by `+1` (when every generator has index `< n - 2`). -/
private def shiftWordUp {n : Nat} : (w : Word n) → (∀ g ∈ w, g.index.val + 1 < n - 1) → Word n
  | [], _ => []
  | g :: rest, h =>
      shiftGenUp g (h g List.mem_cons_self) ::
        shiftWordUp rest (fun x hx => h x (List.mem_cons_of_mem g hx))

private theorem sweepUpFrom_mem_bounds {n : Nat} :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1) (g : Generator n),
      g ∈ sweepUpFrom start len hB → start ≤ g.index.val ∧ g.index.val < start + len
  | _, 0, _, _, hm => False.elim (by cases hm)
  | start, len + 1, hB, g, hm => by
      cases hm with
      | head => exact ⟨Nat.le_refl start, by dsimp only; omega0⟩
      | tail _ ht =>
          have ⟨h1, h2⟩ := sweepUpFrom_mem_bounds (start + 1) len (by omega0) g ht
          exact ⟨by omega0, by omega0⟩

private theorem halfTwistAt_mem_bounds {n : Nat} (off : Nat) :
    ∀ (m : Nat) (hB : off + m ≤ n) (g : Generator n),
      g ∈ halfTwistAt off m hB → off ≤ g.index.val ∧ g.index.val + 1 < off + m
  | 0, _, _, hm => False.elim (by cases hm)
  | 1, _, _, hm => False.elim (by cases hm)
  | m + 2, hB, g, hm => by
      change g ∈ sweepUpFrom off (m + 1) (by omega0) ++ halfTwistAt off (m + 1) (by omega0) at hm
      have hOr : ∀ {xs ys : Word n}, g ∈ xs ++ ys → g ∈ xs ∨ g ∈ ys := by
        intro xs
        induction xs with
        | nil => intro _ h; exact Or.inr h
        | cons x r ih =>
            intro ys h
            cases h with
            | head => exact Or.inl List.mem_cons_self
            | tail _ ht =>
                rcases ih ht with hL | hR
                · exact Or.inl (List.mem_cons_of_mem x hL)
                · exact Or.inr hR
      rcases hOr hm with hL | hR
      · have ⟨h1, h2⟩ := sweepUpFrom_mem_bounds off (m + 1) (by omega0) g hL
        exact ⟨h1, by omega0⟩
      · have ⟨h1, h2⟩ := halfTwistAt_mem_bounds off (m + 1) (by omega0) g hR
        exact ⟨h1, by omega0⟩

private theorem shiftWordUp_append {n : Nat} :
    ∀ (w₁ w₂ : Word n) (h₁ : ∀ g ∈ w₁, g.index.val + 1 < n - 1)
      (h₂ : ∀ g ∈ w₂, g.index.val + 1 < n - 1)
      (h₁₂ : ∀ g ∈ w₁ ++ w₂, g.index.val + 1 < n - 1),
      shiftWordUp (w₁ ++ w₂) h₁₂ = shiftWordUp w₁ h₁ ++ shiftWordUp w₂ h₂
  | [], _, _, _, _ => rfl
  | g :: rest, w₂, h₁, h₂, h₁₂ => by
      change shiftGenUp g _ :: shiftWordUp (rest ++ w₂) _ =
        shiftGenUp g _ :: (shiftWordUp rest _ ++ shiftWordUp w₂ h₂)
      congr 1
      exact shiftWordUp_append rest w₂
        (fun x hx => h₁ x (List.mem_cons_of_mem g hx)) h₂
        (fun x hx => h₁₂ x (List.mem_cons_of_mem g hx))

private theorem shiftWordUp_sweepUpFrom {n : Nat} :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1) (hB' : (start + 1) + len ≤ n - 1)
      (hMem : ∀ g ∈ sweepUpFrom start len hB, g.index.val + 1 < n - 1),
      shiftWordUp (sweepUpFrom start len hB) hMem = sweepUpFrom (start + 1) len hB'
  | _, 0, _, _, _ => rfl
  | start, len + 1, hB, hB', hMem => by
      change shiftGenUp ⟨⟨start, _⟩, .positive⟩ _ ::
          shiftWordUp (sweepUpFrom (start + 1) len _) _ =
        ⟨⟨start + 1, _⟩, .positive⟩ :: sweepUpFrom (start + 2) len _
      congr 1
      exact shiftWordUp_sweepUpFrom (start + 1) len (by omega0) (by omega0) _

private theorem shiftWordUp_halfTwistAt {n : Nat} (off : Nat) :
    ∀ (m : Nat) (hB : off + m ≤ n) (hB' : (off + 1) + m ≤ n)
      (hMem : ∀ g ∈ halfTwistAt off m hB, g.index.val + 1 < n - 1),
      shiftWordUp (halfTwistAt off m hB) hMem = halfTwistAt (off + 1) m hB'
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | m + 2, hB, hB', hMem => by
      have hSw : ∀ g : Generator n, g ∈ sweepUpFrom off (m + 1) (by omega0) →
          g.index.val + 1 < n - 1 := by
        intro g hg
        have ⟨_, h2⟩ := sweepUpFrom_mem_bounds off (m + 1) (by omega0) g hg
        omega0
      have hRec : ∀ g : Generator n, g ∈ halfTwistAt off (m + 1) (by omega0) →
          g.index.val + 1 < n - 1 := by
        intro g hg
        have ⟨_, h2⟩ := halfTwistAt_mem_bounds off (m + 1) (by omega0) g hg
        omega0
      change shiftWordUp (sweepUpFrom off (m + 1) _ ++ halfTwistAt off (m + 1) _) hMem =
        sweepUpFrom (off + 1) (m + 1) _ ++ halfTwistAt (off + 1) (m + 1) _
      rw [shiftWordUp_append _ _ hSw hRec hMem,
          shiftWordUp_sweepUpFrom off (m + 1) (by omega0) (by omega0) hSw,
          shiftWordUp_halfTwistAt off (m + 1) (by omega0) (by omega0) hRec]

/-- Pushing an entire bounded word `w` leftwards across `sweepUpFrom start len` shifts every
generator in `w` up by `+1`. -/
private theorem sweepUpFrom_push_word {n : Nat} (start len : Nat) (hB : start + len ≤ n - 1) :
    ∀ (w : Word n) (hMem : ∀ g ∈ w, start ≤ g.index.val ∧ g.index.val + 1 < start + len),
      Artin.Equivalent
        (sweepUpFrom start len hB ++ w)
        (shiftWordUp w (fun g hg => by have := (hMem g hg).2; omega0) ++ sweepUpFrom start len hB)
  | [], _ => by
      rw [Append.append_nil]
      exact Artin.Equivalent.refl _
  | g :: rest, hMem => by
      have hg := hMem g List.mem_cons_self
      have hRest : ∀ x ∈ rest, start ≤ x.index.val ∧ x.index.val + 1 < start + len :=
        fun x hx => hMem x (List.mem_cons_of_mem g hx)
      have h1 : Artin.Equivalent
          ((sweepUpFrom start len hB ++ [g]) ++ rest)
          (([shiftGenUp g (by omega0)] ++ sweepUpFrom start len hB) ++ rest) :=
        (sweepUpFrom_push start len hB g hg.1 hg.2).append_right rest
      have h2 : Artin.Equivalent
          ([shiftGenUp g (by omega0)] ++ (sweepUpFrom start len hB ++ rest))
          ([shiftGenUp g (by omega0)] ++
            (shiftWordUp rest (fun x hx => by have := (hRest x hx).2; omega0) ++
              sweepUpFrom start len hB)) :=
        (sweepUpFrom_push_word start len hB rest hRest).append_left [shiftGenUp g (by omega0)]
      rw [Append.append_assoc] at h1
      rw [← Append.append_assoc] at h2
      exact Artin.Equivalent.trans h1 h2

/-- Pushing `halfTwistAt off m` across `sweepUpFrom off m` shifts it up to `halfTwistAt (off + 1) m`. -/
private theorem sweepUpFrom_halfTwist_comm {n : Nat} (off m : Nat) (hB : off + (m + 1) ≤ n) :
    Artin.Equivalent (strands := n)
      (sweepUpFrom off m (by omega0) ++ halfTwistAt off m (by omega0))
      (halfTwistAt (off + 1) m (by omega0) ++ sweepUpFrom off m (by omega0)) := by
  have hMem : ∀ g : Generator n, g ∈ halfTwistAt off m (by omega0) →
      off ≤ g.index.val ∧ g.index.val + 1 < off + m :=
    fun g hg => halfTwistAt_mem_bounds off m (by omega0) g hg
  have hPush := sweepUpFrom_push_word off m (by omega0) (halfTwistAt off m (by omega0)) hMem
  rw [shiftWordUp_halfTwistAt off m (by omega0) (by omega0)] at hPush
  exact hPush

/-- Pushing a word `w` up-shifted across `sweepDownAt off len` shifts it back down. -/
private theorem sweepDownAt_push_word {n : Nat} (off len : Nat) (hB : off + len ≤ n - 1) :
    ∀ (w : Word n) (hMem : ∀ g ∈ w, off ≤ g.index.val ∧ g.index.val + 1 < off + len),
      Artin.Equivalent
        (sweepDownAt off len hB ++
          shiftWordUp w (fun g hg => by have := (hMem g hg).2; omega0))
        (w ++ sweepDownAt off len hB)
  | [], _ => by
      dsimp only [shiftWordUp]
      rw [Append.append_nil]
      exact Artin.Equivalent.refl _
  | g :: rest, hMem => by
      have hg := hMem g List.mem_cons_self
      have hRest : ∀ x ∈ rest, off ≤ x.index.val ∧ x.index.val + 1 < off + len :=
        fun x hx => hMem x (List.mem_cons_of_mem g hx)
      let gUp := shiftGenUp g (by omega0)
      have hDownUp : shiftGenDown gUp (by change 0 < g.index.val + 1; omega0) = g := by
        cases g with
        | mk gi gs =>
            cases gi with
            | mk gv hgv =>
                dsimp only [gUp, shiftGenDown, shiftGenUp]
                congr 1
      have h1 : Artin.Equivalent
          ((sweepDownAt off len hB ++ [gUp]) ++
            shiftWordUp rest (fun x hx => by have := (hRest x hx).2; omega0))
          (([g] ++ sweepDownAt off len hB) ++
            shiftWordUp rest (fun x hx => by have := (hRest x hx).2; omega0)) := by
        have hStep := sweepDownAt_push off len hB gUp (by change off < g.index.val + 1; omega0)
          (by change g.index.val + 1 < off + len; omega0)
        rw [hDownUp] at hStep
        exact hStep.append_right _
      have h2 : Artin.Equivalent
          ([g] ++ (sweepDownAt off len hB ++
            shiftWordUp rest (fun x hx => by have := (hRest x hx).2; omega0)))
          ([g] ++ (rest ++ sweepDownAt off len hB)) :=
        (sweepDownAt_push_word off len hB rest hRest).append_left [g]
      rw [Append.append_assoc] at h1
      rw [← Append.append_assoc] at h2
      exact Artin.Equivalent.trans h1 h2

private theorem sweepUpFrom_append_last {n : Nat} :
    ∀ (start len : Nat) (hB : start + (len + 1) ≤ n - 1),
      sweepUpFrom start (len + 1) hB =
        sweepUpFrom start len (by omega0) ++ [⟨⟨start + len, by omega0⟩, .positive⟩]
  | _, 0, _ => rfl
  | start, len + 1, hB => by
      change ⟨⟨start, _⟩, .positive⟩ :: sweepUpFrom (start + 1) (len + 1) _ =
        ⟨⟨start, _⟩, .positive⟩ ::
          (sweepUpFrom (start + 1) len _ ++ [⟨⟨start + (len + 1), _⟩, .positive⟩])
      congr 1
      have hRec := sweepUpFrom_append_last (n := n) (start + 1) len (by omega0)
      rw [hRec]
      have hEq : start + 1 + len = start + (len + 1) := by omega0
      congr 2
      exact congrArg (fun k => Generator.mk k .positive) (Fin.ext hEq)

/-- Dual factorization of `halfTwistAt`: `halfTwistAt off (m + 1) ≡ halfTwistAt off m ++ sweepDownAt off m`. -/
private theorem halfTwistAt_eq_right_sweepDown {n : Nat} (off : Nat) :
    ∀ (m : Nat) (hB : off + (m + 1) ≤ n),
      Artin.Equivalent
        (halfTwistAt off (m + 1) hB)
        (halfTwistAt off m (by omega0) ++ sweepDownAt off m (by omega0))
  | 0, _ => Artin.Equivalent.refl []
  | 1, _ => Artin.Equivalent.refl _
  | m + 2, hB => by
      -- halfTwistAt off (m + 3) = sweepUpFrom off (m + 2) ++ halfTwistAt off (m + 2)
      -- ≡ sweepUpFrom off (m + 2) ++ (halfTwistAt off (m + 1) ++ sweepDownAt off (m + 1))
      -- ≡ (halfTwistAt (off + 1) (m + 1) ++ sweepUpFrom off (m + 2)) ++ sweepDownAt off (m + 1)
      -- = (halfTwistAt (off + 1) (m + 1) ++ sweepUpFrom off (m + 1)) ++ sweepDownAt off (m + 2)
      -- ≡ halfTwistAt off (m + 2) ++ sweepDownAt off (m + 2)
      have ih := halfTwistAt_eq_right_sweepDown (n := n) off (m + 1) (by omega0)
      have h1 : Artin.Equivalent (strands := n)
          (sweepUpFrom off (m + 2) (by omega0) ++ halfTwistAt off (m + 2) (by omega0))
          (sweepUpFrom off (m + 2) (by omega0) ++
            (halfTwistAt off (m + 1) (by omega0) ++ sweepDownAt off (m + 1) (by omega0))) :=
        ih.append_left _
      have hMem : ∀ g : Generator n, g ∈ halfTwistAt off (m + 1) (by omega0) →
          off ≤ g.index.val ∧ g.index.val + 1 < off + (m + 2) := by
        intro g hg
        have ⟨hL, hR⟩ := halfTwistAt_mem_bounds off (m + 1) (by omega0) g hg
        exact ⟨hL, by omega0⟩
      have hPush := sweepUpFrom_push_word off (m + 2) (by omega0)
        (halfTwistAt off (m + 1) (by omega0)) hMem
      rw [shiftWordUp_halfTwistAt off (m + 1) (by omega0) (by omega0)] at hPush
      have h2 : Artin.Equivalent (strands := n)
          ((sweepUpFrom off (m + 2) (by omega0) ++ halfTwistAt off (m + 1) (by omega0)) ++
            sweepDownAt off (m + 1) (by omega0))
          ((halfTwistAt (off + 1) (m + 1) (by omega0) ++ sweepUpFrom off (m + 2) (by omega0)) ++
            sweepDownAt off (m + 1) (by omega0)) :=
        hPush.append_right _
      rw [Append.append_assoc] at h2
      have hSplit :
          (halfTwistAt (n := n) (off + 1) (m + 1) (by omega0) ++ sweepUpFrom off (m + 2) (by omega0)) ++
            sweepDownAt off (m + 1) (by omega0) =
          (halfTwistAt (n := n) (off + 1) (m + 1) (by omega0) ++ sweepUpFrom off (m + 1) (by omega0)) ++
            sweepDownAt off (m + 2) (by omega0) := by
        rw [sweepUpFrom_append_last off (m + 1) (by omega0),
            ← Append.append_assoc, Append.append_assoc _ _ (sweepDownAt off (m + 1) _)]
        rfl
      have hBack : Artin.Equivalent (strands := n)
          ((halfTwistAt (off + 1) (m + 1) (by omega0) ++ sweepUpFrom off (m + 1) (by omega0)) ++
            sweepDownAt off (m + 2) (by omega0))
          ((sweepUpFrom off (m + 1) (by omega0) ++ halfTwistAt off (m + 1) (by omega0)) ++
            sweepDownAt off (m + 2) (by omega0)) :=
        (Artin.Equivalent.symm (sweepUpFrom_halfTwist_comm off (m + 1) (by omega0))).append_right _
      rw [hSplit] at h2
      exact Artin.Equivalent.trans h1 (Artin.Equivalent.trans h2 hBack)

/-- Left-descending factorization of `halfTwistAt`:
`halfTwistAt off (m + 1) ≡ sweepDownAt off m ++ halfTwistAt (off + 1) m`. -/
private theorem halfTwistAt_eq_left_sweepDown {n : Nat} (off m : Nat) (hB : off + (m + 1) ≤ n) :
    Artin.Equivalent
      (halfTwistAt off (m + 1) hB)
      (sweepDownAt off m (by omega0) ++ halfTwistAt (off + 1) m (by omega0)) := by
  have h1 := halfTwistAt_eq_right_sweepDown off m hB
  have hMem : ∀ g : Generator n, g ∈ halfTwistAt off m (by omega0) →
      off ≤ g.index.val ∧ g.index.val + 1 < off + m :=
    fun g hg => halfTwistAt_mem_bounds off m (by omega0) g hg
  have h2 := sweepDownAt_push_word off m (by omega0) (halfTwistAt off m (by omega0)) hMem
  rw [shiftWordUp_halfTwistAt off m (by omega0) (by omega0)] at h2
  exact Artin.Equivalent.trans h1 (Artin.Equivalent.symm h2)

/-! ## General Garside Conjugation Theorem and Full Twist Centrality (`Δ_n² ∈ Z(B_n)`) -/

/-- Flip a generator inside the sub-block `[off, off + m - 2]` (`i ↦ off + (off + m - 2 - i)`). -/
private def flipGenAt {n : Nat} (off m : Nat) (g : Generator n)
    (hLo : off ≤ g.index.val) (hHi : g.index.val + 1 < off + m) (hB : off + m ≤ n) : Generator n :=
  ⟨⟨off + (off + m - 2 - g.index.val), by omega0⟩, g.sign⟩

/-- General inductive Garside conjugation on any sub-block `[off, off + m)`:
`halfTwistAt off m ++ [g] ≡ [flipGenAt off m g] ++ halfTwistAt off m`. -/
private theorem halfTwistAt_conj {n : Nat} :
    ∀ (m off : Nat) (hB : off + m ≤ n) (g : Generator n)
      (hLo : off ≤ g.index.val) (hHi : g.index.val + 1 < off + m),
      Artin.Equivalent
        (halfTwistAt off m hB ++ [g])
        ([flipGenAt off m g hLo hHi hB] ++ halfTwistAt off m hB)
  | 0, _, _, _, _, hHi => False.elim (by omega0)
  | 1, _, _, _, hLo, hHi => False.elim (by omega0)
  | 2, off, hB, g, hLo, hHi => by
      have hgIdx : g.index.val = off := by omega0
      have hFlipEq : flipGenAt off 2 g hLo hHi hB = g := by
        cases g with
        | mk gi gs =>
            cases gi with
            | mk gv hgv =>
                dsimp only at hgIdx
                unfold flipGenAt
                dsimp only
                congr 1
                exact Fin.ext (by dsimp only; omega0)
      rw [hFlipEq]
      cases g with
      | mk gi gs =>
          cases gi with
          | mk gv hgv =>
              dsimp only at hgIdx
              subst hgIdx
              cases gs with
              | positive => exact Artin.Equivalent.refl _
              | negative =>
                  let p : Generator n := ⟨⟨gv, hgv⟩, .positive⟩
                  have h1 : Artin.Equivalent [p, p.reverse] [] :=
                    Artin.Equivalent.step (Artin.Rewrite.cancel [] [] p)
                  have h2 : Artin.Equivalent [p.reverse, p] [] := by
                    have h := Artin.Equivalent.step (Artin.Rewrite.cancel [] [] p.reverse)
                    rw [Generator.reverse_reverse] at h
                    exact h
                  exact Artin.Equivalent.trans h1 (Artin.Equivalent.symm h2)
  | m' + 3, off, hB, g, hLo, hHi => by
      match Nat.decLt (g.index.val + 1) (off + (m' + 2)) with
      | isTrue hTop =>
          -- Case 1: g lies in the lower sub-block [off, off + m' + 2)
          have ih := halfTwistAt_conj (m' + 2) off (by omega0) g hLo hTop
          have h1 : Artin.Equivalent
              (sweepUpFrom off (m' + 2) (by omega0) ++ (halfTwistAt off (m' + 2) (by omega0) ++ [g]))
              (sweepUpFrom off (m' + 2) (by omega0) ++
                ([flipGenAt off (m' + 2) g hLo hTop (by omega0)] ++
                  halfTwistAt off (m' + 2) (by omega0))) :=
            ih.append_left _
          have hPush := sweepUpFrom_push off (m' + 2) (by omega0)
            (flipGenAt off (m' + 2) g hLo hTop (by omega0))
            (by unfold flipGenAt; dsimp only; omega0)
            (by unfold flipGenAt; dsimp only; omega0)
          have h2 := hPush.append_right (halfTwistAt off (m' + 2) (by omega0))
          have hFlipEq :
              shiftGenUp (flipGenAt off (m' + 2) g hLo hTop (by omega0))
                (by unfold flipGenAt; dsimp only; omega0) =
              flipGenAt off (m' + 3) g hLo hHi hB := by
            unfold shiftGenUp flipGenAt
            dsimp only
            congr 1
            exact Fin.ext (by dsimp only; omega0)
          rw [hFlipEq] at h2
          have hLAssoc :
              (sweepUpFrom off (m' + 2) (by omega0) ++ halfTwistAt off (m' + 2) (by omega0)) ++ [g] =
              sweepUpFrom off (m' + 2) (by omega0) ++
                (halfTwistAt off (m' + 2) (by omega0) ++ [g]) :=
            Append.append_assoc _ _ _
          have hMAssoc :
              sweepUpFrom off (m' + 2) (by omega0) ++
                ([flipGenAt off (m' + 2) g hLo hTop (by omega0)] ++
                  halfTwistAt off (m' + 2) (by omega0)) =
              (sweepUpFrom off (m' + 2) (by omega0) ++
                [flipGenAt off (m' + 2) g hLo hTop (by omega0)]) ++
                halfTwistAt off (m' + 2) (by omega0) :=
            (Append.append_assoc _ _ _).symm
          have hRAssoc :
              ([flipGenAt off (m' + 3) g hLo hHi hB] ++ sweepUpFrom off (m' + 2) (by omega0)) ++
                halfTwistAt off (m' + 2) (by omega0) =
              [flipGenAt off (m' + 3) g hLo hHi hB] ++
                (sweepUpFrom off (m' + 2) (by omega0) ++ halfTwistAt off (m' + 2) (by omega0)) :=
            Append.append_assoc _ _ _
          rw [hMAssoc] at h1
          rw [hRAssoc] at h2
          change Artin.Equivalent
            ((sweepUpFrom off (m' + 2) (by omega0) ++ halfTwistAt off (m' + 2) (by omega0)) ++ [g])
            ([flipGenAt off (m' + 3) g hLo hHi hB] ++
              (sweepUpFrom off (m' + 2) (by omega0) ++ halfTwistAt off (m' + 2) (by omega0)))
          rw [hLAssoc]
          exact Artin.Equivalent.trans h1 h2
      | isFalse hTop =>
          -- Case 2: g is the top generator `g.index = off + m' + 1`
          have hDual := halfTwistAt_eq_left_sweepDown off (m' + 2) hB
          have h1 := hDual.append_right [g]
          have hLoUp : off + 1 ≤ g.index.val := by omega0
          have hHiUp : g.index.val + 1 < (off + 1) + (m' + 2) := by omega0
          have ih := halfTwistAt_conj (m' + 2) (off + 1) (by omega0) g hLoUp hHiUp
          have h2 := ih.append_left (sweepDownAt off (m' + 2) (by omega0))
          let flippedUp := flipGenAt (off + 1) (m' + 2) g hLoUp hHiUp (by omega0)
          have hPush := sweepDownAt_push off (m' + 2) (by omega0) flippedUp
            (by unfold flippedUp flipGenAt; dsimp only; omega0)
            (by unfold flippedUp flipGenAt; dsimp only; omega0)
          have h3 := hPush.append_right (halfTwistAt (off + 1) (m' + 2) (by omega0))
          have hFlipEq :
              shiftGenDown flippedUp (by unfold flippedUp flipGenAt; dsimp only; omega0) =
              flipGenAt off (m' + 3) g hLo hHi hB := by
            unfold shiftGenDown flippedUp flipGenAt
            dsimp only
            congr 1
            exact Fin.ext (by dsimp only; omega0)
          rw [hFlipEq] at h3
          have h4 := (Artin.Equivalent.symm hDual).append_left
            [flipGenAt off (m' + 3) g hLo hHi hB]
          have hMid :
              sweepDownAt off (m' + 2) (by omega0) ++
                ([flippedUp] ++ halfTwistAt (off + 1) (m' + 2) (by omega0)) =
              (sweepDownAt off (m' + 2) (by omega0) ++ [flippedUp]) ++
                halfTwistAt (off + 1) (m' + 2) (by omega0) :=
            (Append.append_assoc _ _ _).symm
          have hRight :
              ([flipGenAt off (m' + 3) g hLo hHi hB] ++ sweepDownAt off (m' + 2) (by omega0)) ++
                halfTwistAt (off + 1) (m' + 2) (by omega0) =
              [flipGenAt off (m' + 3) g hLo hHi hB] ++
                (sweepDownAt off (m' + 2) (by omega0) ++
                  halfTwistAt (off + 1) (m' + 2) (by omega0)) :=
            Append.append_assoc _ _ _
          rw [Append.append_assoc] at h1
          rw [hMid] at h2
          rw [hRight] at h3
          exact Artin.Equivalent.trans h1
            (Artin.Equivalent.trans h2 (Artin.Equivalent.trans h3 h4))

/-- **Garside Half-Twist Conjugation Theorem (for all `n : Nat` and all `g : Generator n`)**:
`Δ_n · g ≡ garsideFlip(g) · Δ_n`. -/
theorem halfTwist_conj {n : Nat} (g : Generator n) :
    Artin.Equivalent (halfTwist n ++ [g]) ([garsideFlip g] ++ halfTwist n) := by
  have hHi : g.index.val + 1 < 0 + n := by
    have := g.index.isLt
    have hGe2 : 2 ≤ n := by omega0
    omega0
  have h := halfTwistAt_conj n 0 (by omega0) g (Nat.zero_le _) hHi
  have hEq : flipGenAt 0 n g (Nat.zero_le _) hHi (by omega0) = garsideFlip g := by
    unfold flipGenAt garsideFlip
    congr 1
    exact Fin.ext (by dsimp only; omega0)
  rw [hEq] at h
  exact h

/-- **Garside Full-Twist Generator Centrality**: `Δ_n² · g ≡ g · Δ_n²` for every `n` and `g`. -/
theorem fullTwist_conj_gen {n : Nat} (g : Generator n) :
    Artin.Equivalent (fullTwist n ++ [g]) ([g] ++ fullTwist n) := by
  unfold fullTwist
  have h1 : Artin.Equivalent (halfTwist n ++ (halfTwist n ++ [g]))
      (halfTwist n ++ ([garsideFlip g] ++ halfTwist n)) :=
    (halfTwist_conj g).append_left (halfTwist n)
  have h2 : Artin.Equivalent ((halfTwist n ++ [garsideFlip g]) ++ halfTwist n)
      (([garsideFlip (garsideFlip g)] ++ halfTwist n) ++ halfTwist n) :=
    (halfTwist_conj (garsideFlip g)).append_right (halfTwist n)
  rw [garsideFlip_involutive] at h2
  have hL : (halfTwist n ++ halfTwist n) ++ [g] = halfTwist n ++ (halfTwist n ++ [g]) :=
    Append.append_assoc _ _ _
  have hM : halfTwist n ++ ([garsideFlip g] ++ halfTwist n) =
      (halfTwist n ++ [garsideFlip g]) ++ halfTwist n :=
    (Append.append_assoc _ _ _).symm
  have hR : ([g] ++ halfTwist n) ++ halfTwist n = [g] ++ (halfTwist n ++ halfTwist n) :=
    Append.append_assoc _ _ _
  rw [hL]
  rw [hM] at h1
  rw [hR] at h2
  exact Artin.Equivalent.trans h1 h2

/-- **Garside Center Theorem (`Δ_n² ∈ Z(B_n)` for EVERY `n : Nat` and EVERY `w : Word n`)**:
the full twist `fullTwist n` commutes with every braid word `w` up to constructive zero-axiom
Artin equivalence. -/
theorem fullTwist_central {n : Nat} :
    ∀ w : Word n, Artin.Equivalent (fullTwist n ++ w) (w ++ fullTwist n)
  | [] => by
      rw [Append.append_nil]
      exact Artin.Equivalent.refl _
  | g :: rest => by
      have h1 : Artin.Equivalent ((fullTwist n ++ [g]) ++ rest) (([g] ++ fullTwist n) ++ rest) :=
        (fullTwist_conj_gen g).append_right rest
      have h2 : Artin.Equivalent ([g] ++ (fullTwist n ++ rest)) ([g] ++ (rest ++ fullTwist n)) :=
        (fullTwist_central rest).append_left [g]
      rw [Append.append_assoc] at h1
      rw [← Append.append_assoc] at h2
      exact Artin.Equivalent.trans h1 h2

/-! ## Permutation action, purity (`Δ_n² ∈ P_n`), and writhe formulas -/

private theorem sweepUpFrom_permutation {n : Nat} :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1) (i : Fin n),
      (i.val = start →
        ((sweepUpFrom start len hB).permutation.forward i).val = start + len) ∧
      (start < i.val → i.val ≤ start + len →
        ((sweepUpFrom start len hB).permutation.forward i).val + 1 = i.val) ∧
      ((i.val < start ∨ start + len < i.val) →
        ((sweepUpFrom start len hB).permutation.forward i).val = i.val)
  | start, 0, _, i =>
      ⟨fun h => by change i.val = start + 0; omega0,
       fun h1 h2 => False.elim (by omega0),
       fun _ => rfl⟩
  | start, len + 1, hB, i => by
      let head : Generator n := ⟨⟨start, by omega0⟩, .positive⟩
      let j : Fin n := head.permutation.forward i
      have hRec := sweepUpFrom_permutation (start + 1) len (by omega0) j
      refine ⟨?_, ?_, ?_⟩
      · intro h0
        have hEqL : i = head.left := Fin.ext h0
        have hj : j = head.right := by
          change head.permutation.forward i = head.right
          rw [hEqL]
          exact Purelib.Data.Fin.Bijection.Transposition.swapIndices_left head.left head.right
        have hjVal : j.val = start + 1 := by rw [hj]; rfl
        have hStep := hRec.1 hjVal
        change ((sweepUpFrom (start + 1) len (by omega0)).permutation.forward j).val =
          start + (len + 1)
        rw [hStep]
        omega0
      · intro hGt hLe
        match Nat.decEq i.val (start + 1) with
        | isTrue h1 =>
            have hEqR : i = head.right := Fin.ext h1
            have hj : j = head.left := by
              change head.permutation.forward i = head.left
              rw [hEqR]
              exact Purelib.Data.Fin.Bijection.Transposition.swapIndices_right head.left head.right
            have hjVal : j.val = start := by rw [hj]; rfl
            have hStep := hRec.2.2 (Or.inl (by omega0))
            change ((sweepUpFrom (start + 1) len (by omega0)).permutation.forward j).val + 1 =
              i.val
            rw [hStep, hjVal]
            omega0
        | isFalse h1 =>
            have hj : j = i :=
              Purelib.Data.Fin.Bijection.Transposition.swapIndices_of_ne
                (fun h => by have hv := congrArg Fin.val h; change i.val = start at hv; omega0)
                (fun h => h1 (congrArg Fin.val h))
            have hjVal : j.val = i.val := congrArg Fin.val hj
            have hStep := hRec.2.1 (by omega0) (by omega0)
            change ((sweepUpFrom (start + 1) len (by omega0)).permutation.forward j).val + 1 =
              i.val
            rw [hStep, hjVal]
      · intro hOut
        have hj : j = i :=
          Purelib.Data.Fin.Bijection.Transposition.swapIndices_of_ne
            (fun h => by
              have hv := congrArg Fin.val h
              change i.val = start at hv
              rcases hOut with hL | hR <;> omega0)
            (fun h => by
              have hv := congrArg Fin.val h
              change i.val = start + 1 at hv
              rcases hOut with hL | hR <;> omega0)
        have hjVal : j.val = i.val := congrArg Fin.val hj
        have hOut' : j.val < start + 1 ∨ start + 1 + len < j.val := by
          rcases hOut with hL | hR
          · exact Or.inl (by omega0)
          · exact Or.inr (by omega0)
        have hStep := hRec.2.2 hOut'
        change ((sweepUpFrom (start + 1) len (by omega0)).permutation.forward j).val = i.val
        rw [hStep, hjVal]

private theorem halfTwistAt_permutation {n : Nat} :
    ∀ (m off : Nat) (hB : off + m ≤ n) (i : Fin n),
      (off ≤ i.val → i.val < off + m →
        ((halfTwistAt off m hB).permutation.forward i).val + i.val + 1 = 2 * off + m) ∧
      ((i.val < off ∨ off + m ≤ i.val) →
        ((halfTwistAt off m hB).permutation.forward i).val = i.val)
  | 0, off, _, i =>
      ⟨fun h1 h2 => False.elim (by omega0), fun _ => rfl⟩
  | 1, off, _, i =>
      ⟨fun h1 h2 => by change i.val + i.val + 1 = 2 * off + 1; omega0, fun _ => rfl⟩
  | m + 2, off, hB, i => by
      let j : Fin n := (sweepUpFrom off (m + 1) (by omega0)).permutation.forward i
      have hSw := sweepUpFrom_permutation off (m + 1) (by omega0) i
      have hRec := halfTwistAt_permutation (m + 1) off (by omega0) j
      refine ⟨?_, ?_⟩
      · intro hLo hHi
        change ((sweepUpFrom off (m + 1) (by omega0) ++
          halfTwistAt off (m + 1) (by omega0)).permutation.forward i).val + i.val + 1 =
          2 * off + (m + 2)
        rw [Word.permutation_append]
        change ((halfTwistAt off (m + 1) (by omega0)).permutation.forward j).val + i.val + 1 =
          2 * off + (m + 2)
        match Nat.decEq i.val off with
        | isTrue hEq =>
            have hjVal : j.val = off + (m + 1) := hSw.1 hEq
            have hStep := hRec.2 (Or.inr (by omega0))
            rw [hStep, hjVal]
            omega0
        | isFalse hNe =>
            have hjVal : j.val + 1 = i.val := hSw.2.1 (by omega0) (by omega0)
            have hStep := hRec.1 (by omega0) (by omega0)
            omega0
      · intro hOut
        change ((sweepUpFrom off (m + 1) (by omega0) ++
          halfTwistAt off (m + 1) (by omega0)).permutation.forward i).val = i.val
        rw [Word.permutation_append]
        change ((halfTwistAt off (m + 1) (by omega0)).permutation.forward j).val = i.val
        have hOutSw : i.val < off ∨ off + (m + 1) < i.val := by
          rcases hOut with hL | hR
          · exact Or.inl hL
          · exact Or.inr (by omega0)
        have hjVal : j.val = i.val := hSw.2.2 hOutSw
        have hOutRec : j.val < off ∨ off + (m + 1) ≤ j.val := by
          rcases hOut with hL | hR
          · exact Or.inl (by omega0)
          · exact Or.inr (by omega0)
        have hStep := hRec.2 hOutRec
        rw [hStep, hjVal]

/-- The Garside half-twist `Δ_n` induces the order-reversing permutation
`Δ_n(i) + i + 1 = n` (i.e., `i ↦ n - 1 - i`). -/
theorem halfTwist_permutation {n : Nat} (i : Fin n) :
    ((halfTwist n).permutation.forward i).val + i.val + 1 = n := by
  unfold halfTwist
  have h := (halfTwistAt_permutation n 0 (by omega0) i).1 (Nat.zero_le _)
    (by have := i.isLt; omega0)
  omega0

/-- The Garside full twist `Δ_n²` is a pure braid (`Δ_n² ∈ P_n`) for every `n : Nat`. -/
theorem fullTwist_isPure {n : Nat} (i : Fin n) :
    (fullTwist n).permutation.forward i = i := by
  unfold fullTwist
  rw [Word.permutation_append]
  apply Fin.ext
  change ((halfTwist n).permutation.forward ((halfTwist n).permutation.forward i)).val = i.val
  have h1 := halfTwist_permutation i
  have h2 := halfTwist_permutation ((halfTwist n).permutation.forward i)
  omega0

private theorem nat_succ_mul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
      change (a + 1) * b + (a + 1) = a * b + a + (b + 1)
      rw [nat_succ_mul a b]
      omega0

private theorem nat_zero_mul : ∀ b : Nat, 0 * b = 0
  | 0 => rfl
  | b + 1 => nat_zero_mul b

private theorem nat_mul_comm_aux : ∀ a b : Nat, a * b = b * a
  | 0, b => nat_zero_mul b
  | a + 1, b => by
      rw [nat_succ_mul a b, nat_mul_comm_aux a b]
      rfl

private theorem sweepUpFrom_writhe {n : Nat} :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1),
      Word.writhe (sweepUpFrom start len hB) = Int.ofNat len
  | _, 0, _ => rfl
  | start, len + 1, hB => by
      change (1 : Int) + Word.writhe (sweepUpFrom (start + 1) len (by omega0)) = Int.ofNat (len + 1)
      rw [sweepUpFrom_writhe (start + 1) len (by omega0)]
      exact congrArg Int.ofNat (Nat.add_comm 1 len)

private theorem halfTwistAt_writhe_mul_two {n : Nat} (off : Nat) :
    ∀ (m : Nat) (hB : off + m ≤ n),
      2 * Word.writhe (halfTwistAt off m hB) = Int.ofNat (m * (m - 1))
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, hB => by
      change 2 * Word.writhe (sweepUpFrom off (m + 1) (by omega0) ++
        halfTwistAt off (m + 1) (by omega0)) = Int.ofNat ((m + 2) * (m + 1))
      rw [Word.writhe_append, sweepUpFrom_writhe]
      have ih := halfTwistAt_writhe_mul_two (n := n) off (m + 1) (by omega0)
      rw [Purelib.Data.Int.Arithmetic.mul_add, ih]
      have hNat : 2 * (m + 1) + (m + 1) * m = (m + 2) * (m + 1) := by
        have h1 : (m + 1) * m = m * (m + 1) := nat_mul_comm_aux (m + 1) m
        have h2 : (m + 2) * (m + 1) = (m + 1) * (m + 1) + (m + 1) := nat_succ_mul (m + 1) (m + 1)
        have h3 : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := nat_succ_mul m (m + 1)
        rw [h1, h2, h3]
        omega0
      change Int.ofNat (2 * (m + 1)) + Int.ofNat ((m + 1) * m) = Int.ofNat ((m + 2) * (m + 1))
      exact congrArg Int.ofNat hNat

/-- Twice the writhe of the Garside half-twist `Δ_n` equals `n · (n - 1)`. -/
theorem halfTwist_writhe_mul_two (n : Nat) :
    2 * Word.writhe (halfTwist n) = Int.ofNat (n * (n - 1)) :=
  halfTwistAt_writhe_mul_two 0 n (by omega0)

/-- The writhe of the Garside full twist `Δ_n²` equals `n · (n - 1)` for every `n : Nat`. -/
theorem fullTwist_writhe (n : Nat) :
    Word.writhe (fullTwist n) = Int.ofNat (n * (n - 1)) := by
  unfold fullTwist
  rw [Word.writhe_append]
  have h2 := halfTwist_writhe_mul_two n
  omega0

/-! ## Word-level Garside flip automorphism, lengths, left divisibility, and `(σ₁⋯σ_{n-1})^n ≡ Δ_n²` -/

/-- Apply the `180°` Garside diagram flip `σ_i^ε ↦ σ_{n - 2 - i}^ε` letterwise to a braid word. -/
@[expose] def garsideFlipWord {n : Nat} (w : Word n) : Word n :=
  w.map garsideFlip

/-- `garsideFlipWord` is an involution on `Word n`. -/
theorem garsideFlipWord_involutive {n : Nat} :
    ∀ (w : Word n), garsideFlipWord (garsideFlipWord w) = w
  | [] => rfl
  | g :: rest => by
      change garsideFlip (garsideFlip g) :: garsideFlipWord (garsideFlipWord rest) = g :: rest
      rw [garsideFlip_involutive, garsideFlipWord_involutive rest]

/-- `garsideFlipWord` distributes over word concatenation. -/
theorem garsideFlipWord_append {n : Nat} :
    ∀ (u v : Word n), garsideFlipWord (u ++ v) = garsideFlipWord u ++ garsideFlipWord v
  | [], _ => rfl
  | g :: rest, v => by
      change garsideFlip g :: garsideFlipWord (rest ++ v) =
        garsideFlip g :: (garsideFlipWord rest ++ garsideFlipWord v)
      rw [garsideFlipWord_append rest v]

/-- **Garside Half-Twist Word Conjugation Theorem (for all `n` and all `w : Word n`)**:
`Δ_n · w ≡ garsideFlipWord w · Δ_n`. -/
theorem halfTwist_conj_word {n : Nat} :
    ∀ (w : Word n), Artin.Equivalent (halfTwist n ++ w) (garsideFlipWord w ++ halfTwist n)
  | [] => by
      rw [Append.append_nil]
      exact Artin.Equivalent.refl _
  | g :: rest => by
      have h1 : Artin.Equivalent ((halfTwist n ++ [g]) ++ rest)
          (([garsideFlip g] ++ halfTwist n) ++ rest) :=
        (halfTwist_conj g).append_right rest
      have h2 : Artin.Equivalent ([garsideFlip g] ++ (halfTwist n ++ rest))
          ([garsideFlip g] ++ (garsideFlipWord rest ++ halfTwist n)) :=
        (halfTwist_conj_word rest).append_left [garsideFlip g]
      rw [Append.append_assoc] at h1
      rw [← Append.append_assoc] at h2
      exact Artin.Equivalent.trans h1 h2

/-- `garsideFlipWord` is a braid-group automorphism (preserves `Artin.Equivalent`). -/
theorem garsideFlipWord_artin {n : Nat} {w₁ w₂ : Word n}
    (equiv : Artin.Equivalent w₁ w₂) :
    Artin.Equivalent (garsideFlipWord w₁) (garsideFlipWord w₂) := by
  have hL : Artin.Equivalent (garsideFlipWord w₁ ++ halfTwist n) (halfTwist n ++ w₁) :=
    Artin.Equivalent.symm (halfTwist_conj_word w₁)
  have hMid : Artin.Equivalent (halfTwist n ++ w₁) (halfTwist n ++ w₂) :=
    equiv.append_left (halfTwist n)
  have hR : Artin.Equivalent (halfTwist n ++ w₂) (garsideFlipWord w₂ ++ halfTwist n) :=
    halfTwist_conj_word w₂
  have hAll : Artin.Equivalent (garsideFlipWord w₁ ++ halfTwist n) (garsideFlipWord w₂ ++ halfTwist n) :=
    Artin.Equivalent.trans hL (Artin.Equivalent.trans hMid hR)
  have hCancel := Artin.Equivalent.append_inverse (halfTwist n)
  have h1 : Artin.Equivalent (garsideFlipWord w₁)
      (garsideFlipWord w₁ ++ (halfTwist n ++ (halfTwist n).inverse)) := by
    have h := (Artin.Equivalent.symm hCancel).append_left (garsideFlipWord w₁)
    rw [Append.append_nil] at h
    exact h
  have h2 : Artin.Equivalent ((garsideFlipWord w₁ ++ halfTwist n) ++ (halfTwist n).inverse)
      ((garsideFlipWord w₂ ++ halfTwist n) ++ (halfTwist n).inverse) :=
    hAll.append_right (halfTwist n).inverse
  have h3 : Artin.Equivalent (garsideFlipWord w₂ ++ (halfTwist n ++ (halfTwist n).inverse))
      (garsideFlipWord w₂) := by
    have h := hCancel.append_left (garsideFlipWord w₂)
    rw [Append.append_nil] at h
    exact h
  rw [← Append.append_assoc] at h1
  rw [Append.append_assoc (garsideFlipWord w₂)] at h2
  exact Artin.Equivalent.trans h1 (Artin.Equivalent.trans h2 h3)

private theorem sweepUpFrom_length {n : Nat} :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1),
      (sweepUpFrom (n := n) start len hB).length = len
  | _, 0, _ => rfl
  | start, len + 1, hB => by
      change (sweepUpFrom (n := n) (start + 1) len (by omega0)).length + 1 = len + 1
      rw [sweepUpFrom_length (start + 1) len (by omega0)]

private theorem halfTwistAt_length_mul_two {n : Nat} (off : Nat) :
    ∀ (m : Nat) (hB : off + m ≤ n),
      2 * (halfTwistAt (n := n) off m hB).length = m * (m - 1)
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, hB => by
      change 2 * (sweepUpFrom (n := n) off (m + 1) (by omega0) ++
        halfTwistAt (n := n) off (m + 1) (by omega0)).length = (m + 2) * (m + 1)
      have ih := halfTwistAt_length_mul_two (n := n) off (m + 1) (by omega0)
      rw [List.length_append, sweepUpFrom_length, Nat.mul_add, ih]
      have hNat : 2 * (m + 1) + (m + 1) * m = (m + 2) * (m + 1) := by
        have h1 : (m + 1) * m = m * (m + 1) := nat_mul_comm_aux (m + 1) m
        have h2 : (m + 2) * (m + 1) = (m + 1) * (m + 1) + (m + 1) := nat_succ_mul (m + 1) (m + 1)
        have h3 : (m + 1) * (m + 1) = m * (m + 1) + (m + 1) := nat_succ_mul m (m + 1)
        rw [h1, h2, h3]
        omega0
      exact hNat

/-- Twice the crossing count of `halfTwist n` equals `n · (n - 1)`. -/
theorem halfTwist_length_mul_two (n : Nat) :
    2 * (halfTwist n).length = n * (n - 1) :=
  halfTwistAt_length_mul_two 0 n (by omega0)

/-- The crossing count of `fullTwist n` equals `n · (n - 1)`. -/
theorem fullTwist_length (n : Nat) :
    (fullTwist n).length = n * (n - 1) := by
  unfold fullTwist
  rw [List.length_append]
  have h2 := halfTwist_length_mul_two n
  omega0

/-- Predicate asserting that every generator in a braid word has `.positive` sign. -/
@[expose] def PositiveWord {n : Nat} : Word n → Prop
  | [] => True
  | g :: rest => g.sign = .positive ∧ PositiveWord rest

private theorem positiveWord_append {n : Nat} :
    ∀ {u v : Word n}, PositiveWord u → PositiveWord v → PositiveWord (u ++ v)
  | [], _, _, hv => hv
  | _ :: _, _, ⟨hHead, hTail⟩, hv => ⟨hHead, positiveWord_append hTail hv⟩

private theorem sweepUpFrom_positive {n : Nat} :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1), PositiveWord (sweepUpFrom (n := n) start len hB)
  | _, 0, _ => trivial
  | start, len + 1, hB => ⟨rfl, sweepUpFrom_positive (start + 1) len (by omega0)⟩

private theorem halfTwistAt_positive {n : Nat} (off : Nat) :
    ∀ (m : Nat) (hB : off + m ≤ n), PositiveWord (halfTwistAt (n := n) off m hB)
  | 0, _ => trivial
  | 1, _ => trivial
  | m + 2, hB => positiveWord_append (sweepUpFrom_positive (n := n) off (m + 1) (by omega0))
      (halfTwistAt_positive (n := n) off (m + 1) (by omega0))

private theorem halfTwistAt_left_divisible {n : Nat} (off : Nat) :
    ∀ (m : Nat) (hB : off + m ≤ n) (i : Fin (n - 1)),
      off ≤ i.val → i.val + 1 < off + m →
      ∃ u : Word n, PositiveWord u ∧ Artin.Equivalent (halfTwistAt (n := n) off m hB) (⟨i, .positive⟩ :: u)
  | 0, _, _, _, hHi => False.elim (by omega0)
  | 1, _, _, hLo, hHi => False.elim (by omega0)
  | m + 2, hB, i, hLo, hHi => by
      by_cases hEq : i.val = off
      · refine ⟨sweepUpFrom (n := n) (off + 1) m (by omega0) ++ halfTwistAt (n := n) off (m + 1) (by omega0),
          positiveWord_append (sweepUpFrom_positive (n := n) (off + 1) m (by omega0))
            (halfTwistAt_positive (n := n) off (m + 1) (by omega0)), ?_⟩
        have hGen : (⟨⟨off, by omega0⟩, .positive⟩ : Generator n) = ⟨i, .positive⟩ :=
          congrArg (fun k => Generator.mk k .positive) (Fin.ext hEq.symm)
        change Artin.Equivalent
          ((⟨⟨off, by omega0⟩, .positive⟩ : Generator n) ::
            (sweepUpFrom (n := n) (off + 1) m (by omega0) ++ halfTwistAt (n := n) off (m + 1) (by omega0)))
          (⟨i, .positive⟩ ::
            (sweepUpFrom (n := n) (off + 1) m (by omega0) ++ halfTwistAt (n := n) off (m + 1) (by omega0)))
        rw [hGen]
        exact Artin.Equivalent.refl _
      · let j : Fin (n - 1) := ⟨i.val - 1, by have := i.isLt; omega0⟩
        have hjLo : off ≤ j.val := by change off ≤ i.val - 1; omega0
        have hjHi : j.val + 1 < off + (m + 1) := by change i.val - 1 + 1 < off + (m + 1); omega0
        obtain ⟨u, hPosU, hEquiv⟩ :=
          halfTwistAt_left_divisible off (m + 1) (by omega0) j hjLo hjHi
        refine ⟨sweepUpFrom (n := n) off (m + 1) (by omega0) ++ u,
          positiveWord_append (sweepUpFrom_positive (n := n) off (m + 1) (by omega0)) hPosU, ?_⟩
        have h1 : Artin.Equivalent (strands := n)
            (sweepUpFrom (n := n) off (m + 1) (by omega0) ++ halfTwistAt (n := n) off (m + 1) (by omega0))
            (sweepUpFrom (n := n) off (m + 1) (by omega0) ++ (⟨j, .positive⟩ :: u)) :=
          hEquiv.append_left _
        have hPush := sweepUpFrom_push (n := n) off (m + 1) (by omega0) ⟨j, .positive⟩ hjLo hjHi
        have hShiftEq : shiftGenUp ⟨j, .positive⟩ (by change i.val - 1 + 1 < n - 1; have := i.isLt; omega0) =
            ⟨i, .positive⟩ := by
          unfold shiftGenUp
          exact congrArg (fun k => Generator.mk k .positive) (Fin.ext (by change i.val - 1 + 1 = i.val; omega0))
        rw [hShiftEq] at hPush
        have h2 : Artin.Equivalent (strands := n)
            ((sweepUpFrom (n := n) off (m + 1) (by omega0) ++ [⟨j, .positive⟩]) ++ u)
            (([⟨i, .positive⟩] ++ sweepUpFrom (n := n) off (m + 1) (by omega0)) ++ u) :=
          hPush.append_right u
        rw [Append.append_assoc] at h2
        exact Artin.Equivalent.trans h1 h2

/-- **Garside left divisibility of `Δ_n`**: for every positive generator `σ_i`, there exists a
positive braid word `u` with `Δ_n ≡ σ_i · u`. -/
theorem halfTwist_left_divisible {n : Nat} (i : Fin (n - 1)) :
    ∃ u : Word n, PositiveWord u ∧ Artin.Equivalent (halfTwist n) (⟨i, .positive⟩ :: u) :=
  halfTwistAt_left_divisible 0 n (by omega0) i (Nat.zero_le _) (by have := i.isLt; omega0)

/-- Right-ascending dual factorization of `halfTwistAt`: `V_{m-2} ++ ... ++ V_0`. -/
private def halfTwistRight {n : Nat} : (off m : Nat) → off + m ≤ n → Word n
  | _, 0, _ => []
  | _, 1, _ => []
  | off, m + 2, hB =>
      halfTwistRight (off + 1) (m + 1) (by omega0) ++ sweepUpFrom (n := n) off (m + 1) (by omega0)

private theorem sweepUpFrom_congr {n : Nat} {s₁ s₂ l₁ l₂ : Nat}
    (hs : s₁ = s₂) (hl : l₁ = l₂) (h1 : s₁ + l₁ ≤ n - 1) (h2 : s₂ + l₂ ≤ n - 1) :
    sweepUpFrom (n := n) s₁ l₁ h1 = sweepUpFrom (n := n) s₂ l₂ h2 := by
  subst hs; subst hl; rfl

private theorem halfTwistRight_congr {n : Nat} {o₁ o₂ m₁ m₂ : Nat}
    (ho : o₁ = o₂) (hm : m₁ = m₂) (h1 : o₁ + m₁ ≤ n) (h2 : o₂ + m₂ ≤ n) :
    halfTwistRight (n := n) o₁ m₁ h1 = halfTwistRight (n := n) o₂ m₂ h2 := by
  subst ho; subst hm; rfl

private theorem halfTwistAt_eq_right {n : Nat} :
    ∀ (m off : Nat) (hB : off + m ≤ n),
      Artin.Equivalent (halfTwistAt (n := n) off m hB) (halfTwistRight (n := n) off m hB)
  | 0, _, _ => Artin.Equivalent.refl []
  | 1, _, _ => Artin.Equivalent.refl []
  | m + 2, off, hB => by
      have h1 := sweepUpFrom_halfTwist_comm (n := n) off (m + 1) (by omega0)
      have h2 := (halfTwistAt_eq_right (m + 1) (off + 1) (by omega0)).append_right
        (sweepUpFrom (n := n) off (m + 1) (by omega0))
      exact Artin.Equivalent.trans h1 h2

private theorem sweepUpFrom_split {n : Nat} :
    ∀ (start a b : Nat) (hB : start + (a + b) ≤ n - 1),
      sweepUpFrom (n := n) start (a + b) hB =
        sweepUpFrom (n := n) start a (by omega0) ++ sweepUpFrom (n := n) (start + a) b (by omega0)
  | start, 0, b, hB =>
      sweepUpFrom_congr (Nat.add_zero start).symm (Nat.zero_add b) hB (by omega0)
  | start, a + 1, b, hB => by
      have hL : sweepUpFrom (n := n) start ((a + 1) + b) hB =
          ⟨⟨start, by omega0⟩, .positive⟩ :: sweepUpFrom (n := n) (start + 1) (a + b) (by omega0) := by
        rw [sweepUpFrom_congr rfl (by omega0 : (a + 1) + b = (a + b) + 1) hB (by omega0)]
        rfl
      rw [hL, sweepUpFrom_split (start + 1) a b (by omega0)]
      change ⟨⟨start, by omega0⟩, .positive⟩ ::
          (sweepUpFrom (n := n) (start + 1) a (by omega0) ++
            sweepUpFrom (n := n) (start + 1 + a) b (by omega0)) =
        ⟨⟨start, by omega0⟩, .positive⟩ ::
          (sweepUpFrom (n := n) (start + 1) a (by omega0) ++
            sweepUpFrom (n := n) (start + (a + 1)) b (by omega0))
      rw [sweepUpFrom_congr (by omega0 : start + 1 + a = start + (a + 1)) rfl (by omega0) (by omega0)]

private theorem mem_append_direct {α : Type*} {x : α} :
    ∀ {u v : List α}, x ∈ u ++ v → x ∈ u ∨ x ∈ v
  | [], _, h => Or.inr h
  | _ :: _, _, .head _ => Or.inl (.head _)
  | y :: _, _, .tail _ hIn =>
      match mem_append_direct hIn with
      | Or.inl h => Or.inl (.tail y h)
      | Or.inr h => Or.inr h

private theorem far_comm_gen_word {n : Nat} (g : Generator n) :
    ∀ (v : Word n),
      (∀ h : Generator n, h ∈ v → g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val) →
      Artin.Equivalent (g :: v) (v ++ [g])
  | [], _ => Artin.Equivalent.refl [g]
  | h :: rest, hSep => by
      have h1 : Artin.Equivalent ([] ++ [g, h] ++ rest) ([] ++ [h, g] ++ rest) :=
        Artin.Equivalent.step (Artin.Rewrite.far [] rest g h (hSep h (.head rest)))
      have h2 : Artin.Equivalent (h :: (g :: rest)) (h :: (rest ++ [g])) :=
        (far_comm_gen_word g rest (fun z hz => hSep z (.tail h hz))).append_left [h]
      exact Artin.Equivalent.trans h1 h2

private theorem far_comm_words {n : Nat} :
    ∀ (u v : Word n),
      (∀ g h : Generator n, g ∈ u → h ∈ v →
        g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val) →
      Artin.Equivalent (u ++ v) (v ++ u)
  | [], v, _ => by rw [Append.append_nil]; exact Artin.Equivalent.refl v
  | g :: rest, v, hSep => by
      have h1 : Artin.Equivalent (g :: (rest ++ v)) (g :: (v ++ rest)) :=
        (far_comm_words rest v (fun a b ha hb => hSep a b (.tail g ha) hb)).append_left [g]
      have h2 : Artin.Equivalent ((g :: v) ++ rest) ((v ++ [g]) ++ rest) :=
        (far_comm_gen_word g v (fun b hb => hSep g b (.head rest) hb)).append_right rest
      rw [Append.append_assoc] at h2
      exact Artin.Equivalent.trans h1 h2

/-- Partial prefix product `U_m ++ U_{m-1} ++ ... ++ U_{m - j}` used in `(σ₁⋯σ_{n-1})^n ≡ Δ_n²`. -/
private def bandPrefix {n : Nat} (off m : Nat) : (j : Nat) → j ≤ m → off + m ≤ n - 1 → Word n
  | 0, _, hB => sweepUpFrom (n := n) off m hB
  | j + 1, hj, hB =>
      bandPrefix off m j (by omega0) hB ++ sweepUpFrom (n := n) off (m - (j + 1)) (by omega0)

/-- Partial suffix product `V_m ++ V_{m-1} ++ ... ++ V_{m - j}` used in `(σ₁⋯σ_{n-1})^n ≡ Δ_n²`. -/
private def bandSuffix {n : Nat} (off m : Nat) : (j : Nat) → j ≤ m → off + m ≤ n - 1 → Word n
  | 0, _, _ => []
  | j + 1, hj, hB =>
      bandSuffix off m j (by omega0) hB ++
        sweepUpFrom (n := n) (off + (m - (j + 1))) (j + 1) (by omega0)

private theorem bandSuffix_mem_ge {n : Nat} (off m : Nat) :
    ∀ (j : Nat) (hj : j ≤ m) (hB : off + m ≤ n - 1) (g : Generator n),
      g ∈ bandSuffix (n := n) off m j hj hB → off + (m - j) ≤ g.index.val
  | 0, _, _, _, hMem => by cases hMem
  | j + 1, hj, hB, g, hMem => by
      rcases mem_append_direct hMem with hLeft | hRight
      · have hGe := bandSuffix_mem_ge off m j (by omega0) hB g hLeft
        omega0
      · have ⟨hGe, _⟩ := sweepUpFrom_mem_bounds (n := n) (off + (m - (j + 1))) (j + 1) (by omega0) g hRight
        exact hGe

private theorem repeat_sweepUpFrom_eq_prefix_suffix {n : Nat} (off m : Nat) (hB : off + m ≤ n - 1) :
    ∀ (j : Nat) (hj : j ≤ m),
      Artin.Equivalent
        (Word.repeatWord (sweepUpFrom (n := n) off m hB) (j + 1))
        (bandPrefix (n := n) off m j hj hB ++ bandSuffix (n := n) off m j hj hB)
  | 0, _ => by
      change Artin.Equivalent ([] ++ sweepUpFrom (n := n) off m hB) (sweepUpFrom (n := n) off m hB ++ [])
      rw [Append.append_nil]
      exact Artin.Equivalent.refl _
  | j + 1, hj => by
      let B := sweepUpFrom (n := n) off m hB
      let U := sweepUpFrom (n := n) off (m - (j + 1)) (by omega0)
      let V := sweepUpFrom (n := n) (off + (m - (j + 1))) (j + 1) (by omega0)
      let P := bandPrefix (n := n) off m j (by omega0) hB
      let Q := bandSuffix (n := n) off m j (by omega0) hB
      have hSplit : B = U ++ V := by
        have hC := sweepUpFrom_congr (n := n) rfl (by omega0 : m = (m - (j + 1)) + (j + 1)) hB (by omega0)
        exact hC.trans (sweepUpFrom_split (n := n) off (m - (j + 1)) (j + 1) (by omega0))
      have ih := repeat_sweepUpFrom_eq_prefix_suffix off m hB j (by omega0)
      have h1 : Artin.Equivalent (Word.repeatWord B (j + 1) ++ B) ((P ++ Q) ++ (U ++ V)) := by
        have h := ih.append_right B
        have hR : (P ++ Q) ++ B = (P ++ Q) ++ (U ++ V) := congrArg ((P ++ Q) ++ ·) hSplit
        rw [hR] at h
        exact h
      have hComm : Artin.Equivalent (Q ++ U) (U ++ Q) := by
        refine far_comm_words Q U (fun g h hg hh => ?_)
        have hG := bandSuffix_mem_ge off m j (by omega0) hB g hg
        have ⟨_, hH⟩ := sweepUpFrom_mem_bounds (n := n) off (m - (j + 1)) (by omega0) h hh
        exact Or.inr (by omega0)
      have h2 : Artin.Equivalent ((P ++ Q) ++ (U ++ V)) ((P ++ U) ++ (Q ++ V)) := by
        have hMid := (hComm.append_left P).append_right V
        have hL : (P ++ Q) ++ (U ++ V) = (P ++ (Q ++ U)) ++ V := by
          rw [Append.append_assoc P Q (U ++ V), ← Append.append_assoc Q U V, ← Append.append_assoc P (Q ++ U) V]
        have hR : (P ++ (U ++ Q)) ++ V = (P ++ U) ++ (Q ++ V) := by
          rw [← Append.append_assoc P U Q, Append.append_assoc (P ++ U) Q V]
        rw [hL, ← hR]
        exact hMid
      exact Artin.Equivalent.trans h1 h2

private theorem halfTwistAt_congr {n : Nat} {o₁ o₂ m₁ m₂ : Nat}
    (ho : o₁ = o₂) (hm : m₁ = m₂) (h1 : o₁ + m₁ ≤ n) (h2 : o₂ + m₂ ≤ n) :
    halfTwistAt (n := n) o₁ m₁ h1 = halfTwistAt (n := n) o₂ m₂ h2 := by
  subst ho; subst hm; rfl

private theorem sweepUpFrom_append_halfTwistAt {n : Nat} (off : Nat) :
    ∀ (k : Nat) (hB : off + k ≤ n - 1) (hN : off + (k + 1) ≤ n),
      sweepUpFrom (n := n) off k hB ++ halfTwistAt (n := n) off k (by omega0) =
        halfTwistAt (n := n) off (k + 1) hN
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

private theorem bandPrefix_eq_halfTwistAt {n : Nat} (off : Nat) :
    ∀ (m j : Nat) (hj : j ≤ m) (hB : off + m ≤ n - 1) (hN : off + (m + 1) ≤ n),
      bandPrefix (n := n) off m j hj hB ++ halfTwistAt (n := n) off (m - j) (by omega0) =
        halfTwistAt (n := n) off (m + 1) hN
  | m, 0, _, hB, hN => by
      cases m with
      | zero => rfl
      | succ m' => rfl
  | m, j + 1, hj, hB, hN => by
      change (bandPrefix (n := n) off m j (by omega0) hB ++
          sweepUpFrom (n := n) off (m - (j + 1)) (by omega0)) ++
          halfTwistAt (n := n) off (m - (j + 1)) (by omega0) =
        halfTwistAt (n := n) off (m + 1) hN
      rw [Append.append_assoc,
        sweepUpFrom_append_halfTwistAt (n := n) off (m - (j + 1)) (by omega0) (by omega0),
        halfTwistAt_congr (n := n) rfl (by omega0 : m - (j + 1) + 1 = m - j) (by omega0) (by omega0)]
      exact bandPrefix_eq_halfTwistAt off m j (by omega0) hB hN

private theorem bandSuffix_eq_halfTwistRight {n : Nat} (off m : Nat) :
    ∀ (j : Nat) (hj : j ≤ m) (hB : off + m ≤ n - 1) (hN : off + (m + 1) ≤ n),
      bandSuffix (n := n) off m j hj hB =
        halfTwistRight (n := n) (off + (m - j)) (j + 1) (by omega0)
  | 0, _, _, _ => rfl
  | j + 1, hj, hB, hN => by
      change bandSuffix (n := n) off m j (by omega0) hB ++
          sweepUpFrom (n := n) (off + (m - (j + 1))) (j + 1) (by omega0) =
        halfTwistRight (n := n) (off + (m - (j + 1)) + 1) (j + 1) (by omega0) ++
          sweepUpFrom (n := n) (off + (m - (j + 1))) (j + 1) (by omega0)
      rw [bandSuffix_eq_halfTwistRight off m j (by omega0) hB hN]
      congr 1
      exact halfTwistRight_congr (by omega0) rfl (by omega0) (by omega0)

private theorem sweepUpFrom_eq_ofFn {n : Nat} :
    ∀ (start len : Nat) (hB : start + len ≤ n - 1),
      sweepUpFrom (n := n) start len hB =
        List.ofFn (fun i : Fin len =>
          Generator.positiveGenerator (strands := n) ⟨start + i.val, by have := i.isLt; omega0⟩)
  | _, 0, _ => rfl
  | start, len + 1, hB => by
      rw [OfFn.Basic.ofFn_succ]
      change Generator.positiveGenerator ⟨start, by omega0⟩ ::
          sweepUpFrom (n := n) (start + 1) len (by omega0) =
        Generator.positiveGenerator ⟨start + 0, by omega0⟩ ::
          List.ofFn (fun i : Fin len => Generator.positiveGenerator ⟨start + (i.val + 1), _⟩)
      rw [sweepUpFrom_eq_ofFn (start + 1) len (by omega0)]
      have hHead : Generator.positiveGenerator (strands := n) ⟨start, by omega0⟩ =
          Generator.positiveGenerator (strands := n) ⟨start + 0, by omega0⟩ :=
        congrArg Generator.positiveGenerator (Fin.ext (Nat.add_zero start).symm)
      have hTail : List.ofFn (fun i : Fin len =>
            Generator.positiveGenerator (strands := n) ⟨start + 1 + i.val, by have := i.isLt; omega0⟩) =
          List.ofFn (fun i : Fin len =>
            Generator.positiveGenerator (strands := n) ⟨start + (i.val + 1), by have := i.isLt; omega0⟩) :=
        OfFn.Basic.ofFn_congr (fun i =>
          congrArg (Generator.positiveGenerator (strands := n))
            (Fin.ext (by change start + 1 + i.val = start + (i.val + 1); omega0)))
      rw [hHead, hTail]

/-- The positive torus band `positiveBand n` coincides literally with `sweepUpFrom 0 (n - 1)`. -/
theorem sweepUpFrom_eq_positiveBand (n : Nat) :
    sweepUpFrom (n := n) 0 (n - 1) (by omega0) = PositiveBand.Basic.positiveBand n := by
  rw [sweepUpFrom_eq_ofFn]
  unfold PositiveBand.Basic.positiveBand
  exact OfFn.Basic.ofFn_congr (fun i => congrArg Generator.positiveGenerator (Fin.ext (Nat.zero_add i.val)))

/-- **Full-twist torus-power theorem (`Δ_n² ≡ (σ_0 σ_1 ⋯ σ_{n-2})^n` for every `n : Nat`)**:
the Garside full twist on `n` strands is Artin-equivalent to the `n`-th power of the positive
torus band `positiveBand n`. -/
theorem fullTwist_eq_torus_power (n : Nat) :
    Artin.Equivalent (fullTwist n) (Word.repeatWord (PositiveBand.Basic.positiveBand n) n) := by
  cases n with
  | zero => exact Artin.Equivalent.refl []
  | succ m =>
      have hB : 0 + m ≤ (m + 1) - 1 := by omega0
      have hRep := repeat_sweepUpFrom_eq_prefix_suffix (n := m + 1) 0 m hB m (Nat.le_refl m)
      have hBand : sweepUpFrom (n := m + 1) 0 m hB = PositiveBand.Basic.positiveBand (m + 1) :=
        sweepUpFrom_eq_positiveBand (m + 1)
      rw [hBand] at hRep
      have hPre : bandPrefix (n := m + 1) 0 m m (Nat.le_refl m) hB = halfTwist (m + 1) := by
        have h := bandPrefix_eq_halfTwistAt (n := m + 1) 0 m m (Nat.le_refl m) hB (by omega0)
        have h0 : halfTwistAt (n := m + 1) 0 (m - m) (by omega0) = [] :=
          halfTwistAt_congr (n := m + 1) rfl (Nat.sub_self m) (by omega0) (by omega0)
        rw [h0, Append.append_nil] at h
        exact h
      have hSuf : bandSuffix (n := m + 1) 0 m m (Nat.le_refl m) hB =
          halfTwistRight (n := m + 1) 0 (m + 1) (by omega0) := by
        have h := bandSuffix_eq_halfTwistRight (n := m + 1) 0 m m (Nat.le_refl m) hB (by omega0)
        exact h.trans (halfTwistRight_congr (by omega0) rfl (by omega0) (by omega0))
      rw [hPre, hSuf] at hRep
      have hRight := (halfTwistAt_eq_right (n := m + 1) (m + 1) 0 (by omega0)).append_left (halfTwist (m + 1))
      exact Artin.Equivalent.trans hRight (Artin.Equivalent.symm hRep)

end

end Purelib.Topology.Knot.Braid.Garside
