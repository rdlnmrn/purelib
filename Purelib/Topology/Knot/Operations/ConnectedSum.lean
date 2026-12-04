module

public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Closure.Basic
public import Purelib.Topology.Knot.Closure.Orbits
public import Purelib.Topology.Knot.Surface.Seifert
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.Fin.Bijection.Orbit
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.List.Append
import Purelib.Data.List.Map
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive connected sum and disjoint union of closed braids

Defines the braid connected sum `c₁ # c₂` on `n₁ + n₂ - 1` strands (joining the rightmost
strand of `c₁` to the leftmost strand of `c₂`) and the split disjoint union `c₁ ⊔ c₂` on
`n₁ + n₂` strands. Proves exact writhe additivity, crossing-number additivity, Seifert
Euler-characteristic additivity (`χ(c₁ # c₂) = χ(c₁) + χ(c₂) - 1`), component-count
identities, associativity, mirror distributivity, unknot unit laws, Artin invariance, and
full Markov invariance of disjoint union.
-/

namespace Purelib.Topology.Knot.Operations.ConnectedSum

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Data.List.Map
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Closure.Labeling
open Purelib.Topology.Knot.Closure.Orbits
open Purelib.Topology.Knot.Surface.Seifert

public section

/-! ## Generator embeddings and braid connected sum / disjoint union -/

/-- Embed a generator on `n₁` strands into `n` strands (`n₁ ≤ n`) preserving its index. -/
@[expose] def embedGenLeft {n₁ n : Nat} (h : n₁ ≤ n) (g : Generator n₁) : Generator n :=
  ⟨⟨g.index.val, by have := g.index.isLt; omega0⟩, g.sign⟩

/-- Embed a generator on `n₂` strands into `n` strands by shifting its index by `offset`
(`offset + (n₂ - 1) ≤ n - 1`). -/
@[expose] def embedGenShift {n₂ n : Nat} (offset : Nat) (h : offset + (n₂ - 1) ≤ n - 1)
    (g : Generator n₂) : Generator n :=
  ⟨⟨g.index.val + offset, by have := g.index.isLt; omega0⟩, g.sign⟩

/-- Embed a braid word on `n₁` strands into `n` strands (`n₁ ≤ n`). -/
@[expose] def embedWordLeft {n₁ n : Nat} (h : n₁ ≤ n) (w : Word n₁) : Word n :=
  w.map (embedGenLeft h)

/-- Embed a braid word on `n₂` strands into `n` strands shifted by `offset`. -/
@[expose] def embedWordShift {n₂ n : Nat} (offset : Nat) (h : offset + (n₂ - 1) ≤ n - 1)
    (w : Word n₂) : Word n :=
  w.map (embedGenShift offset h)

/-- Constructive braid connected sum `c₁ # c₂` of two braid closures.
For nonempty braids `n₁ ≥ 1, n₂ ≥ 1`, forms a braid on `n₁ + n₂ - 1` strands placing
`c₁.word` on strands `0 .. n₁ - 1` and `c₂.word` shifted onto strands `n₁ - 1 .. n₁ + n₂ - 2`,
sharing the middle strand `n₁ - 1`. -/
@[expose] def connectedSum (c₁ c₂ : Closure) : Closure :=
  if h1 : c₁.strands = 0 then c₂
  else if h2 : c₂.strands = 0 then c₁
  else
    let n := c₁.strands + c₂.strands - 1
    let w₁ := embedWordLeft (n := n) (by omega0) c₁.word
    let w₂ := embedWordShift (n := n) (c₁.strands - 1) (by omega0) c₂.word
    ⟨n, w₁ ++ w₂⟩

/-- Constructive split disjoint union `c₁ ⊔ c₂` of two braid closures on `n₁ + n₂` strands,
placing `c₁.word` on strands `0 .. n₁ - 1` and `c₂.word` on strands `n₁ .. n₁ + n₂ - 1`. -/
@[expose] def disjointUnion (c₁ c₂ : Closure) : Closure :=
  if h1 : c₁.strands = 0 then c₂
  else if h2 : c₂.strands = 0 then c₁
  else
    let n := c₁.strands + c₂.strands
    let w₁ := embedWordLeft (n := n) (by omega0) c₁.word
    let w₂ := embedWordShift (n := n) c₁.strands (by omega0) c₂.word
    ⟨n, w₁ ++ w₂⟩

/-! ## Algebraic and topological properties -/

/-- `embedWordLeft` preserves word length. -/
theorem length_embedWordLeft {n₁ n : Nat} (h : n₁ ≤ n) (w : Word n₁) :
    (embedWordLeft h w).length = w.length :=
  length_map _ w

/-- `embedWordShift` preserves word length. -/
theorem length_embedWordShift {n₂ n : Nat} (offset : Nat) (h : offset + (n₂ - 1) ≤ n - 1)
    (w : Word n₂) : (embedWordShift offset h w).length = w.length :=
  length_map _ w

/-- `embedWordLeft` preserves writhe. -/
theorem writhe_embedWordLeft {n₁ n : Nat} (h : n₁ ≤ n) :
    ∀ (w : Word n₁), Word.writhe (embedWordLeft h w) = Word.writhe w
  | [] => rfl
  | g :: rest => by
      change Word.writhe (embedGenLeft h g :: embedWordLeft h rest) = Word.writhe (g :: rest)
      rw [Word.writhe_cons, Word.writhe_cons, writhe_embedWordLeft h rest]
      rfl

/-- `embedWordShift` preserves writhe. -/
theorem writhe_embedWordShift {n₂ n : Nat} (offset : Nat) (h : offset + (n₂ - 1) ≤ n - 1) :
    ∀ (w : Word n₂), Word.writhe (embedWordShift offset h w) = Word.writhe w
  | [] => rfl
  | g :: rest => by
      change Word.writhe (embedGenShift offset h g :: embedWordShift offset h rest) = Word.writhe (g :: rest)
      rw [Word.writhe_cons, Word.writhe_cons, writhe_embedWordShift offset h rest]
      rfl

/-- Every 0-strand braid word is necessarily empty. -/
private theorem word_eq_nil_of_strands_zero {n : Nat} (hn : n = 0) :
    ∀ (w : Word n), w = []
  | [] => rfl
  | g :: _ => by
      subst hn
      exact Fin.elim0 g.index

/-- Crossing count of `connectedSum c₁ c₂` is the sum of crossing counts. -/
theorem length_connectedSum (c₁ c₂ : Closure) :
    (connectedSum c₁ c₂).word.length = c₁.word.length + c₂.word.length := by
  unfold connectedSum
  by_cases h1 : c₁.strands = 0
  · rw [dite_eq_left h1, word_eq_nil_of_strands_zero h1 c₁.word]
    change c₂.word.length = 0 + c₂.word.length; omega0
  · rw [dite_eq_right h1]
    by_cases h2 : c₂.strands = 0
    · rw [dite_eq_left h2, word_eq_nil_of_strands_zero h2 c₂.word]
      change c₁.word.length = c₁.word.length + 0; omega0
    · rw [dite_eq_right h2]
      dsimp only
      rw [List.length_append, length_embedWordLeft, length_embedWordShift]

/-- Writhe of `connectedSum c₁ c₂` is the sum of writhes. -/
theorem writhe_connectedSum (c₁ c₂ : Closure) :
    Word.writhe (connectedSum c₁ c₂).word = Word.writhe c₁.word + Word.writhe c₂.word := by
  unfold connectedSum
  by_cases h1 : c₁.strands = 0
  · rw [dite_eq_left h1, word_eq_nil_of_strands_zero h1 c₁.word]
    change Word.writhe c₂.word = 0 + Word.writhe c₂.word
    omega0
  · rw [dite_eq_right h1]
    by_cases h2 : c₂.strands = 0
    · rw [dite_eq_left h2, word_eq_nil_of_strands_zero h2 c₂.word]
      change Word.writhe c₁.word = Word.writhe c₁.word + 0
      omega0
    · rw [dite_eq_right h2]
      dsimp only
      rw [Word.writhe_append, writhe_embedWordLeft, writhe_embedWordShift]

/-- Writhe of `disjointUnion c₁ c₂` is the sum of writhes. -/
theorem writhe_disjointUnion (c₁ c₂ : Closure) :
    Word.writhe (disjointUnion c₁ c₂).word = Word.writhe c₁.word + Word.writhe c₂.word := by
  unfold disjointUnion
  by_cases h1 : c₁.strands = 0
  · rw [dite_eq_left h1, word_eq_nil_of_strands_zero h1 c₁.word]
    change Word.writhe c₂.word = 0 + Word.writhe c₂.word
    omega0
  · rw [dite_eq_right h1]
    by_cases h2 : c₂.strands = 0
    · rw [dite_eq_left h2, word_eq_nil_of_strands_zero h2 c₂.word]
      change Word.writhe c₁.word = Word.writhe c₁.word + 0
      omega0
    · rw [dite_eq_right h2]
      dsimp only
      rw [Word.writhe_append, writhe_embedWordLeft, writhe_embedWordShift]

/-- Seifert Euler characteristic of `connectedSum c₁ c₂`:
`χ(S(c₁ # c₂)) = χ(S(c₁)) + χ(S(c₂)) - 1` (for nonempty braids). -/
theorem seifertEulerChar_connectedSum {c₁ c₂ : Closure}
    (h1 : c₁.strands ≠ 0) (h2 : c₂.strands ≠ 0) :
    seifertEulerChar (connectedSum c₁ c₂) =
      seifertEulerChar c₁ + seifertEulerChar c₂ - 1 := by
  have hStrands : (connectedSum c₁ c₂).strands = c₁.strands + c₂.strands - 1 := by
    unfold connectedSum
    rw [dite_eq_right h1, dite_eq_right h2]
  have hLen := length_connectedSum c₁ c₂
  unfold seifertEulerChar
  omega0

/-- Seifert Euler characteristic of `disjointUnion c₁ c₂` is strictly additive:
`χ(S(c₁ ⊔ c₂)) = χ(S(c₁)) + χ(S(c₂))`. -/
theorem seifertEulerChar_disjointUnion (c₁ c₂ : Closure) :
    seifertEulerChar (disjointUnion c₁ c₂) =
      seifertEulerChar c₁ + seifertEulerChar c₂ := by
  unfold disjointUnion
  by_cases h1 : c₁.strands = 0
  · rw [dite_eq_left h1]
    have hLen1 : c₁.word.length = 0 := by rw [word_eq_nil_of_strands_zero h1 c₁.word]; rfl
    unfold seifertEulerChar
    omega0
  · rw [dite_eq_right h1]
    by_cases h2 : c₂.strands = 0
    · rw [dite_eq_left h2]
      have hLen2 : c₂.word.length = 0 := by rw [word_eq_nil_of_strands_zero h2 c₂.word]; rfl
      unfold seifertEulerChar
      omega0
    · rw [dite_eq_right h2]
      unfold seifertEulerChar
      dsimp only
      rw [List.length_append, length_embedWordLeft, length_embedWordShift]
      omega0

private theorem embedWordLeft_mirror {n₁ n : Nat} (h : n₁ ≤ n) :
    ∀ (w : Word n₁), embedWordLeft h (w.map Generator.reverse) =
      (embedWordLeft h w).map Generator.reverse
  | [] => rfl
  | g :: rest => by
      change embedGenLeft h g.reverse :: embedWordLeft h (rest.map Generator.reverse) =
        (embedGenLeft h g).reverse :: (embedWordLeft h rest).map Generator.reverse
      rw [embedWordLeft_mirror h rest]
      rfl

private theorem embedWordShift_mirror {n₂ n : Nat} (offset : Nat)
    (h : offset + (n₂ - 1) ≤ n - 1) :
    ∀ (w : Word n₂), embedWordShift offset h (w.map Generator.reverse) =
      (embedWordShift offset h w).map Generator.reverse
  | [] => rfl
  | g :: rest => by
      change embedGenShift offset h g.reverse :: embedWordShift offset h (rest.map Generator.reverse) =
        (embedGenShift offset h g).reverse :: (embedWordShift offset h rest).map Generator.reverse
      rw [embedWordShift_mirror offset h rest]
      rfl

/-- Mirroring distributes over `connectedSum`: `mirror (c₁ # c₂) = mirror c₁ # mirror c₂`. -/
theorem mirror_connectedSum (c₁ c₂ : Closure) :
    Markov.mirror (connectedSum c₁ c₂) = connectedSum (Markov.mirror c₁) (Markov.mirror c₂) := by
  unfold connectedSum Markov.mirror mirrorWord
  by_cases h1 : c₁.strands = 0
  · rw [dite_eq_left h1, dite_eq_left h1]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : c₂.strands = 0
    · rw [dite_eq_left h2, dite_eq_left h2]
    · rw [dite_eq_right h2, dite_eq_right h2]
      dsimp only
      rw [map_append, embedWordLeft_mirror, embedWordShift_mirror]

private theorem closure_mk_embedShift_zero {n k : Nat} (hk : k = n)
    (hB : 0 + (n - 1) ≤ k - 1) (w : Word n) :
    (⟨k, embedWordShift (n := k) 0 hB w⟩ : Closure) = ⟨n, w⟩ := by
  subst hk
  have hMap : embedWordShift (n := k) 0 hB w = w := by
    induction w with
    | nil => rfl
    | cons g rest ih =>
        change embedGenShift 0 hB g :: embedWordShift 0 hB rest = g :: rest
        have hG : embedGenShift (n := k) 0 hB g = g := by
          rcases g with ⟨⟨idx, hi⟩, s⟩
          unfold embedGenShift; dsimp only
          exact congrArg (fun x => Generator.mk x s) (Fin.ext (Nat.add_zero idx))
        rw [hG, ih]
  exact congrArg (Closure.mk k) hMap

/-- Left unit law: `⟨1, []⟩ # c = c` for any nonempty braid closure `c`. -/
theorem connectedSum_unknot_left {c : Closure} (h : c.strands ≠ 0) :
    connectedSum ⟨1, []⟩ c = c := by
  rcases c with ⟨n, w⟩
  cases n with
  | zero => exact False.elim (h rfl)
  | succ m =>
      clear h
      unfold connectedSum
      have h1 : (1 : Nat) ≠ 0 := by decide
      have h2 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [dite_eq_right h1, dite_eq_right h2]
      dsimp only
      exact closure_mk_embedShift_zero (by omega0) (by omega0) w

/-- Right unit law: `c # ⟨1, []⟩ = c` for any nonempty braid closure `c`. -/
theorem connectedSum_unknot_right {c : Closure} (h : c.strands ≠ 0) :
    connectedSum c ⟨1, []⟩ = c := by
  rcases c with ⟨n, w⟩
  cases n with
  | zero => exact False.elim (h rfl)
  | succ m =>
      clear h
      unfold connectedSum
      have h1 : (1 : Nat) ≠ 0 := by decide
      have h2 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [dite_eq_right h2, dite_eq_right h1]
      dsimp only
      have hMap : embedWordLeft (n := m + 1) (Nat.le_refl _) w ++ [] = w := by
        rw [List.append_nil]
        induction w with
        | nil => rfl
        | cons g rest ih =>
            change embedGenLeft _ g :: embedWordLeft _ rest = g :: rest
            have hG : embedGenLeft (n := m + 1) (Nat.le_refl _) g = g := by
              rcases g with ⟨⟨idx, hi⟩, s⟩; rfl
            rw [hG, ih]
      exact congrArg (Closure.mk (m + 1)) hMap

/-! ## Artin functoriality of `embedWordLeft` and `embedWordShift` -/

/-- `embedWordLeft` preserves Artin equivalence. -/
theorem embedWordLeft_artin {n₁ n : Nat} (h : n₁ ≤ n) {w₁ w₂ : Word n₁}
    (hEq : Artin.Equivalent w₁ w₂) :
    Artin.Equivalent (embedWordLeft h w₁) (embedWordLeft h w₂) := by
  induction hEq with
  | refl _ => exact Artin.Equivalent.refl _
  | symm _ ih => exact Artin.Equivalent.symm ih
  | trans _ _ ih1 ih2 => exact Artin.Equivalent.trans ih1 ih2
  | step hStep =>
      cases hStep with
      | cancel before after g =>
          unfold embedWordLeft
          rw [map_append, map_append, map_append]
          exact Artin.Equivalent.step
            (Artin.Rewrite.cancel (embedWordLeft h before) (embedWordLeft h after) (embedGenLeft h g))
      | far before after g₁ g₂ hFar =>
          unfold embedWordLeft
          rw [map_append, map_append, map_append, map_append]
          exact Artin.Equivalent.step
            (Artin.Rewrite.far (embedWordLeft h before) (embedWordLeft h after)
              (embedGenLeft h g₁) (embedGenLeft h g₂) hFar)
      | artin before after idx s =>
          unfold embedWordLeft
          rw [map_append, map_append, map_append, map_append]
          let idx' : Fin (n - 2) := ⟨idx.val, by have := idx.isLt; omega0⟩
          exact Artin.Equivalent.step
            (Artin.Rewrite.artin (embedWordLeft h before) (embedWordLeft h after) idx' s)

/-- `embedWordShift` preserves Artin equivalence. -/
theorem embedWordShift_artin {n₂ n : Nat} (offset : Nat) (h : offset + (n₂ - 1) ≤ n - 1)
    {w₁ w₂ : Word n₂} (hEq : Artin.Equivalent w₁ w₂) :
    Artin.Equivalent (embedWordShift offset h w₁) (embedWordShift offset h w₂) := by
  induction hEq with
  | refl _ => exact Artin.Equivalent.refl _
  | symm _ ih => exact Artin.Equivalent.symm ih
  | trans _ _ ih1 ih2 => exact Artin.Equivalent.trans ih1 ih2
  | step hStep =>
      cases hStep with
      | cancel before after g =>
          unfold embedWordShift
          rw [map_append, map_append, map_append]
          exact Artin.Equivalent.step
            (Artin.Rewrite.cancel (embedWordShift offset h before) (embedWordShift offset h after)
              (embedGenShift offset h g))
      | far before after g₁ g₂ hFar =>
          unfold embedWordShift
          rw [map_append, map_append, map_append, map_append]
          have hFar' : (embedGenShift offset h g₁).index.val + 1 < (embedGenShift offset h g₂).index.val ∨
              (embedGenShift offset h g₂).index.val + 1 < (embedGenShift offset h g₁).index.val := by
            cases hFar with
            | inl h1 => exact Or.inl (by dsimp [embedGenShift]; omega0)
            | inr h2 => exact Or.inr (by dsimp [embedGenShift]; omega0)
          exact Artin.Equivalent.step
            (Artin.Rewrite.far (embedWordShift offset h before) (embedWordShift offset h after)
              (embedGenShift offset h g₁) (embedGenShift offset h g₂) hFar')
      | artin before after idx s =>
          unfold embedWordShift
          rw [map_append, map_append, map_append, map_append]
          let idx' : Fin (n - 2) := ⟨idx.val + offset, by have := idx.isLt; omega0⟩
          have hLow : embedGenShift offset h (Generator.lower idx s) = Generator.lower idx' s := rfl
          have hUp : embedGenShift offset h (Generator.upper idx s) = Generator.upper idx' s := by
            unfold embedGenShift Generator.upper
            dsimp only [idx']
            exact congrArg (fun x => Generator.mk x s)
              (Fin.ext (show idx.val + 1 + offset = idx.val + offset + 1 by omega0))
          change Artin.Equivalent
            (embedWordShift offset h before ++
              [embedGenShift offset h (Generator.lower idx s),
               embedGenShift offset h (Generator.upper idx s),
               embedGenShift offset h (Generator.lower idx s)] ++
              embedWordShift offset h after)
            (embedWordShift offset h before ++
              [embedGenShift offset h (Generator.upper idx s),
               embedGenShift offset h (Generator.lower idx s),
               embedGenShift offset h (Generator.upper idx s)] ++
              embedWordShift offset h after)
          rw [hLow, hUp]
          exact Artin.Equivalent.step
            (Artin.Rewrite.artin (embedWordShift offset h before) (embedWordShift offset h after) idx' s)

/-! ## Additional algebraic identities, associativity, and Artin congruence -/

/-- Crossing count of `disjointUnion c₁ c₂` is the sum of crossing counts. -/
theorem length_disjointUnion (c₁ c₂ : Closure) :
    (disjointUnion c₁ c₂).word.length = c₁.word.length + c₂.word.length := by
  unfold disjointUnion
  cases decEq c₁.strands 0 with
  | isTrue h1 =>
      rw [dite_eq_left h1, word_eq_nil_of_strands_zero h1 c₁.word]
      change c₂.word.length = 0 + c₂.word.length; omega0
  | isFalse h1 =>
      rw [dite_eq_right h1]
      cases decEq c₂.strands 0 with
      | isTrue h2 =>
          rw [dite_eq_left h2, word_eq_nil_of_strands_zero h2 c₂.word]
          change c₁.word.length = c₁.word.length + 0; omega0
      | isFalse h2 =>
          rw [dite_eq_right h2]
          dsimp only
          rw [List.length_append, length_embedWordLeft, length_embedWordShift]

/-- Mirroring distributes over `disjointUnion`:
`mirror (c₁ ⊔ c₂) = mirror c₁ ⊔ mirror c₂`. -/
theorem mirror_disjointUnion (c₁ c₂ : Closure) :
    Markov.mirror (disjointUnion c₁ c₂) = disjointUnion (Markov.mirror c₁) (Markov.mirror c₂) := by
  unfold disjointUnion Markov.mirror mirrorWord
  cases decEq c₁.strands 0 with
  | isTrue h1 => rw [dite_eq_left h1, dite_eq_left h1]
  | isFalse h1 =>
      rw [dite_eq_right h1, dite_eq_right h1]
      cases decEq c₂.strands 0 with
      | isTrue h2 => rw [dite_eq_left h2, dite_eq_left h2]
      | isFalse h2 =>
          rw [dite_eq_right h2, dite_eq_right h2]
          dsimp only
          rw [map_append, embedWordLeft_mirror, embedWordShift_mirror]

/-- Connected sum respects Artin equivalence in both factors (as a Markov equivalence). -/
theorem connectedSum_artin {n₁ n₂ : Nat} {w₁ w₁' : Word n₁} {w₂ w₂' : Word n₂}
    (h1 : Artin.Equivalent w₁ w₁') (h2 : Artin.Equivalent w₂ w₂') :
    Markov.Equivalent (connectedSum ⟨n₁, w₁⟩ ⟨n₂, w₂⟩) (connectedSum ⟨n₁, w₁'⟩ ⟨n₂, w₂'⟩) := by
  unfold connectedSum
  cases decEq n₁ 0 with
  | isTrue hn1 =>
      rw [dite_eq_left hn1, dite_eq_left hn1]
      exact .step (.artin h2)
  | isFalse hn1 =>
      rw [dite_eq_right hn1, dite_eq_right hn1]
      cases decEq n₂ 0 with
      | isTrue hn2 =>
          rw [dite_eq_left hn2, dite_eq_left hn2]
          exact .step (.artin h1)
      | isFalse hn2 =>
          rw [dite_eq_right hn2, dite_eq_right hn2]
          dsimp only
          exact .step (.artin (Artin.Equivalent.trans
            ((embedWordLeft_artin (by omega0) h1).append_right _)
            ((embedWordShift_artin (n₁ - 1) (by omega0) h2).append_left _)))

/-- Disjoint union respects Artin equivalence in both factors (as a Markov equivalence). -/
theorem disjointUnion_artin {n₁ n₂ : Nat} {w₁ w₁' : Word n₁} {w₂ w₂' : Word n₂}
    (h1 : Artin.Equivalent w₁ w₁') (h2 : Artin.Equivalent w₂ w₂') :
    Markov.Equivalent (disjointUnion ⟨n₁, w₁⟩ ⟨n₂, w₂⟩) (disjointUnion ⟨n₁, w₁'⟩ ⟨n₂, w₂'⟩) := by
  unfold disjointUnion
  cases decEq n₁ 0 with
  | isTrue hn1 =>
      rw [dite_eq_left hn1, dite_eq_left hn1]
      exact .step (.artin h2)
  | isFalse hn1 =>
      rw [dite_eq_right hn1, dite_eq_right hn1]
      cases decEq n₂ 0 with
      | isTrue hn2 =>
          rw [dite_eq_left hn2, dite_eq_left hn2]
          exact .step (.artin h1)
      | isFalse hn2 =>
          rw [dite_eq_right hn2, dite_eq_right hn2]
          dsimp only
          exact .step (.artin (Artin.Equivalent.trans
            ((embedWordLeft_artin (by omega0) h1).append_right _)
            ((embedWordShift_artin n₁ (by omega0) h2).append_left _)))

private theorem embedWordLeft_embedWordLeft {n₁ n₂ n : Nat} (h12 : n₁ ≤ n₂) (h2 : n₂ ≤ n)
    (h1 : n₁ ≤ n) : ∀ (w : Word n₁),
    embedWordLeft h2 (embedWordLeft h12 w) = embedWordLeft h1 w
  | [] => rfl
  | g :: rest => by
      change embedGenLeft h2 (embedGenLeft h12 g) :: embedWordLeft h2 (embedWordLeft h12 rest) =
        embedGenLeft h1 g :: embedWordLeft h1 rest
      rw [embedWordLeft_embedWordLeft h12 h2 h1 rest]
      rfl

private theorem embedWordLeft_embedWordShift {n₂ m n : Nat} (offset : Nat)
    (h1 : offset + (n₂ - 1) ≤ m - 1) (h2 : m ≤ n) (h3 : offset + (n₂ - 1) ≤ n - 1) :
    ∀ (w : Word n₂),
      embedWordLeft h2 (embedWordShift offset h1 w) = embedWordShift offset h3 w
  | [] => rfl
  | g :: rest => by
      change embedGenLeft h2 (embedGenShift offset h1 g) ::
          embedWordLeft h2 (embedWordShift offset h1 rest) =
        embedGenShift offset h3 g :: embedWordShift offset h3 rest
      rw [embedWordLeft_embedWordShift offset h1 h2 h3 rest]
      rfl

private theorem embedWordShift_embedWordLeft {n₁ m n : Nat} (offset : Nat)
    (h1 : n₁ ≤ m) (h2 : offset + (m - 1) ≤ n - 1) (h3 : offset + (n₁ - 1) ≤ n - 1) :
    ∀ (w : Word n₁),
      embedWordShift offset h2 (embedWordLeft h1 w) = embedWordShift offset h3 w
  | [] => rfl
  | g :: rest => by
      change embedGenShift offset h2 (embedGenLeft h1 g) ::
          embedWordShift offset h2 (embedWordLeft h1 rest) =
        embedGenShift offset h3 g :: embedWordShift offset h3 rest
      rw [embedWordShift_embedWordLeft offset h1 h2 h3 rest]
      rfl

private theorem embedWordShift_embedWordShift {n₃ m n : Nat} (off₁ off₂ off₃ : Nat)
    (hOff : off₁ + off₂ = off₃)
    (h1 : off₁ + (n₃ - 1) ≤ m - 1) (h2 : off₂ + (m - 1) ≤ n - 1) (h3 : off₃ + (n₃ - 1) ≤ n - 1) :
    ∀ (w : Word n₃),
      embedWordShift off₂ h2 (embedWordShift off₁ h1 w) = embedWordShift off₃ h3 w
  | [] => rfl
  | g :: rest => by
      change embedGenShift off₂ h2 (embedGenShift off₁ h1 g) ::
          embedWordShift off₂ h2 (embedWordShift off₁ h1 rest) =
        embedGenShift off₃ h3 g :: embedWordShift off₃ h3 rest
      have hG : embedGenShift off₂ h2 (embedGenShift off₁ h1 g) = embedGenShift off₃ h3 g := by
        rcases g with ⟨⟨idx, hi⟩, s⟩
        unfold embedGenShift; dsimp only
        exact congrArg (fun x => Generator.mk x s)
          (Fin.ext (show idx + off₁ + off₂ = idx + off₃ by omega0))
      rw [hG, embedWordShift_embedWordShift off₁ off₂ off₃ hOff h1 h2 h3 rest]

private theorem closure_mk_connectedSum_assoc {n₁ n₂ n₃ nL nR : Nat}
    (hn1 : n₁ ≠ 0) (hn2 : n₂ ≠ 0) (hn3 : n₃ ≠ 0)
    (hnL : nL = n₁ + n₂ - 1 + n₃ - 1) (hnR : nR = n₁ + (n₂ + n₃ - 1) - 1)
    (w₁ : Word n₁) (w₂ : Word n₂) (w₃ : Word n₃) :
    (⟨nL, embedWordLeft (n := nL) (by omega0)
        (embedWordLeft (n := n₁ + n₂ - 1) (by omega0) w₁ ++
          embedWordShift (n := n₁ + n₂ - 1) (n₁ - 1) (by omega0) w₂) ++
        embedWordShift (n := nL) (n₁ + n₂ - 1 - 1) (by omega0) w₃⟩ : Closure) =
      ⟨nR, embedWordLeft (n := nR) (by omega0) w₁ ++
        embedWordShift (n := nR) (n₁ - 1) (by omega0)
          (embedWordLeft (n := n₂ + n₃ - 1) (by omega0) w₂ ++
            embedWordShift (n := n₂ + n₃ - 1) (n₂ - 1) (by omega0) w₃)⟩ := by
  have hEq : nL = nR := by omega0
  subst hEq
  apply congrArg (Closure.mk nL)
  unfold embedWordLeft embedWordShift
  rw [map_append, map_append]
  change (embedWordLeft (n := nL) (by omega0) (embedWordLeft (n := n₁ + n₂ - 1) (by omega0) w₁) ++
      embedWordLeft (n := nL) (by omega0) (embedWordShift (n := n₁ + n₂ - 1) (n₁ - 1) (by omega0) w₂)) ++
      embedWordShift (n := nL) (n₁ + n₂ - 1 - 1) (by omega0) w₃ =
    embedWordLeft (n := nL) (by omega0) w₁ ++
      (embedWordShift (n := nL) (n₁ - 1) (by omega0) (embedWordLeft (n := n₂ + n₃ - 1) (by omega0) w₂) ++
        embedWordShift (n := nL) (n₁ - 1) (by omega0)
          (embedWordShift (n := n₂ + n₃ - 1) (n₂ - 1) (by omega0) w₃))
  rw [embedWordLeft_embedWordLeft _ _ (by omega0),
    embedWordLeft_embedWordShift _ _ _ (by omega0),
    embedWordShift_embedWordLeft _ _ _ (by omega0),
    embedWordShift_embedWordShift (n₂ - 1) (n₁ - 1) (n₁ + n₂ - 1 - 1) (by omega0) _ _ (by omega0),
    Append.append_assoc]

/-- Braid connected sum is strictly associative: `(c₁ # c₂) # c₃ = c₁ # (c₂ # c₃)`. -/
theorem connectedSum_assoc (c₁ c₂ c₃ : Closure) :
    connectedSum (connectedSum c₁ c₂) c₃ = connectedSum c₁ (connectedSum c₂ c₃) := by
  rcases c₁ with ⟨n₁, w₁⟩
  rcases c₂ with ⟨n₂, w₂⟩
  rcases c₃ with ⟨n₃, w₃⟩
  cases decEq n₁ 0 with
  | isTrue h1 =>
      have hL : connectedSum ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ = ⟨n₂, w₂⟩ := by
        unfold connectedSum; rw [dite_eq_left h1]
      have hR : connectedSum ⟨n₁, w₁⟩ (connectedSum ⟨n₂, w₂⟩ ⟨n₃, w₃⟩) =
          connectedSum ⟨n₂, w₂⟩ ⟨n₃, w₃⟩ := by
        unfold connectedSum; rw [dite_eq_left h1]
      rw [hL, hR]
  | isFalse h1 =>
      cases decEq n₂ 0 with
      | isTrue h2 =>
          have hL : connectedSum ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ = ⟨n₁, w₁⟩ := by
            unfold connectedSum; rw [dite_eq_right h1, dite_eq_left h2]
          have hR : connectedSum ⟨n₂, w₂⟩ ⟨n₃, w₃⟩ = ⟨n₃, w₃⟩ := by
            unfold connectedSum; rw [dite_eq_left h2]
          rw [hL, hR]
      | isFalse h2 =>
          cases decEq n₃ 0 with
          | isTrue h3 =>
              have h12 : n₁ + n₂ - 1 ≠ 0 := by omega0
              have hL1 : connectedSum ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ =
                  ⟨n₁ + n₂ - 1, embedWordLeft (n := n₁ + n₂ - 1) (by omega0) w₁ ++
                    embedWordShift (n := n₁ + n₂ - 1) (n₁ - 1) (by omega0) w₂⟩ := by
                unfold connectedSum; rw [dite_eq_right h1, dite_eq_right h2]
              have hR1 : connectedSum ⟨n₂, w₂⟩ ⟨n₃, w₃⟩ = ⟨n₂, w₂⟩ := by
                unfold connectedSum; rw [dite_eq_right h2, dite_eq_left h3]
              rw [hL1, hR1]
              have hL2 : connectedSum
                  ⟨n₁ + n₂ - 1, embedWordLeft (n := n₁ + n₂ - 1) (by omega0) w₁ ++
                    embedWordShift (n := n₁ + n₂ - 1) (n₁ - 1) (by omega0) w₂⟩ ⟨n₃, w₃⟩ =
                  ⟨n₁ + n₂ - 1, embedWordLeft (n := n₁ + n₂ - 1) (by omega0) w₁ ++
                    embedWordShift (n := n₁ + n₂ - 1) (n₁ - 1) (by omega0) w₂⟩ := by
                unfold connectedSum; rw [dite_eq_right h12, dite_eq_left h3]
              rw [hL2, hL1]
          | isFalse h3 =>
              have h12 : n₁ + n₂ - 1 ≠ 0 := by omega0
              have h23 : n₂ + n₃ - 1 ≠ 0 := by omega0
              have hL1 : connectedSum ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ =
                  ⟨n₁ + n₂ - 1, embedWordLeft (n := n₁ + n₂ - 1) (by omega0) w₁ ++
                    embedWordShift (n := n₁ + n₂ - 1) (n₁ - 1) (by omega0) w₂⟩ := by
                unfold connectedSum; rw [dite_eq_right h1, dite_eq_right h2]
              have hR1 : connectedSum ⟨n₂, w₂⟩ ⟨n₃, w₃⟩ =
                  ⟨n₂ + n₃ - 1, embedWordLeft (n := n₂ + n₃ - 1) (by omega0) w₂ ++
                    embedWordShift (n := n₂ + n₃ - 1) (n₂ - 1) (by omega0) w₃⟩ := by
                unfold connectedSum; rw [dite_eq_right h2, dite_eq_right h3]
              rw [hL1, hR1]
              have hL2 : connectedSum
                  ⟨n₁ + n₂ - 1, embedWordLeft (n := n₁ + n₂ - 1) (by omega0) w₁ ++
                    embedWordShift (n := n₁ + n₂ - 1) (n₁ - 1) (by omega0) w₂⟩ ⟨n₃, w₃⟩ =
                  ⟨n₁ + n₂ - 1 + n₃ - 1,
                    embedWordLeft (n := n₁ + n₂ - 1 + n₃ - 1) (by omega0)
                      (embedWordLeft (n := n₁ + n₂ - 1) (by omega0) w₁ ++
                        embedWordShift (n := n₁ + n₂ - 1) (n₁ - 1) (by omega0) w₂) ++
                    embedWordShift (n := n₁ + n₂ - 1 + n₃ - 1) (n₁ + n₂ - 1 - 1) (by omega0) w₃⟩ := by
                unfold connectedSum; rw [dite_eq_right h12, dite_eq_right h3]
              have hR2 : connectedSum ⟨n₁, w₁⟩
                  ⟨n₂ + n₃ - 1, embedWordLeft (n := n₂ + n₃ - 1) (by omega0) w₂ ++
                    embedWordShift (n := n₂ + n₃ - 1) (n₂ - 1) (by omega0) w₃⟩ =
                  ⟨n₁ + (n₂ + n₃ - 1) - 1,
                    embedWordLeft (n := n₁ + (n₂ + n₃ - 1) - 1) (by omega0) w₁ ++
                    embedWordShift (n := n₁ + (n₂ + n₃ - 1) - 1) (n₁ - 1) (by omega0)
                      (embedWordLeft (n := n₂ + n₃ - 1) (by omega0) w₂ ++
                        embedWordShift (n := n₂ + n₃ - 1) (n₂ - 1) (by omega0) w₃)⟩ := by
                unfold connectedSum; rw [dite_eq_right h1, dite_eq_right h23]
              rw [hL2, hR2]
              exact closure_mk_connectedSum_assoc h1 h2 h3 rfl rfl w₁ w₂ w₃

/-! ## Component counts of disjoint union and connected sum -/

/-- Action of `embedGenLeft` on strands `< n₁`. -/
private theorem embedGenLeft_perm_lt {n₁ n : Nat} (h : n₁ ≤ n) (g : Generator n₁)
    (i : Fin n) (hi : i.val < n₁) :
    (embedGenLeft h g).permutation.forward i =
      ⟨(g.permutation.forward ⟨i.val, hi⟩).val,
        Nat.lt_of_lt_of_le (g.permutation.forward ⟨i.val, hi⟩).isLt h⟩ := by
  apply Fin.ext
  change (Transposition.swapIndices (embedGenLeft h g).left (embedGenLeft h g).right i).val =
    (Transposition.swapIndices g.left g.right ⟨i.val, hi⟩).val
  unfold Transposition.swapIndices
  cases decEq (⟨i.val, hi⟩ : Fin n₁) g.left with
  | isTrue hL =>
      have hv : i.val = g.index.val := congrArg Fin.val hL
      have hL' : i = (embedGenLeft h g).left := Fin.ext hv
      rw [ite_eq_left hL, ite_eq_left hL']; rfl
  | isFalse hL =>
      have hL' : i ≠ (embedGenLeft h g).left := fun eq => by
        have hv : i.val = g.index.val := congrArg Fin.val eq
        exact hL (Fin.ext hv)
      rw [ite_eq_right hL, ite_eq_right hL']
      cases decEq (⟨i.val, hi⟩ : Fin n₁) g.right with
      | isTrue hR =>
          have hv : i.val = g.index.val + 1 := congrArg Fin.val hR
          have hR' : i = (embedGenLeft h g).right := Fin.ext hv
          rw [ite_eq_left hR, ite_eq_left hR']; rfl
      | isFalse hR =>
          have hR' : i ≠ (embedGenLeft h g).right := fun eq => by
            have hv : i.val = g.index.val + 1 := congrArg Fin.val eq
            exact hR (Fin.ext hv)
          rw [ite_eq_right hR, ite_eq_right hR']

/-- `embedGenLeft` fixes every strand `≥ n₁`. -/
private theorem embedGenLeft_perm_ge {n₁ n : Nat} (h : n₁ ≤ n) (g : Generator n₁)
    (i : Fin n) (hi : n₁ ≤ i.val) :
    (embedGenLeft h g).permutation.forward i = i := by
  apply Fin.ext
  change (Transposition.swapIndices (embedGenLeft h g).left (embedGenLeft h g).right i).val = i.val
  unfold Transposition.swapIndices
  have hg := g.index.isLt
  have hL : i ≠ (embedGenLeft h g).left := fun eq => by
    have := congrArg Fin.val eq; change i.val = g.index.val at this; omega0
  have hR : i ≠ (embedGenLeft h g).right := fun eq => by
    clear hL
    have := congrArg Fin.val eq; change i.val = g.index.val + 1 at this; omega0
  rw [ite_eq_right hL, ite_eq_right hR]

/-- Action of `embedWordLeft` on strands `< n₁`. -/
private theorem embedWordLeft_perm_lt {n₁ n : Nat} (h : n₁ ≤ n) :
    ∀ (w : Word n₁) (i : Fin n) (hi : i.val < n₁),
      (embedWordLeft h w).permutation.forward i =
        ⟨(w.permutation.forward ⟨i.val, hi⟩).val,
          Nat.lt_of_lt_of_le (w.permutation.forward ⟨i.val, hi⟩).isLt h⟩
  | [], i, _ => Fin.ext rfl
  | g :: rest, i, hi => by
      change (embedWordLeft h rest).permutation.forward
          ((embedGenLeft h g).permutation.forward i) =
        ⟨((Word.permutation rest).forward (g.permutation.forward ⟨i.val, hi⟩)).val, _⟩
      rw [embedGenLeft_perm_lt h g i hi]
      exact embedWordLeft_perm_lt h rest _ (g.permutation.forward ⟨i.val, hi⟩).isLt

/-- `embedWordLeft` fixes every strand `≥ n₁`. -/
private theorem embedWordLeft_perm_ge {n₁ n : Nat} (h : n₁ ≤ n) :
    ∀ (w : Word n₁) (i : Fin n) (_hi : n₁ ≤ i.val),
      (embedWordLeft h w).permutation.forward i = i
  | [], _, _ => rfl
  | g :: rest, i, hi => by
      change (embedWordLeft h rest).permutation.forward
          ((embedGenLeft h g).permutation.forward i) = i
      rw [embedGenLeft_perm_ge h g i hi]
      exact embedWordLeft_perm_ge h rest i hi

/-- `embedGenShift` fixes every strand `< offset`. -/
private theorem embedGenShift_perm_lt {n₂ n : Nat} (offset : Nat)
    (h : offset + (n₂ - 1) ≤ n - 1) (g : Generator n₂)
    (i : Fin n) (hi : i.val < offset) :
    (embedGenShift offset h g).permutation.forward i = i := by
  apply Fin.ext
  change (Transposition.swapIndices (embedGenShift offset h g).left
      (embedGenShift offset h g).right i).val = i.val
  unfold Transposition.swapIndices
  have hL : i ≠ (embedGenShift offset h g).left := fun eq => by
    have := congrArg Fin.val eq; change i.val = g.index.val + offset at this; omega0
  have hR : i ≠ (embedGenShift offset h g).right := fun eq => by
    clear hL
    have := congrArg Fin.val eq; change i.val = g.index.val + offset + 1 at this; omega0
  rw [ite_eq_right hL, ite_eq_right hR]

/-- Action of `embedGenShift` on strands in `[offset, offset + n₂)`. -/
private theorem embedGenShift_perm_ge {n₂ n : Nat} (offset : Nat)
    (h : offset + (n₂ - 1) ≤ n - 1) (hTop : offset + n₂ ≤ n) (g : Generator n₂)
    (i : Fin n) (hLo : offset ≤ i.val) (hHi : i.val < offset + n₂) :
    (embedGenShift offset h g).permutation.forward i =
      ⟨offset + (g.permutation.forward ⟨i.val - offset, by omega0⟩).val,
        by have := (g.permutation.forward ⟨i.val - offset, by omega0⟩).isLt; omega0⟩ := by
  apply Fin.ext
  change (Transposition.swapIndices (embedGenShift offset h g).left
      (embedGenShift offset h g).right i).val =
    offset + (Transposition.swapIndices g.left g.right ⟨i.val - offset, by omega0⟩).val
  unfold Transposition.swapIndices
  cases decEq (⟨i.val - offset, by omega0⟩ : Fin n₂) g.left with
  | isTrue hL =>
      have hv : i.val - offset = g.index.val := congrArg Fin.val hL
      have hL' : i = (embedGenShift offset h g).left := Fin.ext (by
        change i.val = g.index.val + offset; omega0)
      rw [ite_eq_left hL, ite_eq_left hL']
      change g.index.val + offset + 1 = offset + (g.index.val + 1); omega0
  | isFalse hL =>
      have hL' : i ≠ (embedGenShift offset h g).left := fun eq =>
        hL (Fin.ext (by
          have hv : i.val = g.index.val + offset := congrArg Fin.val eq
          change i.val - offset = g.index.val; omega0))
      rw [ite_eq_right hL, ite_eq_right hL']
      cases decEq (⟨i.val - offset, by omega0⟩ : Fin n₂) g.right with
      | isTrue hR =>
          have hv : i.val - offset = g.index.val + 1 := congrArg Fin.val hR
          have hR' : i = (embedGenShift offset h g).right := Fin.ext (by
            change i.val = g.index.val + offset + 1; omega0)
          rw [ite_eq_left hR, ite_eq_left hR']
          change g.index.val + offset = offset + g.index.val; omega0
      | isFalse hR =>
          have hR' : i ≠ (embedGenShift offset h g).right := fun eq =>
            hR (Fin.ext (by
              clear hL hL' hR
              have hv : i.val = g.index.val + offset + 1 := congrArg Fin.val eq
              change i.val - offset = g.index.val + 1; omega0))
          rw [ite_eq_right hR, ite_eq_right hR']
          clear hL hL' hR hR'
          change i.val = offset + (i.val - offset); omega0

/-- `embedWordShift` fixes every strand `< offset`. -/
private theorem embedWordShift_perm_lt {n₂ n : Nat} (offset : Nat)
    (h : offset + (n₂ - 1) ≤ n - 1) :
    ∀ (w : Word n₂) (i : Fin n) (_hi : i.val < offset),
      (embedWordShift offset h w).permutation.forward i = i
  | [], _, _ => rfl
  | g :: rest, i, hi => by
      change (embedWordShift offset h rest).permutation.forward
          ((embedGenShift offset h g).permutation.forward i) = i
      rw [embedGenShift_perm_lt offset h g i hi]
      exact embedWordShift_perm_lt offset h rest i hi

/-- Action of `embedWordShift` on strands in `[offset, offset + n₂)`. -/
private theorem embedWordShift_perm_ge {n₂ n : Nat} (offset : Nat)
    (h : offset + (n₂ - 1) ≤ n - 1) (hTop : offset + n₂ ≤ n) :
    ∀ (w : Word n₂) (i : Fin n) (hLo : offset ≤ i.val) (hHi : i.val < offset + n₂),
      (embedWordShift offset h w).permutation.forward i =
        ⟨offset + (w.permutation.forward ⟨i.val - offset, by omega0⟩).val,
          by have := (w.permutation.forward ⟨i.val - offset, by omega0⟩).isLt; omega0⟩
  | [], i, hLo, _ => Fin.ext (by change i.val = offset + (i.val - offset); omega0)
  | g :: rest, i, hLo, hHi => by
      change (embedWordShift offset h rest).permutation.forward
          ((embedGenShift offset h g).permutation.forward i) =
        ⟨offset + ((Word.permutation rest).forward
          (g.permutation.forward ⟨i.val - offset, by omega0⟩)).val, _⟩
      rw [embedGenShift_perm_ge offset h hTop g i hLo hHi]
      have hNext := (g.permutation.forward ⟨i.val - offset, by omega0⟩).isLt
      have hSub := embedWordShift_perm_ge offset h hTop rest
        ⟨offset + (g.permutation.forward ⟨i.val - offset, by omega0⟩).val, by omega0⟩
        (by dsimp only; omega0) (by dsimp only; omega0)
      rw [hSub]
      apply Fin.ext
      dsimp only
      have hIdx : (⟨offset + (g.permutation.forward ⟨i.val - offset, by omega0⟩).val - offset,
          by omega0⟩ : Fin n₂) = g.permutation.forward ⟨i.val - offset, by omega0⟩ :=
        Fin.ext (by dsimp only; omega0)
      rw [hIdx]

/-- Every empty (0-strand) braid closure has component count 0. -/
private theorem componentCount_zero_of_strands_zero {c : Closure} (h : c.strands = 0) :
    componentCount c = 0 := by
  let L : ComponentLabeling c 0 :=
    { componentOfStrand := fun s => Fin.elim0 (h ▸ s)
      preserved := fun s => Fin.elim0 (h ▸ s)
      represented := fun k => Fin.elim0 k
      separated := fun s => Fin.elim0 (h ▸ s) }
  exact (labeling_count_eq L).symm

/-- Component count of a disjoint union is the exact sum:
`componentCount (c₁ ⊔ c₂) = componentCount c₁ + componentCount c₂`. -/
theorem componentCount_disjointUnion (c₁ c₂ : Closure) :
    componentCount (disjointUnion c₁ c₂) = componentCount c₁ + componentCount c₂ := by
  cases decEq c₁.strands 0 with
  | isTrue h1 =>
      have hU : disjointUnion c₁ c₂ = c₂ := by unfold disjointUnion; rw [dite_eq_left h1]
      rw [hU, componentCount_zero_of_strands_zero h1]; omega0
  | isFalse h1 =>
      cases decEq c₂.strands 0 with
      | isTrue h2 =>
          have hU : disjointUnion c₁ c₂ = c₁ := by
            unfold disjointUnion; rw [dite_eq_right h1, dite_eq_left h2]
          rw [hU, componentCount_zero_of_strands_zero h2]; omega0
      | isFalse h2 =>
          let n₁ := c₁.strands
          let n₂ := c₂.strands
          let n := n₁ + n₂
          let hL : n₁ ≤ n := by omega0
          let hS : n₁ + (n₂ - 1) ≤ n - 1 := by omega0
          let w := embedWordLeft hL c₁.word ++ embedWordShift n₁ hS c₂.word
          have hU : disjointUnion c₁ c₂ = ⟨n, w⟩ := by
            unfold disjointUnion; rw [dite_eq_right h1, dite_eq_right h2]
          rw [hU]
          let k₁ := componentCount c₁
          let k₂ := componentCount c₂
          let L₁ := canonicalLabeling c₁
          let L₂ := canonicalLabeling c₂
          have hPermLt : ∀ (i : Fin n) (hi : i.val < n₁),
              w.permutation.forward i =
                ⟨(c₁.permutation.forward ⟨i.val, hi⟩).val,
                  Nat.lt_of_lt_of_le (c₁.permutation.forward ⟨i.val, hi⟩).isLt hL⟩ := by
            intro i hi
            rw [Word.permutation_append]
            change (embedWordShift n₁ hS c₂.word).permutation.forward
                ((embedWordLeft hL c₁.word).permutation.forward i) = _
            rw [embedWordLeft_perm_lt hL c₁.word i hi]
            exact embedWordShift_perm_lt n₁ hS c₂.word _
              (c₁.permutation.forward ⟨i.val, hi⟩).isLt
          have hPermGe : ∀ (i : Fin n) (hi : n₁ ≤ i.val),
              w.permutation.forward i =
                ⟨n₁ + (c₂.permutation.forward ⟨i.val - n₁, by have := i.isLt; omega0⟩).val,
                  by have := (c₂.permutation.forward ⟨i.val - n₁, by have := i.isLt; omega0⟩).isLt
                     omega0⟩ := by
            intro i hi
            rw [Word.permutation_append]
            change (embedWordShift n₁ hS c₂.word).permutation.forward
                ((embedWordLeft hL c₁.word).permutation.forward i) = _
            rw [embedWordLeft_perm_ge hL c₁.word i hi]
            exact embedWordShift_perm_ge n₁ hS (Nat.le_refl n) c₂.word i hi i.isLt
          have hIterLt : ∀ (steps : Nat) (x : Fin n₁),
              iterateForward w.permutation steps ⟨x.val, by have := x.isLt; omega0⟩ =
                ⟨(iterateForward c₁.permutation steps x).val,
                  by have := (iterateForward c₁.permutation steps x).isLt; omega0⟩ := by
            intro steps
            induction steps with
            | zero => intro x; rfl
            | succ m ih =>
                intro x
                apply Fin.ext
                rw [iterateForward_succ, ih x, hPermLt]
                change (c₁.permutation.forward (iterateForward c₁.permutation m x)).val =
                  (iterateForward c₁.permutation (m + 1) x).val
                rw [iterateForward_succ]
          have hIterGe : ∀ (steps : Nat) (y : Fin n₂),
              iterateForward w.permutation steps ⟨n₁ + y.val, by have := y.isLt; omega0⟩ =
                ⟨n₁ + (iterateForward c₂.permutation steps y).val,
                  by have := (iterateForward c₂.permutation steps y).isLt; omega0⟩ := by
            intro steps
            induction steps with
            | zero => intro y; rfl
            | succ m ih =>
                intro y
                apply Fin.ext
                rw [iterateForward_succ, ih y, hPermGe _ (by dsimp only; omega0)]
                dsimp only
                have hIdx : (⟨n₁ + (iterateForward c₂.permutation m y).val - n₁,
                    by have := (iterateForward c₂.permutation m y).isLt; omega0⟩ : Fin n₂) =
                    iterateForward c₂.permutation m y := Fin.ext (by dsimp only; omega0)
                rw [hIdx, iterateForward_succ]
          let labOf (s : Fin n) : Fin (k₁ + k₂) :=
            if hs : s.val < n₁ then
              ⟨(L₁.componentOfStrand ⟨s.val, hs⟩).val,
                by have := (L₁.componentOfStrand ⟨s.val, hs⟩).isLt; omega0⟩
            else
              ⟨k₁ + (L₂.componentOfStrand ⟨s.val - n₁, by have hsLt : s.val < n := s.isLt; omega0⟩).val,
                by have := (L₂.componentOfStrand ⟨s.val - n₁, by have hsLt : s.val < n := s.isLt; omega0⟩).isLt
                   omega0⟩
          let lab : ComponentLabeling ⟨n, w⟩ (k₁ + k₂) :=
            { componentOfStrand := labOf
              preserved := fun s => by
                change labOf (w.permutation.forward s) = labOf s
                have hsLt : s.val < n := s.isLt
                cases Nat.decLt s.val n₁ with
                | isTrue hs =>
                    rw [hPermLt s hs]
                    dsimp only [labOf]
                    have hLt' : (c₁.permutation.forward ⟨s.val, hs⟩).val < n₁ :=
                      (c₁.permutation.forward ⟨s.val, hs⟩).isLt
                    rw [dite_eq_left hLt', dite_eq_left hs]
                    apply Fin.ext; dsimp only
                    exact congrArg Fin.val (L₁.preserved ⟨s.val, hs⟩)
                | isFalse hs =>
                    rw [hPermGe s (by omega0)]
                    dsimp only [labOf]
                    have hGe' : ¬(n₁ + (c₂.permutation.forward
                        ⟨s.val - n₁, by omega0⟩).val < n₁) := by omega0
                    rw [dite_eq_right hGe', dite_eq_right hs]
                    apply Fin.ext; dsimp only
                    have hIdx : (⟨n₁ + (c₂.permutation.forward
                        ⟨s.val - n₁, by omega0⟩).val - n₁,
                        by have := (c₂.permutation.forward ⟨s.val - n₁, by omega0⟩).isLt
                           omega0⟩ : Fin n₂) =
                        c₂.permutation.forward ⟨s.val - n₁, by omega0⟩ :=
                      Fin.ext (by dsimp only; omega0)
                    rw [hIdx, L₂.preserved]
              represented := fun comp => by
                cases Nat.decLt comp.val k₁ with
                | isTrue hc =>
                    rcases L₁.represented ⟨comp.val, hc⟩ with ⟨x, hx⟩
                    refine ⟨(⟨x.val, by have := x.isLt; omega0⟩ : Fin n), ?_⟩
                    dsimp only [labOf]
                    rw [dite_eq_left x.isLt]
                    exact Fin.ext (by have hv := congrArg Fin.val hx; exact hv)
                | isFalse hc =>
                    rcases L₂.represented ⟨comp.val - k₁, by have := comp.isLt; omega0⟩ with ⟨y, hy⟩
                    refine ⟨(⟨n₁ + y.val, by have := y.isLt; omega0⟩ : Fin n), ?_⟩
                    dsimp only [labOf]
                    have hGe : ¬(n₁ + y.val < n₁) := by omega0
                    rw [dite_eq_right hGe]
                    apply Fin.ext; dsimp only
                    have hIdx : (⟨n₁ + y.val - n₁, by have := y.isLt; omega0⟩ : Fin n₂) = y :=
                      Fin.ext (by dsimp only; omega0)
                    rw [hIdx, hy]; dsimp only; omega0
              separated := fun a b hab => by
                dsimp only [labOf] at hab
                have haLt : a.val < n := a.isLt
                have hbLt : b.val < n := b.isLt
                cases Nat.decLt a.val n₁ with
                | isTrue ha =>
                    rw [dite_eq_left ha] at hab
                    cases Nat.decLt b.val n₁ with
                    | isTrue hb =>
                        rw [dite_eq_left hb] at hab
                        have hEqL : L₁.componentOfStrand ⟨a.val, ha⟩ =
                            L₁.componentOfStrand ⟨b.val, hb⟩ :=
                          Fin.ext (by have hv := congrArg Fin.val hab; exact hv)
                        rcases L₁.separated ⟨a.val, ha⟩ ⟨b.val, hb⟩ hEqL with ⟨steps, hreach⟩
                        refine reaches_fin_of_nat w.permutation steps.val ?_
                        have hA : a = (⟨(⟨a.val, ha⟩ : Fin n₁).val, by omega0⟩ : Fin n) := Fin.ext rfl
                        rw [hA, hIterLt steps.val ⟨a.val, ha⟩]
                        exact Fin.ext (by have hv := congrArg Fin.val hreach; exact hv)
                    | isFalse hb =>
                        rw [dite_eq_right hb] at hab
                        have hv := congrArg Fin.val hab
                        dsimp only at hv
                        have hLt := (L₁.componentOfStrand ⟨a.val, ha⟩).isLt
                        exact False.elim (by omega0)
                | isFalse ha =>
                    rw [dite_eq_right ha] at hab
                    cases Nat.decLt b.val n₁ with
                    | isTrue hb =>
                        rw [dite_eq_left hb] at hab
                        have hv := congrArg Fin.val hab
                        dsimp only at hv
                        have hLt := (L₁.componentOfStrand ⟨b.val, hb⟩).isLt
                        exact False.elim (by omega0)
                    | isFalse hb =>
                        rw [dite_eq_right hb] at hab
                        have hv := congrArg Fin.val hab
                        dsimp only at hv
                        have hEqL : L₂.componentOfStrand ⟨a.val - n₁, by omega0⟩ =
                            L₂.componentOfStrand ⟨b.val - n₁, by omega0⟩ :=
                          Fin.ext (by dsimp only; omega0)
                        rcases L₂.separated _ _ hEqL with ⟨steps, hreach⟩
                        refine reaches_fin_of_nat w.permutation steps.val ?_
                        have hA : a = (⟨n₁ + (⟨a.val - n₁, by omega0⟩ : Fin n₂).val,
                            by omega0⟩ : Fin n) := Fin.ext (by dsimp only; omega0)
                        rw [hA, hIterGe steps.val _]
                        apply Fin.ext; dsimp only
                        have hrv := congrArg Fin.val hreach
                        dsimp only at hrv; omega0 }
          exact (labeling_count_eq lab).symm

/-- Reversing finite-orbit reachability: if `b` reaches `target`, then `target` reaches `b`. -/
private theorem reaches_symm_nat {n : Nat} (p : Bijection n n) {b target : Fin n}
    (steps : Nat) (h : iterateForward p steps b = target) :
    ∃ m : Nat, iterateForward p m target = b := by
  let orb := Orbit.ofPermutation p b
  have hMem : target ∈ orb.nodes := by
    rw [← h]
    exact iterateForward_in_orbit orb orb.start_mem steps
  rcases (orb.mem_nodes target).mp hMem with ⟨k, hk⟩
  rw [orb.node_eq] at hk
  refine ⟨orb.length - k.val, ?_⟩
  rw [← hk, ← iterateForward_add, show k.val + (orb.length - k.val) = orb.length by
    have := k.isLt; omega0]
  exact orb.returned

/-- Component count of a connected sum of nonempty closures:
`componentCount (c₁ # c₂) = componentCount c₁ + componentCount c₂ - 1`. -/
theorem componentCount_connectedSum {c₁ c₂ : Closure}
    (h1 : 0 < c₁.strands) (h2 : 0 < c₂.strands) :
    componentCount (connectedSum c₁ c₂) = componentCount c₁ + componentCount c₂ - 1 := by
  have hn1 : c₁.strands ≠ 0 := by omega0
  have hn2 : c₂.strands ≠ 0 := by omega0
  let n₁ := c₁.strands
  let n₂ := c₂.strands
  let n := n₁ + n₂ - 1
  let hL : n₁ ≤ n := by omega0
  let hS : (n₁ - 1) + (n₂ - 1) ≤ n - 1 := by omega0
  let w := embedWordLeft hL c₁.word ++ embedWordShift (n₁ - 1) hS c₂.word
  have hCS : connectedSum c₁ c₂ = ⟨n, w⟩ := by
    unfold connectedSum; rw [dite_eq_right hn1, dite_eq_right hn2]
  rw [hCS]
  let k₁ := componentCount c₁
  let k₂ := componentCount c₂
  let L₁ := canonicalLabeling c₁
  let L₂ := canonicalLabeling c₂
  let seam₁ : Fin n₁ := ⟨n₁ - 1, by omega0⟩
  let seam₂ : Fin n₂ := ⟨0, h2⟩
  let seam : Fin n := ⟨n₁ - 1, by omega0⟩
  let sc₁ : Fin k₁ := L₁.componentOfStrand seam₁
  let sc₂ : Fin k₂ := L₂.componentOfStrand seam₂
  have hk1 : 0 < k₁ := Nat.lt_of_le_of_lt (Nat.zero_le _) sc₁.isLt
  have hk2 : 0 < k₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) sc₂.isLt
  let k := k₁ + k₂ - 1
  let map₁ (c : Fin k₁) : Fin k := ⟨c.val, by have := c.isLt; omega0⟩
  let map₂ (c : Fin k₂) : Fin k :=
    if hc : c = sc₂ then map₁ sc₁
    else if hlt : c.val < sc₂.val then ⟨k₁ + c.val, by have := sc₂.isLt; clear hc; omega0⟩
    else ⟨k₁ + (c.val - 1), by
      have hNe : c.val ≠ sc₂.val := fun eq => hc (Fin.ext eq)
      have := c.isLt; clear hc; omega0⟩
  let labelOf (s : Fin n) : Fin k :=
    if hs : s.val < n₁ then map₁ (L₁.componentOfStrand ⟨s.val, hs⟩)
    else map₂ (L₂.componentOfStrand ⟨s.val - (n₁ - 1), by have := s.isLt; omega0⟩)
  have hLabelGe : ∀ (s : Fin n) (hs : n₁ - 1 ≤ s.val),
      labelOf s = map₂ (L₂.componentOfStrand ⟨s.val - (n₁ - 1), by have := s.isLt; omega0⟩) := by
    intro s hs
    dsimp only [labelOf]
    cases Nat.decLt s.val n₁ with
    | isTrue hlt =>
        rw [dite_eq_left hlt]
        have hEq1 : (⟨s.val, hlt⟩ : Fin n₁) = seam₁ := Fin.ext (by dsimp only [seam₁]; omega0)
        have hEq2 : (⟨s.val - (n₁ - 1), by have := s.isLt; omega0⟩ : Fin n₂) = seam₂ :=
          Fin.ext (by dsimp only [seam₂]; omega0)
        rw [hEq1, hEq2]
        dsimp only [map₂]
        rw [dite_eq_left rfl]
    | isFalse hge =>
        rw [dite_eq_right hge]
  have hMap2Inj : ∀ (a b : Fin k₂), map₂ a = map₂ b → a = b := by
    intro a b hab
    dsimp only [map₂] at hab
    cases decEq a sc₂ with
    | isTrue ha =>
        rw [dite_eq_left ha] at hab
        cases decEq b sc₂ with
        | isTrue hb => exact ha.trans hb.symm
        | isFalse hb =>
            rw [dite_eq_right hb] at hab
            cases Nat.decLt b.val sc₂.val with
            | isTrue hbl =>
                rw [dite_eq_left hbl] at hab
                have hv := congrArg Fin.val hab; dsimp only [map₁] at hv
                have := sc₁.isLt; clear hab hb; exact False.elim (by omega0)
            | isFalse hbl =>
                rw [dite_eq_right hbl] at hab
                have hv := congrArg Fin.val hab; dsimp only [map₁] at hv
                have := sc₁.isLt; clear hab hb; exact False.elim (by omega0)
    | isFalse ha =>
        rw [dite_eq_right ha] at hab
        cases decEq b sc₂ with
        | isTrue hb =>
            rw [dite_eq_left hb] at hab
            cases Nat.decLt a.val sc₂.val with
            | isTrue hal =>
                rw [dite_eq_left hal] at hab
                have hv := congrArg Fin.val hab; dsimp only [map₁] at hv
                have := sc₁.isLt; clear hab ha; exact False.elim (by omega0)
            | isFalse hal =>
                rw [dite_eq_right hal] at hab
                have hv := congrArg Fin.val hab; dsimp only [map₁] at hv
                have := sc₁.isLt; clear hab ha; exact False.elim (by omega0)
        | isFalse hb =>
            rw [dite_eq_right hb] at hab
            have haNe : a.val ≠ sc₂.val := fun eq => ha (Fin.ext eq)
            have hbNe : b.val ≠ sc₂.val := fun eq => hb (Fin.ext eq)
            cases Nat.decLt a.val sc₂.val with
            | isTrue hal =>
                rw [dite_eq_left hal] at hab
                cases Nat.decLt b.val sc₂.val with
                | isTrue hbl =>
                    rw [dite_eq_left hbl] at hab
                    have hv := congrArg Fin.val hab; dsimp only at hv
                    clear hab ha hb
                    exact Fin.ext (by omega0)
                | isFalse hbl =>
                    rw [dite_eq_right hbl] at hab
                    have hv := congrArg Fin.val hab; dsimp only at hv
                    clear hab ha hb
                    exact False.elim (by omega0)
            | isFalse hal =>
                rw [dite_eq_right hal] at hab
                cases Nat.decLt b.val sc₂.val with
                | isTrue hbl =>
                    rw [dite_eq_left hbl] at hab
                    have hv := congrArg Fin.val hab; dsimp only at hv
                    clear hab ha hb
                    exact False.elim (by omega0)
                | isFalse hbl =>
                    rw [dite_eq_right hbl] at hab
                    have hv := congrArg Fin.val hab; dsimp only at hv
                    clear hab ha hb
                    exact Fin.ext (by omega0)
  have hMap1Map2 : ∀ (a : Fin k₁) (b : Fin k₂), map₁ a = map₂ b → a = sc₁ ∧ b = sc₂ := by
    intro a b hab
    dsimp only [map₂] at hab
    cases decEq b sc₂ with
    | isTrue hb =>
        rw [dite_eq_left hb] at hab
        exact ⟨Fin.ext (by have hv := congrArg Fin.val hab; exact hv), hb⟩
    | isFalse hb =>
        rw [dite_eq_right hb] at hab
        have haLt := a.isLt
        cases Nat.decLt b.val sc₂.val with
        | isTrue hbl =>
            rw [dite_eq_left hbl] at hab
            have hv := congrArg Fin.val hab; dsimp only [map₁] at hv
            clear hab hb; exact False.elim (by omega0)
        | isFalse hbl =>
            rw [dite_eq_right hbl] at hab
            have hv := congrArg Fin.val hab; dsimp only [map₁] at hv
            clear hab hb; exact False.elim (by omega0)
  have hReachSeam2 : ∀ (d : Nat) (y : Fin n₂),
      iterateForward c₂.permutation d y = seam₂ →
        ∃ m : Nat, iterateForward w.permutation m ⟨(n₁ - 1) + y.val, by have := y.isLt; omega0⟩ = seam := by
    intro d
    induction d with
    | zero =>
        intro y hy
        refine ⟨0, Fin.ext ?_⟩
        have hVal : y.val = 0 := congrArg Fin.val hy
        change (n₁ - 1) + y.val = n₁ - 1; omega0
    | succ d' ih =>
        intro y hy
        cases decEq y seam₂ with
        | isTrue hyS =>
            refine ⟨0, Fin.ext ?_⟩
            have hVal : y.val = 0 := congrArg Fin.val hyS
            change (n₁ - 1) + y.val = n₁ - 1; omega0
        | isFalse hyS =>
            have hyPos : 0 < y.val := by
              have hNe : y.val ≠ 0 := fun eq => hyS (Fin.ext eq)
              clear hyS
              omega0
            clear hyS
            let y' : Fin n := ⟨(n₁ - 1) + y.val, by have := y.isLt; omega0⟩
            have hStep : w.permutation.forward y' =
                ⟨(n₁ - 1) + (c₂.permutation.forward y).val,
                  by have := (c₂.permutation.forward y).isLt; omega0⟩ := by
              rw [Word.permutation_append]
              change (embedWordShift (n₁ - 1) hS c₂.word).permutation.forward
                  ((embedWordLeft hL c₁.word).permutation.forward y') = _
              rw [embedWordLeft_perm_ge hL c₁.word y' (by dsimp only [y']; omega0)]
              rw [embedWordShift_perm_ge (n₁ - 1) hS (by omega0) c₂.word y'
                (by dsimp only [y']; omega0) (by dsimp only [y']; have := y.isLt; omega0)]
              apply Fin.ext; dsimp only [y']
              have hIdx : (⟨n₁ - 1 + y.val - (n₁ - 1), by have := y.isLt; omega0⟩ : Fin n₂) = y :=
                Fin.ext (by dsimp only; omega0)
              rw [hIdx]; rfl
            have hyNext : iterateForward c₂.permutation d' (c₂.permutation.forward y) = seam₂ := by
              rw [show d' + 1 = 1 + d' by omega0, iterateForward_add] at hy
              exact hy
            rcases ih (c₂.permutation.forward y) hyNext with ⟨m, hm⟩
            refine ⟨1 + m, ?_⟩
            rw [iterateForward_add]
            change iterateForward w.permutation m (w.permutation.forward y') = seam
            rw [hStep]
            exact hm
  rcases (show ∃ m : Nat, iterateForward w.permutation m
      ((embedWordShift (n₁ - 1) hS c₂.word).permutation.forward seam) = seam by
    have hVal : (embedWordShift (n₁ - 1) hS c₂.word).permutation.forward seam =
        ⟨(n₁ - 1) + (c₂.permutation.forward seam₂).val,
          by have := (c₂.permutation.forward seam₂).isLt; omega0⟩ := by
      rw [embedWordShift_perm_ge (n₁ - 1) hS (by omega0) c₂.word seam
        (Nat.le_refl _) (by dsimp only [seam]; omega0)]
      apply Fin.ext; dsimp only [seam]
      have hIdx : (⟨n₁ - 1 - (n₁ - 1), by omega0⟩ : Fin n₂) = seam₂ :=
        Fin.ext (by dsimp only [seam₂]; omega0)
      rw [hIdx]; rfl
    rw [hVal]
    rcases L₂.separated (c₂.permutation.forward seam₂) seam₂ (L₂.preserved seam₂) with ⟨d, hd⟩
    exact hReachSeam2 d.val (c₂.permutation.forward seam₂) hd) with ⟨mSeam, hmSeam⟩
  have hReachSeam1 : ∀ (d : Nat) (x : Fin n₁),
      iterateForward c₁.permutation d x = seam₁ →
        ∃ m : Nat, iterateForward w.permutation m ⟨x.val, by have := x.isLt; omega0⟩ = seam := by
    intro d
    induction d with
    | zero =>
        intro x hx
        refine ⟨0, Fin.ext ?_⟩
        have hv := congrArg Fin.val hx
        exact hv
    | succ d' ih =>
        intro x hx
        let x' : Fin n := ⟨x.val, by have := x.isLt; omega0⟩
        let nx : Fin n₁ := c₁.permutation.forward x
        have hW1 : (embedWordLeft hL c₁.word).permutation.forward x' =
            ⟨nx.val, by have := nx.isLt; omega0⟩ :=
          embedWordLeft_perm_lt hL c₁.word x' x.isLt
        cases decEq nx seam₁ with
        | isTrue hNx =>
            have hStep : w.permutation.forward x' =
                (embedWordShift (n₁ - 1) hS c₂.word).permutation.forward seam := by
              rw [Word.permutation_append]
              change (embedWordShift (n₁ - 1) hS c₂.word).permutation.forward
                  ((embedWordLeft hL c₁.word).permutation.forward x') = _
              rw [hW1]
              have hEqS : (⟨nx.val, by have := nx.isLt; omega0⟩ : Fin n) = seam :=
                Fin.ext (by have hv := congrArg Fin.val hNx; exact hv)
              rw [hEqS]
            refine ⟨1 + mSeam, ?_⟩
            rw [iterateForward_add]
            change iterateForward w.permutation mSeam (w.permutation.forward x') = seam
            rw [hStep]
            exact hmSeam
        | isFalse hNx =>
            have hNxLt : nx.val < n₁ - 1 := by
              have hLt := nx.isLt
              have hNe : nx.val ≠ n₁ - 1 := fun eq => hNx (Fin.ext eq)
              clear hNx
              omega0
            clear hNx
            have hStep : w.permutation.forward x' = ⟨nx.val, by have := nx.isLt; omega0⟩ := by
              rw [Word.permutation_append]
              change (embedWordShift (n₁ - 1) hS c₂.word).permutation.forward
                  ((embedWordLeft hL c₁.word).permutation.forward x') = _
              rw [hW1]
              exact embedWordShift_perm_lt (n₁ - 1) hS c₂.word _ hNxLt
            have hxNext : iterateForward c₁.permutation d' nx = seam₁ := by
              rw [show d' + 1 = 1 + d' by omega0, iterateForward_add] at hx
              exact hx
            rcases ih nx hxNext with ⟨m, hm⟩
            refine ⟨1 + m, ?_⟩
            rw [iterateForward_add]
            change iterateForward w.permutation m (w.permutation.forward x') = seam
            rw [hStep]
            exact hm
  have hIterNonSeam1 : ∀ (steps : Nat) (x : Fin n₁),
      L₁.componentOfStrand x ≠ sc₁ →
        iterateForward w.permutation steps ⟨x.val, by have := x.isLt; omega0⟩ =
          ⟨(iterateForward c₁.permutation steps x).val,
            by have := (iterateForward c₁.permutation steps x).isLt; omega0⟩ := by
    intro steps
    induction steps with
    | zero => intro x _; rfl
    | succ m ih =>
        intro x hx
        apply Fin.ext
        rw [iterateForward_succ, ih x hx]
        let cur := iterateForward c₁.permutation m x
        let nxt := c₁.permutation.forward cur
        have hNxtNe : L₁.componentOfStrand nxt ≠ sc₁ := by
          rw [L₁.preserved, labeling_preserved_iterate]; exact hx
        have hNxtLt : nxt.val < n₁ - 1 := by
          have hLt := nxt.isLt
          have hNe : nxt.val ≠ n₁ - 1 := fun eq => hNxtNe (by
            have : nxt = seam₁ := Fin.ext eq; rw [this])
          clear hx hNxtNe
          omega0
        clear hx hNxtNe
        change (w.permutation.forward ⟨cur.val, by have := cur.isLt; omega0⟩).val =
          (iterateForward c₁.permutation (m + 1) x).val
        rw [Word.permutation_append]
        change ((embedWordShift (n₁ - 1) hS c₂.word).permutation.forward
            ((embedWordLeft hL c₁.word).permutation.forward ⟨cur.val, _⟩)).val = _
        rw [embedWordLeft_perm_lt hL c₁.word _ cur.isLt,
            embedWordShift_perm_lt (n₁ - 1) hS c₂.word _ hNxtLt,
            iterateForward_succ]
        rfl
  have hIterNonSeam2 : ∀ (steps : Nat) (y : Fin n₂),
      L₂.componentOfStrand y ≠ sc₂ →
        iterateForward w.permutation steps ⟨(n₁ - 1) + y.val, by have := y.isLt; omega0⟩ =
          ⟨(n₁ - 1) + (iterateForward c₂.permutation steps y).val,
            by have := (iterateForward c₂.permutation steps y).isLt; omega0⟩ := by
    intro steps
    induction steps with
    | zero => intro y _; rfl
    | succ m ih =>
        intro y hy
        apply Fin.ext
        rw [iterateForward_succ, ih y hy]
        let cur := iterateForward c₂.permutation m y
        have hCurNe : L₂.componentOfStrand cur ≠ sc₂ := by
          rw [labeling_preserved_iterate]; exact hy
        have hCurPos : 0 < cur.val := by
          have hNe : cur.val ≠ 0 := fun eq => hCurNe (by
            have : cur = seam₂ := Fin.ext eq; rw [this])
          clear hy hCurNe
          omega0
        clear hy hCurNe
        change (w.permutation.forward ⟨(n₁ - 1) + cur.val, by have := cur.isLt; omega0⟩).val =
          (n₁ - 1) + (iterateForward c₂.permutation (m + 1) y).val
        rw [Word.permutation_append]
        change ((embedWordShift (n₁ - 1) hS c₂.word).permutation.forward
            ((embedWordLeft hL c₁.word).permutation.forward ⟨(n₁ - 1) + cur.val, _⟩)).val = _
        rw [embedWordLeft_perm_ge hL c₁.word _ (by dsimp only; omega0),
            embedWordShift_perm_ge (n₁ - 1) hS (by omega0) c₂.word _ (by dsimp only; omega0)
              (by dsimp only; have := cur.isLt; omega0)]
        dsimp only
        have hIdx : (⟨n₁ - 1 + cur.val - (n₁ - 1), by have := cur.isLt; omega0⟩ : Fin n₂) = cur :=
          Fin.ext (by dsimp only; omega0)
        rw [hIdx, iterateForward_succ]; rfl
  let lab : ComponentLabeling ⟨n, w⟩ k :=
    { componentOfStrand := labelOf
      preserved := fun s => by
        change labelOf (w.permutation.forward s) = labelOf s
        rw [Word.permutation_append]
        let mid := (embedWordLeft hL c₁.word).permutation.forward s
        have hMid : labelOf mid = labelOf s := by
          cases Nat.decLt s.val n₁ with
          | isTrue hs =>
              have hMidEq : mid = ⟨(c₁.permutation.forward ⟨s.val, hs⟩).val,
                  by have := (c₁.permutation.forward ⟨s.val, hs⟩).isLt; omega0⟩ :=
                embedWordLeft_perm_lt hL c₁.word s hs
              dsimp only [labelOf]
              rw [hMidEq, dite_eq_left (c₁.permutation.forward ⟨s.val, hs⟩).isLt, dite_eq_left hs]
              exact congrArg map₁ (L₁.preserved ⟨s.val, hs⟩)
          | isFalse hs =>
              have hMidEq : mid = s := embedWordLeft_perm_ge hL c₁.word s (by omega0)
              rw [hMidEq]
        have hEnd : labelOf ((embedWordShift (n₁ - 1) hS c₂.word).permutation.forward mid) =
            labelOf mid := by
          cases Nat.decLt mid.val (n₁ - 1) with
          | isTrue hm =>
              rw [embedWordShift_perm_lt (n₁ - 1) hS c₂.word mid hm]
          | isFalse hm =>
              have hGe : n₁ - 1 ≤ mid.val := by omega0
              have hNextEq : (embedWordShift (n₁ - 1) hS c₂.word).permutation.forward mid =
                  ⟨(n₁ - 1) + (c₂.permutation.forward
                    ⟨mid.val - (n₁ - 1), by have := mid.isLt; omega0⟩).val,
                    by have := (c₂.permutation.forward
                         ⟨mid.val - (n₁ - 1), by have := mid.isLt; omega0⟩).isLt
                       omega0⟩ :=
                embedWordShift_perm_ge (n₁ - 1) hS (by omega0) c₂.word mid hGe
                  (by have := mid.isLt; omega0)
              rw [hNextEq, hLabelGe _ (by dsimp only; omega0), hLabelGe mid hGe]
              apply congrArg map₂
              have hIdx : (⟨(n₁ - 1 + (c₂.permutation.forward
                  ⟨mid.val - (n₁ - 1), by have := mid.isLt; omega0⟩).val) - (n₁ - 1),
                  by have := (c₂.permutation.forward
                       ⟨mid.val - (n₁ - 1), by have := mid.isLt; omega0⟩).isLt; omega0⟩ : Fin n₂) =
                  c₂.permutation.forward ⟨mid.val - (n₁ - 1), by have := mid.isLt; omega0⟩ :=
                Fin.ext (by dsimp only; omega0)
              rw [hIdx]
              exact L₂.preserved _
        exact hEnd.trans hMid
      represented := fun comp => by
        cases Nat.decLt comp.val k₁ with
        | isTrue hc =>
            rcases L₁.represented ⟨comp.val, hc⟩ with ⟨x, hx⟩
            refine ⟨(⟨x.val, by have := x.isLt; omega0⟩ : Fin n), ?_⟩
            dsimp only [labelOf]
            rw [dite_eq_left x.isLt, hx]
        | isFalse hc =>
            let target₂ : Fin k₂ :=
              if hlt : comp.val - k₁ < sc₂.val then
                ⟨comp.val - k₁, by have := sc₂.isLt; omega0⟩
              else
                ⟨comp.val - k₁ + 1, by have := comp.isLt; omega0⟩
            rcases L₂.represented target₂ with ⟨y, hy⟩
            refine ⟨(⟨(n₁ - 1) + y.val, by have := y.isLt; omega0⟩ : Fin n), ?_⟩
            rw [hLabelGe _ (by dsimp only; omega0)]
            have hIdx : (⟨(n₁ - 1) + y.val - (n₁ - 1), by have := y.isLt; omega0⟩ : Fin n₂) = y :=
              Fin.ext (by dsimp only; omega0)
            rw [hIdx, hy]
            dsimp only [map₂]
            have hNotSc2 : target₂ ≠ sc₂ := by
              dsimp only [target₂]
              cases Nat.decLt (comp.val - k₁) sc₂.val with
              | isTrue hlt =>
                  rw [dite_eq_left hlt]
                  intro eq; have := congrArg Fin.val eq; dsimp only at this; omega0
              | isFalse hlt =>
                  rw [dite_eq_right hlt]
                  intro eq; have := congrArg Fin.val eq; dsimp only at this; omega0
            rw [dite_eq_right hNotSc2]
            cases Nat.decLt (comp.val - k₁) sc₂.val with
            | isTrue hlt =>
                have hT : target₂ = ⟨comp.val - k₁, by clear hNotSc2; have := sc₂.isLt; omega0⟩ := by
                  dsimp only [target₂]; rw [dite_eq_left hlt]
                have hTLt : target₂.val < sc₂.val := by rw [hT]; exact hlt
                rw [dite_eq_left hTLt]
                apply Fin.ext; dsimp only; rw [hT]; dsimp only; clear hT hNotSc2; omega0
            | isFalse hlt =>
                have hT : target₂ = ⟨comp.val - k₁ + 1, by clear hNotSc2; have := comp.isLt; omega0⟩ := by
                  dsimp only [target₂]; rw [dite_eq_right hlt]
                have hTGe : ¬(target₂.val < sc₂.val) := by rw [hT]; dsimp only; clear hT hNotSc2; omega0
                rw [dite_eq_right hTGe]
                apply Fin.ext; dsimp only; rw [hT]; dsimp only; clear hTGe hT hNotSc2; omega0
      separated := fun a b hab => by
        have haLt : a.val < n := a.isLt
        have hbLt : b.val < n := b.isLt
        have hReachViaSeam : (∃ m₁, iterateForward w.permutation m₁ a = seam) →
            (∃ m₂, iterateForward w.permutation m₂ b = seam) →
            ∃ steps : Fin n, iterateForward w.permutation steps.val a = b := by
          rintro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
          rcases reaches_symm_nat w.permutation m₂ hm₂ with ⟨m₂', hm₂'⟩
          refine reaches_fin_of_nat w.permutation (m₁ + m₂') ?_
          rw [iterateForward_add, hm₁, hm₂']
        cases Nat.decLt a.val n₁ with
        | isTrue ha =>
            cases Nat.decLt b.val n₁ with
            | isTrue hb =>
                dsimp only [labelOf] at hab
                rw [dite_eq_left ha, dite_eq_left hb] at hab
                have hEq1 : L₁.componentOfStrand ⟨a.val, ha⟩ = L₁.componentOfStrand ⟨b.val, hb⟩ :=
                  Fin.ext (by have hv := congrArg Fin.val hab; exact hv)
                cases decEq (L₁.componentOfStrand ⟨a.val, ha⟩) sc₁ with
                | isTrue hSc =>
                    rcases L₁.separated ⟨a.val, ha⟩ seam₁ hSc with ⟨da, hda⟩
                    rcases L₁.separated ⟨b.val, hb⟩ seam₁ (hEq1.symm.trans hSc) with ⟨db, hdb⟩
                    exact hReachViaSeam (hReachSeam1 da.val ⟨a.val, ha⟩ hda)
                      (hReachSeam1 db.val ⟨b.val, hb⟩ hdb)
                | isFalse hSc =>
                    rcases L₁.separated ⟨a.val, ha⟩ ⟨b.val, hb⟩ hEq1 with ⟨steps, hreach⟩
                    refine reaches_fin_of_nat w.permutation steps.val ?_
                    have hA : a = (⟨(⟨a.val, ha⟩ : Fin n₁).val, by clear hSc; omega0⟩ : Fin n) := Fin.ext rfl
                    rw [hA, hIterNonSeam1 steps.val ⟨a.val, ha⟩ hSc]
                    exact Fin.ext (by have hv := congrArg Fin.val hreach; exact hv)
            | isFalse hb =>
                dsimp only [labelOf] at hab
                rw [dite_eq_left ha, dite_eq_right hb] at hab
                rcases hMap1Map2 _ _ hab with ⟨hSc1, hSc2⟩
                rcases L₁.separated ⟨a.val, ha⟩ seam₁ hSc1 with ⟨da, hda⟩
                let yb : Fin n₂ := ⟨b.val - (n₁ - 1), by omega0⟩
                rcases L₂.separated yb seam₂ hSc2 with ⟨db, hdb⟩
                have hB : b = (⟨(n₁ - 1) + yb.val, by have := yb.isLt; omega0⟩ : Fin n) :=
                  Fin.ext (by dsimp only [yb]; omega0)
                refine hReachViaSeam (hReachSeam1 da.val ⟨a.val, ha⟩ hda) ?_
                rw [hB]; exact hReachSeam2 db.val yb hdb
        | isFalse ha =>
            cases Nat.decLt b.val n₁ with
            | isTrue hb =>
                dsimp only [labelOf] at hab
                rw [dite_eq_right ha, dite_eq_left hb] at hab
                rcases hMap1Map2 _ _ hab.symm with ⟨hSc1, hSc2⟩
                let ya : Fin n₂ := ⟨a.val - (n₁ - 1), by omega0⟩
                rcases L₂.separated ya seam₂ hSc2 with ⟨da, hda⟩
                rcases L₁.separated ⟨b.val, hb⟩ seam₁ hSc1 with ⟨db, hdb⟩
                have hA : a = (⟨(n₁ - 1) + ya.val, by have := ya.isLt; omega0⟩ : Fin n) :=
                  Fin.ext (by dsimp only [ya]; omega0)
                refine hReachViaSeam ?_ (hReachSeam1 db.val ⟨b.val, hb⟩ hdb)
                rw [hA]; exact hReachSeam2 da.val ya hda
            | isFalse hb =>
                dsimp only [labelOf] at hab
                rw [dite_eq_right ha, dite_eq_right hb] at hab
                have hEq2 := hMap2Inj _ _ hab
                let ya : Fin n₂ := ⟨a.val - (n₁ - 1), by omega0⟩
                let yb : Fin n₂ := ⟨b.val - (n₁ - 1), by omega0⟩
                have hA : a = (⟨(n₁ - 1) + ya.val, by have := ya.isLt; omega0⟩ : Fin n) :=
                  Fin.ext (by dsimp only [ya]; omega0)
                have hB : b = (⟨(n₁ - 1) + yb.val, by have := yb.isLt; omega0⟩ : Fin n) :=
                  Fin.ext (by dsimp only [yb]; omega0)
                cases decEq (L₂.componentOfStrand ya) sc₂ with
                | isTrue hSc =>
                    rcases L₂.separated ya seam₂ hSc with ⟨da, hda⟩
                    rcases L₂.separated yb seam₂ (hEq2.symm.trans hSc) with ⟨db, hdb⟩
                    refine hReachViaSeam ?_ ?_
                    · rw [hA]; exact hReachSeam2 da.val ya hda
                    · rw [hB]; exact hReachSeam2 db.val yb hdb
                | isFalse hSc =>
                    rcases L₂.separated ya yb hEq2 with ⟨steps, hreach⟩
                    refine reaches_fin_of_nat w.permutation steps.val ?_
                    rw [hA, hIterNonSeam2 steps.val ya hSc]
                    apply Fin.ext; dsimp only [yb]
                    have hrv := congrArg Fin.val hreach
                    dsimp only [yb] at hrv; clear hSc; omega0 }
  exact (labeling_count_eq lab).symm

/-- The connected sum of two knots is unconditionally a knot. -/
theorem isKnot_connectedSum {c₁ c₂ : Closure} (h1 : c₁.IsKnot) (h2 : c₂.IsKnot) :
    (connectedSum c₁ c₂).IsKnot := by
  cases decEq c₁.strands 0 with
  | isTrue hz1 =>
      have hU : connectedSum c₁ c₂ = c₂ := by unfold connectedSum; rw [dite_eq_left hz1]
      rw [hU]; exact h2
  | isFalse hz1 =>
      cases decEq c₂.strands 0 with
      | isTrue hz2 =>
          have hU : connectedSum c₁ c₂ = c₁ := by
            unfold connectedSum; rw [dite_eq_right hz1, dite_eq_left hz2]
          rw [hU]; exact h1
      | isFalse hz2 =>
          have hp1 : 0 < c₁.strands := by omega0
          have hp2 : 0 < c₂.strands := by omega0
          have hc1 : componentCount c₁ = 1 := (isKnot_iff_one_component hp1).mp h1
          have hc2 : componentCount c₂ = 1 := (isKnot_iff_one_component hp2).mp h2
          apply isKnot_of_componentCount_one
          rw [componentCount_connectedSum hp1 hp2, hc1, hc2]

/-- A connected sum of nonempty braid closures is a knot iff both summands are knots. -/
theorem isKnot_connectedSum_iff {c₁ c₂ : Closure} (h1 : 0 < c₁.strands) (h2 : 0 < c₂.strands) :
    (connectedSum c₁ c₂).IsKnot ↔ c₁.IsKnot ∧ c₂.IsKnot := by
  constructor
  · intro hSum
    have hpSum : 0 < (connectedSum c₁ c₂).strands := by
      unfold connectedSum
      have hn1 : c₁.strands ≠ 0 := by omega0
      have hn2 : c₂.strands ≠ 0 := by omega0
      rw [dite_eq_right hn1, dite_eq_right hn2]; dsimp only; omega0
    have hcSum : componentCount (connectedSum c₁ c₂) = 1 :=
      (isKnot_iff_one_component hpSum).mp hSum
    rw [componentCount_connectedSum h1 h2] at hcSum
    have hk1 : 0 < componentCount c₁ :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) ((canonicalLabeling c₁).componentOfStrand ⟨0, h1⟩).isLt
    have hk2 : 0 < componentCount c₂ :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) ((canonicalLabeling c₂).componentOfStrand ⟨0, h2⟩).isLt
    exact ⟨isKnot_of_componentCount_one (by omega0), isKnot_of_componentCount_one (by omega0)⟩
  · rintro ⟨hk1, hk2⟩
    exact isKnot_connectedSum hk1 hk2

/-! ## Full Markov invariance and commutativity of disjoint union -/

/-- A single generator commutes past a word when every generator in the word is far from it. -/
private theorem artin_comm_gen_word {n : Nat} (g : Generator n) :
    ∀ (w : Word n),
      (∀ h ∈ w, g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val) →
      Artin.Equivalent (g :: w) (w ++ [g])
  | [], _ => Artin.Equivalent.refl _
  | h :: rest, hFar => by
      have hGH : g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val :=
        hFar h (List.Mem.head rest)
      have hRest : ∀ x ∈ rest, g.index.val + 1 < x.index.val ∨ x.index.val + 1 < g.index.val :=
        fun x hx => hFar x (List.Mem.tail h hx)
      have s1 : Artin.Equivalent (g :: h :: rest) (h :: g :: rest) :=
        Artin.Equivalent.step (Artin.Rewrite.far [] rest g h hGH)
      have s2 : Artin.Equivalent (h :: g :: rest) (h :: (rest ++ [g])) :=
        (artin_comm_gen_word g rest hRest).append_left [h]
      exact Artin.Equivalent.trans s1 s2

/-- Two words with mutually far generator indices commute up to Artin equivalence. -/
private theorem artin_comm_words {n : Nat} :
    ∀ (w₁ w₂ : Word n),
      (∀ g ∈ w₁, ∀ h ∈ w₂, g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val) →
      Artin.Equivalent (w₁ ++ w₂) (w₂ ++ w₁)
  | [], w₂, _ => by rw [List.nil_append, Append.append_nil]; exact Artin.Equivalent.refl _
  | g :: rest, w₂, hFar => by
      have hG : ∀ h ∈ w₂, g.index.val + 1 < h.index.val ∨ h.index.val + 1 < g.index.val :=
        fun h hh => hFar g (List.Mem.head rest) h hh
      have hR : ∀ x ∈ rest, ∀ h ∈ w₂, x.index.val + 1 < h.index.val ∨ h.index.val + 1 < x.index.val :=
        fun x hx h hh => hFar x (List.Mem.tail g hx) h hh
      have s1 : Artin.Equivalent (g :: (rest ++ w₂)) (g :: (w₂ ++ rest)) :=
        (artin_comm_words rest w₂ hR).append_left [g]
      have s2 : Artin.Equivalent ((g :: w₂) ++ rest) ((w₂ ++ [g]) ++ rest) :=
        (artin_comm_gen_word g w₂ hG).append_right rest
      change Artin.Equivalent (g :: (rest ++ w₂)) (w₂ ++ (g :: rest))
      rw [show w₂ ++ (g :: rest) = (w₂ ++ [g]) ++ rest by rw [Append.append_assoc]; rfl]
      exact Artin.Equivalent.trans s1 s2

/-- Every generator in `embedWordLeft h w₁` has index `< n₁ - 1`. -/
private theorem mem_embedWordLeft_index {n₁ n : Nat} (h : n₁ ≤ n) :
    ∀ (w : Word n₁) (g : Generator n), g ∈ embedWordLeft h w → g.index.val < n₁ - 1
  | [], _, hm => by cases hm
  | x :: rest, g, hm => by
      change g ∈ embedGenLeft h x :: embedWordLeft h rest at hm
      cases hm with
      | head => exact x.index.isLt
      | tail _ hTail => exact mem_embedWordLeft_index h rest g hTail

/-- Every generator in `embedWordShift offset h w₂` has index `≥ offset`. -/
private theorem mem_embedWordShift_index {n₂ n : Nat} (offset : Nat)
    (h : offset + (n₂ - 1) ≤ n - 1) :
    ∀ (w : Word n₂) (g : Generator n), g ∈ embedWordShift offset h w → offset ≤ g.index.val
  | [], _, hm => by cases hm
  | x :: rest, g, hm => by
      change g ∈ embedGenShift offset h x :: embedWordShift offset h rest at hm
      cases hm with
      | head => change offset ≤ x.index.val + offset; omega0
      | tail _ hTail => exact mem_embedWordShift_index offset h rest g hTail

/-- `embedWordLeft` and `embedWordShift` with `offset ≥ n₁` commute up to Artin equivalence. -/
private theorem embedWordLeft_comm_embedWordShift {n₁ n₂ n : Nat}
    (hL : n₁ ≤ n) (offset : Nat) (hOff : n₁ ≤ offset) (hS : offset + (n₂ - 1) ≤ n - 1)
    (w₁ : Word n₁) (w₂ : Word n₂) :
    Artin.Equivalent (embedWordLeft hL w₁ ++ embedWordShift offset hS w₂)
      (embedWordShift offset hS w₂ ++ embedWordLeft hL w₁) := by
  apply artin_comm_words
  intro g hg h hh
  have h1 := mem_embedWordLeft_index hL w₁ g hg
  have h2 := mem_embedWordShift_index offset hS w₂ h hh
  exact Or.inl (by omega0)

/-- `embedWordShift` distributes over `Word.inverse`. -/
private theorem embedWordShift_inverse {n₂ n : Nat} (offset : Nat)
    (h : offset + (n₂ - 1) ≤ n - 1) (w : Word n₂) :
    embedWordShift offset h w.inverse = (embedWordShift offset h w).inverse := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
      have hL : Word.inverse (g :: rest) = Word.inverse rest ++ [g.reverse] :=
        Word.inverse_cons g rest
      have hR : (embedWordShift offset h (g :: rest)).inverse =
          (embedWordShift offset h rest).inverse ++ [(embedGenShift offset h g).reverse] :=
        Word.inverse_cons (embedGenShift offset h g) (embedWordShift offset h rest)
      rw [hL, hR]
      unfold embedWordShift
      rw [map_append]
      change embedWordShift offset h (Word.inverse rest) ++ [embedGenShift offset h g.reverse] = _
      rw [ih]
      rfl

/-- Positive generator at index `k` on `n` strands. -/
private def posGen (n : Nat) (k : Nat) (hk : k < n - 1) : Generator n :=
  ⟨⟨k, hk⟩, .positive⟩

/-- Horizontal positive braid row `[σ_start, σ_{start+1}, ..., σ_{start+len-1}]`. -/
private def swapRow (n : Nat) : (start len : Nat) → start + len ≤ n - 1 → Word n
  | _, 0, _ => []
  | start, len + 1, h => posGen n start (by omega0) :: swapRow n (start + 1) len (by omega0)

/-- Every generator in `swapRow n start len` has index in `[start, start + len)`. -/
private theorem mem_swapRow_bounds {n : Nat} :
    ∀ (start len : Nat) (h : start + len ≤ n - 1) (g : Generator n),
      g ∈ swapRow n start len h → start ≤ g.index.val ∧ g.index.val < start + len
  | _, 0, _, _, hm => by cases hm
  | start, len + 1, h, g, hm => by
      change g ∈ posGen n start (by omega0) :: swapRow n (start + 1) len (by omega0) at hm
      cases hm with
      | head => exact ⟨Nat.le_refl start, by change start < start + (len + 1); omega0⟩
      | tail _ hTail =>
          have hb := mem_swapRow_bounds (start + 1) len (by omega0) g hTail
          exact ⟨by omega0, by omega0⟩

/-- Pushing `σ_{j+1}` from the left through `swapRow n start len` shifts it down to `σ_j`. -/
private theorem posGen_swapRow_push {n : Nat} :
    ∀ (len start j : Nat) (hRow : start + len ≤ n - 1)
      (_hLo : start ≤ j) (hHi : j + 1 < start + len),
      Artin.Equivalent (posGen n (j + 1) (by omega0) :: swapRow n start len hRow)
        (swapRow n start len hRow ++ [posGen n j (by omega0)])
  | 0, _, _, _, _, hHi => False.elim (by omega0)
  | 1, _, _, _, hLo, hHi => False.elim (by omega0)
  | m + 2, start, j, hRow, hLo, hHi => by
      cases decEq j start with
      | isTrue hEq =>
          subst hEq
          change Artin.Equivalent
            (posGen n (j + 1) (by omega0) :: posGen n j (by omega0) ::
              posGen n (j + 1) (by omega0) :: swapRow n (j + 2) m (by omega0))
            ((posGen n j (by omega0) :: posGen n (j + 1) (by omega0) ::
              swapRow n (j + 2) m (by omega0)) ++ [posGen n j (by omega0)])
          let idx : Fin (n - 2) := ⟨j, by omega0⟩
          have hBraid : Artin.Equivalent
              ([posGen n (j + 1) (by omega0), posGen n j (by omega0),
                posGen n (j + 1) (by omega0)] ++ swapRow n (j + 2) m (by omega0))
              ([posGen n j (by omega0), posGen n (j + 1) (by omega0),
                posGen n j (by omega0)] ++ swapRow n (j + 2) m (by omega0)) := by
            have hStep := Artin.Equivalent.step
              (Artin.Rewrite.artin [] (swapRow n (j + 2) m (by omega0)) idx .positive)
            exact Artin.Equivalent.symm hStep
          have hComm : Artin.Equivalent
              (posGen n j (by omega0) :: swapRow n (j + 2) m (by omega0))
              (swapRow n (j + 2) m (by omega0) ++ [posGen n j (by omega0)]) := by
            apply artin_comm_gen_word
            intro h hh
            have hb := mem_swapRow_bounds (j + 2) m (by omega0) h hh
            exact Or.inl (by dsimp only [posGen]; omega0)
          exact Artin.Equivalent.trans hBraid
            (hComm.append_left [posGen n j (by omega0), posGen n (j + 1) (by omega0)])
      | isFalse hNe =>
          change Artin.Equivalent
            (posGen n (j + 1) (by omega0) :: posGen n start (by omega0) ::
              swapRow n (start + 1) (m + 1) (by omega0))
            (posGen n start (by omega0) ::
              (swapRow n (start + 1) (m + 1) (by omega0) ++ [posGen n j (by omega0)]))
          have hFar : (posGen n (j + 1) (by omega0)).index.val + 1 <
                (posGen n start (by omega0)).index.val ∨
              (posGen n start (by omega0)).index.val + 1 <
                (posGen n (j + 1) (by omega0)).index.val :=
            Or.inr (by dsimp only [posGen]; omega0)
          have s1 : Artin.Equivalent
              (posGen n (j + 1) (by omega0) :: posGen n start (by omega0) ::
                swapRow n (start + 1) (m + 1) (by omega0))
              (posGen n start (by omega0) :: posGen n (j + 1) (by omega0) ::
                swapRow n (start + 1) (m + 1) (by omega0)) :=
            Artin.Equivalent.step (Artin.Rewrite.far [] (swapRow n (start + 1) (m + 1) (by omega0))
              (posGen n (j + 1) (by omega0)) (posGen n start (by omega0)) hFar)
          have s2 := (posGen_swapRow_push (n := n) (m + 1) (start + 1) j (by omega0) (by omega0)
            (by omega0)).append_left [posGen n start (by omega0)]
          exact Artin.Equivalent.trans s1 s2

/-- Pushing `σ_m` from the left through two adjacent rows `swapRow n (m + 1) len ++ swapRow n m len`
emerges on the right as `σ_{m + len}`. -/
private theorem posGen_twoRows_push {n : Nat} :
    ∀ (len m : Nat) (h : m + 1 + len ≤ n - 1),
      Artin.Equivalent
        (posGen n m (by omega0) :: (swapRow n (m + 1) len h ++ swapRow n m len (by omega0)))
        ((swapRow n (m + 1) len h ++ swapRow n m len (by omega0)) ++
          [posGen n (m + len) (by omega0)])
  | 0, m, _ => Artin.Equivalent.refl _
  | len + 1, m, h => by
      change Artin.Equivalent
        (posGen n m (by omega0) ::
          ((posGen n (m + 1) (by omega0) :: swapRow n (m + 2) len (by omega0)) ++
            (posGen n m (by omega0) :: swapRow n (m + 1) len (by omega0))))
        (((posGen n (m + 1) (by omega0) :: swapRow n (m + 2) len (by omega0)) ++
          (posGen n m (by omega0) :: swapRow n (m + 1) len (by omega0))) ++
          [posGen n (m + (len + 1)) (by omega0)])
      have hCommM : Artin.Equivalent
          (swapRow n (m + 2) len (by omega0) ++ [posGen n m (by omega0)])
          (posGen n m (by omega0) :: swapRow n (m + 2) len (by omega0)) := by
        apply Artin.Equivalent.symm
        apply artin_comm_gen_word
        intro g hg
        have hb := mem_swapRow_bounds (m + 2) len (by omega0) g hg
        exact Or.inl (by dsimp only [posGen]; omega0)
      have s1 : Artin.Equivalent
          (posGen n m (by omega0) :: posGen n (m + 1) (by omega0) ::
            ((swapRow n (m + 2) len (by omega0) ++ [posGen n m (by omega0)]) ++
              swapRow n (m + 1) len (by omega0)))
          (posGen n m (by omega0) :: posGen n (m + 1) (by omega0) ::
            ((posGen n m (by omega0) :: swapRow n (m + 2) len (by omega0)) ++
              swapRow n (m + 1) len (by omega0))) :=
        (hCommM.append_right _).append_left [posGen n m (by omega0), posGen n (m + 1) (by omega0)]
      let idx : Fin (n - 2) := ⟨m, by omega0⟩
      have s2 : Artin.Equivalent
          ([posGen n m (by omega0), posGen n (m + 1) (by omega0), posGen n m (by omega0)] ++
            (swapRow n (m + 2) len (by omega0) ++ swapRow n (m + 1) len (by omega0)))
          ([posGen n (m + 1) (by omega0), posGen n m (by omega0), posGen n (m + 1) (by omega0)] ++
            (swapRow n (m + 2) len (by omega0) ++ swapRow n (m + 1) len (by omega0))) :=
        Artin.Equivalent.step (Artin.Rewrite.artin [] _ idx .positive)
      have s3 : Artin.Equivalent
          (posGen n (m + 1) (by omega0) :: posGen n m (by omega0) ::
            (posGen n (m + 1) (by omega0) ::
              (swapRow n (m + 2) len (by omega0) ++ swapRow n (m + 1) len (by omega0))))
          (posGen n (m + 1) (by omega0) :: posGen n m (by omega0) ::
            ((swapRow n (m + 2) len (by omega0) ++ swapRow n (m + 1) len (by omega0)) ++
              [posGen n (m + 1 + len) (by omega0)])) :=
        (posGen_twoRows_push (n := n) len (m + 1) (by omega0)).append_left
          [posGen n (m + 1) (by omega0), posGen n m (by omega0)]
      have s4 : Artin.Equivalent
          (posGen n (m + 1) (by omega0) ::
            ((posGen n m (by omega0) :: swapRow n (m + 2) len (by omega0)) ++
              (swapRow n (m + 1) len (by omega0) ++ [posGen n (m + 1 + len) (by omega0)])))
          (posGen n (m + 1) (by omega0) ::
            ((swapRow n (m + 2) len (by omega0) ++ [posGen n m (by omega0)]) ++
              (swapRow n (m + 1) len (by omega0) ++ [posGen n (m + 1 + len) (by omega0)]))) :=
        ((Artin.Equivalent.symm hCommM).append_right _).append_left [posGen n (m + 1) (by omega0)]
      have hEq1 : posGen n m (by omega0) ::
            ((posGen n (m + 1) (by omega0) :: swapRow n (m + 2) len (by omega0)) ++
              (posGen n m (by omega0) :: swapRow n (m + 1) len (by omega0))) =
          posGen n m (by omega0) :: posGen n (m + 1) (by omega0) ::
            ((swapRow n (m + 2) len (by omega0) ++ [posGen n m (by omega0)]) ++
              swapRow n (m + 1) len (by omega0)) := by
        rw [Append.append_assoc (swapRow n (m + 2) len (by omega0)) [posGen n m (by omega0)]
            (swapRow n (m + 1) len (by omega0))]
        rfl
      have hEq2 : posGen n m (by omega0) :: posGen n (m + 1) (by omega0) ::
            ((posGen n m (by omega0) :: swapRow n (m + 2) len (by omega0)) ++
              swapRow n (m + 1) len (by omega0)) =
          [posGen n m (by omega0), posGen n (m + 1) (by omega0), posGen n m (by omega0)] ++
            (swapRow n (m + 2) len (by omega0) ++ swapRow n (m + 1) len (by omega0)) := rfl
      have hEq3 : [posGen n (m + 1) (by omega0), posGen n m (by omega0),
              posGen n (m + 1) (by omega0)] ++
            (swapRow n (m + 2) len (by omega0) ++ swapRow n (m + 1) len (by omega0)) =
          posGen n (m + 1) (by omega0) :: posGen n m (by omega0) ::
            (posGen n (m + 1) (by omega0) ::
              (swapRow n (m + 2) len (by omega0) ++ swapRow n (m + 1) len (by omega0))) := rfl
      have hEq4 : posGen n (m + 1) (by omega0) :: posGen n m (by omega0) ::
            ((swapRow n (m + 2) len (by omega0) ++ swapRow n (m + 1) len (by omega0)) ++
              [posGen n (m + 1 + len) (by omega0)]) =
          posGen n (m + 1) (by omega0) ::
            ((posGen n m (by omega0) :: swapRow n (m + 2) len (by omega0)) ++
              (swapRow n (m + 1) len (by omega0) ++ [posGen n (m + 1 + len) (by omega0)])) := by
        rw [Append.append_assoc (swapRow n (m + 2) len (by omega0))
            (swapRow n (m + 1) len (by omega0)) [posGen n (m + 1 + len) (by omega0)]]
        rfl
      have hEq5 : posGen n (m + 1) (by omega0) ::
            ((swapRow n (m + 2) len (by omega0) ++ [posGen n m (by omega0)]) ++
              (swapRow n (m + 1) len (by omega0) ++ [posGen n (m + 1 + len) (by omega0)])) =
          ((posGen n (m + 1) (by omega0) :: swapRow n (m + 2) len (by omega0)) ++
            (posGen n m (by omega0) :: swapRow n (m + 1) len (by omega0))) ++
            [posGen n (m + (len + 1)) (by omega0)] := by
        have hGen : posGen n (m + 1 + len) (by omega0) = posGen n (m + (len + 1)) (by omega0) := by
          unfold posGen
          exact congrArg (fun x => Generator.mk x .positive) (Fin.ext (by dsimp only; omega0))
        rw [hGen,
            Append.append_assoc (swapRow n (m + 2) len (by omega0)) [posGen n m (by omega0)]
              (swapRow n (m + 1) len (by omega0) ++ [posGen n (m + (len + 1)) (by omega0)]),
            Append.append_assoc (posGen n (m + 1) (by omega0) :: swapRow n (m + 2) len (by omega0))
              (posGen n m (by omega0) :: swapRow n (m + 1) len (by omega0))
              [posGen n (m + (len + 1)) (by omega0)]]
        rfl
      rw [hEq1, ← hEq5]
      refine Artin.Equivalent.trans s1 ?_
      rw [hEq2]
      refine Artin.Equivalent.trans s2 ?_
      rw [hEq3]
      refine Artin.Equivalent.trans s3 ?_
      rw [hEq4]
      exact s4

/-- Block-swap braid passing the first `k` strands over the next `n₂` strands. -/
private def swapBlock (n : Nat) : (k n₂ : Nat) → k + n₂ ≤ n → Word n
  | 0, _, _ => []
  | k + 1, n₂, h => swapRow n k n₂ (by omega0) ++ swapBlock n k n₂ (by omega0)

/-- Every generator in `swapBlock n k n₂` has index `< k + n₂ - 1`. -/
private theorem mem_swapBlock_upper {n : Nat} :
    ∀ (k n₂ : Nat) (h : k + n₂ ≤ n) (g : Generator n),
      g ∈ swapBlock n k n₂ h → g.index.val + 1 < k + n₂
  | 0, _, _, _, hm => by cases hm
  | k + 1, n₂, h, g, hm => by
      change g ∈ swapRow n k n₂ (by omega0) ++ swapBlock n k n₂ (by omega0) at hm
      rcases Membership.mem_append.mp hm with hInRow | hInRest
      · have hb := mem_swapRow_bounds k n₂ (by omega0) g hInRow
        omega0
      · have hb := mem_swapBlock_upper k n₂ (by omega0) g hInRest
        omega0

/-- Pushing a positive right-block generator `σ_{k + r}` through `swapBlock n k n₂` shifts it to `σ_r`. -/
private theorem posGen_swapBlock_pushRight {n : Nat} :
    ∀ (k n₂ r : Nat) (h : k + n₂ ≤ n) (hr : r < n₂ - 1),
      Artin.Equivalent (posGen n (k + r) (by omega0) :: swapBlock n k n₂ h)
        (swapBlock n k n₂ h ++ [posGen n r (by omega0)])
  | 0, _, r, _, _ => by
      change Artin.Equivalent [posGen n (0 + r) _] [posGen n r _]
      have hG : posGen n (0 + r) (by omega0) = posGen n r (by omega0) :=
        congrArg (fun x => Generator.mk x .positive) (Fin.ext (Nat.zero_add r))
      rw [hG]; exact Artin.Equivalent.refl _
  | k + 1, n₂, r, h, hr => by
      change Artin.Equivalent
        (posGen n (k + 1 + r) (by omega0) ::
          (swapRow n k n₂ (by omega0) ++ swapBlock n k n₂ (by omega0)))
        ((swapRow n k n₂ (by omega0) ++ swapBlock n k n₂ (by omega0)) ++ [posGen n r (by omega0)])
      have hG : posGen n (k + 1 + r) (by omega0) = posGen n (k + r + 1) (by omega0) :=
        congrArg (fun x => Generator.mk x .positive) (Fin.ext (by dsimp only; omega0))
      rw [hG]
      have s1 : Artin.Equivalent
          ((posGen n (k + r + 1) (by omega0) :: swapRow n k n₂ (by omega0)) ++
            swapBlock n k n₂ (by omega0))
          ((swapRow n k n₂ (by omega0) ++ [posGen n (k + r) (by omega0)]) ++
            swapBlock n k n₂ (by omega0)) :=
        (posGen_swapRow_push (n := n) n₂ k (k + r) (by omega0) (by omega0) (by omega0)).append_right _
      have s2 : Artin.Equivalent
          (swapRow n k n₂ (by omega0) ++
            (posGen n (k + r) (by omega0) :: swapBlock n k n₂ (by omega0)))
          (swapRow n k n₂ (by omega0) ++
            (swapBlock n k n₂ (by omega0) ++ [posGen n r (by omega0)])) :=
        (posGen_swapBlock_pushRight (n := n) k n₂ r (by omega0) hr).append_left _
      have hA1 : (swapRow n k n₂ (by omega0) ++ [posGen n (k + r) (by omega0)]) ++
            swapBlock n k n₂ (by omega0) =
          swapRow n k n₂ (by omega0) ++
            (posGen n (k + r) (by omega0) :: swapBlock n k n₂ (by omega0)) := by
        rw [Append.append_assoc]; rfl
      have hA2 : swapRow n k n₂ (by omega0) ++
            (swapBlock n k n₂ (by omega0) ++ [posGen n r (by omega0)]) =
          (swapRow n k n₂ (by omega0) ++ swapBlock n k n₂ (by omega0)) ++
            [posGen n r (by omega0)] := by
        rw [Append.append_assoc]
      refine Artin.Equivalent.trans s1 ?_
      rw [hA1, ← hA2]
      exact s2

/-- Pushing a positive left-block generator `σ_i` (`i < k - 1`) through `swapBlock n k n₂`
shifts it to `σ_{i + n₂}`. -/
private theorem posGen_swapBlock_pushLeft {n : Nat} :
    ∀ (k n₂ i : Nat) (h : k + n₂ ≤ n) (hi : i + 1 < k),
      Artin.Equivalent (posGen n i (by omega0) :: swapBlock n k n₂ h)
        (swapBlock n k n₂ h ++ [posGen n (i + n₂) (by omega0)])
  | 0, _, _, _, hi => False.elim (by omega0)
  | 1, _, _, _, hi => False.elim (by omega0)
  | m + 2, n₂, i, h, hi => by
      cases decEq i m with
      | isTrue hEq =>
          subst hEq
          change Artin.Equivalent
            (posGen n i (by omega0) ::
              (swapRow n (i + 1) n₂ (by omega0) ++
                (swapRow n i n₂ (by omega0) ++ swapBlock n i n₂ (by omega0))))
            ((swapRow n (i + 1) n₂ (by omega0) ++
              (swapRow n i n₂ (by omega0) ++ swapBlock n i n₂ (by omega0))) ++
              [posGen n (i + n₂) (by omega0)])
          have s1 : Artin.Equivalent
              ((posGen n i (by omega0) ::
                (swapRow n (i + 1) n₂ (by omega0) ++ swapRow n i n₂ (by omega0))) ++
                swapBlock n i n₂ (by omega0))
              (((swapRow n (i + 1) n₂ (by omega0) ++ swapRow n i n₂ (by omega0)) ++
                [posGen n (i + n₂) (by omega0)]) ++ swapBlock n i n₂ (by omega0)) :=
            (posGen_twoRows_push (n := n) n₂ i (by omega0)).append_right _
          have hComm : Artin.Equivalent
              (posGen n (i + n₂) (by omega0) :: swapBlock n i n₂ (by omega0))
              (swapBlock n i n₂ (by omega0) ++ [posGen n (i + n₂) (by omega0)]) := by
            apply artin_comm_gen_word
            intro g hg
            have hb := mem_swapBlock_upper i n₂ (by omega0) g hg
            exact Or.inr (by dsimp only [posGen]; omega0)
          have s2 := hComm.append_left
            (swapRow n (i + 1) n₂ (by omega0) ++ swapRow n i n₂ (by omega0))
          have hA0 : posGen n i (by omega0) ::
                (swapRow n (i + 1) n₂ (by omega0) ++
                  (swapRow n i n₂ (by omega0) ++ swapBlock n i n₂ (by omega0))) =
              (posGen n i (by omega0) ::
                (swapRow n (i + 1) n₂ (by omega0) ++ swapRow n i n₂ (by omega0))) ++
                swapBlock n i n₂ (by omega0) := by
            rw [← Append.append_assoc (swapRow n (i + 1) n₂ (by omega0))
                (swapRow n i n₂ (by omega0)) (swapBlock n i n₂ (by omega0))]
            rfl
          have hA1 : ((swapRow n (i + 1) n₂ (by omega0) ++ swapRow n i n₂ (by omega0)) ++
                [posGen n (i + n₂) (by omega0)]) ++ swapBlock n i n₂ (by omega0) =
              (swapRow n (i + 1) n₂ (by omega0) ++ swapRow n i n₂ (by omega0)) ++
                (posGen n (i + n₂) (by omega0) :: swapBlock n i n₂ (by omega0)) := by
            rw [Append.append_assoc (swapRow n (i + 1) n₂ (by omega0) ++ swapRow n i n₂ (by omega0))
                [posGen n (i + n₂) (by omega0)] (swapBlock n i n₂ (by omega0))]
            rfl
          have hA2 : (swapRow n (i + 1) n₂ (by omega0) ++ swapRow n i n₂ (by omega0)) ++
                (swapBlock n i n₂ (by omega0) ++ [posGen n (i + n₂) (by omega0)]) =
              (swapRow n (i + 1) n₂ (by omega0) ++
                (swapRow n i n₂ (by omega0) ++ swapBlock n i n₂ (by omega0))) ++
                [posGen n (i + n₂) (by omega0)] := by
            rw [Append.append_assoc (swapRow n (i + 1) n₂ (by omega0))
                (swapRow n i n₂ (by omega0)) (swapBlock n i n₂ (by omega0) ++
                  [posGen n (i + n₂) (by omega0)]),
                Append.append_assoc (swapRow n (i + 1) n₂ (by omega0))
                (swapRow n i n₂ (by omega0) ++ swapBlock n i n₂ (by omega0))
                [posGen n (i + n₂) (by omega0)],
                Append.append_assoc (swapRow n i n₂ (by omega0))
                (swapBlock n i n₂ (by omega0)) [posGen n (i + n₂) (by omega0)]]
          rw [hA0, ← hA2]
          refine Artin.Equivalent.trans s1 ?_
          rw [hA1]
          exact s2
      | isFalse hNe =>
          change Artin.Equivalent
            (posGen n i (by omega0) ::
              (swapRow n (m + 1) n₂ (by omega0) ++ swapBlock n (m + 1) n₂ (by omega0)))
            ((swapRow n (m + 1) n₂ (by omega0) ++ swapBlock n (m + 1) n₂ (by omega0)) ++
              [posGen n (i + n₂) (by omega0)])
          have hComm : Artin.Equivalent
              (posGen n i (by omega0) :: swapRow n (m + 1) n₂ (by omega0))
              (swapRow n (m + 1) n₂ (by omega0) ++ [posGen n i (by omega0)]) := by
            apply artin_comm_gen_word
            intro g hg
            have hb := mem_swapRow_bounds (m + 1) n₂ (by omega0) g hg
            exact Or.inl (by dsimp only [posGen]; omega0)
          have s1 := hComm.append_right (swapBlock n (m + 1) n₂ (by omega0))
          have s2 := (posGen_swapBlock_pushLeft (n := n) (m + 1) n₂ i (by omega0) (by omega0))
            |>.append_left (swapRow n (m + 1) n₂ (by omega0))
          have hA1 : (swapRow n (m + 1) n₂ (by omega0) ++ [posGen n i (by omega0)]) ++
                swapBlock n (m + 1) n₂ (by omega0) =
              swapRow n (m + 1) n₂ (by omega0) ++
                (posGen n i (by omega0) :: swapBlock n (m + 1) n₂ (by omega0)) := by
            rw [Append.append_assoc]; rfl
          have hA2 : swapRow n (m + 1) n₂ (by omega0) ++
                (swapBlock n (m + 1) n₂ (by omega0) ++ [posGen n (i + n₂) (by omega0)]) =
              (swapRow n (m + 1) n₂ (by omega0) ++ swapBlock n (m + 1) n₂ (by omega0)) ++
                [posGen n (i + n₂) (by omega0)] := by
            rw [Append.append_assoc]
          refine Artin.Equivalent.trans s1 ?_
          rw [hA1, ← hA2]
          exact s2

/-- If `g ++ B ≈ B ++ g'`, then `g.reverse ++ B ≈ B ++ g'.reverse`. -/
private theorem artin_push_reverse {n : Nat} {g g' : Generator n} {B : Word n}
    (h : Artin.Equivalent (g :: B) (B ++ [g'])) :
    Artin.Equivalent (g.reverse :: B) (B ++ [g'.reverse]) := by
  have h1 : Artin.Equivalent (g.reverse :: B) (g.reverse :: (B ++ [g', g'.reverse])) := by
    have hC := Artin.Equivalent.symm (Artin.Equivalent.step (Artin.Rewrite.cancel B [] g'))
    rw [Append.append_nil, Append.append_nil] at hC
    exact hC.append_left [g.reverse]
  have h2 : Artin.Equivalent (g.reverse :: (B ++ [g', g'.reverse]))
      (g.reverse :: (g :: (B ++ [g'.reverse]))) := by
    have hEqL : g.reverse :: (B ++ [g', g'.reverse]) =
        [g.reverse] ++ (B ++ [g']) ++ [g'.reverse] := by
      rw [Append.append_assoc [g.reverse] (B ++ [g']) [g'.reverse],
          Append.append_assoc B [g'] [g'.reverse]]
      rfl
    have hEqR : g.reverse :: (g :: (B ++ [g'.reverse])) =
        [g.reverse] ++ (g :: B) ++ [g'.reverse] := rfl
    rw [hEqL, hEqR]
    exact ((Artin.Equivalent.symm h).append_left [g.reverse]).append_right [g'.reverse]
  have h3 : Artin.Equivalent (g.reverse :: g :: (B ++ [g'.reverse])) (B ++ [g'.reverse]) := by
    have hC := Artin.Equivalent.step (Artin.Rewrite.cancel [] (B ++ [g'.reverse]) g.reverse)
    rw [Generator.reverse_reverse, List.nil_append, List.nil_append] at hC
    exact hC
  exact Artin.Equivalent.trans h1 (Artin.Equivalent.trans h2 h3)

/-- Pushing any signed generator through `swapBlock` from left or right. -/
private theorem gen_swapBlock_pushLeft {n₁ n₂ : Nat} (hn1 : n₁ ≠ 0) (hn2 : n₂ ≠ 0)
    (g : Generator n₁) :
    Artin.Equivalent
      (embedGenLeft (n := n₁ + n₂) (by omega0) g :: swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _))
      (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
        [embedGenShift (n := n₁ + n₂) n₂ (by omega0) g]) := by
  rcases g with ⟨⟨idx, hi⟩, s⟩
  have hPos := posGen_swapBlock_pushLeft (n := n₁ + n₂) n₁ n₂ idx (Nat.le_refl _) (by omega0)
  cases s with
  | positive => exact hPos
  | negative => exact artin_push_reverse hPos

private theorem gen_swapBlock_pushRight {n₁ n₂ : Nat} (_hn1 : n₁ ≠ 0) (hn2 : n₂ ≠ 0)
    (g : Generator n₂) :
    Artin.Equivalent
      (embedGenShift (n := n₁ + n₂) n₁ (by omega0) g :: swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _))
      (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
        [embedGenLeft (n := n₁ + n₂) (by omega0) g]) := by
  rcases g with ⟨⟨idx, hi⟩, s⟩
  have hPos := posGen_swapBlock_pushRight (n := n₁ + n₂) n₁ n₂ idx (Nat.le_refl _) hi
  have hEqL : posGen (n₁ + n₂) (n₁ + idx) (by omega0) =
      embedGenShift (n := n₁ + n₂) n₁ (by omega0) ⟨⟨idx, hi⟩, .positive⟩ :=
    congrArg (fun x => Generator.mk x .positive)
      (Fin.ext (show n₁ + idx = idx + n₁ by omega0))
  rw [hEqL] at hPos
  cases s with
  | positive => exact hPos
  | negative => exact artin_push_reverse hPos

private theorem word_swapBlock_pushLeft {n₁ n₂ : Nat} (hn1 : n₁ ≠ 0) (hn2 : n₂ ≠ 0) :
    ∀ (w₁ : Word n₁),
      Artin.Equivalent
        (embedWordLeft (n := n₁ + n₂) (by omega0) w₁ ++ swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _))
        (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
          embedWordShift (n := n₁ + n₂) n₂ (by omega0) w₁)
  | [] => by
      change [] ++ swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) |>
        fun lhs => Artin.Equivalent lhs (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++ [])
      rw [List.nil_append, Append.append_nil]; exact Artin.Equivalent.refl _
  | g :: rest => by
      have s1 := (word_swapBlock_pushLeft hn1 hn2 rest).append_left
        [embedGenLeft (n := n₁ + n₂) (by omega0) g]
      have s2 := (gen_swapBlock_pushLeft hn1 hn2 g).append_right
        (embedWordShift (n := n₁ + n₂) n₂ (by omega0) rest)
      have hEq1 : embedGenLeft (n := n₁ + n₂) (by omega0) g ::
            (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
              embedWordShift (n := n₁ + n₂) n₂ (by omega0) rest) =
          (embedGenLeft (n := n₁ + n₂) (by omega0) g ::
            swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _)) ++
            embedWordShift (n := n₁ + n₂) n₂ (by omega0) rest := rfl
      have hEq2 : (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
              [embedGenShift (n := n₁ + n₂) n₂ (by omega0) g]) ++
            embedWordShift (n := n₁ + n₂) n₂ (by omega0) rest =
          swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
            (embedGenShift (n := n₁ + n₂) n₂ (by omega0) g ::
              embedWordShift (n := n₁ + n₂) n₂ (by omega0) rest) := by
        rw [Append.append_assoc]; rfl
      refine Artin.Equivalent.trans s1 ?_
      change Artin.Equivalent
        (embedGenLeft (n := n₁ + n₂) (by omega0) g ::
          (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
            embedWordShift (n := n₁ + n₂) n₂ (by omega0) rest))
        (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
          (embedGenShift (n := n₁ + n₂) n₂ (by omega0) g ::
            embedWordShift (n := n₁ + n₂) n₂ (by omega0) rest))
      rw [hEq1, ← hEq2]
      exact s2

private theorem word_swapBlock_pushRight {n₁ n₂ : Nat} (hn1 : n₁ ≠ 0) (hn2 : n₂ ≠ 0) :
    ∀ (w₂ : Word n₂),
      Artin.Equivalent
        (embedWordShift (n := n₁ + n₂) n₁ (by omega0) w₂ ++
          swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _))
        (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
          embedWordLeft (n := n₁ + n₂) (by omega0) w₂)
  | [] => by
      change [] ++ swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) |>
        fun lhs => Artin.Equivalent lhs (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++ [])
      rw [List.nil_append, Append.append_nil]; exact Artin.Equivalent.refl _
  | g :: rest => by
      have s1 := (word_swapBlock_pushRight hn1 hn2 rest).append_left
        [embedGenShift (n := n₁ + n₂) n₁ (by omega0) g]
      have s2 := (gen_swapBlock_pushRight hn1 hn2 g).append_right
        (embedWordLeft (n := n₁ + n₂) (by omega0) rest)
      have hEq1 : embedGenShift (n := n₁ + n₂) n₁ (by omega0) g ::
            (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
              embedWordLeft (n := n₁ + n₂) (by omega0) rest) =
          (embedGenShift (n := n₁ + n₂) n₁ (by omega0) g ::
            swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _)) ++
            embedWordLeft (n := n₁ + n₂) (by omega0) rest := rfl
      have hEq2 : (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
              [embedGenLeft (n := n₁ + n₂) (by omega0) g]) ++
            embedWordLeft (n := n₁ + n₂) (by omega0) rest =
          swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
            (embedGenLeft (n := n₁ + n₂) (by omega0) g ::
              embedWordLeft (n := n₁ + n₂) (by omega0) rest) := by
        rw [Append.append_assoc]; rfl
      refine Artin.Equivalent.trans s1 ?_
      change Artin.Equivalent
        (embedGenShift (n := n₁ + n₂) n₁ (by omega0) g ::
          (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
            embedWordLeft (n := n₁ + n₂) (by omega0) rest))
        (swapBlock (n₁ + n₂) n₁ n₂ (Nat.le_refl _) ++
          (embedGenLeft (n := n₁ + n₂) (by omega0) g ::
            embedWordLeft (n := n₁ + n₂) (by omega0) rest))
      rw [hEq1, ← hEq2]
      exact s2

private theorem closure_eq_comm_disjointUnion {n₁ n₂ nA nB : Nat}
    (hEq : nA = nB) (h2A : n₂ ≤ nA) (h2B : n₂ ≤ nB)
    (hS2A : n₂ + (n₁ - 1) ≤ nA - 1) (hS2B : n₂ + (n₁ - 1) ≤ nB - 1)
    (w₁ : Word n₁) (w₂ : Word n₂) :
    (⟨nA, embedWordLeft h2A w₂ ++ embedWordShift n₂ hS2A w₁⟩ : Closure) =
      ⟨nB, embedWordLeft h2B w₂ ++ embedWordShift n₂ hS2B w₁⟩ := by
  subst hEq; rfl

/-- Disjoint union is commutative up to Markov equivalence:
`c₁ ⊔ c₂ ~_M c₂ ⊔ c₁`. -/
theorem disjointUnion_comm_markov (c₁ c₂ : Closure) :
    Markov.Equivalent (disjointUnion c₁ c₂) (disjointUnion c₂ c₁) := by
  rcases c₁ with ⟨n₁, w₁⟩
  rcases c₂ with ⟨n₂, w₂⟩
  cases decEq n₁ 0 with
  | isTrue h1 =>
      have hL : disjointUnion ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ = ⟨n₂, w₂⟩ := by
        unfold disjointUnion; rw [dite_eq_left h1]
      have hR : disjointUnion ⟨n₂, w₂⟩ ⟨n₁, w₁⟩ = ⟨n₂, w₂⟩ := by
        unfold disjointUnion
        cases decEq n₂ 0 with
        | isTrue h2 =>
            rw [dite_eq_left h2]
            have hEq : n₁ = n₂ := h1.trans h2.symm
            subst hEq
            rw [word_eq_nil_of_strands_zero h1 w₁, word_eq_nil_of_strands_zero h1 w₂]
        | isFalse h2 => rw [dite_eq_right h2, dite_eq_left h1]
      rw [hL, hR]; exact .refl _
  | isFalse h1 =>
      cases decEq n₂ 0 with
      | isTrue h2 =>
          have hL : disjointUnion ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ = ⟨n₁, w₁⟩ := by
            unfold disjointUnion; rw [dite_eq_right h1, dite_eq_left h2]
          have hR : disjointUnion ⟨n₂, w₂⟩ ⟨n₁, w₁⟩ = ⟨n₁, w₁⟩ := by
            unfold disjointUnion; rw [dite_eq_left h2]
          rw [hL, hR]; exact .refl _
      | isFalse h2 =>
          have hL : disjointUnion ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ =
              ⟨n₁ + n₂, embedWordLeft (n := n₁ + n₂) (by omega0) w₁ ++
                embedWordShift (n := n₁ + n₂) n₁ (by omega0) w₂⟩ := by
            unfold disjointUnion; rw [dite_eq_right h1, dite_eq_right h2]
          have hR : disjointUnion ⟨n₂, w₂⟩ ⟨n₁, w₁⟩ =
              ⟨n₂ + n₁, embedWordLeft (n := n₂ + n₁) (by omega0) w₂ ++
                embedWordShift (n := n₂ + n₁) n₂ (by omega0) w₁⟩ := by
            unfold disjointUnion; rw [dite_eq_right h2, dite_eq_right h1]
          rw [hL, hR]
          let n := n₁ + n₂
          let B : Word n := swapBlock n n₁ n₂ (Nat.le_refl n)
          let W12 : Word n := embedWordLeft (n := n) (by omega0) w₁ ++
            embedWordShift (n := n) n₁ (by omega0) w₂
          let W21 : Word n := embedWordLeft (n := n) (by omega0) w₂ ++
            embedWordShift (n := n) n₂ (by omega0) w₁
          have hConj : Markov.Equivalent ⟨n, W12⟩ ⟨n, B.inverse ++ W12 ++ B.inverse.inverse⟩ :=
            .step (.conjugate B.inverse W12)
          have hPush : Artin.Equivalent (W12 ++ B)
              (B ++ (embedWordShift (n := n) n₂ (by omega0) w₁ ++
                embedWordLeft (n := n) (by omega0) w₂)) := by
            have s1 : Artin.Equivalent
                (embedWordLeft (n := n) (by omega0) w₁ ++
                  (embedWordShift (n := n) n₁ (by omega0) w₂ ++ B))
                (embedWordLeft (n := n) (by omega0) w₁ ++
                  (B ++ embedWordLeft (n := n) (by omega0) w₂)) :=
              (word_swapBlock_pushRight h1 h2 w₂).append_left _
            have s2 : Artin.Equivalent
                ((embedWordLeft (n := n) (by omega0) w₁ ++ B) ++
                  embedWordLeft (n := n) (by omega0) w₂)
                ((B ++ embedWordShift (n := n) n₂ (by omega0) w₁) ++
                  embedWordLeft (n := n) (by omega0) w₂) :=
              (word_swapBlock_pushLeft h1 h2 w₁).append_right _
            dsimp only [W12]
            rw [Append.append_assoc]
            refine Artin.Equivalent.trans s1 ?_
            rw [← Append.append_assoc]
            refine Artin.Equivalent.trans s2 ?_
            rw [Append.append_assoc]
            exact Artin.Equivalent.refl _
          have hComm : Artin.Equivalent
              (embedWordShift (n := n) n₂ (by omega0) w₁ ++
                embedWordLeft (n := n) (by omega0) w₂) W21 :=
            Artin.Equivalent.symm (embedWordLeft_comm_embedWordShift
              (by omega0) n₂ (Nat.le_refl n₂) (by omega0) w₂ w₁)
          have hArtin : Artin.Equivalent (B.inverse ++ W12 ++ B.inverse.inverse) W21 := by
            rw [Word.inverse_inverse, Append.append_assoc]
            have s1 := (Artin.Equivalent.trans hPush (hComm.append_left B)).append_left B.inverse
            have hCancel : Artin.Equivalent (B.inverse ++ B) [] := by
              have h := Artin.Equivalent.append_inverse B.inverse
              rw [Word.inverse_inverse] at h
              exact h
            have s2 : Artin.Equivalent ((B.inverse ++ B) ++ W21) W21 :=
              hCancel.append_right W21
            refine Artin.Equivalent.trans s1 ?_
            rw [← Append.append_assoc]
            exact s2
          have hEq : (⟨n, W21⟩ : Closure) =
              ⟨n₂ + n₁, embedWordLeft (n := n₂ + n₁) (by omega0) w₂ ++
                embedWordShift (n := n₂ + n₁) n₂ (by omega0) w₁⟩ :=
            closure_eq_comm_disjointUnion (Nat.add_comm n₁ n₂)
              (by omega0) (by omega0) (by omega0) (by omega0) w₁ w₂
          rw [← hEq]
          exact .trans hConj (.step (.artin hArtin))

/-- Disjoint union with a stabilized right factor equals stabilization of the disjoint union. -/
private theorem disjointUnion_stabilize_right {c₁ c₂ : Closure}
    (h1 : c₁.strands ≠ 0) (h2 : 0 < c₂.strands) (sign : CrossingSign)
    (hPos : 0 < (disjointUnion c₁ c₂).strands) :
    disjointUnion c₁ (Markov.stabilize c₂ h2 sign) =
      Markov.stabilize (disjointUnion c₁ c₂) hPos sign := by
  have h2' : c₂.strands ≠ 0 := by omega0
  have h2s : c₂.strands + 1 ≠ 0 := Nat.succ_ne_zero _
  have hLHS : disjointUnion c₁ (Markov.stabilize c₂ h2 sign) =
      ⟨c₁.strands + (c₂.strands + 1),
        embedWordLeft (n := c₁.strands + (c₂.strands + 1)) (by omega0) c₁.word ++
        embedWordShift (n := c₁.strands + (c₂.strands + 1)) c₁.strands (by omega0)
          (stabilizeWord h2 sign c₂.word)⟩ := by
    unfold disjointUnion
    rw [dite_eq_right h1, dite_eq_right (show (Markov.stabilize c₂ h2 sign).strands ≠ 0 from h2s)]
    rfl
  have hBase : disjointUnion c₁ c₂ =
      ⟨c₁.strands + c₂.strands,
        embedWordLeft (n := c₁.strands + c₂.strands) (by omega0) c₁.word ++
        embedWordShift (n := c₁.strands + c₂.strands) c₁.strands (by omega0) c₂.word⟩ := by
    unfold disjointUnion; rw [dite_eq_right h1, dite_eq_right h2']
  rw [hLHS]
  have hPosSum : 0 < c₁.strands + c₂.strands := by omega0
  have hRHS : Markov.stabilize (disjointUnion c₁ c₂) hPos sign =
      Markov.stabilize ⟨c₁.strands + c₂.strands,
        embedWordLeft (n := c₁.strands + c₂.strands) (by omega0) c₁.word ++
        embedWordShift (n := c₁.strands + c₂.strands) c₁.strands (by omega0) c₂.word⟩
        hPosSum sign := by
    generalize hPos' : hPos = hp
    clear hPos'
    revert hp
    rw [hBase]
    intro hp
    rfl
  rw [hRHS]
  unfold Markov.stabilize stabilizeWord
  dsimp only
  apply congrArg (Closure.mk (c₁.strands + c₂.strands + 1))
  unfold embedWordShift liftWord
  rw [map_append, map_append]
  change embedWordLeft (n := c₁.strands + c₂.strands + 1) (by omega0) c₁.word ++
      (embedWordShift (n := c₁.strands + c₂.strands + 1) c₁.strands (by omega0)
          (liftWord c₂.word) ++
        [embedGenShift (n := c₁.strands + c₂.strands + 1) c₁.strands (by omega0)
          (stabilizeGenerator c₂.strands h2 sign)]) =
    (liftWord (embedWordLeft (n := c₁.strands + c₂.strands) (by omega0) c₁.word) ++
      liftWord (embedWordShift (n := c₁.strands + c₂.strands) c₁.strands (by omega0) c₂.word)) ++
      [stabilizeGenerator (c₁.strands + c₂.strands) (by omega0) sign]
  rw [← Append.append_assoc]
  have hL : embedWordLeft (n := c₁.strands + c₂.strands + 1) (by omega0) c₁.word =
      liftWord (embedWordLeft (n := c₁.strands + c₂.strands) (by omega0) c₁.word) := by
    induction c₁.word with
    | nil => rfl
    | cons g rest ih =>
        change embedGenLeft _ g :: embedWordLeft _ rest =
          liftGenerator (embedGenLeft _ g) :: liftWord (embedWordLeft _ rest)
        rw [ih]; rfl
  have hR : embedWordShift (n := c₁.strands + c₂.strands + 1) c₁.strands (by omega0)
        (liftWord c₂.word) =
      liftWord (embedWordShift (n := c₁.strands + c₂.strands) c₁.strands (by omega0) c₂.word) := by
    induction c₂.word with
    | nil => rfl
    | cons g rest ih =>
        change embedGenShift _ _ (liftGenerator g) :: embedWordShift _ _ (liftWord rest) =
          liftGenerator (embedGenShift _ _ g) :: liftWord (embedWordShift _ _ rest)
        rw [ih]; rfl
  have hStab : embedGenShift (n := c₁.strands + c₂.strands + 1) c₁.strands (by omega0)
        (stabilizeGenerator c₂.strands h2 sign) =
      stabilizeGenerator (c₁.strands + c₂.strands) (by omega0) sign := by
    unfold embedGenShift stabilizeGenerator
    exact congrArg (fun x => Generator.mk x sign) (Fin.ext (by dsimp only; omega0))
  rw [hL, hR, hStab]

/-- Right congruence of `disjointUnion` with respect to Markov equivalence. -/
theorem disjointUnion_markov_right (c₁ : Closure) {c₂ c₂' : Closure}
    (h2 : Markov.Equivalent c₂ c₂') :
    Markov.Equivalent (disjointUnion c₁ c₂) (disjointUnion c₁ c₂') := by
  induction h2 with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | step move =>
      cases decEq c₁.strands 0 with
      | isTrue h1 =>
          have hL : ∀ x, disjointUnion c₁ x = x := fun x => by
            unfold disjointUnion; rw [dite_eq_left h1]
          rw [hL, hL]
          exact .step move
      | isFalse h1 =>
          cases move with
          | artin hArtin =>
              exact disjointUnion_artin (Artin.Equivalent.refl c₁.word) hArtin
          | conjugate conj word =>
              rename_i n₂
              cases decEq n₂ 0 with
              | isTrue hn2 =>
                  have hU1 : disjointUnion c₁ ⟨n₂, word⟩ = c₁ := by
                    unfold disjointUnion; rw [dite_eq_right h1, dite_eq_left hn2]
                  have hU2 : disjointUnion c₁ ⟨n₂, conj ++ word ++ conj.inverse⟩ = c₁ := by
                    unfold disjointUnion; rw [dite_eq_right h1, dite_eq_left hn2]
                  rw [hU1, hU2]; exact .refl _
              | isFalse hn2 =>
                  let n := c₁.strands + n₂
                  let w₁ := embedWordLeft (n := n) (by omega0) c₁.word
                  let w₂ := embedWordShift (n := n) c₁.strands (by omega0) word
                  let wC := embedWordShift (n := n) c₁.strands (by omega0) conj
                  have hU1 : disjointUnion c₁ ⟨n₂, word⟩ = ⟨n, w₁ ++ w₂⟩ := by
                    unfold disjointUnion; rw [dite_eq_right h1, dite_eq_right hn2]
                  have hU2 : disjointUnion c₁ ⟨n₂, conj ++ word ++ conj.inverse⟩ =
                      ⟨n, w₁ ++ embedWordShift (n := n) c₁.strands (by omega0)
                        (conj ++ word ++ conj.inverse)⟩ := by
                    unfold disjointUnion; rw [dite_eq_right h1, dite_eq_right hn2]
                  rw [hU1, hU2]
                  have hConj : Markov.Equivalent ⟨n, w₁ ++ w₂⟩
                      ⟨n, wC ++ (w₁ ++ w₂) ++ wC.inverse⟩ :=
                    .step (.conjugate wC (w₁ ++ w₂))
                  have hComm := Artin.Equivalent.symm
                    (embedWordLeft_comm_embedWordShift (n := n) (by omega0) c₁.strands
                      (Nat.le_refl _) (by omega0) c₁.word conj)
                  have hArtin : Artin.Equivalent (wC ++ (w₁ ++ w₂) ++ wC.inverse)
                      (w₁ ++ embedWordShift (n := n) c₁.strands (by omega0)
                        (conj ++ word ++ conj.inverse)) := by
                    have hExp : embedWordShift (n := n) c₁.strands (by omega0)
                        (conj ++ word ++ conj.inverse) = (wC ++ w₂) ++ wC.inverse := by
                      unfold embedWordShift
                      rw [map_append, map_append]
                      change (wC ++ w₂) ++ embedWordShift _ _ conj.inverse = _
                      rw [embedWordShift_inverse]
                    rw [hExp]
                    have hEqL : wC ++ (w₁ ++ w₂) ++ wC.inverse =
                        (wC ++ w₁) ++ (w₂ ++ wC.inverse) := by
                      rw [← Append.append_assoc wC w₁ w₂,
                          Append.append_assoc (wC ++ w₁) w₂ wC.inverse]
                    have hEqR : w₁ ++ ((wC ++ w₂) ++ wC.inverse) =
                        (w₁ ++ wC) ++ (w₂ ++ wC.inverse) := by
                      rw [Append.append_assoc wC w₂ wC.inverse,
                          ← Append.append_assoc w₁ wC (w₂ ++ wC.inverse)]
                    rw [hEqL, hEqR]
                    exact hComm.append_right _
                  exact .trans hConj (.step (.artin hArtin))
          | stabilize _ hPos sign =>
              rename_i c2
              have hPosU : 0 < (disjointUnion c₁ c2).strands := by
                unfold disjointUnion
                have h2' : c2.strands ≠ 0 := by omega0
                rw [dite_eq_right h1, dite_eq_right h2']; dsimp only; omega0
              rw [disjointUnion_stabilize_right h1 hPos sign hPosU]
              exact .step (.stabilize (disjointUnion c₁ c2) hPosU sign)

/-- Disjoint union respects full Markov equivalence in both factors. -/
theorem disjointUnion_markov {c₁ c₁' c₂ c₂' : Closure}
    (h1 : Markov.Equivalent c₁ c₁') (h2 : Markov.Equivalent c₂ c₂') :
    Markov.Equivalent (disjointUnion c₁ c₂) (disjointUnion c₁' c₂') :=
  .trans (disjointUnion_markov_right c₁ h2)
    (.trans (disjointUnion_comm_markov c₁ c₂')
      (.trans (disjointUnion_markov_right c₂' h1)
        (disjointUnion_comm_markov c₂' c₁')))

end

end Purelib.Topology.Knot.Operations.ConnectedSum
