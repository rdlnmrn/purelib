module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Data.List.Nat.Order
public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Temperley–Lieb planar pairings and basis-level Markov trace laws

Defines canonical fixed-point-free pairings `Pairing n` on `2n` endpoints, cap/cup pairing
actions `capOp` and `pairOp`, basis-level Temperley–Lieb relations, closure loop counts, and
Markov trace identities via `KauffmanBracket.Orbits.OrbitBridge`.
-/

namespace Purelib.Topology.Knot.Braid.TemperleyLieb.Pairings

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List.Nat.Order
open Purelib.Data.List.OfFn.Basic
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

public section

/-! ## Canonical fixed-point-free pairings on `2n` endpoints -/

set_option genInjectivity false in
/-- A canonical fixed-point-free involution on `2n` endpoints (`2k` = bottom of strand `k`,
`2k + 1` = top of strand `k`), stored as a `List Nat` of length `2n`. -/
structure Pairing (n : Nat) where
  /-- Image list of length `2 * n`. -/
  val : List Nat
  /-- Exact length `2 * n`. -/
  len : val.length = 2 * n
  /-- Every entry is `< 2 * n`. -/
  lt : ∀ i : Fin (2 * n), val[i.val]'(by rw [len]; exact i.isLt) < 2 * n
  /-- Involution law: `val[val[i]] = i`. -/
  invol : ∀ i : Fin (2 * n),
    val[val[i.val]'(by rw [len]; exact i.isLt)]'(by rw [len]; exact lt i) = i.val
  /-- Fixed-point-free law: `val[i] ≠ i`. -/
  noFix : ∀ i : Fin (2 * n), val[i.val]'(by rw [len]; exact i.isLt) ≠ i.val

namespace Pairing

/-- Evaluate a pairing at endpoint `i : Fin (2 * n)`. -/
@[expose] def apply {n : Nat} (p : Pairing n) (i : Fin (2 * n)) : Fin (2 * n) :=
  ⟨p.val[i.val]'(by rw [p.len]; exact i.isLt), p.lt i⟩

/-- Involution law for `Pairing.apply`. -/
theorem apply_invol {n : Nat} (p : Pairing n) (i : Fin (2 * n)) :
    p.apply (p.apply i) = i :=
  Fin.ext (p.invol i)

/-- Fixed-point-free law for `Pairing.apply`. -/
theorem apply_ne {n : Nat} (p : Pairing n) (i : Fin (2 * n)) :
    p.apply i ≠ i :=
  fun h => p.noFix i (congrArg Fin.val h)

/-- Injectivity of `Pairing.apply`. -/
theorem apply_inj {n : Nat} (p : Pairing n) {i j : Fin (2 * n)} (h : p.apply i = p.apply j) :
    i = j := by
  have h2 := congrArg p.apply h
  rw [p.apply_invol, p.apply_invol] at h2
  exact h2

/-- Convert a pairing to a `Bijection (2 * n) (2 * n)`. -/
@[expose] def toBijection {n : Nat} (p : Pairing n) : Bijection (2 * n) (2 * n) where
  forward := p.apply
  backward := p.apply
  backward_forward := p.apply_invol
  forward_backward := p.apply_invol

/-- Structural equality of pairings reduces to equality of underlying lists. -/
theorem eq_of_val_eq {n : Nat} {p q : Pairing n} (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

/-- Structural zero-axiom extensionality for `List Nat` from equal lengths and entries. -/
private theorem listNat_ext : ∀ {xs ys : List Nat},
    xs.length = ys.length →
    (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), xs[i]'h1 = ys[i]'h2) →
    xs = ys
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by cases h
  | [], _ :: _, h, _ => by cases h
  | x :: xs, y :: ys, hLen, hGet => by
      have hHead : x = y := hGet 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hTail : xs = ys := listNat_ext (Nat.succ.inj hLen)
        (fun i h1 h2 => hGet (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      rw [hHead, hTail]

/-- Pointwise extensionality for pairings (structural induction, zero axioms). -/
theorem ext {n : Nat} {p q : Pairing n} (h : ∀ i : Fin (2 * n), p.apply i = q.apply i) :
    p = q := by
  apply eq_of_val_eq
  refine listNat_ext (by rw [p.len, q.len]) (fun i h1 _ => ?_)
  have hi : i < 2 * n := by rw [← p.len]; exact h1
  exact congrArg Fin.val (h ⟨i, hi⟩)

/-- Decidable equality on `Pairing n`. -/
@[expose] def decEq {n : Nat} (p q : Pairing n) : Decidable (p = q) :=
  if h : p.val = q.val then isTrue (eq_of_val_eq h)
  else isFalse (fun hEq => h (congrArg Pairing.val hEq))

/-- `DecidableEq` instance for `Pairing n`. -/
instance {n : Nat} : DecidableEq (Pairing n) := decEq

/-- Construct a pairing directly from a fixed-point-free involution on `Fin (2 * n)`. -/
@[expose] def ofFn {n : Nat} (f : Fin (2 * n) → Fin (2 * n))
    (hInv : ∀ i, f (f i) = i) (hNoFix : ∀ i, f i ≠ i) : Pairing n where
  val := List.ofFn (fun i : Fin (2 * n) => (f i).val)
  len := length_ofFn
  lt i := by
    rw [getElem_ofFn (fun j : Fin (2 * n) => (f j).val) i]
    exact (f i).isLt
  invol i := by
    have hFi : (List.ofFn (fun j : Fin (2 * n) => (f j).val))[i.val]'(by
        rw [length_ofFn]; exact i.isLt) = (f i).val :=
      getElem_ofFn (fun j : Fin (2 * n) => (f j).val) i _
    have hOut : (List.ofFn (fun j : Fin (2 * n) => (f j).val))[(f i).val]'(by
        rw [length_ofFn]; exact (f i).isLt) = (f (f i)).val :=
      getElem_ofFn (fun j : Fin (2 * n) => (f j).val) (f i) _
    have hEq : (List.ofFn (fun j : Fin (2 * n) => (f j).val))[
        (List.ofFn (fun j : Fin (2 * n) => (f j).val))[i.val]'(by
          rw [length_ofFn]; exact i.isLt)]'(by
        have hLen : (List.ofFn (fun j : Fin (2 * n) => (f j).val)).length = 2 * n := length_ofFn
        rw [hFi, hLen]; exact (f i).isLt) =
      (List.ofFn (fun j : Fin (2 * n) => (f j).val))[(f i).val]'(by
        rw [length_ofFn]; exact (f i).isLt) := by
      congr 1
    exact hEq.trans (hOut.trans (congrArg Fin.val (hInv i)))
  noFix i := by
    rw [getElem_ofFn (fun j : Fin (2 * n) => (f j).val) i]
    exact fun h => hNoFix i (Fin.ext h)

/-- Evaluation formula for `Pairing.ofFn`. -/
theorem apply_ofFn {n : Nat} (f : Fin (2 * n) → Fin (2 * n))
    (hInv : ∀ i, f (f i) = i) (hNoFix : ∀ i, f i ≠ i) (i : Fin (2 * n)) :
    (ofFn f hInv hNoFix).apply i = f i := by
  apply Fin.ext
  change (List.ofFn (fun j : Fin (2 * n) => (f j).val))[i.val]'_ = (f i).val
  exact getElem_ofFn (fun j : Fin (2 * n) => (f j).val) i _

/-- Parity-flip involution `2k ↔ 2k + 1` on `Fin (2 * n)`. -/
@[expose] def flipBit {n : Nat} (i : Fin (2 * n)) : Fin (2 * n) :=
  if _ : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega0⟩
  else ⟨i.val - 1, by have := i.isLt; omega0⟩

/-- Involution law for `flipBit`. -/
theorem flipBit_invol {n : Nat} (i : Fin (2 * n)) : flipBit (flipBit i) = i := by
  apply Fin.ext
  unfold flipBit
  by_cases h : i.val % 2 = 0
  · rw [dite_eq_left h]
    have hOdd : ¬ ((i.val + 1) % 2 = 0) := by omega0
    rw [dite_eq_right hOdd]
    change i.val + 1 - 1 = i.val; omega0
  · rw [dite_eq_right h]
    have hEven : (i.val - 1) % 2 = 0 := by omega0
    rw [dite_eq_left hEven]
    change i.val - 1 + 1 = i.val; omega0

/-- Fixed-point-free law for `flipBit`. -/
theorem flipBit_ne {n : Nat} (i : Fin (2 * n)) : flipBit i ≠ i := by
  intro hEq
  have hv := congrArg Fin.val hEq
  unfold flipBit at hv
  by_cases h : i.val % 2 = 0
  · rw [dite_eq_left h] at hv; change i.val + 1 = i.val at hv; omega0
  · rw [dite_eq_right h] at hv; change i.val - 1 = i.val at hv; omega0

/-- Bijection form of `flipBit` (glues top `2k + 1` to bottom `2k`). -/
@[expose] def closeBij (n : Nat) : Bijection (2 * n) (2 * n) where
  forward := flipBit
  backward := flipBit
  backward_forward := flipBit_invol
  forward_backward := flipBit_invol

/-- Identity pairing connecting bottom `2k` directly to top `2k + 1`. -/
@[expose] def idPairing (n : Nat) : Pairing n :=
  ofFn flipBit flipBit_invol flipBit_ne

/-- Splice two unpaired distinct endpoints `a ≠ b` (with `p a ≠ b`) into `a ↔ b` and `p a ↔ p b`. -/
@[expose] def splice {n : Nat} (p : Pairing n) (a b : Fin (2 * n))
    (hab : a ≠ b) (hNe : p.apply a ≠ b) : Pairing n :=
  let x := p.apply a
  let y := p.apply b
  let f (k : Fin (2 * n)) : Fin (2 * n) :=
    if k = a then b
    else if k = b then a
    else if k = x then y
    else if k = y then x
    else p.apply k
  have hxa : x ≠ a := p.apply_ne a
  have hxb : x ≠ b := hNe
  have hya : y ≠ a := fun h => hNe (by
    have := congrArg p.apply h; rw [p.apply_invol] at this; exact this.symm)
  have hyb : y ≠ b := p.apply_ne b
  have hxy : x ≠ y := fun h => hab (p.apply_inj h)
  ofFn f
    (fun k => by
      unfold f
      by_cases h1 : k = a
      · subst h1; rw [ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl]
      · rw [ite_eq_right h1]
        by_cases h2 : k = b
        · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right h2]
          by_cases h3 : k = x
          · subst h3
            rw [ite_eq_left rfl, ite_eq_right hya, ite_eq_right hyb,
                ite_eq_right hxy.symm, ite_eq_left rfl]
          · rw [ite_eq_right h3]
            by_cases h4 : k = y
            · subst h4
              rw [ite_eq_left rfl, ite_eq_right hxa, ite_eq_right hxb, ite_eq_left rfl]
            · rw [ite_eq_right h4]
              have hpk_a : p.apply k ≠ a := fun h =>
                h3 (by have := congrArg p.apply h; rw [p.apply_invol] at this; exact this)
              have hpk_b : p.apply k ≠ b := fun h =>
                h4 (by have := congrArg p.apply h; rw [p.apply_invol] at this; exact this)
              have hpk_x : p.apply k ≠ x := fun h => h1 (p.apply_inj h)
              have hpk_y : p.apply k ≠ y := fun h => h2 (p.apply_inj h)
              rw [ite_eq_right hpk_a, ite_eq_right hpk_b,
                  ite_eq_right hpk_x, ite_eq_right hpk_y, p.apply_invol])
    (fun k => by
      unfold f
      by_cases h1 : k = a
      · subst h1; rw [ite_eq_left rfl]; exact hab.symm
      · rw [ite_eq_right h1]
        by_cases h2 : k = b
        · subst h2; rw [ite_eq_left rfl]; exact hab
        · rw [ite_eq_right h2]
          by_cases h3 : k = x
          · subst h3; rw [ite_eq_left rfl]; exact hxy.symm
          · rw [ite_eq_right h3]
            by_cases h4 : k = y
            · subst h4; rw [ite_eq_left rfl]; exact hxy
            · rw [ite_eq_right h4]; exact p.apply_ne k)

/-- General evaluation formula for `Pairing.splice`. -/
theorem apply_splice {n : Nat} (p : Pairing n) (a b : Fin (2 * n))
    (hab : a ≠ b) (hNe : p.apply a ≠ b) (k : Fin (2 * n)) :
    (p.splice a b hab hNe).apply k =
      if k = a then b
      else if k = b then a
      else if k = p.apply a then p.apply b
      else if k = p.apply b then p.apply a
      else p.apply k := by
  unfold splice; exact apply_ofFn _ _ _ k

/-- Splicing `a` and `b` maps `a` to `b`. -/
theorem splice_a {n : Nat} (p : Pairing n) (a b : Fin (2 * n)) (hab : a ≠ b) (hNe : p.apply a ≠ b) :
    (p.splice a b hab hNe).apply a = b := by
  rw [apply_splice, ite_eq_left rfl]

/-- Splicing `a` and `b` maps `b` to `a`. -/
theorem splice_b {n : Nat} (p : Pairing n) (a b : Fin (2 * n)) (hab : a ≠ b) (hNe : p.apply a ≠ b) :
    (p.splice a b hab hNe).apply b = a := by
  rw [apply_splice, ite_eq_right hab.symm, ite_eq_left rfl]

/-- Splicing `a` and `b` maps `p(a)` to `p(b)`. -/
theorem splice_pa {n : Nat} (p : Pairing n) (a b : Fin (2 * n)) (hab : a ≠ b) (hNe : p.apply a ≠ b) :
    (p.splice a b hab hNe).apply (p.apply a) = p.apply b := by
  rw [apply_splice, ite_eq_right (p.apply_ne a), ite_eq_right hNe, ite_eq_left rfl]

/-- Splicing `a` and `b` maps `p(b)` to `p(a)`. -/
theorem splice_pb {n : Nat} (p : Pairing n) (a b : Fin (2 * n)) (hab : a ≠ b) (hNe : p.apply a ≠ b) :
    (p.splice a b hab hNe).apply (p.apply b) = p.apply a := by
  have h1 : p.apply b ≠ a := fun h => hNe (by have := congrArg p.apply h; rw [p.apply_invol] at this; exact this.symm)
  have h2 : p.apply b ≠ p.apply a := fun h => hab (p.apply_inj h).symm
  rw [apply_splice, ite_eq_right h1, ite_eq_right (p.apply_ne b), ite_eq_right h2, ite_eq_left rfl]

/-- Splicing `a` and `b` fixes all endpoints outside `{a, b, p(a), p(b)}`. -/
theorem splice_other {n : Nat} (p : Pairing n) (a b : Fin (2 * n)) (hab : a ≠ b) (hNe : p.apply a ≠ b)
    {k : Fin (2 * n)} (h1 : k ≠ a) (h2 : k ≠ b) (h3 : k ≠ p.apply a) (h4 : k ≠ p.apply b) :
    (p.splice a b hab hNe).apply k = p.apply k := by
  rw [apply_splice, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- Apply a Temperley–Lieb pair operator on `a ≠ b`: closes a loop if `p a = b`, else splices. -/
@[expose] def pairOp {n : Nat} (a b : Fin (2 * n)) (hab : a ≠ b) (p : Pairing n) :
    Pairing n × Bool :=
  if h : p.apply a = b then (p, true)
  else (p.splice a b hab h, false)

/-- Embed a pairing on `n` strands into `n + 1` strands by adding vertical strand `2n ↔ 2n + 1`. -/
@[expose] def embed {n : Nat} (p : Pairing n) : Pairing (n + 1) :=
  let f (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
    if hk : k.val < 2 * n then
      ⟨(p.apply ⟨k.val, hk⟩).val, by have := (p.apply ⟨k.val, hk⟩).isLt; omega0⟩
    else if k.val = 2 * n then ⟨2 * n + 1, by omega0⟩
    else ⟨2 * n, by omega0⟩
  ofFn f
    (fun k => by
      apply Fin.ext
      unfold f
      by_cases hk : k.val < 2 * n
      · rw [dite_eq_left hk]
        have hLt : (p.apply ⟨k.val, hk⟩).val < 2 * n := (p.apply ⟨k.val, hk⟩).isLt
        rw [dite_eq_left hLt]
        exact p.invol ⟨k.val, hk⟩
      · rw [dite_eq_right hk]
        by_cases h0 : k.val = 2 * n
        · rw [ite_eq_left h0, dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n)),
              ite_eq_right (by omega0 : 2 * n + 1 ≠ 2 * n)]
          exact h0.symm
        · have h1 : k.val = 2 * n + 1 := by have := k.isLt; omega0
          rw [ite_eq_right h0, dite_eq_right (by omega0 : ¬ (2 * n < 2 * n)), ite_eq_left rfl]
          exact h1.symm)
    (fun k hEq => by
      have hv := congrArg Fin.val hEq
      unfold f at hv
      by_cases hk : k.val < 2 * n
      · rw [dite_eq_left hk] at hv; exact p.noFix ⟨k.val, hk⟩ hv
      · rw [dite_eq_right hk] at hv
        by_cases h0 : k.val = 2 * n
        · rw [ite_eq_left h0] at hv; change 2 * n + 1 = k.val at hv; omega0
        · rw [ite_eq_right h0] at hv; change 2 * n = k.val at hv; omega0)

/-- Evaluation formula for `Pairing.embed`. -/
theorem apply_embed {n : Nat} (p : Pairing n) (k : Fin (2 * (n + 1))) :
    p.embed.apply k =
      if hk : k.val < 2 * n then
        ⟨(p.apply ⟨k.val, hk⟩).val, by have := (p.apply ⟨k.val, hk⟩).isLt; omega0⟩
      else if k.val = 2 * n then ⟨2 * n + 1, by omega0⟩
      else ⟨2 * n, by omega0⟩ := by
  unfold embed; exact apply_ofFn _ _ _ k

/-- `embed (idPairing n) = idPairing (n + 1)`. -/
theorem embed_idPairing (n : Nat) : (idPairing n).embed = idPairing (n + 1) := by
  apply ext; intro k
  rw [apply_embed]
  have hIdR : (idPairing (n + 1)).apply k = flipBit k := apply_ofFn _ _ _ k
  rw [hIdR]
  by_cases hk : k.val < 2 * n
  · rw [dite_eq_left hk]
    have hIdL : (idPairing n).apply ⟨k.val, hk⟩ = flipBit ⟨k.val, hk⟩ := apply_ofFn _ _ _ _
    apply Fin.ext
    change ((idPairing n).apply ⟨k.val, hk⟩).val = (flipBit k).val
    rw [hIdL]; unfold flipBit
    by_cases hE : k.val % 2 = 0
    · rw [dite_eq_left hE, dite_eq_left hE]
    · rw [dite_eq_right hE, dite_eq_right hE]
  · rw [dite_eq_right hk]
    apply Fin.ext; unfold flipBit
    by_cases h0 : k.val = 2 * n
    · rw [ite_eq_left h0, dite_eq_left (by omega0 : k.val % 2 = 0)]
      change 2 * n + 1 = k.val + 1; omega0
    · rw [ite_eq_right h0, dite_eq_right (by have := k.isLt; omega0 : ¬ (k.val % 2 = 0))]
      change 2 * n = k.val - 1; have := k.isLt; omega0

/-- Top cap operator `e_i` on adjacent strands `i` and `i + 1` (`0 ≤ i < n - 1`). -/
@[expose] def capOp {n : Nat} (i : Fin (n - 1)) (p : Pairing n) : Pairing n × Bool :=
  pairOp ⟨2 * i.val + 1, by have := i.isLt; omega0⟩
    ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0) p

/-- Bottom cup operator `e_i` on adjacent strands `i` and `i + 1` (`0 ≤ i < n - 1`). -/
@[expose] def cupOp {n : Nat} (i : Fin (n - 1)) (p : Pairing n) : Pairing n × Bool :=
  pairOp ⟨2 * i.val, by have := i.isLt; omega0⟩
    ⟨2 * i.val + 2, by have := i.isLt; omega0⟩
    (fun h => by have hv := congrArg Fin.val h; change 2 * i.val = 2 * i.val + 2 at hv; omega0) p

/-! ### Basis-level Temperley–Lieb relations -/

/-- Idempotence `e_i² = d · e_i` at the basis level. -/
theorem pairOp_idem {n : Nat} (a b : Fin (2 * n)) (hab : a ≠ b) (p : Pairing n) :
    let r1 := pairOp a b hab p
    pairOp a b hab r1.1 = (r1.1, true) := by
  dsimp only
  unfold pairOp
  by_cases h : p.apply a = b
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_left (splice_a p a b hab h)]

/-- Adjacent Temperley–Lieb relation `e_i · e_{i+1} · e_i = e_i` at the basis level. -/
theorem pairOp_braid {n : Nat} (a b c : Fin (2 * n))
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (p : Pairing n) :
    let r1 := pairOp a b hab p
    let r2 := pairOp b c hbc r1.1
    let r3 := pairOp a b hab r2.1
    r3.1 = r1.1 ∧ r2.2 = false ∧ r3.2 = false := by
  dsimp only
  have h1ab : (pairOp a b hab p).1.apply a = b := by
    unfold pairOp
    by_cases h : p.apply a = b
    · rw [dite_eq_left h]; exact h
    · rw [dite_eq_right h]; exact splice_a p a b hab h
  let p1 := (pairOp a b hab p).1
  have h1ba : p1.apply b = a := by rw [← h1ab, p1.apply_invol]
  have hNe2 : p1.apply b ≠ c := by rw [h1ba]; exact hac
  have hR2 : pairOp b c hbc p1 = (p1.splice b c hbc hNe2, false) := by
    unfold pairOp; rw [dite_eq_right hNe2]
  let p2 := p1.splice b c hbc hNe2
  have h2a : p2.apply a = p1.apply c := by
    have h := splice_pa p1 b c hbc hNe2; rw [h1ba] at h; exact h
  have h2b : p2.apply b = c := splice_a p1 b c hbc hNe2
  have h2c : p2.apply c = b := by rw [← h2b, p2.apply_invol]
  have h1c_ne_b : p1.apply c ≠ b := fun h => hac (by rw [← h1ab] at h; exact (p1.apply_inj h).symm)
  have hNe3 : p2.apply a ≠ b := by rw [h2a]; exact h1c_ne_b
  have hR3 : pairOp a b hab p2 = (p2.splice a b hab hNe3, false) := by
    unfold pairOp; rw [dite_eq_right hNe3]
  rw [hR2, hR3]
  refine ⟨ext (fun k => ?_), rfl, rfl⟩
  by_cases k1 : k = a
  · subst k1; rw [splice_a, h1ab]
  · by_cases k2 : k = b
    · subst k2; rw [splice_b, h1ba]
    · by_cases k3 : k = p1.apply c
      · subst k3
        have h := splice_pa p2 a b hab hNe3
        rw [h2a, h2b] at h
        rw [h, p1.apply_invol]
      · by_cases k4 : k = c
        · subst k4
          have h := splice_pb p2 a b hab hNe3
          rw [h2a, h2b] at h; exact h
        · have hk_pa2 : k ≠ p2.apply a := by rw [h2a]; exact k3
          have hk_pb2 : k ≠ p2.apply b := by rw [h2b]; exact k4
          rw [splice_other p2 a b hab hNe3 k1 k2 hk_pa2 hk_pb2]
          have hk_pb1 : k ≠ p1.apply b := by rw [h1ba]; exact k1
          exact splice_other p1 b c hbc hNe2 k2 k4 hk_pb1 k3

/-- Commutativity of two pair operators on disjoint pairs `{a, b} ∩ {c, d} = ∅`. -/
theorem pairOp_comm_disjoint {n : Nat} (a b c d : Fin (2 * n))
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (p : Pairing n) :
    let r1 := pairOp a b hab p
    let r12 := pairOp c d hcd r1.1
    let r2 := pairOp c d hcd p
    let r21 := pairOp a b hab r2.1
    r12.1 = r21.1 ∧
      ((if r1.2 then (1 : Nat) else 0) + (if r12.2 then 1 else 0) =
       (if r2.2 then 1 else 0) + (if r21.2 then 1 else 0)) := by
  dsimp only
  unfold pairOp
  by_cases hAB : p.apply a = b
  · by_cases hCD : p.apply c = d
    · rw [dite_eq_left hAB]; dsimp only
      rw [dite_eq_left hCD]; dsimp only
      rw [dite_eq_left hAB]
      exact ⟨rfl, rfl⟩
    · rw [dite_eq_left hAB]; dsimp only
      rw [dite_eq_right hCD]; dsimp only
      have hAB' : (p.splice c d hcd hCD).apply a = b := by
        rw [splice_other p c d hcd hCD hac had
              (fun h => hbc (by rw [h, p.apply_invol] at hAB; exact hAB.symm))
              (fun h => hbd (by rw [h, p.apply_invol] at hAB; exact hAB.symm)),
            hAB]
      rw [dite_eq_left hAB']
      exact ⟨rfl, rfl⟩
  · by_cases hCD : p.apply c = d
    · rw [dite_eq_right hAB]; dsimp only
      rw [dite_eq_left hCD]; dsimp only
      have hCD' : (p.splice a b hab hAB).apply c = d := by
        rw [splice_other p a b hab hAB hac.symm hbc.symm
              (fun h => had (by rw [h, p.apply_invol] at hCD; exact hCD))
              (fun h => hbd (by rw [h, p.apply_invol] at hCD; exact hCD)),
            hCD]
      rw [dite_eq_left hCD', dite_eq_right hAB]
      exact ⟨rfl, rfl⟩
    · rw [dite_eq_right hAB, dite_eq_right hCD]
      let p1 := p.splice a b hab hAB
      let p2 := p.splice c d hcd hCD
      have h1CD : p1.apply c = d ↔
          (p.apply a = c ∧ p.apply b = d) ∨ (p.apply a = d ∧ p.apply b = c) := by
        constructor
        · intro hEq
          by_cases h1 : c = p.apply a
          · rw [h1, splice_pa] at hEq; exact Or.inl ⟨h1.symm, hEq⟩
          · by_cases h2 : c = p.apply b
            · rw [h2, splice_pb] at hEq; exact Or.inr ⟨hEq, h2.symm⟩
            · rw [splice_other p a b hab hAB hac.symm hbc.symm h1 h2] at hEq
              exact False.elim (hCD hEq)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [← h1, splice_pa, h2]
          · rw [← h2, splice_pb, h1]
      have h2AB : p2.apply a = b ↔
          (p.apply a = c ∧ p.apply b = d) ∨ (p.apply a = d ∧ p.apply b = c) := by
        constructor
        · intro hEq
          by_cases h1 : a = p.apply c
          · rw [h1, splice_pa] at hEq
            exact Or.inl ⟨by rw [h1, p.apply_invol], by rw [← hEq, p.apply_invol]⟩
          · by_cases h2 : a = p.apply d
            · rw [h2, splice_pb] at hEq
              exact Or.inr ⟨by rw [h2, p.apply_invol], by rw [← hEq, p.apply_invol]⟩
            · rw [splice_other p c d hcd hCD hac had h1 h2] at hEq
              exact False.elim (hAB hEq)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hC : a = p.apply c := by rw [← h1, p.apply_invol]
            have hD : p.apply d = b := by rw [← h2, p.apply_invol]
            rw [hC, splice_pa, hD]
          · have hD : a = p.apply d := by rw [← h1, p.apply_invol]
            have hC : p.apply c = b := by rw [← h2, p.apply_invol]
            rw [hD, splice_pb, hC]
      by_cases hCross : (p.apply a = c ∧ p.apply b = d) ∨ (p.apply a = d ∧ p.apply b = c)
      · rw [dite_eq_left (h1CD.mpr hCross), dite_eq_left (h2AB.mpr hCross)]
        refine ⟨ext (fun k => ?_), rfl⟩
        rcases hCross with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · have hC : p.apply c = a := by rw [← hA, p.apply_invol]
          have hD : p.apply d = b := by rw [← hB, p.apply_invol]
          have h2a : p2.apply a = b := by have h := splice_pa p c d hcd hCD; rw [hC, hD] at h; exact h
          have h2b : p2.apply b = a := by have h := splice_pb p c d hcd hCD; rw [hC, hD] at h; exact h
          have h1c : p1.apply c = d := by have h := splice_pa p a b hab hAB; rw [hA, hB] at h; exact h
          have h1d : p1.apply d = c := by have h := splice_pb p a b hab hAB; rw [hA, hB] at h; exact h
          by_cases k1 : k = a
          · subst k1; rw [splice_a, h2a]
          · by_cases k2 : k = b
            · subst k2; rw [splice_b, h2b]
            · by_cases k3 : k = c
              · subst k3; rw [h1c, splice_a]
              · by_cases k4 : k = d
                · subst k4; rw [h1d, splice_b]
                · rw [splice_other p a b hab hAB k1 k2 (by rw [hA]; exact k3) (by rw [hB]; exact k4),
                      splice_other p c d hcd hCD k3 k4 (by rw [hC]; exact k1) (by rw [hD]; exact k2)]
        · have hC : p.apply c = b := by rw [← hB, p.apply_invol]
          have hD : p.apply d = a := by rw [← hA, p.apply_invol]
          have h2a : p2.apply a = b := by have h := splice_pb p c d hcd hCD; rw [hC, hD] at h; exact h
          have h2b : p2.apply b = a := by have h := splice_pa p c d hcd hCD; rw [hC, hD] at h; exact h
          have h1c : p1.apply c = d := by have h := splice_pb p a b hab hAB; rw [hA, hB] at h; exact h
          have h1d : p1.apply d = c := by have h := splice_pa p a b hab hAB; rw [hA, hB] at h; exact h
          by_cases k1 : k = a
          · subst k1; rw [splice_a, h2a]
          · by_cases k2 : k = b
            · subst k2; rw [splice_b, h2b]
            · by_cases k3 : k = c
              · subst k3; rw [h1c, splice_a]
              · by_cases k4 : k = d
                · subst k4; rw [h1d, splice_b]
                · rw [splice_other p a b hab hAB k1 k2 (by rw [hA]; exact k4) (by rw [hB]; exact k3),
                      splice_other p c d hcd hCD k3 k4 (by rw [hC]; exact k2) (by rw [hD]; exact k1)]
      · have h1 : p1.apply c ≠ d := fun h => hCross (h1CD.mp h)
        have h2 : p2.apply a ≠ b := fun h => hCross (h2AB.mp h)
        rw [dite_eq_right h1, dite_eq_right h2]
        let q1 := p1.splice c d hcd h1
        let q2 := p2.splice a b hab h2
        have h1a : p1.apply a = b := splice_a p a b hab hAB
        have h1b : p1.apply b = a := splice_b p a b hab hAB
        have h2c : p2.apply c = d := splice_a p c d hcd hCD
        have h2d : p2.apply d = c := splice_b p c d hcd hCD
        have hq1_a : q1.apply a = b := by
          rw [splice_other p1 c d hcd h1 hac had
                (fun h => hbc (by rw [h, p1.apply_invol] at h1a; exact h1a.symm))
                (fun h => hbd (by rw [h, p1.apply_invol] at h1a; exact h1a.symm)), h1a]
        have hq1_b : q1.apply b = a := by rw [← hq1_a, q1.apply_invol]
        have hq2_c : q2.apply c = d := by
          rw [splice_other p2 a b hab h2 hac.symm hbc.symm
                (fun h => had (by rw [h, p2.apply_invol] at h2c; exact h2c))
                (fun h => hbd (by rw [h, p2.apply_invol] at h2c; exact h2c)), h2c]
        have hq2_d : q2.apply d = c := by rw [← hq2_c, q2.apply_invol]
        -- Helper: for any endpoint `k ∉ {a, b, c, d}`, evaluate `q1.apply k = q2.apply k` cleanly:
        refine ⟨ext (fun k => ?_), rfl⟩
        by_cases ka : k = a
        · subst ka; rw [hq1_a, splice_a]
        · by_cases kb : k = b
          · subst kb; rw [hq1_b, splice_b]
          · by_cases kc : k = c
            · subst kc; rw [splice_a, hq2_c]
            · by_cases kd : k = d
              · subst kd; rw [splice_b, hq2_d]
              · -- Now `k ∉ {a, b, c, d}`! Split on which of `p a, p b, p c, p d` equals `k`:
                by_cases hka : k = p.apply a
                · subst hka
                  by_cases hbc' : p.apply b = c
                  · have hpc : p.apply c = b := by rw [← hbc', p.apply_invol]
                    have hpd_ne : p.apply d ≠ a ∧ p.apply d ≠ b ∧ p.apply d ≠ c ∧ p.apply d ≠ d :=
                      ⟨fun h => hCross (Or.inr ⟨by rw [← h, p.apply_invol], hbc'⟩),
                       fun h => hcd (by rw [← hpc] at h; exact (p.apply_inj h).symm),
                       fun h => hCD (by rw [← h, p.apply_invol]), p.apply_ne d⟩
                    have hp1c : p1.apply c = p.apply a := by rw [← hbc', splice_pb]
                    have hp1d : p1.apply d = p.apply d :=
                      splice_other p a b hab hAB had.symm hbd.symm
                        (fun h => hpd_ne.1 (by rw [h, p.apply_invol]))
                        (fun h => hcd (by rw [hbc'] at h; exact h.symm))
                    have hp2a : p2.apply a = p.apply a :=
                      splice_other p c d hcd hCD hac had
                        (fun h => hab (by rw [hpc] at h; exact h)) hpd_ne.1.symm
                    have hp2b : p2.apply b = p.apply d := by rw [← hpc, splice_pa]
                    have hL := splice_pa p1 c d hcd h1; rw [hp1c, hp1d] at hL
                    have hR := splice_pa p2 a b hab h2; rw [hp2a, hp2b] at hR
                    exact hL.trans hR.symm
                  · by_cases hbd' : p.apply b = d
                    · have hpd : p.apply d = b := by rw [← hbd', p.apply_invol]
                      have hpc_ne : p.apply c ≠ a ∧ p.apply c ≠ b ∧ p.apply c ≠ c ∧ p.apply c ≠ d :=
                        ⟨fun h => hCross (Or.inl ⟨by rw [← h, p.apply_invol], hbd'⟩),
                         fun h => hcd (by rw [← hpd] at h; exact p.apply_inj h),
                         p.apply_ne c, hCD⟩
                      have hp1d : p1.apply d = p.apply a := by rw [← hbd', splice_pb]
                      have hp1c : p1.apply c = p.apply c :=
                        splice_other p a b hab hAB hac.symm hbc.symm
                          (fun h => hpc_ne.1 (by rw [h, p.apply_invol]))
                          (fun h => hcd (by rw [hbd'] at h; exact h))
                      have hp2a : p2.apply a = p.apply a :=
                        splice_other p c d hcd hCD hac had hpc_ne.1.symm
                          (fun h => hab (by rw [hpd] at h; exact h))
                      have hp2b : p2.apply b = p.apply c := by rw [← hpd, splice_pb]
                      have hL := splice_pb p1 c d hcd h1; rw [hp1d, hp1c] at hL
                      have hR := splice_pa p2 a b hab h2; rw [hp2a, hp2b] at hR
                      exact hL.trans hR.symm
                    · have hp1pa : p1.apply (p.apply a) = p.apply b := splice_pa p a b hab hAB
                      have hp1c_ne : p.apply a ≠ p1.apply c := fun h => hbc' (by
                        have := congrArg p1.apply h; rw [hp1pa, p1.apply_invol] at this; exact this)
                      have hp1d_ne : p.apply a ≠ p1.apply d := fun h => hbd' (by
                        have := congrArg p1.apply h; rw [hp1pa, p1.apply_invol] at this; exact this)
                      have hp2a : p2.apply a = p.apply a :=
                        splice_other p c d hcd hCD hac had
                          (fun h => kc (by rw [h, p.apply_invol]))
                          (fun h => kd (by rw [h, p.apply_invol]))
                      have hp2b : p2.apply b = p.apply b :=
                        splice_other p c d hcd hCD hbc hbd
                          (fun h => hbc' (by rw [h, p.apply_invol]))
                          (fun h => hbd' (by rw [h, p.apply_invol]))
                      have hL := splice_other p1 c d hcd h1 kc kd hp1c_ne hp1d_ne; rw [hp1pa] at hL
                      have hR := splice_pa p2 a b hab h2; rw [hp2a, hp2b] at hR
                      exact hL.trans hR.symm
                · by_cases hkb : k = p.apply b
                  · subst hkb
                    by_cases hac' : p.apply a = c
                    · have hpc : p.apply c = a := by rw [← hac', p.apply_invol]
                      have hpd_ne : p.apply d ≠ a ∧ p.apply d ≠ b :=
                        ⟨fun h => hcd (by rw [← hpc] at h; exact (p.apply_inj h).symm),
                         fun h => hCross (Or.inl ⟨hac', by rw [← h, p.apply_invol]⟩)⟩
                      have hp1c : p1.apply c = p.apply b := by rw [← hac', splice_pa]
                      have hp1d : p1.apply d = p.apply d :=
                        splice_other p a b hab hAB had.symm hbd.symm
                          (fun h => hcd (by rw [hac'] at h; exact h.symm))
                          (fun h => hpd_ne.2 (by rw [h, p.apply_invol]))
                      have hp2b : p2.apply b = p.apply b :=
                        splice_other p c d hcd hCD hbc hbd
                          (fun h => hab (by rw [hpc] at h; exact h.symm)) hpd_ne.2.symm
                      have hp2a : p2.apply a = p.apply d := by rw [← hpc, splice_pa]
                      have hL := splice_pa p1 c d hcd h1; rw [hp1c, hp1d] at hL
                      have hR := splice_pb p2 a b hab h2; rw [hp2b, hp2a] at hR
                      exact hL.trans hR.symm
                    · by_cases had' : p.apply a = d
                      · have hpd : p.apply d = a := by rw [← had', p.apply_invol]
                        have hpc_ne : p.apply c ≠ a ∧ p.apply c ≠ b :=
                          ⟨fun h => hcd (by rw [← hpd] at h; exact p.apply_inj h),
                           fun h => hCross (Or.inr ⟨had', by rw [← h, p.apply_invol]⟩)⟩
                        have hp1d : p1.apply d = p.apply b := by rw [← had', splice_pa]
                        have hp1c : p1.apply c = p.apply c :=
                          splice_other p a b hab hAB hac.symm hbc.symm
                            (fun h => hcd (by rw [had'] at h; exact h))
                            (fun h => hpc_ne.2 (by rw [h, p.apply_invol]))
                        have hp2b : p2.apply b = p.apply b :=
                          splice_other p c d hcd hCD hbc hbd hpc_ne.2.symm
                            (fun h => hab (by rw [hpd] at h; exact h.symm))
                        have hp2a : p2.apply a = p.apply c := by rw [← hpd, splice_pb]
                        have hL := splice_pb p1 c d hcd h1; rw [hp1d, hp1c] at hL
                        have hR := splice_pb p2 a b hab h2; rw [hp2b, hp2a] at hR
                        exact hL.trans hR.symm
                      · have hp1pb : p1.apply (p.apply b) = p.apply a := splice_pb p a b hab hAB
                        have hp1c_ne : p.apply b ≠ p1.apply c := fun h => hac' (by
                          have := congrArg p1.apply h; rw [hp1pb, p1.apply_invol] at this; exact this)
                        have hp1d_ne : p.apply b ≠ p1.apply d := fun h => had' (by
                          have := congrArg p1.apply h; rw [hp1pb, p1.apply_invol] at this; exact this)
                        have hp2b : p2.apply b = p.apply b :=
                          splice_other p c d hcd hCD hbc hbd
                            (fun h => kc (by rw [h, p.apply_invol]))
                            (fun h => kd (by rw [h, p.apply_invol]))
                        have hp2a : p2.apply a = p.apply a :=
                          splice_other p c d hcd hCD hac had
                            (fun h => hac' (by rw [h, p.apply_invol]))
                            (fun h => had' (by rw [h, p.apply_invol]))
                        have hL := splice_other p1 c d hcd h1 kc kd hp1c_ne hp1d_ne; rw [hp1pb] at hL
                        have hR := splice_pb p2 a b hab h2; rw [hp2b, hp2a] at hR
                        exact hL.trans hR.symm
                  · by_cases hkc : k = p.apply c
                    · subst hkc
                      -- `p c ∉ {a, b, c, d, p a, p b}` so `p a, p b ≠ c`!
                      have hpa_ne_c : p.apply a ≠ c := fun h => ka (by rw [← h, p.apply_invol])
                      have hpb_ne_c : p.apply b ≠ c := fun h => kb (by rw [← h, p.apply_invol])
                      have hp1c : p1.apply c = p.apply c :=
                        splice_other p a b hab hAB hac.symm hbc.symm hpa_ne_c.symm hpb_ne_c.symm
                      by_cases hda : p.apply d = a
                      · have hpa_d : p.apply a = d := by rw [← hda, p.apply_invol]
                        have hpb_ne_d : p.apply b ≠ d := fun h => hab (p.apply_inj (hpa_d.trans h.symm))
                        have hp1d : p1.apply d = p.apply b := by rw [← hpa_d, splice_pa]
                        have hp2a : p2.apply a = p.apply c := by rw [← hda, splice_pb]
                        have hp2b : p2.apply b = p.apply b :=
                          splice_other p c d hcd hCD hbc hbd
                            (fun h => hpb_ne_c (by rw [h, p.apply_invol]))
                            (fun h => hpb_ne_d (by rw [h, p.apply_invol]))
                        have hL := splice_pa p1 c d hcd h1; rw [hp1c, hp1d] at hL
                        have hR := splice_pa p2 a b hab h2; rw [hp2a, hp2b] at hR
                        exact hL.trans hR.symm
                      · by_cases hdb : p.apply d = b
                        · have hpb_d : p.apply b = d := by rw [← hdb, p.apply_invol]
                          have hpa_ne_d : p.apply a ≠ d := fun h => hab (p.apply_inj (h.trans hpb_d.symm))
                          have hp1d : p1.apply d = p.apply a := by rw [← hpb_d, splice_pb]
                          have hp2b : p2.apply b = p.apply c := by rw [← hdb, splice_pb]
                          have hp2a : p2.apply a = p.apply a :=
                            splice_other p c d hcd hCD hac had
                              (fun h => hpa_ne_c (by rw [h, p.apply_invol]))
                              (fun h => hpa_ne_d (by rw [h, p.apply_invol]))
                          have hL := splice_pa p1 c d hcd h1; rw [hp1c, hp1d] at hL
                          have hR := splice_pb p2 a b hab h2; rw [hp2b, hp2a] at hR
                          exact hL.trans hR.symm
                        · have hp1d : p1.apply d = p.apply d :=
                            splice_other p a b hab hAB had.symm hbd.symm
                              (fun h => hda (by rw [h, p.apply_invol]))
                              (fun h => hdb (by rw [h, p.apply_invol]))
                          have hp2pc : p2.apply (p.apply c) = p.apply d := splice_pa p c d hcd hCD
                          have hp2a_ne : p.apply c ≠ p2.apply a := fun h => hda (by
                            have := congrArg p2.apply h; rw [hp2pc, p2.apply_invol] at this; exact this)
                          have hp2b_ne : p.apply c ≠ p2.apply b := fun h => hdb (by
                            have := congrArg p2.apply h; rw [hp2pc, p2.apply_invol] at this; exact this)
                          have hL := splice_pa p1 c d hcd h1; rw [hp1c, hp1d] at hL
                          have hR := splice_other p2 a b hab h2 ka kb hp2a_ne hp2b_ne; rw [hp2pc] at hR
                          exact hL.trans hR.symm
                    · by_cases hkd : k = p.apply d
                      · subst hkd
                        have hpa_ne_d : p.apply a ≠ d := fun h => ka (by rw [← h, p.apply_invol])
                        have hpb_ne_d : p.apply b ≠ d := fun h => kb (by rw [← h, p.apply_invol])
                        have hp1d : p1.apply d = p.apply d :=
                          splice_other p a b hab hAB had.symm hbd.symm hpa_ne_d.symm hpb_ne_d.symm
                        by_cases hca : p.apply c = a
                        · have hpa_c : p.apply a = c := by rw [← hca, p.apply_invol]
                          have hpb_ne_c : p.apply b ≠ c := fun h => hab (p.apply_inj (hpa_c.trans h.symm))
                          have hp1c : p1.apply c = p.apply b := by rw [← hpa_c, splice_pa]
                          have hp2a : p2.apply a = p.apply d := by rw [← hca, splice_pa]
                          have hp2b : p2.apply b = p.apply b :=
                            splice_other p c d hcd hCD hbc hbd
                              (fun h => hpb_ne_c (by rw [h, p.apply_invol]))
                              (fun h => hpb_ne_d (by rw [h, p.apply_invol]))
                          have hL := splice_pb p1 c d hcd h1; rw [hp1d, hp1c] at hL
                          have hR := splice_pa p2 a b hab h2; rw [hp2a, hp2b] at hR
                          exact hL.trans hR.symm
                        · by_cases hcb : p.apply c = b
                          · have hpb_c : p.apply b = c := by rw [← hcb, p.apply_invol]
                            have hpa_ne_c : p.apply a ≠ c := fun h => hab (p.apply_inj (h.trans hpb_c.symm))
                            have hp1c : p1.apply c = p.apply a := by rw [← hpb_c, splice_pb]
                            have hp2b : p2.apply b = p.apply d := by rw [← hcb, splice_pa]
                            have hp2a : p2.apply a = p.apply a :=
                              splice_other p c d hcd hCD hac had
                                (fun h => hpa_ne_c (by rw [h, p.apply_invol]))
                                (fun h => hpa_ne_d (by rw [h, p.apply_invol]))
                            have hL := splice_pb p1 c d hcd h1; rw [hp1d, hp1c] at hL
                            have hR := splice_pb p2 a b hab h2; rw [hp2b, hp2a] at hR
                            exact hL.trans hR.symm
                          · have hp1c : p1.apply c = p.apply c :=
                              splice_other p a b hab hAB hac.symm hbc.symm
                                (fun h => hca (by rw [h, p.apply_invol]))
                                (fun h => hcb (by rw [h, p.apply_invol]))
                            have hp2pd : p2.apply (p.apply d) = p.apply c := splice_pb p c d hcd hCD
                            have hp2a_ne : p.apply d ≠ p2.apply a := fun h => hca (by
                              have := congrArg p2.apply h; rw [hp2pd, p2.apply_invol] at this; exact this)
                            have hp2b_ne : p.apply d ≠ p2.apply b := fun h => hcb (by
                              have := congrArg p2.apply h; rw [hp2pd, p2.apply_invol] at this; exact this)
                            have hL := splice_pb p1 c d hcd h1; rw [hp1d, hp1c] at hL
                            have hR := splice_other p2 a b hab h2 ka kb hp2a_ne hp2b_ne; rw [hp2pd] at hR
                            exact hL.trans hR.symm
                      · -- `k` is completely disjoint from `{a, b, c, d, p a, p b, p c, p d}`!
                        have hp1k : p1.apply k = p.apply k :=
                          splice_other p a b hab hAB ka kb hka hkb
                        have hp2k : p2.apply k = p.apply k :=
                          splice_other p c d hcd hCD kc kd hkc hkd
                        have hne1c : k ≠ p1.apply c := fun h => by
                          have := congrArg p1.apply h; rw [hp1k, p1.apply_invol] at this
                          exact hkc (by rw [← this, p.apply_invol])
                        have hne1d : k ≠ p1.apply d := fun h => by
                          have := congrArg p1.apply h; rw [hp1k, p1.apply_invol] at this
                          exact hkd (by rw [← this, p.apply_invol])
                        have hne2a : k ≠ p2.apply a := fun h => by
                          have := congrArg p2.apply h; rw [hp2k, p2.apply_invol] at this
                          exact hka (by rw [← this, p.apply_invol])
                        have hne2b : k ≠ p2.apply b := fun h => by
                          have := congrArg p2.apply h; rw [hp2k, p2.apply_invol] at this
                          exact hkb (by rw [← this, p.apply_invol])
                        rw [splice_other p1 c d hcd h1 kc kd hne1c hne1d, hp1k,
                            splice_other p2 a b hab h2 ka kb hne2a hne2b, hp2k]

/-- `capOp i` and `cupOp i` produce the exact same diagram and loop flag (`false`) on `idPairing n`. -/
theorem capOp_idPairing_eq_cupOp {n : Nat} (i : Fin (n - 1)) :
    capOp i (idPairing n) = cupOp i (idPairing n) := by
  unfold capOp cupOp pairOp
  let a1 : Fin (2 * n) := ⟨2 * i.val + 1, by have := i.isLt; omega0⟩
  let b1 : Fin (2 * n) := ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
  let a0 : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega0⟩
  let b0 : Fin (2 * n) := ⟨2 * i.val + 2, by have := i.isLt; omega0⟩
  have hId_a1 : (idPairing n).apply a1 = a0 := by
    unfold idPairing; rw [apply_ofFn]; apply Fin.ext; unfold flipBit
    rw [dite_eq_right (by change ¬ ((2 * i.val + 1) % 2 = 0); omega0)]
    change 2 * i.val + 1 - 1 = 2 * i.val; omega0
  have hId_b1 : (idPairing n).apply b1 = b0 := by
    unfold idPairing; rw [apply_ofFn]; apply Fin.ext; unfold flipBit
    rw [dite_eq_right (by change ¬ ((2 * i.val + 3) % 2 = 0); omega0)]
    change 2 * i.val + 3 - 1 = 2 * i.val + 2; omega0
  have hId_a0 : (idPairing n).apply a0 = a1 := by rw [← hId_a1, (idPairing n).apply_invol]
  have hId_b0 : (idPairing n).apply b0 = b1 := by rw [← hId_b1, (idPairing n).apply_invol]
  have hNe1 : (idPairing n).apply a1 ≠ b1 := by
    rw [hId_a1]; intro h; have hv := congrArg Fin.val h; change 2 * i.val = 2 * i.val + 3 at hv; omega0
  have hNe0 : (idPairing n).apply a0 ≠ b0 := by
    rw [hId_a0]; intro h; have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 2 at hv; omega0
  have hab1 : a1 ≠ b1 := fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0
  have hab0 : a0 ≠ b0 := fun h => by have hv := congrArg Fin.val h; change 2 * i.val = 2 * i.val + 2 at hv; omega0
  rw [dite_eq_right hNe1, dite_eq_right hNe0]
  congr 1
  apply ext; intro k
  by_cases k1 : k = a1
  · subst k1
    have hR := splice_pa (idPairing n) a0 b0 hab0 hNe0; rw [hId_a0, hId_b0] at hR
    rw [splice_a, hR]
  · by_cases k2 : k = b1
    · subst k2
      have hR := splice_pb (idPairing n) a0 b0 hab0 hNe0; rw [hId_a0, hId_b0] at hR
      rw [splice_b, hR]
    · by_cases k3 : k = a0
      · subst k3
        have hL := splice_pa (idPairing n) a1 b1 hab1 hNe1; rw [hId_a1, hId_b1] at hL
        rw [hL, splice_a]
      · by_cases k4 : k = b0
        · subst k4
          have hL := splice_pb (idPairing n) a1 b1 hab1 hNe1; rw [hId_a1, hId_b1] at hL
          rw [hL, splice_b]
        · rw [splice_other _ a1 b1 hab1 hNe1 k1 k2 (by rw [hId_a1]; exact k3) (by rw [hId_b1]; exact k4),
              splice_other _ a0 b0 hab0 hNe0 k3 k4 (by rw [hId_a0]; exact k1) (by rw [hId_b0]; exact k2)]

/-- `capOp` on a lifted index `i < n - 1` commutes with `Pairing.embed`. -/
theorem capOp_embed {n : Nat} (i : Fin (n - 1)) (p : Pairing n) :
    let i' : Fin (n + 1 - 1) := ⟨i.val, by have := i.isLt; omega0⟩
    let r := capOp i p
    capOp i' p.embed = (r.1.embed, r.2) := by
  dsimp only
  unfold capOp pairOp
  let a : Fin (2 * n) := ⟨2 * i.val + 1, by have := i.isLt; omega0⟩
  let b : Fin (2 * n) := ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
  let a' : Fin (2 * (n + 1)) := ⟨2 * i.val + 1, by have := i.isLt; omega0⟩
  let b' : Fin (2 * (n + 1)) := ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
  have hEa : p.embed.apply a' = ⟨(p.apply a).val, by have := (p.apply a).isLt; omega0⟩ := by
    rw [apply_embed, dite_eq_left (by change 2 * i.val + 1 < 2 * n; have := i.isLt; omega0)]
  have hEb : p.embed.apply b' = ⟨(p.apply b).val, by have := (p.apply b).isLt; omega0⟩ := by
    rw [apply_embed, dite_eq_left (by change 2 * i.val + 3 < 2 * n; have := i.isLt; omega0)]
  by_cases h : p.apply a = b
  · have h' : p.embed.apply a' = b' := Fin.ext (by
      have hv := congrArg Fin.val h
      change (p.embed.apply a').val = b'.val
      rw [hEa]; exact hv)
    rw [dite_eq_left h', dite_eq_left h]
  · have h' : p.embed.apply a' ≠ b' := fun hEq => h (Fin.ext (by
      have hv := congrArg Fin.val hEq; rw [hEa] at hv; exact hv))
    rw [dite_eq_right h', dite_eq_right h]
    congr 1
    apply ext; intro k
    have hab : a ≠ b := fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0
    have hab' : a' ≠ b' := fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0
    change (p.embed.splice a' b' hab' h').apply k = (p.splice a b hab h).embed.apply k
    rw [apply_splice, hEa, hEb, apply_embed]
    by_cases hk : k.val < 2 * n
    · rw [dite_eq_left hk]
      let k0 : Fin (2 * n) := ⟨k.val, hk⟩
      have hSub : ∀ (u : Fin (2 * n)) (u' : Fin (2 * (n + 1))), u'.val = u.val → (k = u' ↔ k0 = u) :=
        fun u u' hu => ⟨fun hEq => Fin.ext (by rw [← hu]; exact congrArg Fin.val hEq),
                        fun hEq => Fin.ext (by rw [hu]; exact congrArg Fin.val hEq)⟩
      apply Fin.ext
      rw [apply_embed, dite_eq_left hk]
      have hRVal : ((p.splice a b hab h).apply k0).val =
          (if k0 = a then b else if k0 = b then a
           else if k0 = p.apply a then p.apply b else if k0 = p.apply b then p.apply a
           else p.apply k0).val := congrArg Fin.val (apply_splice p a b hab h k0)
      change _ = ((p.splice a b hab h).apply k0).val
      rw [hRVal]
      by_cases k1 : k0 = a
      · rw [ite_eq_left ((hSub a a' rfl).mpr k1), ite_eq_left k1]
      · rw [ite_eq_right (fun hEq => k1 ((hSub a a' rfl).mp hEq)), ite_eq_right k1]
        by_cases k2 : k0 = b
        · rw [ite_eq_left ((hSub b b' rfl).mpr k2), ite_eq_left k2]
        · rw [ite_eq_right (fun hEq => k2 ((hSub b b' rfl).mp hEq)), ite_eq_right k2]
          by_cases k3 : k0 = p.apply a
          · rw [ite_eq_left ((hSub (p.apply a) _ rfl).mpr k3), ite_eq_left k3]
          · rw [ite_eq_right (fun hEq => k3 ((hSub (p.apply a) _ rfl).mp hEq)), ite_eq_right k3]
            by_cases k4 : k0 = p.apply b
            · rw [ite_eq_left ((hSub (p.apply b) _ rfl).mpr k4), ite_eq_left k4]
            · rw [ite_eq_right (fun hEq => k4 ((hSub (p.apply b) _ rfl).mp hEq)), ite_eq_right k4]
    · rw [dite_eq_right hk]
      have hneA : k ≠ a' := fun hEq => hk (by rw [hEq]; exact a.isLt)
      have hneB : k ≠ b' := fun hEq => hk (by rw [hEq]; exact b.isLt)
      have hnePA : k ≠ ⟨(p.apply a).val, by have := (p.apply a).isLt; omega0⟩ :=
        fun hEq => hk (by rw [hEq]; exact (p.apply a).isLt)
      have hnePB : k ≠ ⟨(p.apply b).val, by have := (p.apply b).isLt; omega0⟩ :=
        fun hEq => hk (by rw [hEq]; exact (p.apply b).isLt)
      rw [ite_eq_right hneA, ite_eq_right hneB, ite_eq_right hnePA, ite_eq_right hnePB,
          apply_embed, dite_eq_right hk]

/-! ### Closure loop counts and Markov trace laws on basis pairings -/

/-- Closure loop count of a pairing `p` on `n` strands: `orbitCount (close ∘ p) / 2`. -/
@[expose] def loopCount {n : Nat} (p : Pairing n) : Nat :=
  orbitCount (Bijection.comp (closeBij n) p.toBijection) / 2

/-- Trace polynomial of a single basis pairing `p`: `d^{loopCount p - 1}`. -/
@[expose] def tracePoly {n : Nat} (p : Pairing n) : LaurentInt :=
  pow kauffmanD (p.loopCount - 1)

/-- The composition `close ∘ p` always has an even number of orbits. -/
theorem two_mul_loopCount {n : Nat} (p : Pairing n) :
    2 * p.loopCount = orbitCount (Bijection.comp (closeBij n) p.toBijection) := by
  have hEven := involutions_orbitCount_even (closeBij n) p.toBijection
    (fun x => flipBit_invol x) (fun x => p.apply_invol x)
    (fun x => flipBit_ne x) (fun x => p.apply_ne x)
  unfold loopCount
  omega0

/-- Every pairing on `n ≥ 1` strands closes to at least `1` loop. -/
theorem loopCount_pos {n : Nat} (hPos : 0 < n) (p : Pairing n) : 0 < p.loopCount := by
  have h2 := two_mul_loopCount p
  have hOrb : 0 < orbitCount (Bijection.comp (closeBij n) p.toBijection) := by
    have hL := (canonicalOrbitLabeling (Bijection.comp (closeBij n) p.toBijection)).label ⟨0, by omega0⟩
    have := hL.isLt
    omega0
  omega0

/-- Involution replacing `a ↔ flipBit a, b ↔ flipBit b` by `a ↔ b, flipBit a ↔ flipBit b`. -/
private def swapCloseBij {n : Nat} (a b : Fin (2 * n)) (hab : a ≠ b) (hFlip : flipBit a ≠ b) :
    Bijection (2 * n) (2 * n) :=
  let fa := flipBit a
  let fb := flipBit b
  have hfab : fa ≠ fb := fun h => hab (by
    have := congrArg flipBit h; rw [flipBit_invol, flipBit_invol] at this; exact this)
  have hfb_ne_a : fb ≠ a := fun h => hFlip (by
    have := congrArg flipBit h; rw [flipBit_invol] at this; exact this.symm)
  let f (k : Fin (2 * n)) : Fin (2 * n) :=
    if k = a then b
    else if k = b then a
    else if k = fa then fb
    else if k = fb then fa
    else flipBit k
  have hInv : ∀ k, f (f k) = k := fun k => by
    unfold f
    by_cases k1 : k = a
    · subst k1; rw [ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl]
    · rw [ite_eq_right k1]
      by_cases k2 : k = b
      · subst k2; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right k2]
        by_cases k3 : k = fa
        · subst k3
          rw [ite_eq_left rfl, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b),
              ite_eq_right hfab.symm, ite_eq_left rfl]
        · rw [ite_eq_right k3]
          by_cases k4 : k = fb
          · subst k4
            rw [ite_eq_left rfl, ite_eq_right (flipBit_ne a), ite_eq_right hFlip, ite_eq_left rfl]
          · rw [ite_eq_right k4]
            have h1 : flipBit k ≠ a := fun h => k3 (by
              have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
            have h2 : flipBit k ≠ b := fun h => k4 (by
              have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
            have h3 : flipBit k ≠ fa := fun h => k1 (by
              have := congrArg flipBit h; rw [flipBit_invol, flipBit_invol] at this; exact this)
            have h4 : flipBit k ≠ fb := fun h => k2 (by
              have := congrArg flipBit h; rw [flipBit_invol, flipBit_invol] at this; exact this)
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, flipBit_invol]
  { forward := f, backward := f, backward_forward := hInv, forward_backward := hInv }

/-- If `f.forward x = y`, then `x` is reachable forward from `y` along the finite orbit of `f`. -/
private theorem iterateForward_symm_one {N : Nat} (f : Bijection N N) {x y : Fin N}
    (h : f.forward x = y) : ∃ s, iterateForward f s y = x := by
  let orb := Orbit.ofPermutation f x
  have hkPos : 0 < orb.length := orb.positive
  have hkRet : iterateForward f orb.length x = x := orb.returned
  refine ⟨orb.length - 1, ?_⟩
  have hAdd : iterateForward f (orb.length - 1) (f.forward x) = iterateForward f orb.length x := by
    have h1 : iterateForward f (orb.length - 1) (iterateForward f 1 x) =
        iterateForward f (1 + (orb.length - 1)) x :=
      (iterateForward_add f 1 (orb.length - 1) x).symm
    have hk : 1 + (orb.length - 1) = orb.length := by omega0
    change iterateForward f (orb.length - 1) (iterateForward f 1 x) = _
    rw [h1, hk]
  rw [← h, hAdd, hkRet]

/-- Build an `OrbitBridge` with zero closed internal orbits on the left side. -/
@[expose] def mkBridge0 {N₁ N₂ K₂ : Nat} {f₁ : Bijection N₁ N₁} {f₂ : Bijection N₂ N₂}
    (toTwo : Fin N₁ → Fin N₂)
    (toOne : Fin N₂ → Sum (Fin N₁) (Fin K₂))
    (rep₂ : Fin K₂ → Fin N₂)
    (toOne_rep₂ : ∀ k, toOne (rep₂ k) = Sum.inr k)
    (step₁ : ∀ x, ∃ s, iterateForward f₂ s (toTwo x) = toTwo (f₁.forward x))
    (step₂ : ∀ y, match toOne y with
      | Sum.inl x => ∃ x', toOne (f₂.forward y) = Sum.inl x' ∧ ∃ s, iterateForward f₁ s x = x'
      | Sum.inr k => toOne (f₂.forward y) = Sum.inr k)
    (round₁ : ∀ x, ∃ x', toOne (toTwo x) = Sum.inl x' ∧ ∃ s, iterateForward f₁ s x = x')
    (round₂ : ∀ y, match toOne y with
      | Sum.inl x => ∃ s, iterateForward f₂ s y = toTwo x
      | Sum.inr k => ∃ s, iterateForward f₂ s y = rep₂ k) :
    OrbitBridge f₁ f₂ 0 K₂ where
  toTwo := fun x => Sum.inl (toTwo x)
  toOne := toOne
  rep₁ := fun r => False.elim (Nat.not_lt_zero r.val r.isLt)
  rep₂ := rep₂
  toTwo_rep₁ := fun r => False.elim (Nat.not_lt_zero r.val r.isLt)
  toOne_rep₂ := toOne_rep₂
  step₁ := fun x => ⟨toTwo (f₁.forward x), rfl, step₁ x⟩
  step₂ := step₂
  round₁ := round₁
  round₂ := fun y => by
    cases h : toOne y with
    | inl x =>
        have h2 := round₂ y; rw [h] at h2
        exact ⟨toTwo x, rfl, h2⟩
    | inr k =>
        have h2 := round₂ y; rw [h] at h2; exact h2

/-- Key orbit-transfer lemma: applying `pairOp a b` to `p` and closing via `flipBit` (plus `+2`
orbits if a loop closed) has the exact same orbit count as closing `p` via `swapCloseBij a b`. -/
private theorem orbitCount_pairOp_eq_swapClose {n : Nat} (p : Pairing n)
    (a b : Fin (2 * n)) (hab : a ≠ b) (hFlip : flipBit a ≠ b) :
    let r := pairOp a b hab p
    orbitCount (Bijection.comp (closeBij n) r.1.toBijection) + (if r.2 then 2 else 0) =
      orbitCount (Bijection.comp (swapCloseBij a b hab hFlip) p.toBijection) := by
  dsimp only
  let fa := flipBit a
  let fb := flipBit b
  have hfab : fa ≠ fb := fun h => hab (by
    have := congrArg flipBit h; rw [flipBit_invol, flipBit_invol] at this; exact this)
  have hfb_ne_a : fb ≠ a := fun h => hFlip (by
    have := congrArg flipBit h; rw [flipBit_invol] at this; exact this.symm)
  let sw := swapCloseBij a b hab hFlip
  have hSw_a : sw.forward a = b := by change (if a = a then b else _) = b; rw [ite_eq_left rfl]
  have hSw_b : sw.forward b = a := by
    change (if b = a then b else if b = b then a else _) = a
    rw [ite_eq_right hab.symm, ite_eq_left rfl]
  have hSw_fa : sw.forward fa = fb := by
    change (if fa = a then b else if fa = b then a else if fa = fa then fb else _) = fb
    rw [ite_eq_right (flipBit_ne a), ite_eq_right hFlip, ite_eq_left rfl]
  have hSw_fb : sw.forward fb = fa := by
    change (if fb = a then b else if fb = b then a else if fb = fa then fb else if fb = fb then fa else _) = fa
    rw [ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b), ite_eq_right hfab.symm, ite_eq_left rfl]
  have hSw_other : ∀ k, k ≠ a → k ≠ b → k ≠ fa → k ≠ fb → sw.forward k = flipBit k := by
    intro k k1 k2 k3 k4
    change (if k = a then b else if k = b then a else if k = fa then fb else if k = fb then fa else flipBit k) = _
    rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, ite_eq_right k4]
  unfold pairOp
  by_cases hAB : p.apply a = b
  · rw [dite_eq_left hAB]
    have hBA : p.apply b = a := by rw [← hAB, p.apply_invol]
    let g1 := Bijection.comp (closeBij n) p.toBijection
    let g2 := Bijection.comp sw p.toBijection
    have hg2_a : g2.forward a = a := by change sw.forward (p.apply a) = a; rw [hAB, hSw_b]
    have hg2_b : g2.forward b = b := by change sw.forward (p.apply b) = b; rw [hBA, hSw_a]
    have hg1_a : g1.forward a = fb := by change flipBit (p.apply a) = fb; rw [hAB]
    have hg1_b : g1.forward b = fa := by change flipBit (p.apply b) = fa; rw [hBA]
    let bridge : OrbitBridge g1 g2 0 2 :=
      mkBridge0
        (fun x => if x = a then fb else if x = b then fa else x)
        (fun y =>
          if y = a then Sum.inr ⟨0, by decide⟩
          else if y = b then Sum.inr ⟨1, by decide⟩
          else Sum.inl y)
        (fun r => if r.val = 0 then a else b)
        (fun r => by
          match r with
          | ⟨0, _⟩ => rw [ite_eq_left rfl, ite_eq_left rfl]
          | ⟨1, _⟩ => rw [ite_eq_right (by decide : (1 : Nat) ≠ 0), ite_eq_right hab.symm, ite_eq_left rfl])
        (fun x => by
          by_cases x1 : x = a
          · subst x1; rw [hg1_a, ite_eq_left rfl, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b)]
            exact ⟨0, rfl⟩
          · by_cases x2 : x = b
            · subst x2; rw [hg1_b, ite_eq_right hab.symm, ite_eq_left rfl,
                ite_eq_right (flipBit_ne a), ite_eq_right hFlip]
              exact ⟨0, rfl⟩
            · rw [ite_eq_right x1, ite_eq_right x2]
              have hpx_a : p.apply x ≠ a := fun h => x2 (by rw [← hBA] at h; exact p.apply_inj h)
              have hpx_b : p.apply x ≠ b := fun h => x1 (by rw [← hAB] at h; exact p.apply_inj h)
              by_cases hpx_fa : p.apply x = fa
              · have h1 : g1.forward x = a := by
                  change flipBit (p.apply x) = a; rw [hpx_fa, flipBit_invol]
                have h2 : g2.forward x = fb := by
                  change sw.forward (p.apply x) = fb; rw [hpx_fa, hSw_fa]
                rw [h1, ite_eq_left rfl]
                exact ⟨1, by change g2.forward x = fb; exact h2⟩
              · by_cases hpx_fb : p.apply x = fb
                · have h1 : g1.forward x = b := by
                    change flipBit (p.apply x) = b; rw [hpx_fb, flipBit_invol]
                  have h2 : g2.forward x = fa := by
                    change sw.forward (p.apply x) = fa; rw [hpx_fb, hSw_fb]
                  rw [h1, ite_eq_right hab.symm, ite_eq_left rfl]
                  exact ⟨1, by change g2.forward x = fa; exact h2⟩
                · have h1 : g1.forward x = flipBit (p.apply x) := rfl
                  have h2 : g2.forward x = flipBit (p.apply x) :=
                    hSw_other (p.apply x) hpx_a hpx_b hpx_fa hpx_fb
                  have hne_a : flipBit (p.apply x) ≠ a := fun h => hpx_fa (by
                    have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                  have hne_b : flipBit (p.apply x) ≠ b := fun h => hpx_fb (by
                    have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                  rw [h1, ite_eq_right hne_a, ite_eq_right hne_b]
                  exact ⟨1, by change g2.forward x = flipBit (p.apply x); exact h2⟩)
        (fun y => by
          by_cases y1 : y = a
          · subst y; rw [ite_eq_left rfl]; dsimp only; rw [hg2_a, ite_eq_left rfl]
          · by_cases y2 : y = b
            · subst y; rw [ite_eq_right hab.symm, ite_eq_left rfl]; dsimp only
              rw [hg2_b, ite_eq_right hab.symm, ite_eq_left rfl]
            · rw [ite_eq_right y1, ite_eq_right y2]; dsimp only
              have hpy_a : p.apply y ≠ a := fun h => y2 (by rw [← hBA] at h; exact p.apply_inj h)
              have hpy_b : p.apply y ≠ b := fun h => y1 (by rw [← hAB] at h; exact p.apply_inj h)
              by_cases hpy_fa : p.apply y = fa
              · have h1 : g1.forward y = a := by
                  change flipBit (p.apply y) = a; rw [hpy_fa, flipBit_invol]
                have h2 : g2.forward y = fb := by
                  change sw.forward (p.apply y) = fb; rw [hpy_fa, hSw_fa]
                rw [h2, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b)]
                exact ⟨fb, rfl, ⟨2, by change g1.forward (g1.forward y) = fb; rw [h1, hg1_a]⟩⟩
              · by_cases hpy_fb : p.apply y = fb
                · have h1 : g1.forward y = b := by
                    change flipBit (p.apply y) = b; rw [hpy_fb, flipBit_invol]
                  have h2 : g2.forward y = fa := by
                    change sw.forward (p.apply y) = fa; rw [hpy_fb, hSw_fb]
                  rw [h2, ite_eq_right (flipBit_ne a), ite_eq_right hFlip]
                  exact ⟨fa, rfl, ⟨2, by change g1.forward (g1.forward y) = fa; rw [h1, hg1_b]⟩⟩
                · have h2 : g2.forward y = flipBit (p.apply y) :=
                    hSw_other (p.apply y) hpy_a hpy_b hpy_fa hpy_fb
                  have hne_a : flipBit (p.apply y) ≠ a := fun h => hpy_fa (by
                    have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                  have hne_b : flipBit (p.apply y) ≠ b := fun h => hpy_fb (by
                    have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                  rw [h2, ite_eq_right hne_a, ite_eq_right hne_b]
                  exact ⟨flipBit (p.apply y), rfl, ⟨1, rfl⟩⟩)
        (fun x => by
          by_cases x1 : x = a
          · subst x1; rw [ite_eq_left rfl, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b)]
            exact ⟨fb, rfl, ⟨1, hg1_a⟩⟩
          · by_cases x2 : x = b
            · subst x2; rw [ite_eq_right hab.symm, ite_eq_left rfl,
                ite_eq_right (flipBit_ne a), ite_eq_right hFlip]
              exact ⟨fa, rfl, ⟨1, hg1_b⟩⟩
            · rw [ite_eq_right x1, ite_eq_right x2, ite_eq_right x1, ite_eq_right x2]
              exact ⟨x, rfl, ⟨0, rfl⟩⟩)
        (fun y => by
          by_cases y1 : y = a
          · subst y; rw [ite_eq_left rfl]; dsimp only; exact ⟨0, rfl⟩
          · by_cases y2 : y = b
            · subst y; rw [ite_eq_right hab.symm, ite_eq_left rfl]; dsimp only; exact ⟨0, rfl⟩
            · rw [ite_eq_right y1, ite_eq_right y2]; dsimp only
              rw [ite_eq_right y1, ite_eq_right y2]; exact ⟨0, rfl⟩)
    have hC := orbitCount_of_bridge bridge
    change orbitCount g1 + 2 = orbitCount g2
    omega0
  · rw [dite_eq_right hAB]
    let p' := p.splice a b hab hAB
    let g1 := Bijection.comp (closeBij n) p'.toBijection
    let g2 := Bijection.comp sw p.toBijection
    have hg1_a : g1.forward a = fb := by change flipBit (p'.apply a) = fb; rw [splice_a]
    have hg1_b : g1.forward b = fa := by change flipBit (p'.apply b) = fa; rw [splice_b]
    have hg1_pa : g1.forward (p.apply a) = flipBit (p.apply b) := by
      change flipBit (p'.apply (p.apply a)) = _; rw [splice_pa]
    have hg1_pb : g1.forward (p.apply b) = flipBit (p.apply a) := by
      change flipBit (p'.apply (p.apply b)) = _; rw [splice_pb]
    have hg2_pa : g2.forward (p.apply a) = b := by
      change sw.forward (p.apply (p.apply a)) = b; rw [p.apply_invol, hSw_a]
    have hg2_pb : g2.forward (p.apply b) = a := by
      change sw.forward (p.apply (p.apply b)) = a; rw [p.apply_invol, hSw_b]
    have hpa_ne_a : p.apply a ≠ a := p.apply_ne a
    have hpa_ne_b : p.apply a ≠ b := hAB
    have hpb_ne_a : p.apply b ≠ a := fun h => hAB (by
      have := congrArg p.apply h; rw [p.apply_invol] at this; exact this.symm)
    have hpb_ne_b : p.apply b ≠ b := p.apply_ne b
    let bridge : OrbitBridge g1 g2 0 0 :=
      mkBridge0
        (fun x => if x = a then fb else if x = b then fa else x)
        (fun y => Sum.inl (if y = a then p.apply b else if y = b then p.apply a else y))
        (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
        (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
        (fun x => by
          by_cases x1 : x = a
          · subst x1; rw [hg1_a, ite_eq_left rfl, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b)]
            exact ⟨0, rfl⟩
          · by_cases x2 : x = b
            · subst x2; rw [hg1_b, ite_eq_right hab.symm, ite_eq_left rfl,
                ite_eq_right (flipBit_ne a), ite_eq_right hFlip]
              exact ⟨0, rfl⟩
            · rw [ite_eq_right x1, ite_eq_right x2]
              by_cases x3 : x = p.apply a
              · subst x3; rw [hg1_pa]
                by_cases hpb_fa : p.apply b = fa
                · rw [hpb_fa, flipBit_invol, ite_eq_left rfl]
                  exact ⟨2, by
                    change g2.forward (g2.forward (p.apply a)) = fb
                    rw [hg2_pa]; change sw.forward (p.apply b) = fb; rw [hpb_fa, hSw_fa]⟩
                · by_cases hpb_fb : p.apply b = fb
                  · rw [hpb_fb, flipBit_invol, ite_eq_right hab.symm, ite_eq_left rfl]
                    exact ⟨2, by
                      change g2.forward (g2.forward (p.apply a)) = fa
                      rw [hg2_pa]; change sw.forward (p.apply b) = fa; rw [hpb_fb, hSw_fb]⟩
                  · have hneA : flipBit (p.apply b) ≠ a := fun h => hpb_fa (by
                      have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                    have hneB : flipBit (p.apply b) ≠ b := fun h => hpb_fb (by
                      have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                    rw [ite_eq_right hneA, ite_eq_right hneB]
                    exact ⟨2, by
                      change g2.forward (g2.forward (p.apply a)) = flipBit (p.apply b)
                      rw [hg2_pa]
                      exact hSw_other (p.apply b) hpb_ne_a hpb_ne_b hpb_fa hpb_fb⟩
              · by_cases x4 : x = p.apply b
                · subst x4; rw [hg1_pb]
                  by_cases hpa_fa : p.apply a = fa
                  · rw [hpa_fa, flipBit_invol, ite_eq_left rfl]
                    exact ⟨2, by
                      change g2.forward (g2.forward (p.apply b)) = fb
                      rw [hg2_pb]; change sw.forward (p.apply a) = fb; rw [hpa_fa, hSw_fa]⟩
                  · by_cases hpa_fb : p.apply a = fb
                    · rw [hpa_fb, flipBit_invol, ite_eq_right hab.symm, ite_eq_left rfl]
                      exact ⟨2, by
                        change g2.forward (g2.forward (p.apply b)) = fa
                        rw [hg2_pb]; change sw.forward (p.apply a) = fa; rw [hpa_fb, hSw_fb]⟩
                    · have hneA : flipBit (p.apply a) ≠ a := fun h => hpa_fa (by
                        have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                      have hneB : flipBit (p.apply a) ≠ b := fun h => hpa_fb (by
                        have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                      rw [ite_eq_right hneA, ite_eq_right hneB]
                      exact ⟨2, by
                        change g2.forward (g2.forward (p.apply b)) = flipBit (p.apply a)
                        rw [hg2_pb]
                        exact hSw_other (p.apply a) hpa_ne_a hpa_ne_b hpa_fa hpa_fb⟩
                · have hpx_a : p.apply x ≠ a := fun h => x3 (by rw [← h, p.apply_invol])
                  have hpx_b : p.apply x ≠ b := fun h => x4 (by rw [← h, p.apply_invol])
                  have hg1x : g1.forward x = flipBit (p.apply x) := by
                    change flipBit (p'.apply x) = _; rw [splice_other p a b hab hAB x1 x2 x3 x4]
                  rw [hg1x]
                  by_cases hpx_fa : p.apply x = fa
                  · rw [hpx_fa, flipBit_invol, ite_eq_left rfl]
                    exact ⟨1, by change sw.forward (p.apply x) = fb; rw [hpx_fa, hSw_fa]⟩
                  · by_cases hpx_fb : p.apply x = fb
                    · rw [hpx_fb, flipBit_invol, ite_eq_right hab.symm, ite_eq_left rfl]
                      exact ⟨1, by change sw.forward (p.apply x) = fa; rw [hpx_fb, hSw_fb]⟩
                    · have hneA : flipBit (p.apply x) ≠ a := fun h => hpx_fa (by
                        have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                      have hneB : flipBit (p.apply x) ≠ b := fun h => hpx_fb (by
                        have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                      rw [ite_eq_right hneA, ite_eq_right hneB]
                      exact ⟨1, hSw_other (p.apply x) hpx_a hpx_b hpx_fa hpx_fb⟩)
        (fun y => by
          dsimp only
          by_cases y1 : y = a
          · subst y; rw [ite_eq_left rfl]
            by_cases hpa_fa : p.apply a = fa
            · have hg2a : g2.forward a = fb := by change sw.forward (p.apply a) = fb; rw [hpa_fa, hSw_fa]
              rw [hg2a, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b)]
              exact ⟨fb, rfl, ⟨2, by
                change g1.forward (g1.forward (p.apply b)) = fb
                rw [hg1_pb, hpa_fa, flipBit_invol, hg1_a]⟩⟩
            · by_cases hpa_fb : p.apply a = fb
              · have hg2a : g2.forward a = fa := by change sw.forward (p.apply a) = fa; rw [hpa_fb, hSw_fb]
                rw [hg2a, ite_eq_right (flipBit_ne a), ite_eq_right hFlip]
                exact ⟨fa, rfl, ⟨2, by
                  change g1.forward (g1.forward (p.apply b)) = fa
                  rw [hg1_pb, hpa_fb, flipBit_invol, hg1_b]⟩⟩
              · have hg2a : g2.forward a = flipBit (p.apply a) :=
                  hSw_other (p.apply a) hpa_ne_a hpa_ne_b hpa_fa hpa_fb
                have hneA : flipBit (p.apply a) ≠ a := fun h => hpa_fa (by
                  have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                have hneB : flipBit (p.apply a) ≠ b := fun h => hpa_fb (by
                  have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                rw [hg2a, ite_eq_right hneA, ite_eq_right hneB]
                exact ⟨flipBit (p.apply a), rfl, ⟨1, hg1_pb⟩⟩
          · by_cases y2 : y = b
            · subst y; rw [ite_eq_right hab.symm, ite_eq_left rfl]
              by_cases hpb_fa : p.apply b = fa
              · have hg2b : g2.forward b = fb := by change sw.forward (p.apply b) = fb; rw [hpb_fa, hSw_fa]
                rw [hg2b, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b)]
                exact ⟨fb, rfl, ⟨2, by
                  change g1.forward (g1.forward (p.apply a)) = fb
                  rw [hg1_pa, hpb_fa, flipBit_invol, hg1_a]⟩⟩
              · by_cases hpb_fb : p.apply b = fb
                · have hg2b : g2.forward b = fa := by change sw.forward (p.apply b) = fa; rw [hpb_fb, hSw_fb]
                  rw [hg2b, ite_eq_right (flipBit_ne a), ite_eq_right hFlip]
                  exact ⟨fa, rfl, ⟨2, by
                    change g1.forward (g1.forward (p.apply a)) = fa
                    rw [hg1_pa, hpb_fb, flipBit_invol, hg1_b]⟩⟩
                · have hg2b : g2.forward b = flipBit (p.apply b) :=
                    hSw_other (p.apply b) hpb_ne_a hpb_ne_b hpb_fa hpb_fb
                  have hneA : flipBit (p.apply b) ≠ a := fun h => hpb_fa (by
                    have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                  have hneB : flipBit (p.apply b) ≠ b := fun h => hpb_fb (by
                    have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                  rw [hg2b, ite_eq_right hneA, ite_eq_right hneB]
                  exact ⟨flipBit (p.apply b), rfl, ⟨1, hg1_pa⟩⟩
            · rw [ite_eq_right y1, ite_eq_right y2]
              by_cases y3 : y = p.apply a
              · subst y3; rw [hg2_pa, ite_eq_right hab.symm, ite_eq_left rfl]
                exact ⟨p.apply a, rfl, ⟨0, rfl⟩⟩
              · by_cases y4 : y = p.apply b
                · subst y4; rw [hg2_pb, ite_eq_left rfl]
                  exact ⟨p.apply b, rfl, ⟨0, rfl⟩⟩
                · have hpy_a : p.apply y ≠ a := fun h => y3 (by rw [← h, p.apply_invol])
                  have hpy_b : p.apply y ≠ b := fun h => y4 (by rw [← h, p.apply_invol])
                  have hg1y : g1.forward y = flipBit (p.apply y) := by
                    change flipBit (p'.apply y) = _; rw [splice_other p a b hab hAB y1 y2 y3 y4]
                  by_cases hpy_fa : p.apply y = fa
                  · have hg2y : g2.forward y = fb := by change sw.forward (p.apply y) = fb; rw [hpy_fa, hSw_fa]
                    rw [hg2y, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b)]
                    exact ⟨fb, rfl, ⟨2, by
                      change g1.forward (g1.forward y) = fb
                      rw [hg1y, hpy_fa, flipBit_invol, hg1_a]⟩⟩
                  · by_cases hpy_fb : p.apply y = fb
                    · have hg2y : g2.forward y = fa := by change sw.forward (p.apply y) = fa; rw [hpy_fb, hSw_fb]
                      rw [hg2y, ite_eq_right (flipBit_ne a), ite_eq_right hFlip]
                      exact ⟨fa, rfl, ⟨2, by
                        change g1.forward (g1.forward y) = fa
                        rw [hg1y, hpy_fb, flipBit_invol, hg1_b]⟩⟩
                    · have hg2y : g2.forward y = flipBit (p.apply y) :=
                        hSw_other (p.apply y) hpy_a hpy_b hpy_fa hpy_fb
                      have hneA : flipBit (p.apply y) ≠ a := fun h => hpy_fa (by
                        have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                      have hneB : flipBit (p.apply y) ≠ b := fun h => hpy_fb (by
                        have := congrArg flipBit h; rw [flipBit_invol] at this; exact this)
                      rw [hg2y, ite_eq_right hneA, ite_eq_right hneB]
                      exact ⟨flipBit (p.apply y), rfl, ⟨1, hg1y⟩⟩)
        (fun x => by
          by_cases x1 : x = a
          · subst x1; rw [ite_eq_left rfl, ite_eq_right hfb_ne_a, ite_eq_right (flipBit_ne b)]
            exact ⟨fb, rfl, ⟨1, hg1_a⟩⟩
          · by_cases x2 : x = b
            · subst x2; rw [ite_eq_right hab.symm, ite_eq_left rfl,
                ite_eq_right (flipBit_ne a), ite_eq_right hFlip]
              exact ⟨fa, rfl, ⟨1, hg1_b⟩⟩
            · rw [ite_eq_right x1, ite_eq_right x2, ite_eq_right x1, ite_eq_right x2]
              exact ⟨x, rfl, ⟨0, rfl⟩⟩)
        (fun y => by
          dsimp only
          by_cases y1 : y = a
          · subst y1; rw [ite_eq_left rfl, ite_eq_right hpb_ne_a, ite_eq_right hpb_ne_b]
            exact iterateForward_symm_one g2 hg2_pb
          · by_cases y2 : y = b
            · subst y2; rw [ite_eq_right hab.symm, ite_eq_left rfl,
                ite_eq_right hpa_ne_a, ite_eq_right hpa_ne_b]
              exact iterateForward_symm_one g2 hg2_pa
            · rw [ite_eq_right y1, ite_eq_right y2, ite_eq_right y1, ite_eq_right y2]
              exact ⟨0, rfl⟩)
    have hC := orbitCount_of_bridge bridge
    change orbitCount g1 + 0 = orbitCount g2
    omega0

/-- Basis trace symmetry: `capOp i p` and `cupOp i p` contribute identically to the Markov trace. -/
theorem trace_capOp_eq_cupOp {n : Nat} (i : Fin (n - 1)) (p : Pairing n) :
    let rc := capOp i p
    let ru := cupOp i p
    (if rc.2 then mul kauffmanD rc.1.tracePoly else rc.1.tracePoly) =
    (if ru.2 then mul kauffmanD ru.1.tracePoly else ru.1.tracePoly) := by
  dsimp only
  have hPos : 0 < n := by have := i.isLt; omega0
  let a1 : Fin (2 * n) := ⟨2 * i.val + 1, by have := i.isLt; omega0⟩
  let b1 : Fin (2 * n) := ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
  let a0 : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega0⟩
  let b0 : Fin (2 * n) := ⟨2 * i.val + 2, by have := i.isLt; omega0⟩
  have hab1 : a1 ≠ b1 := fun h => by have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 3 at hv; omega0
  have hab0 : a0 ≠ b0 := fun h => by have hv := congrArg Fin.val h; change 2 * i.val = 2 * i.val + 2 at hv; omega0
  have hfa1 : flipBit a1 = a0 := by
    apply Fin.ext; unfold flipBit; dsimp only [a1, a0]
    rw [dite_eq_right (by omega0 : ¬ ((2 * i.val + 1) % 2 = 0))]; change 2 * i.val + 1 - 1 = 2 * i.val; omega0
  have hfb1 : flipBit b1 = b0 := by
    apply Fin.ext; unfold flipBit; dsimp only [b1, b0]
    rw [dite_eq_right (by omega0 : ¬ ((2 * i.val + 3) % 2 = 0))]; change 2 * i.val + 3 - 1 = 2 * i.val + 2; omega0
  have hfa0 : flipBit a0 = a1 := by rw [← hfa1, flipBit_invol]
  have hfb0 : flipBit b0 = b1 := by rw [← hfb1, flipBit_invol]
  have hFlip1 : flipBit a1 ≠ b1 := by
    rw [hfa1]; intro h; have hv := congrArg Fin.val h; change 2 * i.val = 2 * i.val + 3 at hv; omega0
  have hFlip0 : flipBit a0 ≠ b0 := by
    rw [hfa0]; intro h; have hv := congrArg Fin.val h; change 2 * i.val + 1 = 2 * i.val + 2 at hv; omega0
  have hCap := orbitCount_pairOp_eq_swapClose p a1 b1 hab1 hFlip1
  have hCup := orbitCount_pairOp_eq_swapClose p a0 b0 hab0 hFlip0
  have hSwEq : orbitCount (Bijection.comp (swapCloseBij a1 b1 hab1 hFlip1) p.toBijection) =
      orbitCount (Bijection.comp (swapCloseBij a0 b0 hab0 hFlip0) p.toBijection) := by
    refine orbitCount_same (fun x => ?_)
    change (swapCloseBij a1 b1 hab1 hFlip1).forward (p.apply x) =
      (swapCloseBij a0 b0 hab0 hFlip0).forward (p.apply x)
    generalize p.apply x = k
    unfold swapCloseBij; dsimp only
    rw [hfa1, hfb1, hfa0, hfb0]
    by_cases k1 : k = a1
    · rw [k1]
      have hne0 : a1 ≠ a0 := by rw [← hfa0]; exact flipBit_ne a0
      have hne2 : a1 ≠ b0 := fun h => hFlip0 (by rw [hfa0]; exact h)
      rw [ite_eq_left rfl, ite_eq_right hne0, ite_eq_right hne2, ite_eq_left rfl]
    · rw [ite_eq_right k1]
      by_cases k2 : k = b1
      · rw [k2]
        have hne0 : b1 ≠ a0 := fun h => hFlip1 (by rw [hfa1]; exact h.symm)
        have hne2 : b1 ≠ b0 := by rw [← hfb0]; exact flipBit_ne b0
        rw [ite_eq_left rfl, ite_eq_right hne0, ite_eq_right hne2, ite_eq_right hab1.symm, ite_eq_left rfl]
      · rw [ite_eq_right k2]
        by_cases k3 : k = a0
        · rw [k3, ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right k3]
          by_cases k4 : k = b0
          · rw [k4, ite_eq_left rfl, ite_eq_right hab0.symm, ite_eq_left rfl]
          · rw [ite_eq_right k4, ite_eq_right k3, ite_eq_right k4, ite_eq_right k1, ite_eq_right k2]
  have h2c := two_mul_loopCount (capOp i p).1
  have h2u := two_mul_loopCount (cupOp i p).1
  have hPosC : 0 < (capOp i p).1.loopCount := loopCount_pos hPos (capOp i p).1
  have hPosU : 0 < (cupOp i p).1.loopCount := loopCount_pos hPos (cupOp i p).1
  have hTot : (capOp i p).1.loopCount + (if (capOp i p).2 then 1 else 0) =
      (cupOp i p).1.loopCount + (if (cupOp i p).2 then 1 else 0) := by
    change orbitCount (Bijection.comp (closeBij n) (capOp i p).1.toBijection) +
        (if (capOp i p).2 then 2 else 0) = _ at hCap
    change orbitCount (Bijection.comp (closeBij n) (cupOp i p).1.toBijection) +
        (if (cupOp i p).2 then 2 else 0) = _ at hCup
    rw [hSwEq, ← hCup, ← h2c, ← h2u] at hCap
    cases hfc : (capOp i p).2 <;> cases hfu : (cupOp i p).2 <;> (
      rw [hfc, hfu] at hCap
      try rw [ite_eq_left rfl] at hCap ⊢
      try rw [ite_eq_right (by decide : false ≠ true)] at hCap ⊢
      omega0)
  unfold tracePoly
  cases hfc : (capOp i p).2 <;> cases hfu : (cupOp i p).2
  · rw [hfc, hfu] at hTot
    rw [ite_eq_right (by decide : false ≠ true)] at hTot
    rw [ite_eq_right (by decide : false ≠ true), ite_eq_right (by decide : false ≠ true)]
    have hEq : (capOp i p).1.loopCount = (cupOp i p).1.loopCount := by omega0
    rw [hEq]
  · rw [hfc, hfu] at hTot
    rw [ite_eq_right (by decide : false ≠ true)] at hTot
    rw [ite_eq_left rfl] at hTot
    rw [ite_eq_right (by decide : false ≠ true), ite_eq_left rfl]
    have hEq : (capOp i p).1.loopCount - 1 = ((cupOp i p).1.loopCount - 1) + 1 := by omega0
    rw [hEq, pow_succ]
  · rw [hfc, hfu] at hTot
    rw [ite_eq_left rfl] at hTot
    rw [ite_eq_right (by decide : false ≠ true)] at hTot
    rw [ite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
    have hEq : (cupOp i p).1.loopCount - 1 = ((capOp i p).1.loopCount - 1) + 1 := by omega0
    rw [hEq, pow_succ]
  · rw [hfc, hfu] at hTot
    rw [ite_eq_left rfl] at hTot
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hEq : (capOp i p).1.loopCount = (cupOp i p).1.loopCount := by omega0
    rw [hEq]

/-- Embedding a pairing into `n + 1` strands adds exactly `1` closed loop (`tracePoly` scales by `d`). -/
theorem loopCount_embed {n : Nat} (p : Pairing n) :
    p.embed.loopCount = p.loopCount + 1 := by
  let g1 := Bijection.comp (closeBij n) p.toBijection
  let g2 := Bijection.comp (closeBij (n + 1)) p.embed.toBijection
  have hEmbStep : ∀ x : Fin (2 * n),
      g2.forward ⟨x.val, by have := x.isLt; omega0⟩ =
        ⟨(g1.forward x).val, by have := (g1.forward x).isLt; omega0⟩ := by
    intro x
    apply Fin.ext
    change (flipBit (p.embed.apply ⟨x.val, _⟩)).val = (flipBit (p.apply x)).val
    rw [apply_embed, dite_eq_left x.isLt]
    unfold flipBit
    by_cases hE : (p.apply x).val % 2 = 0
    · rw [dite_eq_left hE, dite_eq_left hE]
    · rw [dite_eq_right hE, dite_eq_right hE]
  have hFix0 : g2.forward ⟨2 * n, by omega0⟩ = ⟨2 * n, by omega0⟩ := by
    apply Fin.ext; change (flipBit (p.embed.apply ⟨2 * n, _⟩)).val = 2 * n
    rw [apply_embed, dite_eq_right (Nat.lt_irrefl (2 * n)), ite_eq_left rfl]
    unfold flipBit; rw [dite_eq_right (by omega0 : ¬ ((2 * n + 1) % 2 = 0))]
    change 2 * n + 1 - 1 = 2 * n; omega0
  have hFix1 : g2.forward ⟨2 * n + 1, by omega0⟩ = ⟨2 * n + 1, by omega0⟩ := by
    apply Fin.ext; change (flipBit (p.embed.apply ⟨2 * n + 1, _⟩)).val = 2 * n + 1
    rw [apply_embed, dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n)),
        ite_eq_right (by omega0 : 2 * n + 1 ≠ 2 * n)]
    unfold flipBit; rw [dite_eq_left (by omega0 : (2 * n) % 2 = 0)]
  let bridge : OrbitBridge g1 g2 0 2 :=
    mkBridge0
      (fun x => ⟨x.val, by have := x.isLt; omega0⟩)
      (fun y =>
        if hy : y.val < 2 * n then Sum.inl ⟨y.val, hy⟩
        else if y.val = 2 * n then Sum.inr ⟨0, by decide⟩
        else Sum.inr ⟨1, by decide⟩)
      (fun r => if r.val = 0 then ⟨2 * n, by omega0⟩ else ⟨2 * n + 1, by omega0⟩)
      (fun r => by
        match r with
        | ⟨0, _⟩ => rw [ite_eq_left rfl, dite_eq_right (Nat.lt_irrefl (2 * n)), ite_eq_left rfl]
        | ⟨1, _⟩ =>
            rw [ite_eq_right (by decide : (1 : Nat) ≠ 0),
                dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n)),
                ite_eq_right (by omega0 : 2 * n + 1 ≠ 2 * n)])
      (fun x => ⟨1, hEmbStep x⟩)
      (fun y => by
        by_cases hy : y.val < 2 * n
        · rw [dite_eq_left hy]; dsimp only
          let x : Fin (2 * n) := ⟨y.val, hy⟩
          have hgf : g2.forward y = ⟨(g1.forward x).val, by have := (g1.forward x).isLt; omega0⟩ :=
            hEmbStep x
          rw [hgf, dite_eq_left (g1.forward x).isLt]
          exact ⟨g1.forward x, rfl, ⟨1, rfl⟩⟩
        · rw [dite_eq_right hy]
          by_cases h0 : y.val = 2 * n
          · rw [ite_eq_left h0]; dsimp only
            have hyEq : y = ⟨2 * n, by omega0⟩ := Fin.ext h0
            rw [hyEq, hFix0, dite_eq_right (Nat.lt_irrefl (2 * n)), ite_eq_left rfl]
          · rw [ite_eq_right h0]; dsimp only
            have h1 : y.val = 2 * n + 1 := by have := y.isLt; omega0
            have hyEq : y = ⟨2 * n + 1, by omega0⟩ := Fin.ext h1
            rw [hyEq, hFix1, dite_eq_right (by omega0 : ¬ (2 * n + 1 < 2 * n)),
                ite_eq_right (by omega0 : 2 * n + 1 ≠ 2 * n)])
      (fun x => by rw [dite_eq_left x.isLt]; exact ⟨x, rfl, ⟨0, rfl⟩⟩)
      (fun y => by
        by_cases hy : y.val < 2 * n
        · rw [dite_eq_left hy]; dsimp only; exact ⟨0, rfl⟩
        · rw [dite_eq_right hy]
          by_cases h0 : y.val = 2 * n
          · rw [ite_eq_left h0]; dsimp only; exact ⟨0, Fin.ext h0⟩
          · have h1 : y.val = 2 * n + 1 := by have := y.isLt; omega0
            rw [ite_eq_right h0]; dsimp only; exact ⟨0, Fin.ext h1⟩)
  have hOrb := orbitCount_of_bridge bridge
  change orbitCount g1 + 2 = orbitCount g2 + 0 at hOrb
  dsimp only [g1, g2] at hOrb
  have h1 := two_mul_loopCount p
  have h2 := two_mul_loopCount p.embed
  omega0

/-- Stabilization cap on the newly added strand (`i = n - 1`) produces `flag = false` and
preserves `loopCount` identically. -/
theorem capOp_embed_last_loopCount {n : Nat} (hPos : 0 < n) (p : Pairing n) :
    let iLast : Fin (n + 1 - 1) := ⟨n - 1, by omega0⟩
    let r := capOp iLast p.embed
    r.2 = false ∧ r.1.loopCount = p.loopCount := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 hPos)
  | succ m =>
      dsimp only
      let iLast : Fin (m + 1 + 1 - 1) := ⟨m, by omega0⟩
      let a : Fin (2 * (m + 1 + 1)) := ⟨2 * m + 1, by omega0⟩
      let b : Fin (2 * (m + 1 + 1)) := ⟨2 * m + 3, by omega0⟩
      let a0 : Fin (2 * (m + 1)) := ⟨2 * m + 1, by omega0⟩
      have hab : a ≠ b := fun h => by
        have hv := congrArg Fin.val h; change 2 * m + 1 = 2 * m + 3 at hv; omega0
      have hEmbA : p.embed.apply a = ⟨(p.apply a0).val, by have := (p.apply a0).isLt; omega0⟩ := by
        rw [apply_embed, dite_eq_left (by change 2 * m + 1 < 2 * (m + 1); omega0)]
      have hEmbB : p.embed.apply b = ⟨2 * (m + 1), by omega0⟩ := by
        rw [apply_embed,
            dite_eq_right (by change ¬ (2 * m + 3 < 2 * (m + 1)); omega0),
            ite_eq_right (by change 2 * m + 3 ≠ 2 * (m + 1); omega0)]
      have hNe : p.embed.apply a ≠ b := by
        rw [hEmbA]; intro h; have hv := congrArg Fin.val h
        change (p.apply a0).val = 2 * m + 3 at hv; have := (p.apply a0).isLt; omega0
      have hCapEq : capOp iLast p.embed = (p.embed.splice a b hab hNe, false) := by
        unfold capOp pairOp
        exact dite_eq_right hNe
      change (capOp iLast p.embed).2 = false ∧ (capOp iLast p.embed).1.loopCount = p.loopCount
      rw [hCapEq]
      refine ⟨rfl, ?_⟩
      let p' := p.embed.splice a b hab hNe
      let g1 := Bijection.comp (closeBij (m + 1)) p.toBijection
      let g2 := Bijection.comp (closeBij (m + 1 + 1)) p'.toBijection
      let c2n : Fin (2 * (m + 1 + 1)) := ⟨2 * (m + 1), by omega0⟩
      have hp'_a : p'.apply a = b := splice_a p.embed a b hab hNe
      have hp'_b : p'.apply b = a := splice_b p.embed a b hab hNe
      have hp'_pa : p'.apply ⟨(p.apply a0).val, by have := (p.apply a0).isLt; omega0⟩ = c2n := by
        have h := splice_pa p.embed a b hab hNe; rw [hEmbA, hEmbB] at h; exact h
      have hp'_c2n : p'.apply c2n = ⟨(p.apply a0).val, by have := (p.apply a0).isLt; omega0⟩ := by
        have h := splice_pb p.embed a b hab hNe; rw [hEmbA, hEmbB] at h; exact h
      have hg2_a : g2.forward a = c2n := by
        apply Fin.ext; change (flipBit (p'.apply a)).val = 2 * (m + 1)
        rw [hp'_a]; unfold flipBit; dsimp only [b]
        rw [dite_eq_right (by omega0 : ¬ ((2 * m + 3) % 2 = 0))]
        change 2 * m + 3 - 1 = 2 * (m + 1); omega0
      have hg2_c2n : g2.forward c2n = ⟨(g1.forward a0).val, by have := (g1.forward a0).isLt; omega0⟩ := by
        apply Fin.ext; change (flipBit (p'.apply c2n)).val = (flipBit (p.apply a0)).val
        rw [hp'_c2n]; unfold flipBit
        by_cases hE : (p.apply a0).val % 2 = 0
        · rw [dite_eq_left hE, dite_eq_left hE]
        · rw [dite_eq_right hE, dite_eq_right hE]
      have hg2_pa : g2.forward ⟨(p.apply a0).val, by have := (p.apply a0).isLt; omega0⟩ = b := by
        apply Fin.ext; change (flipBit (p'.apply _)).val = b.val
        rw [hp'_pa]; unfold flipBit; dsimp only [b, c2n]
        rw [dite_eq_left (by omega0 : (2 * (m + 1)) % 2 = 0)]
        change 2 * (m + 1) + 1 = 2 * m + 3; omega0
      have hg2_b : g2.forward b =
          ⟨(g1.forward (p.apply a0)).val, by have := (g1.forward (p.apply a0)).isLt; omega0⟩ := by
        apply Fin.ext; change (flipBit (p'.apply b)).val = (flipBit (p.apply (p.apply a0))).val
        rw [hp'_b, p.apply_invol]; unfold flipBit; dsimp only [a, a0]
        rw [dite_eq_right (by omega0 : ¬ ((2 * m + 1) % 2 = 0)),
            dite_eq_right (by omega0 : ¬ ((2 * m + 1) % 2 = 0))]
      have hg2_other : ∀ x : Fin (2 * (m + 1)), x ≠ a0 → x ≠ p.apply a0 →
          g2.forward ⟨x.val, by have := x.isLt; omega0⟩ =
            ⟨(g1.forward x).val, by have := (g1.forward x).isLt; omega0⟩ := by
        intro x h1 h2
        have hx' : (⟨x.val, by have := x.isLt; omega0⟩ : Fin (2 * (m + 1 + 1))) ≠ a :=
          fun h => h1 (Fin.ext (by
            have hv := congrArg Fin.val h; change x.val = 2 * m + 1 at hv; exact hv))
        have hxb : (⟨x.val, by have := x.isLt; omega0⟩ : Fin (2 * (m + 1 + 1))) ≠ b :=
          fun h => by
            have hv := congrArg Fin.val h; change x.val = 2 * m + 3 at hv
            have := x.isLt; omega0
        have hxpa : (⟨x.val, by have := x.isLt; omega0⟩ : Fin (2 * (m + 1 + 1))) ≠ p.embed.apply a := by
          rw [hEmbA]; intro h; exact h2 (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        have hxpb : (⟨x.val, by have := x.isLt; omega0⟩ : Fin (2 * (m + 1 + 1))) ≠ p.embed.apply b := by
          rw [hEmbB]; intro h; have hv := congrArg Fin.val h
          change x.val = 2 * (m + 1) at hv; have := x.isLt; omega0
        apply Fin.ext
        change (flipBit (p'.apply ⟨x.val, _⟩)).val = (flipBit (p.apply x)).val
        rw [splice_other p.embed a b hab hNe hx' hxb hxpa hxpb, apply_embed, dite_eq_left x.isLt]
        unfold flipBit
        by_cases hE : (p.apply x).val % 2 = 0
        · rw [dite_eq_left hE, dite_eq_left hE]
        · rw [dite_eq_right hE, dite_eq_right hE]
      let bridge : OrbitBridge g1 g2 0 0 :=
        mkBridge0
          (fun x => ⟨x.val, by have := x.isLt; omega0⟩)
          (fun y =>
            if hy : y.val < 2 * (m + 1) then Sum.inl ⟨y.val, hy⟩
            else if y.val = 2 * (m + 1) then Sum.inl a0
            else Sum.inl (p.apply a0))
          (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
          (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
          (fun x => by
            by_cases h1 : x = a0
            · subst h1
              exact ⟨2, by change g2.forward (g2.forward a) = _; rw [hg2_a, hg2_c2n]⟩
            · by_cases h2 : x = p.apply a0
              · subst h2
                exact ⟨2, by
                  change g2.forward (g2.forward ⟨(p.apply a0).val, _⟩) = _
                  rw [hg2_pa, hg2_b]⟩
              · exact ⟨1, hg2_other x h1 h2⟩)
          (fun y => by
            by_cases hy : y.val < 2 * (m + 1)
            · rw [dite_eq_left hy]; dsimp only
              let x : Fin (2 * (m + 1)) := ⟨y.val, hy⟩
              by_cases h1 : x = a0
              · have hya : y = a := Fin.ext (by change x.val = a0.val; exact congrArg Fin.val h1)
                have hgf : g2.forward y = c2n := by rw [hya, hg2_a]
                rw [hgf, dite_eq_right (Nat.lt_irrefl (2 * (m + 1))), ite_eq_left rfl]
                exact ⟨a0, rfl, ⟨0, h1⟩⟩
              · by_cases h2 : x = p.apply a0
                · have hypa : y = ⟨(p.apply a0).val, by have := (p.apply a0).isLt; omega0⟩ :=
                    Fin.ext (by change x.val = (p.apply a0).val; exact congrArg Fin.val h2)
                  have hgf : g2.forward y = b := by rw [hypa, hg2_pa]
                  have hbnlt : ¬ (b.val < 2 * (m + 1)) := by dsimp only [b]; omega0
                  have hbne : b.val ≠ 2 * (m + 1) := by dsimp only [b]; omega0
                  rw [hgf, dite_eq_right hbnlt, ite_eq_right hbne]
                  exact ⟨p.apply a0, rfl, ⟨0, h2⟩⟩
                · have hgf : g2.forward y = ⟨(g1.forward x).val, by have := (g1.forward x).isLt; omega0⟩ :=
                    hg2_other x h1 h2
                  rw [hgf, dite_eq_left (g1.forward x).isLt]
                  exact ⟨g1.forward x, rfl, ⟨1, rfl⟩⟩
            · rw [dite_eq_right hy]
              by_cases h0 : y.val = 2 * (m + 1)
              · rw [ite_eq_left h0]; dsimp only
                have hyEq : y = c2n := Fin.ext h0
                rw [hyEq, hg2_c2n, dite_eq_left (g1.forward a0).isLt]
                exact ⟨g1.forward a0, rfl, ⟨1, rfl⟩⟩
              · rw [ite_eq_right h0]; dsimp only
                have h1 : y.val = 2 * (m + 1) + 1 := by have := y.isLt; omega0
                have hyEq : y = b := Fin.ext (by change y.val = 2 * m + 3; omega0)
                rw [hyEq, hg2_b, dite_eq_left (g1.forward (p.apply a0)).isLt]
                exact ⟨g1.forward (p.apply a0), rfl, ⟨1, rfl⟩⟩)
          (fun x => by rw [dite_eq_left x.isLt]; exact ⟨x, rfl, ⟨0, rfl⟩⟩)
          (fun y => by
            by_cases hy : y.val < 2 * (m + 1)
            · rw [dite_eq_left hy]; dsimp only; exact ⟨0, rfl⟩
            · rw [dite_eq_right hy]
              by_cases h0 : y.val = 2 * (m + 1)
              · rw [ite_eq_left h0]; dsimp only
                have hyEq : y = c2n := Fin.ext h0
                rw [hyEq]
                exact iterateForward_symm_one g2 hg2_a
              · rw [ite_eq_right h0]; dsimp only
                have h1 : y.val = 2 * (m + 1) + 1 := by have := y.isLt; omega0
                have hyEq : y = b := Fin.ext (by change y.val = 2 * m + 3; omega0)
                rw [hyEq]
                exact iterateForward_symm_one g2 hg2_pa)
      have hOrb := orbitCount_of_bridge bridge
      change orbitCount g1 + 0 = orbitCount g2 + 0 at hOrb
      dsimp only [g1, g2] at hOrb
      have h1 := two_mul_loopCount p
      have h2 := two_mul_loopCount p'
      change p'.loopCount = p.loopCount
      omega0

end Pairing



/-- Vertical reflection (top ↔ bottom via `flipBit`) of a pairing `p : Pairing n`. -/
@[expose] def Pairing.flip {n : Nat} (p : Pairing n) : Pairing n :=
  Pairing.ofFn (fun i => Pairing.flipBit (p.apply (Pairing.flipBit i)))
    (fun i => by rw [Pairing.flipBit_invol, p.apply_invol, Pairing.flipBit_invol])
    (fun i h => by
      have h1 := congrArg Pairing.flipBit h
      rw [Pairing.flipBit_invol] at h1
      exact p.apply_ne (Pairing.flipBit i) h1)

/-- Pointwise action of vertical pairing reflection `Pairing.flip`. -/
theorem Pairing.apply_flip {n : Nat} (p : Pairing n) (i : Fin (2 * n)) :
    p.flip.apply i = Pairing.flipBit (p.apply (Pairing.flipBit i)) :=
  Pairing.apply_ofFn _ _ _ i

/-- Vertical reflection fixes the identity pairing. -/
theorem Pairing.flip_idPairing (n : Nat) :
    (Pairing.idPairing n).flip = Pairing.idPairing n := by
  apply Pairing.ext; intro i
  rw [Pairing.apply_flip]
  have hId : ∀ k, (Pairing.idPairing n).apply k = Pairing.flipBit k := Pairing.apply_ofFn _ _ _
  rw [hId, hId, Pairing.flipBit_invol]

/-- Vertical reflection preserves the closure loop count of a pairing. -/
theorem Pairing.flip_loopCount {n : Nat} (p : Pairing n) :
    p.flip.loopCount = p.loopCount := by
  let g1 := Bijection.comp (Pairing.closeBij n) p.toBijection
  let g2 := Bijection.comp (Pairing.closeBij n) p.flip.toBijection
  have hStep : ∀ x : Fin (2 * n), g2.forward (Pairing.flipBit x) = Pairing.flipBit (g1.forward x) := by
    intro x
    change Pairing.flipBit (p.flip.apply (Pairing.flipBit x)) = Pairing.flipBit (Pairing.flipBit (p.apply x))
    rw [Pairing.apply_flip, Pairing.flipBit_invol, Pairing.flipBit_invol, Pairing.flipBit_invol]
  let bridge : OrbitBridge g1 g2 0 0 :=
    Pairing.mkBridge0
      Pairing.flipBit
      (fun y => Sum.inl (Pairing.flipBit y))
      (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
      (fun r => False.elim (Nat.not_lt_zero r.val r.isLt))
      (fun x => ⟨1, hStep x⟩)
      (fun y => by
        dsimp only
        have hY := hStep (Pairing.flipBit y)
        rw [Pairing.flipBit_invol] at hY
        refine ⟨g1.forward (Pairing.flipBit y), ?_, ⟨1, rfl⟩⟩
        rw [hY, Pairing.flipBit_invol])
      (fun x => ⟨x, by rw [Pairing.flipBit_invol], ⟨0, rfl⟩⟩)
      (fun y => by dsimp only; rw [Pairing.flipBit_invol]; exact ⟨0, rfl⟩)
  have hOrb := orbitCount_of_bridge bridge
  change orbitCount g1 + 0 = orbitCount g2 + 0 at hOrb
  dsimp only [g1, g2] at hOrb
  have h1 := Pairing.two_mul_loopCount p
  have h2 := Pairing.two_mul_loopCount p.flip
  omega0

/-- Vertical reflection conjugates `capOp` into `cupOp`. -/
theorem Pairing.flip_capOp {n : Nat} (i : Fin (n - 1)) (p : Pairing n) :
    let r := Pairing.capOp i p
    Pairing.cupOp i p.flip = (r.1.flip, r.2) := by
  dsimp only
  unfold Pairing.capOp Pairing.cupOp Pairing.pairOp
  let a1 : Fin (2 * n) := ⟨2 * i.val + 1, by have := i.isLt; omega0⟩
  let b1 : Fin (2 * n) := ⟨2 * i.val + 3, by have := i.isLt; omega0⟩
  let a0 : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega0⟩
  let b0 : Fin (2 * n) := ⟨2 * i.val + 2, by have := i.isLt; omega0⟩
  have hFa0 : Pairing.flipBit a0 = a1 := by
    apply Fin.ext; unfold Pairing.flipBit; dsimp only [a0, a1]
    rw [dite_eq_left (by omega0 : (2 * i.val) % 2 = 0)]
  have hFb0 : Pairing.flipBit b0 = b1 := by
    apply Fin.ext; unfold Pairing.flipBit; dsimp only [b0, b1]
    rw [dite_eq_left (by omega0 : (2 * i.val + 2) % 2 = 0)]
  have hFa1 : Pairing.flipBit a1 = a0 := by rw [← hFa0, Pairing.flipBit_invol]
  have hFb1 : Pairing.flipBit b1 = b0 := by rw [← hFb0, Pairing.flipBit_invol]
  have hCond : p.flip.apply a0 = b0 ↔ p.apply a1 = b1 := by
    rw [Pairing.apply_flip, hFa0]
    constructor
    · intro h
      have h' := congrArg Pairing.flipBit h
      rw [Pairing.flipBit_invol, hFb0] at h'
      exact h'
    · intro h; rw [h, hFb1]
  by_cases h : p.apply a1 = b1
  · rw [dite_eq_left (hCond.mpr h), dite_eq_left h]
  · have h' : p.flip.apply a0 ≠ b0 := fun hEq => h (hCond.mp hEq)
    rw [dite_eq_right h', dite_eq_right h]
    congr 1
    apply Pairing.ext; intro k
    dsimp only
    rw [Pairing.apply_splice, Pairing.apply_flip (p.splice _ _ _ _), Pairing.apply_splice]
    have hSwap : ∀ (u v : Fin (2 * n)), Pairing.flipBit u = v →
        (k = u ↔ Pairing.flipBit k = v) := by
      intro u v huv
      constructor
      · intro hk; rw [hk, huv]
      · intro hk
        have h1 := congrArg Pairing.flipBit hk
        rw [Pairing.flipBit_invol, ← huv, Pairing.flipBit_invol] at h1
        exact h1
    by_cases k1 : k = a0
    · rw [ite_eq_left k1, ite_eq_left ((hSwap a0 a1 hFa0).mp k1), hFb1]
    · rw [ite_eq_right k1, ite_eq_right (fun hk => k1 ((hSwap a0 a1 hFa0).mpr hk))]
      by_cases k2 : k = b0
      · rw [ite_eq_left k2, ite_eq_left ((hSwap b0 b1 hFb0).mp k2), hFa1]
      · rw [ite_eq_right k2, ite_eq_right (fun hk => k2 ((hSwap b0 b1 hFb0).mpr hk))]
        have hPA : Pairing.flipBit (p.flip.apply a0) = p.apply a1 := by
          rw [Pairing.apply_flip, hFa0, Pairing.flipBit_invol]
        have hPB : Pairing.flipBit (p.flip.apply b0) = p.apply b1 := by
          rw [Pairing.apply_flip, hFb0, Pairing.flipBit_invol]
        by_cases k3 : k = p.flip.apply a0
        · rw [ite_eq_left k3, ite_eq_left ((hSwap _ _ hPA).mp k3), Pairing.apply_flip, hFb0]
        · rw [ite_eq_right k3, ite_eq_right (fun hk => k3 ((hSwap _ _ hPA).mpr hk))]
          by_cases k4 : k = p.flip.apply b0
          · rw [ite_eq_left k4, ite_eq_left ((hSwap _ _ hPB).mp k4), Pairing.apply_flip, hFa0]
          · rw [ite_eq_right k4, ite_eq_right (fun hk => k4 ((hSwap _ _ hPB).mpr hk)),
                Pairing.apply_flip]


end

end Purelib.Topology.Knot.Braid.TemperleyLieb.Pairings
