module

public import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Polynomial.Laurent.Integer
public import Purelib.Topology.Knot.Diagram.Basic
public import Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits
import Purelib.Data.Fin.Cardinality
import Purelib.Tactic.QuotientFreeOmega

/-!
# Kauffman bracket state-sum invariant of planar link diagrams

Defines the Kauffman loop scalar `kauffmanD = -A² - A⁻²`, writhe normalization
`negA3Pow w = (-A³)^w`, and the executable Kauffman bracket `bracket : LinkDiagram → LaurentInt`
by summing over all `2 ^ crossings` smoothing states of a planar link diagram. Proves diagram
isomorphism invariance, unknot/unlink formulas, trivial-circle multiplication, mirror inversion
`bracket D.mirror = invertVar (bracket D)`, and disjoint-union multiplicativity.
-/

namespace Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.Fin.Bijection.Basic
open Purelib.Data.List
open Purelib.Polynomial.Laurent.Integer
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Diagram.Basic
open Purelib.Topology.Knot.Invariants.KauffmanBracket.Orbits

public section

/-! ## Kauffman loop value `d = -A² - A⁻²` and writhe factor `(-A³)^w` -/

/-- The Kauffman loop value `d = -A² - A⁻²`. -/
@[expose] def kauffmanD : LaurentInt :=
  add (monomial (-1) (-2)) (monomial (-1) 2)

/-- The Kauffman loop value is invariant under `A ↦ A⁻¹`. -/
theorem invertVar_kauffmanD : invertVar kauffmanD = kauffmanD := by
  unfold kauffmanD
  rw [invertVar_add, invertVar_monomial, invertVar_monomial, add_comm]
  rfl

/-- Signed writhe normalization factor `(-A³)^w = (-1)^w · A^{3w}`. -/
@[expose] def negA3Pow (w : Int) : LaurentInt :=
  let sign : Int := if w % 2 = 0 then 1 else -1
  monomial sign (3 * w)

/-- `negA3Pow 0 = 1`. -/
theorem negA3Pow_zero : negA3Pow 0 = one := rfl

/-- `negA3Pow 1 = -A³`. -/
theorem negA3Pow_one : negA3Pow 1 = monomial (-1) 3 := rfl

/-- `negA3Pow (-1) = -A⁻³`. -/
theorem negA3Pow_neg_one : negA3Pow (-1) = monomial (-1) (-3) := rfl

/-- Multiplicativity of `(-A³)^w`. -/
theorem negA3Pow_add (a b : Int) : mul (negA3Pow a) (negA3Pow b) = negA3Pow (a + b) := by
  unfold negA3Pow
  dsimp only
  rw [monomial_mul_monomial]
  have hExp : 3 * a + 3 * b = 3 * (a + b) := by omega0
  have hSign : (if a % 2 = 0 then (1 : Int) else -1) * (if b % 2 = 0 then 1 else -1) =
      if (a + b) % 2 = 0 then 1 else -1 := by
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (by omega0)]; rfl
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right (by omega0)]; rfl
    · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right (by omega0)]; rfl
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left (by omega0)]; rfl
  rw [hExp, hSign]

/-- Variable inversion sends `(-A³)^w` to `(-A³)^{-w}`. -/
theorem invertVar_negA3Pow (w : Int) : invertVar (negA3Pow w) = negA3Pow (-w) := by
  unfold negA3Pow
  dsimp only
  rw [invertVar_monomial]
  have hExp : -(3 * w) = 3 * -w := by omega0
  have hSign : (if w % 2 = 0 then (1 : Int) else -1) = if (-w) % 2 = 0 then 1 else -1 := by
    by_cases hw : w % 2 = 0
    · rw [ite_eq_left hw, ite_eq_left (by omega0)]
    · rw [ite_eq_right hw, ite_eq_right (by omega0)]
  rw [hExp, hSign]

/-- Support of `kauffmanD` lies in `[-2, 2]`. -/
theorem hasSupportIn_kauffmanD : HasSupportIn kauffmanD (-2) 2 :=
  hasSupportIn_add (hasSupportIn_monomial (fun _ => by omega0) (fun _ => by omega0))
    (hasSupportIn_monomial (fun _ => by omega0) (fun _ => by omega0))

/-- Support of `kauffmanD ^ n` lies in `[-(2*n), 2*n]`. -/
theorem hasSupportIn_kauffmanD_pow (n : Nat) :
    HasSupportIn (pow kauffmanD n) (-(2 * Int.ofNat n)) (2 * Int.ofNat n) := by
  induction n with
  | zero =>
      intro e he
      rw [pow_zero, coeff_one] at he
      by_cases h0 : (0 : Int) = e
      · subst h0
        change -(2 * (0 : Int)) ≤ 0 ∧ (0 : Int) ≤ 2 * 0
        exact ⟨by omega0, by omega0⟩
      · rw [ite_eq_right h0] at he; exact False.elim (he rfl)
  | succ n ih =>
      rw [pow_succ]
      have hMul := hasSupportIn_mul hasSupportIn_kauffmanD ih
      intro e he
      have ⟨h1, h2⟩ := hMul e he
      have hNat : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hNat]
      exact ⟨by omega0, by omega0⟩

/-! ## Half-edge involutions and state-sum Kauffman bracket -/

/-- Incoming half-edge of port `p` (`2 * p`). -/
@[expose] def inHalf {c : Nat} (p : Fin (2 * c)) : Fin (4 * c) :=
  ⟨2 * p.val, by have := p.isLt; omega0⟩

/-- Outgoing half-edge of port `p` (`2 * p + 1`). -/
@[expose] def outHalf {c : Nat} (p : Fin (2 * c)) : Fin (4 * c) :=
  ⟨2 * p.val + 1, by have := p.isLt; omega0⟩

/-- Fixed-point-free edge involution pairing `out(p) ↔ in(D.glue.forward p)`. -/
@[expose] def edgeInvFwd (D : LinkDiagram) (h : Fin (4 * D.crossings)) : Fin (4 * D.crossings) :=
  let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
  if h.val % 2 = 0 then
    outHalf (D.glue.backward p)
  else
    inHalf (D.glue.forward p)

/-- Evaluation of `edgeInvFwd` on an incoming half-edge. -/
theorem edgeInvFwd_in (D : LinkDiagram) (p : Fin (2 * D.crossings)) :
    edgeInvFwd D (inHalf p) = outHalf (D.glue.backward p) := by
  unfold edgeInvFwd inHalf
  have hMod : (2 * p.val) % 2 = 0 := by omega0
  have hDiv : (⟨(2 * p.val) / 2, by have := p.isLt; omega0⟩ : Fin (2 * D.crossings)) = p :=
    Fin.ext (by change (2 * p.val) / 2 = p.val; omega0)
  dsimp only
  rw [ite_eq_left hMod, hDiv]

/-- Evaluation of `edgeInvFwd` on an outgoing half-edge. -/
theorem edgeInvFwd_out (D : LinkDiagram) (p : Fin (2 * D.crossings)) :
    edgeInvFwd D (outHalf p) = inHalf (D.glue.forward p) := by
  unfold edgeInvFwd outHalf
  have hMod : (2 * p.val + 1) % 2 ≠ 0 := by omega0
  have hDiv : (⟨(2 * p.val + 1) / 2, by have := p.isLt; omega0⟩ : Fin (2 * D.crossings)) = p :=
    Fin.ext (by change (2 * p.val + 1) / 2 = p.val; omega0)
  dsimp only
  rw [ite_eq_right hMod, hDiv]

/-- `edgeInvFwd` is an involution. -/
theorem edgeInvFwd_inv (D : LinkDiagram) (h : Fin (4 * D.crossings)) :
    edgeInvFwd D (edgeInvFwd D h) = h := by
  let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
  by_cases hEven : h.val % 2 = 0
  · have hEq : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
    rw [hEq, edgeInvFwd_in, edgeInvFwd_out, D.glue.forward_backward]
  · have hEq : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
    rw [hEq, edgeInvFwd_out, edgeInvFwd_in, D.glue.backward_forward]

/-- Fixed-point-free edge involution on `Fin (4 * D.crossings)`. -/
@[expose] def edgeInv (D : LinkDiagram) : Bijection (4 * D.crossings) (4 * D.crossings) where
  forward := edgeInvFwd D
  backward := edgeInvFwd D
  backward_forward := edgeInvFwd_inv D
  forward_backward := edgeInvFwd_inv D

/-- `edgeInv` is fixed-point-free. -/
theorem edgeInv_fpf (D : LinkDiagram) (h : Fin (4 * D.crossings)) :
    (edgeInv D).forward h ≠ h := by
  intro hEq
  let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
  by_cases hEven : h.val % 2 = 0
  · have hIn : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
    rw [hIn] at hEq
    change edgeInvFwd D (inHalf p) = inHalf p at hEq
    rw [edgeInvFwd_in] at hEq
    have hVal := congrArg Fin.val hEq
    change 2 * (D.glue.backward p).val + 1 = 2 * p.val at hVal
    omega0
  · have hOut : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
    rw [hOut] at hEq
    change edgeInvFwd D (outHalf p) = outHalf p at hEq
    rw [edgeInvFwd_out] at hEq
    have hVal := congrArg Fin.val hEq
    change 2 * (D.glue.forward p).val = 2 * p.val + 1 at hVal
    omega0

/-- Determines whether smoothing state `b` (`false` = `A`, `true` = `B`) at a crossing of
sign `sign` is the oriented smoothing (`true`) or the unoriented smoothing (`false`). -/
@[expose] def isOrientedSmoothing (sign : CrossingSign) (b : Bool) : Bool :=
  match sign, b with
  | .positive, false => true
  | .positive, true => false
  | .negative, false => false
  | .negative, true => true

/-- Local 4-port smoothing permutation on `{0, 1, 2, 3}` for oriented (`true`) or unoriented (`false`) smoothing. -/
@[expose] def smoothOffset (oriented : Bool) (r : Nat) : Nat :=
  if oriented then
    if r = 0 then 3 else if r = 3 then 0 else if r = 1 then 2 else 1
  else
    if r = 0 then 2 else if r = 2 then 0 else if r = 1 then 3 else 1

/-- `smoothOffset` always returns a half-edge offset in `{0, 1, 2, 3}`. -/
theorem smoothOffset_lt (oriented : Bool) (r : Nat) : smoothOffset oriented r < 4 := by
  unfold smoothOffset
  cases oriented with
  | true =>
      by_cases h0 : r = 0
      · rw [ite_eq_left rfl, ite_eq_left h0]; omega0
      · by_cases h3 : r = 3
        · rw [ite_eq_left rfl, ite_eq_right h0, ite_eq_left h3]; omega0
        · by_cases h1 : r = 1
          · rw [ite_eq_left rfl, ite_eq_right h0, ite_eq_right h3, ite_eq_left h1]; omega0
          · rw [ite_eq_left rfl, ite_eq_right h0, ite_eq_right h3, ite_eq_right h1]; omega0
  | false =>
      by_cases h0 : r = 0
      · rw [ite_eq_right (by decide : false ≠ true), ite_eq_left h0]; omega0
      · by_cases h2 : r = 2
        · rw [ite_eq_right (by decide : false ≠ true), ite_eq_right h0, ite_eq_left h2]; omega0
        · by_cases h1 : r = 1
          · rw [ite_eq_right (by decide : false ≠ true), ite_eq_right h0, ite_eq_right h2, ite_eq_left h1]; omega0
          · rw [ite_eq_right (by decide : false ≠ true), ite_eq_right h0, ite_eq_right h2, ite_eq_right h1]; omega0

private theorem smoothOffset_inv (oriented : Bool) (r : Nat) (hr : r < 4) :
    smoothOffset oriented (smoothOffset oriented r) = r := by
  cases oriented <;> (
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | r + 4, hr => exact False.elim (by omega0))

private theorem smoothOffset_ne (oriented : Bool) (r : Nat) (hr : r < 4) :
    smoothOffset oriented r ≠ r := by
  cases oriented <;> (
    match r, hr with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | r + 4, hr => exact False.elim (by omega0))

/-- Fixed-point-free smoothing involution on `Fin (4 * D.crossings)` for state `s : Fin c → Bool`. -/
@[expose] def smoothInvFwd (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (h : Fin (4 * D.crossings)) : Fin (4 * D.crossings) :=
  let c : Fin D.crossings := ⟨h.val / 4, by have := h.isLt; omega0⟩
  let r := h.val % 4
  let r' := smoothOffset (isOrientedSmoothing (D.signs c) (s c)) r
  ⟨4 * c.val + r', by have hc := c.isLt; have hr' := smoothOffset_lt (isOrientedSmoothing (D.signs c) (s c)) r; omega0⟩

/-- Explicit value of `smoothInvFwd` on half-edge `4 * c + r` (`r < 4`). -/
theorem smoothInvFwd_eval (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (c : Fin D.crossings) (r : Nat) (hr : r < 4) :
    (smoothInvFwd D s ⟨4 * c.val + r, by have := c.isLt; omega0⟩).val =
      4 * c.val + smoothOffset (isOrientedSmoothing (D.signs c) (s c)) r := by
  unfold smoothInvFwd
  have hDiv : (4 * c.val + r) / 4 = c.val := by omega0
  have hMod : (4 * c.val + r) % 4 = r := by omega0
  have hC : (⟨(4 * c.val + r) / 4, by have := c.isLt; omega0⟩ : Fin D.crossings) = c :=
    Fin.ext (by change (4 * c.val + r) / 4 = c.val; omega0)
  dsimp only
  rw [hC, hMod, hDiv]

/-- Pointwise congruence for `smoothInvFwd`. -/
theorem smoothInvFwd_congr (D : LinkDiagram) {s₁ s₂ : Fin D.crossings → Bool}
    (hEq : ∀ i, s₁ i = s₂ i) (h : Fin (4 * D.crossings)) :
    smoothInvFwd D s₁ h = smoothInvFwd D s₂ h := by
  apply Fin.ext
  let c : Fin D.crossings := ⟨h.val / 4, by have := h.isLt; omega0⟩
  let r := h.val % 4
  have hr : r < 4 := by omega0
  have hSub : h = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
    Fin.ext (by change h.val = 4 * (h.val / 4) + h.val % 4; omega0)
  rw [hSub, smoothInvFwd_eval D s₁ c r hr, smoothInvFwd_eval D s₂ c r hr, hEq c]

/-- `smoothInvFwd` is an involution. -/
theorem smoothInvFwd_inv (D : LinkDiagram) (s : Fin D.crossings → Bool)
    (h : Fin (4 * D.crossings)) :
    smoothInvFwd D s (smoothInvFwd D s h) = h := by
  let c : Fin D.crossings := ⟨h.val / 4, by have := h.isLt; omega0⟩
  let r := h.val % 4
  have hr : r < 4 := by omega0
  have hEq : h = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
    Fin.ext (by change h.val = 4 * (h.val / 4) + h.val % 4; omega0)
  rw [hEq]
  let ori := isOrientedSmoothing (D.signs c) (s c)
  have hStep : smoothInvFwd D s ⟨4 * c.val + r, by have := c.isLt; omega0⟩ =
      ⟨4 * c.val + smoothOffset ori r, by have := c.isLt; have := smoothOffset_lt ori r; omega0⟩ :=
    Fin.ext (smoothInvFwd_eval D s c r hr)
  rw [hStep]
  apply Fin.ext
  rw [smoothInvFwd_eval D s c (smoothOffset ori r) (smoothOffset_lt ori r), smoothOffset_inv ori r hr]

/-- Fixed-point-free smoothing involution on `Fin (4 * D.crossings)`. -/
@[expose] def smoothInv (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    Bijection (4 * D.crossings) (4 * D.crossings) where
  forward := smoothInvFwd D s
  backward := smoothInvFwd D s
  backward_forward := smoothInvFwd_inv D s
  forward_backward := smoothInvFwd_inv D s

/-- `smoothInv` is fixed-point-free. -/
theorem smoothInv_fpf (D : LinkDiagram) (s : Fin D.crossings → Bool) (h : Fin (4 * D.crossings)) :
    (smoothInv D s).forward h ≠ h := by
  intro hEq
  let c : Fin D.crossings := ⟨h.val / 4, by have := h.isLt; omega0⟩
  let r := h.val % 4
  have hr : r < 4 := by omega0
  have hSub : h = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
    Fin.ext (by change h.val = 4 * (h.val / 4) + h.val % 4; omega0)
  rw [hSub] at hEq
  have hVal := congrArg Fin.val hEq
  change (smoothInvFwd D s ⟨4 * c.val + r, _⟩).val = 4 * c.val + r at hVal
  rw [smoothInvFwd_eval D s c r hr] at hVal
  have hNe := smoothOffset_ne (isOrientedSmoothing (D.signs c) (s c)) r hr
  omega0

/-- The state-circle step bijection `smoothInv ∘ edgeInv` on `Fin (4 * D.crossings)`. -/
@[expose] def stateStep (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    Bijection (4 * D.crossings) (4 * D.crossings) :=
  Bijection.comp (smoothInv D s) (edgeInv D)

/-- Every `stateStep` has an even number of orbits (`2 * stateCircles`). -/
theorem stateStep_orbitCount_even (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    orbitCount (stateStep D s) % 2 = 0 :=
  involutions_orbitCount_even (smoothInv D s) (edgeInv D)
    (smoothInvFwd_inv D s) (edgeInvFwd_inv D)
    (smoothInv_fpf D s) (edgeInv_fpf D)

/-- Number of crossing-bearing smoothing circles in state `s` (`orbitCount (stateStep D s) / 2`). -/
@[expose] def stateCircles (D : LinkDiagram) (s : Fin D.crossings → Bool) : Nat :=
  orbitCount (stateStep D s) / 2

/-- Exact doubling relation `2 * stateCircles D s = orbitCount (stateStep D s)`. -/
theorem two_mul_stateCircles (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    2 * stateCircles D s = orbitCount (stateStep D s) := by
  have hEven := stateStep_orbitCount_even D s
  unfold stateCircles
  omega0

/-- Any `OrbitBridge` between two `stateStep` bijections transfers `stateCircles` directly. -/
theorem stateCircles_of_bridge {D₁ D₂ : LinkDiagram}
    {s₁ : Fin D₁.crossings → Bool} {s₂ : Fin D₂.crossings → Bool} {L₁ L₂ : Nat}
    (B : OrbitBridge (stateStep D₁ s₁) (stateStep D₂ s₂) (2 * L₁) (2 * L₂)) :
    stateCircles D₁ s₁ + L₂ = stateCircles D₂ s₂ + L₁ := by
  have hOrb := orbitCount_of_bridge B
  have h1 := two_mul_stateCircles D₁ s₁
  have h2 := two_mul_stateCircles D₂ s₂
  omega0

/-- Every crossing-bearing diagram has at least 1 smoothing circle in every state. -/
theorem stateCircles_pos_of_crossings_pos (D : LinkDiagram) (hPos : 0 < D.crossings)
    (s : Fin D.crossings → Bool) : 0 < stateCircles D s := by
  have hL := canonicalOrbitLabeling (stateStep D s)
  have hLt := (hL.label ⟨0, by omega0⟩).isLt
  have hTwo := two_mul_stateCircles D s
  omega0

/-- Every smoothing state has at most `2 * D.crossings` crossing-bearing circles. -/
theorem stateCircles_le (D : LinkDiagram) (s : Fin D.crossings → Bool) :
    stateCircles D s ≤ 2 * D.crossings := by
  let L := canonicalOrbitLabeling (stateStep D s)
  have hInj : Function.Injective (pickRep L) := by
    intro a b hEq
    have ha := pickRep_spec L a
    have hb := pickRep_spec L b
    rw [hEq] at ha
    exact ha.symm.trans hb
  have hCard : orbitCount (stateStep D s) ≤ 4 * D.crossings :=
    Cardinality.fin_card_le_of_injective_direct (pickRep L) hInj
  have hTwo := two_mul_stateCircles D s
  omega0

/-- Pointwise congruence for `stateCircles`. -/
theorem stateCircles_congr (D : LinkDiagram) {s₁ s₂ : Fin D.crossings → Bool}
    (hEq : ∀ i, s₁ i = s₂ i) : stateCircles D s₁ = stateCircles D s₂ := by
  unfold stateCircles
  exact congrArg (· / 2) (orbitCount_same (fun h => smoothInvFwd_congr D hEq _))

/-- Total circle count of state `s`, including crossing-free trivial circles. -/
@[expose] def totalCircles (D : LinkDiagram) (s : Fin D.crossings → Bool) : Nat :=
  D.trivialCircles + stateCircles D s

/-- Signed `A`-exponent of a smoothing state: `+1` per `A`-smoothing (`false`), `-1` per `B`-smoothing (`true`). -/
@[expose] def stateExp : (n : Nat) → (Fin n → Bool) → Int
  | 0, _ => 0
  | n + 1, s => stateExp n (fun i => s i.castSucc) + if s (Fin.last n) then -1 else 1

/-- Pointwise congruence for `stateExp`. -/
theorem stateExp_congr :
    ∀ {n : Nat} {s₁ s₂ : Fin n → Bool}, (∀ i, s₁ i = s₂ i) → stateExp n s₁ = stateExp n s₂
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
      change stateExp n _ + _ = stateExp n _ + _
      rw [stateExp_congr (fun i => h i.castSucc), h (Fin.last n)]

/-- Negating every bit negates `stateExp`. -/
theorem stateExp_flip_all :
    ∀ {n : Nat} (s : Fin n → Bool), stateExp n (fun i => !(s i)) = -(stateExp n s)
  | 0, _ => rfl
  | n + 1, s => by
      change stateExp n (fun i => !(s i.castSucc)) + (if !(s (Fin.last n)) then -1 else 1) =
        -(stateExp n (fun i => s i.castSucc) + (if s (Fin.last n) then -1 else 1))
      cases s (Fin.last n) with
      | false =>
          change stateExp n (fun i => !(s i.castSucc)) + (if true = true then -1 else 1) =
            -(stateExp n (fun i => s i.castSucc) + (if false = true then -1 else 1))
          rw [stateExp_flip_all (fun i => s i.castSucc),
              ite_eq_left rfl, ite_eq_right (by decide : false ≠ true)]
          omega0
      | true =>
          change stateExp n (fun i => !(s i.castSucc)) + (if false = true then -1 else 1) =
            -(stateExp n (fun i => s i.castSucc) + (if true = true then -1 else 1))
          rw [stateExp_flip_all (fun i => s i.castSucc),
              ite_eq_right (by decide : false ≠ true), ite_eq_left rfl]
          omega0

/-- Bounds `-n ≤ stateExp n s ≤ n`. -/
theorem stateExp_bounds :
    ∀ {n : Nat} (s : Fin n → Bool), -(Int.ofNat n) ≤ stateExp n s ∧ stateExp n s ≤ Int.ofNat n
  | 0, _ => by change -(0 : Int) ≤ 0 ∧ (0 : Int) ≤ 0; exact ⟨by omega0, by omega0⟩
  | n + 1, s => by
      have ⟨hLo, hHi⟩ := stateExp_bounds (fun i => s i.castSucc)
      change -(Int.ofNat (n + 1)) ≤ stateExp n (fun i => s i.castSucc) + (if s (Fin.last n) then -1 else 1) ∧
        stateExp n (fun i => s i.castSucc) + (if s (Fin.last n) then -1 else 1) ≤ Int.ofNat (n + 1)
      have hNat : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hNat]
      cases s (Fin.last n) with
      | false =>
          rw [ite_eq_right (by decide : false ≠ true)]
          exact ⟨by omega0, by omega0⟩
      | true =>
          rw [ite_eq_left rfl]
          exact ⟨by omega0, by omega0⟩

/-- Single-state Kauffman bracket contribution `A^{a(s) - b(s)} · d^{totalCircles(s) - 1}`. -/
@[expose] def stateTerm (D : LinkDiagram) (s : Fin D.crossings → Bool) : LaurentInt :=
  mul (varPow (stateExp D.crossings s)) (pow kauffmanD (totalCircles D s - 1))

/-- Pointwise congruence for `stateTerm`. -/
theorem stateTerm_congr (D : LinkDiagram) {s₁ s₂ : Fin D.crossings → Bool}
    (hEq : ∀ i, s₁ i = s₂ i) : stateTerm D s₁ = stateTerm D s₂ := by
  unfold stateTerm totalCircles
  rw [stateExp_congr hEq, stateCircles_congr D hEq]

/-- Extend a boolean assignment on `Fin n` by one final bit `b`. -/
@[expose] def snocBool {n : Nat} (s : Fin n → Bool) (b : Bool) (i : Fin (n + 1)) : Bool :=
  if h : i.val < n then s ⟨i.val, h⟩ else b

/-- `snocBool` agrees with `s` on `i.castSucc`. -/
theorem snocBool_castSucc {n : Nat} (s : Fin n → Bool) (b : Bool) (i : Fin n) :
    snocBool s b i.castSucc = s i :=
  dite_eq_left i.isLt

/-- `snocBool` returns `b` at `Fin.last n`. -/
theorem snocBool_last {n : Nat} (s : Fin n → Bool) (b : Bool) :
    snocBool s b (Fin.last n) = b :=
  dite_eq_right (Nat.lt_irrefl n)

/-- `stateExp` on `snocBool s b`. -/
theorem stateExp_snocBool {n : Nat} (s : Fin n → Bool) (b : Bool) :
    stateExp (n + 1) (snocBool s b) = stateExp n s + if b then -1 else 1 := by
  change stateExp n (fun i => snocBool s b i.castSucc) + (if snocBool s b (Fin.last n) then -1 else 1) = _
  rw [stateExp_congr (snocBool_castSucc s b), snocBool_last]

/-- Structurally recursive sum over all `2 ^ n` boolean smoothing states on `Fin n`. -/
@[expose] def sumStates : (n : Nat) → ((Fin n → Bool) → LaurentInt) → LaurentInt
  | 0, f => f (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | n + 1, f =>
      add (sumStates n (fun s => f (snocBool s false)))
          (sumStates n (fun s => f (snocBool s true)))

/-- Executable Kauffman bracket `⟨D⟩ ∈ ℤ[A, A⁻¹]` of an oriented planar link diagram. -/
@[expose] def bracket (D : LinkDiagram) : LaurentInt :=
  sumStates D.crossings (stateTerm D)

/-! ## `sumStates` algebraic combinators -/

/-- Pointwise congruence for `sumStates`. -/
theorem sumStates_congr :
    ∀ {n : Nat} {f g : (Fin n → Bool) → LaurentInt},
      (∀ s, f s = g s) → sumStates n f = sumStates n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
      change add (sumStates n _) (sumStates n _) = add (sumStates n _) (sumStates n _)
      rw [sumStates_congr (fun s => h (snocBool s false)),
          sumStates_congr (fun s => h (snocBool s true))]

/-- `sumStates` is additive. -/
theorem sumStates_add :
    ∀ {n : Nat} (f g : (Fin n → Bool) → LaurentInt),
      sumStates n (fun s => add (f s) (g s)) = add (sumStates n f) (sumStates n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
      change add (sumStates n (fun s => add (f (snocBool s false)) (g (snocBool s false))))
          (sumStates n (fun s => add (f (snocBool s true)) (g (snocBool s true)))) =
        add (add (sumStates n _) (sumStates n _)) (add (sumStates n _) (sumStates n _))
      rw [sumStates_add, sumStates_add]
      rw [add_assoc, ← add_assoc (sumStates n (fun s => g (snocBool s false))),
          add_comm (sumStates n (fun s => g (snocBool s false))),
          add_assoc (sumStates n (fun s => f (snocBool s true))), ← add_assoc]

/-- `sumStates` of constant `zero` is `zero`. -/
theorem sumStates_zero : ∀ n : Nat, sumStates n (fun _ => zero) = zero
  | 0 => rfl
  | n + 1 => by
      change add (sumStates n (fun _ => zero)) (sumStates n (fun _ => zero)) = zero
      rw [sumStates_zero n, add_zero]

/-- Factoring a constant Laurent polynomial out on the left of `sumStates`. -/
theorem sumStates_mul_left :
    ∀ {n : Nat} (c : LaurentInt) (f : (Fin n → Bool) → LaurentInt),
      sumStates n (fun s => mul c (f s)) = mul c (sumStates n f)
  | 0, _, _ => rfl
  | n + 1, c, f => by
      change add (sumStates n (fun s => mul c (f (snocBool s false))))
          (sumStates n (fun s => mul c (f (snocBool s true)))) =
        mul c (add (sumStates n _) (sumStates n _))
      rw [sumStates_mul_left, sumStates_mul_left, ← mul_add]

/-- Variable inversion distributes through `sumStates`. -/
theorem invertVar_sumStates :
    ∀ {n : Nat} (f : (Fin n → Bool) → LaurentInt),
      invertVar (sumStates n f) = sumStates n (fun s => invertVar (f s))
  | 0, _ => rfl
  | n + 1, f => by
      change invertVar (add (sumStates n _) (sumStates n _)) = add (sumStates n _) (sumStates n _)
      rw [invertVar_add, invertVar_sumStates, invertVar_sumStates]

/-- Complementing every bit preserves `sumStates` for pointwise-extensional functions. -/
theorem sumStates_flip_all :
    ∀ {n : Nat} {f : (Fin n → Bool) → LaurentInt},
      (∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → f s₁ = f s₂) →
      sumStates n (fun s => f (fun i => !(s i))) = sumStates n f
  | 0, _, hCong => hCong _ _ (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | n + 1, f, hCong => by
      change add (sumStates n (fun s => f (fun i => !(snocBool s false i))))
          (sumStates n (fun s => f (fun i => !(snocBool s true i)))) =
        add (sumStates n (fun s => f (snocBool s false)))
          (sumStates n (fun s => f (snocBool s true)))
      have hStep : ∀ (b : Bool),
          sumStates n (fun s => f (fun i => !(snocBool s b i))) =
            sumStates n (fun s => f (snocBool s (!b))) := by
        intro b
        have hEq : sumStates n (fun s => f (fun i => !(snocBool s b i))) =
            sumStates n (fun s => f (snocBool (fun j => !(s j)) (!b))) :=
          sumStates_congr (fun s => hCong _ _ (fun i => by
            unfold snocBool
            by_cases hi : i.val < n
            · rw [dite_eq_left hi, dite_eq_left hi]
            · rw [dite_eq_right hi, dite_eq_right hi]))
        rw [hEq]
        exact sumStates_flip_all (f := fun s => f (snocBool s (!b))) (fun s₁ s₂ hS => hCong _ _ (fun i => by
          change (if h : i.val < n then s₁ ⟨i.val, h⟩ else !b) = if h : i.val < n then s₂ ⟨i.val, h⟩ else !b
          by_cases hi : i.val < n
          · rw [dite_eq_left hi, dite_eq_left hi]; exact hS ⟨i.val, hi⟩
          · rw [dite_eq_right hi, dite_eq_right hi]))
      rw [hStep false, hStep true, add_comm]
      rfl

/-- Flipping a single bit `k` preserves `sumStates` for pointwise-extensional functions. -/
theorem sumStates_flip_bit :
    ∀ {n : Nat} (k : Fin n) {f : (Fin n → Bool) → LaurentInt},
      (∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → f s₁ = f s₂) →
      sumStates n (fun s => f (fun i => if i = k then !(s i) else s i)) = sumStates n f
  | 0, k, _, _ => False.elim (Nat.not_lt_zero k.val k.isLt)
  | n + 1, k, f, hCong => by
      change add (sumStates n (fun s => f (fun i => if i = k then !(snocBool s false i) else snocBool s false i)))
          (sumStates n (fun s => f (fun i => if i = k then !(snocBool s true i) else snocBool s true i))) =
        add (sumStates n (fun s => f (snocBool s false)))
          (sumStates n (fun s => f (snocBool s true)))
      by_cases hk : k.val < n
      · let k' : Fin n := ⟨k.val, hk⟩
        have hBranch : ∀ (b : Bool),
            sumStates n (fun s => f (fun i => if i = k then !(snocBool s b i) else snocBool s b i)) =
              sumStates n (fun s => f (snocBool s b)) := by
          intro b
          have hEq : sumStates n (fun s => f (fun i => if i = k then !(snocBool s b i) else snocBool s b i)) =
              sumStates n (fun s => f (snocBool (fun j => if j = k' then !(s j) else s j) b)) :=
            sumStates_congr (fun s => hCong _ _ (fun i => by
              unfold snocBool
              by_cases hi : i.val < n
              · by_cases hik : i = k
                · have hik' : (⟨i.val, hi⟩ : Fin n) = k' := Fin.ext (by have hv := congrArg Fin.val hik; exact hv)
                  rw [ite_eq_left hik, dite_eq_left hi, dite_eq_left hi]
                  dsimp only
                  rw [ite_eq_left hik']
                · have hik' : (⟨i.val, hi⟩ : Fin n) ≠ k' :=
                    fun h => hik (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
                  rw [ite_eq_right hik, dite_eq_left hi, dite_eq_left hi]
                  dsimp only
                  rw [ite_eq_right hik']
              · have hik : i ≠ k := fun h => hi (h ▸ hk)
                rw [ite_eq_right hik, dite_eq_right hi, dite_eq_right hi]))
          rw [hEq]
          exact sumStates_flip_bit k' (f := fun s => f (snocBool s b)) (fun s₁ s₂ hS => hCong _ _ (fun i => by
            change (if h : i.val < n then s₁ ⟨i.val, h⟩ else b) = if h : i.val < n then s₂ ⟨i.val, h⟩ else b
            by_cases hi : i.val < n
            · rw [dite_eq_left hi, dite_eq_left hi]; exact hS ⟨i.val, hi⟩
            · rw [dite_eq_right hi, dite_eq_right hi]))
        rw [hBranch false, hBranch true]
      · have hkLast : k = Fin.last n := Fin.ext (by have := k.isLt; change k.val = n; omega0)
        subst hkLast
        have hBranch : ∀ (b : Bool),
            sumStates n (fun s => f (fun i => if i = Fin.last n then !(snocBool s b i) else snocBool s b i)) =
              sumStates n (fun s => f (snocBool s (!b))) := by
          intro b
          exact sumStates_congr (fun s => hCong _ _ (fun i => by
            unfold snocBool
            by_cases hi : i.val < n
            · have hNe : i ≠ Fin.last n := fun h => by have := congrArg Fin.val h; change i.val = n at this; omega0
              rw [ite_eq_right hNe, dite_eq_left hi, dite_eq_left hi]
            · have hEq : i = Fin.last n := Fin.ext (by have := i.isLt; change i.val = n; omega0)
              rw [ite_eq_left hEq, dite_eq_right hi, dite_eq_right hi]))
        rw [hBranch false, hBranch true, add_comm]
        rfl

/-- Splitting `sumStates` by the value of bit `k`. -/
theorem sumStates_split_bit {n : Nat} (k : Fin n) (f : (Fin n → Bool) → LaurentInt) :
    sumStates n f =
      add (sumStates n (fun s => if s k = false then f s else zero))
          (sumStates n (fun s => if s k = true then f s else zero)) := by
  rw [← sumStates_add]
  refine sumStates_congr (fun s => ?_)
  cases h : s k
  · rw [ite_eq_left rfl, ite_eq_right (by decide : false ≠ true), add_zero]
  · rw [ite_eq_right (by decide : true ≠ false), ite_eq_left rfl, zero_add]

/-- Swapping bit `k` with `Fin.last n` preserves `sumStates`. -/
private theorem sumStates_swapLast {n : Nat} (k : Fin (n + 1)) {f : (Fin (n + 1) → Bool) → LaurentInt}
    (hCong : ∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → f s₁ = f s₂) :
    sumStates (n + 1) (fun s => f (fun i =>
      if i = k then s (Fin.last n) else if i = Fin.last n then s k else s i)) =
      sumStates (n + 1) f := by
  by_cases hk : k.val < n
  · let k' : Fin n := ⟨k.val, hk⟩
    have hSwapBranch : ∀ (b1 b2 : Bool),
        sumStates n (fun s =>
          if s k' = b1 then f (fun i =>
            if i = k then snocBool s b2 (Fin.last n)
            else if i = Fin.last n then snocBool s b2 k
            else snocBool s b2 i) else zero) =
        sumStates n (fun s =>
          if s k' = b2 then f (snocBool s b1) else zero) := by
      intro b1 b2
      by_cases hEqB : b1 = b2
      · subst hEqB
        refine sumStates_congr (fun s => ?_)
        by_cases hsk : s k' = b1
        · rw [ite_eq_left hsk, ite_eq_left hsk]
          refine hCong _ _ (fun i => ?_)
          by_cases hik : i = k
          · rw [hik, ite_eq_left rfl, snocBool_last]
            have hK : snocBool s b1 k = s k' := dite_eq_left hk
            rw [hK, hsk]
          · rw [ite_eq_right hik]
            by_cases hil : i = Fin.last n
            · rw [hil, ite_eq_left rfl, snocBool_last]
              have hK : snocBool s b1 k = s k' := dite_eq_left hk
              rw [hK, hsk]
            · rw [ite_eq_right hil]
        · rw [ite_eq_right hsk, ite_eq_right hsk]
      · have hFlip := sumStates_flip_bit k' (f := fun s => if s k' = b2 then f (snocBool s b1) else zero)
          (fun s₁ s₂ hS => by
            rw [hS k']
            by_cases hsk : s₂ k' = b2
            · rw [ite_eq_left hsk, ite_eq_left hsk]
              exact hCong _ _ (fun i => by
                change (if h : i.val < n then s₁ ⟨i.val, h⟩ else b1) = if h : i.val < n then s₂ ⟨i.val, h⟩ else b1
                by_cases hi : i.val < n
                · rw [dite_eq_left hi, dite_eq_left hi]; exact hS ⟨i.val, hi⟩
                · rw [dite_eq_right hi, dite_eq_right hi])
            · rw [ite_eq_right hsk, ite_eq_right hsk])
        rw [← hFlip]
        refine sumStates_congr (fun s => ?_)
        have hNotB1 : (!b1) = b2 := by cases b1 <;> cases b2 <;> first | rfl | exact False.elim (hEqB rfl)
        dsimp only
        by_cases hsk : s k' = b1
        · have hFlipCond : (if k' = k' then !(s k') else s k') = b2 := by rw [ite_eq_left rfl, hsk, hNotB1]
          rw [ite_eq_left hsk, ite_eq_left hFlipCond]
          refine hCong _ _ (fun i => ?_)
          by_cases hik : i = k
          · subst hik
            rw [ite_eq_left rfl, snocBool_last]
            unfold snocBool
            rw [dite_eq_left hk]
            dsimp only
            rw [ite_eq_left rfl, hsk, hNotB1]
          · rw [ite_eq_right hik]
            by_cases hil : i = Fin.last n
            · subst hil
              rw [ite_eq_left rfl, snocBool_last]
              have hK : snocBool s b2 k = s k' := dite_eq_left hk
              rw [hK, hsk]
            · rw [ite_eq_right hil]
              have hiLt : i.val < n := by
                have := i.isLt
                have hNe : i.val ≠ n := fun h => hil (Fin.ext h)
                omega0
              unfold snocBool
              rw [dite_eq_left hiLt, dite_eq_left hiLt]
              have hNeK' : (⟨i.val, hiLt⟩ : Fin n) ≠ k' :=
                fun h => hik (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
              dsimp only
              rw [ite_eq_right hNeK']
        · have hFlipCond : (if k' = k' then !(s k') else s k') ≠ b2 := by
            rw [ite_eq_left rfl]
            cases hVal : s k' <;> cases b1 <;> cases b2 <;>
              first
              | exact False.elim (hsk hVal)
              | exact False.elim (hEqB rfl)
              | decide
          rw [ite_eq_right hsk, ite_eq_right hFlipCond]
    change add (sumStates n _) (sumStates n _) = add (sumStates n _) (sumStates n _)
    rw [sumStates_split_bit k' (fun s => f (fun i =>
          if i = k then snocBool s false (Fin.last n)
          else if i = Fin.last n then snocBool s false k
          else snocBool s false i)),
        sumStates_split_bit k' (fun s => f (fun i =>
          if i = k then snocBool s true (Fin.last n)
          else if i = Fin.last n then snocBool s true k
          else snocBool s true i)),
        sumStates_split_bit k' (fun s => f (snocBool s false)),
        sumStates_split_bit k' (fun s => f (snocBool s true)),
        hSwapBranch false false, hSwapBranch true false, hSwapBranch false true, hSwapBranch true true]
    rw [add_assoc, ← add_assoc (sumStates n (fun s => if s k' = false then f (snocBool s true) else zero)),
        add_comm (sumStates n (fun s => if s k' = false then f (snocBool s true) else zero)),
        add_assoc (sumStates n (fun s => if s k' = true then f (snocBool s false) else zero)), ← add_assoc]
  · have hkLast : k = Fin.last n := Fin.ext (by have := k.isLt; change k.val = n; omega0)
    subst hkLast
    refine sumStates_congr (fun s => hCong _ _ (fun i => ?_))
    by_cases hi : i = Fin.last n
    · subst hi; rw [ite_eq_left rfl]
    · rw [ite_eq_right hi, ite_eq_right hi]

/-- Any crossing-index permutation `σ : Bijection n n` preserves `sumStates` for pointwise-extensional functions. -/
theorem sumStates_perm :
    ∀ {n : Nat} (σ : Bijection n n) {f : (Fin n → Bool) → LaurentInt},
      (∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → f s₁ = f s₂) →
      sumStates n (fun s => f (fun i => s (σ.forward i))) = sumStates n f
  | 0, _, _, hCong => hCong _ _ (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | n + 1, σ, f, hCong => by
      let k : Fin (n + 1) := σ.forward (Fin.last n)
      let swFwd (i : Fin (n + 1)) : Fin (n + 1) :=
        if i = k then Fin.last n else if i = Fin.last n then k else i
      have swInv : ∀ i, swFwd (swFwd i) = i := by
        intro i
        unfold swFwd
        by_cases h1 : i = k
        · subst h1; rw [ite_eq_left rfl]
          by_cases h2 : Fin.last n = k
          · rw [ite_eq_left h2]; exact h2
          · rw [ite_eq_right h2, ite_eq_left rfl]
        · rw [ite_eq_right h1]
          by_cases h2 : i = Fin.last n
          · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      let τFwd (i : Fin (n + 1)) : Fin (n + 1) := swFwd (σ.forward i)
      let τBwd (j : Fin (n + 1)) : Fin (n + 1) := σ.backward (swFwd j)
      have hτLast : τFwd (Fin.last n) = Fin.last n := by
        unfold τFwd swFwd
        change (if k = k then Fin.last n else _) = Fin.last n
        rw [ite_eq_left rfl]
      have hτLt : ∀ i : Fin n, (τFwd i.castSucc).val < n := by
        intro i
        have hLt := (τFwd i.castSucc).isLt
        have hNe : τFwd i.castSucc ≠ Fin.last n := by
          intro hEq
          have h1 := congrArg swFwd hEq
          rw [swInv] at h1
          have h2 : swFwd (Fin.last n) = k := by
            unfold swFwd
            by_cases hk : Fin.last n = k
            · rw [ite_eq_left hk]; exact hk
            · rw [ite_eq_right hk, ite_eq_left rfl]
          rw [h2] at h1
          have h3 := congrArg σ.backward h1
          rw [σ.backward_forward, σ.backward_forward] at h3
          have hVal := congrArg Fin.val h3
          have hi := i.isLt
          change i.val = n at hVal
          omega0
        have hValNe : (τFwd i.castSucc).val ≠ n := fun h => hNe (Fin.ext h)
        omega0
      have hτBwdLt : ∀ j : Fin n, (τBwd j.castSucc).val < n := by
        intro j
        have hLt := (τBwd j.castSucc).isLt
        have hNe : τBwd j.castSucc ≠ Fin.last n := by
          intro hEq
          have h1 := congrArg σ.forward hEq
          rw [σ.forward_backward] at h1
          have h2 := congrArg swFwd h1
          rw [swInv] at h2
          have h3 : swFwd k = Fin.last n := by unfold swFwd; rw [ite_eq_left rfl]
          rw [h3] at h2
          have hVal := congrArg Fin.val h2
          have hj := j.isLt
          change j.val = n at hVal
          omega0
        have hValNe : (τBwd j.castSucc).val ≠ n := fun h => hNe (Fin.ext h)
        omega0
      let τ' : Bijection n n :=
        { forward := fun i => ⟨(τFwd i.castSucc).val, hτLt i⟩
          backward := fun j => ⟨(τBwd j.castSucc).val, hτBwdLt j⟩
          backward_forward := fun i => by
            apply Fin.ext
            change (σ.backward (swFwd ⟨(swFwd (σ.forward i.castSucc)).val, _⟩)).val = i.val
            have hCast : (⟨(swFwd (σ.forward i.castSucc)).val, by have := hτLt i; omega0⟩ : Fin (n + 1)) =
                swFwd (σ.forward i.castSucc) := Fin.ext rfl
            rw [hCast, swInv, σ.backward_forward]
            rfl
          forward_backward := fun j => by
            apply Fin.ext
            change (swFwd (σ.forward ⟨(σ.backward (swFwd j.castSucc)).val, _⟩)).val = j.val
            have hCast : (⟨(σ.backward (swFwd j.castSucc)).val, by have := hτBwdLt j; omega0⟩ : Fin (n + 1)) =
                σ.backward (swFwd j.castSucc) := Fin.ext rfl
            rw [hCast, σ.forward_backward, swInv]
            rfl }
      have hStep1 : sumStates (n + 1) (fun s => f (fun i => s (σ.forward i))) =
          sumStates (n + 1) (fun s => f (fun i => s (τFwd i))) := by
        rw [← sumStates_swapLast k (f := fun s => f (fun i => s (τFwd i)))
          (fun s₁ s₂ hS => hCong _ _ (fun i => hS (τFwd i)))]
        refine sumStates_congr (fun s => hCong _ _ (fun i => ?_))
        change s (σ.forward i) =
          (if τFwd i = k then s (Fin.last n) else if τFwd i = Fin.last n then s k else s (τFwd i))
        have hSw : (if τFwd i = k then s (Fin.last n) else if τFwd i = Fin.last n then s k else s (τFwd i)) =
            s (swFwd (τFwd i)) := by
          unfold swFwd
          by_cases h1 : τFwd i = k
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : τFwd i = Fin.last n
            · rw [ite_eq_left h2, ite_eq_left h2]
            · rw [ite_eq_right h2, ite_eq_right h2]
        rw [hSw]
        exact congrArg s (swInv (σ.forward i)).symm
      rw [hStep1]
      change add (sumStates n (fun s => f (fun i => snocBool s false (τFwd i))))
          (sumStates n (fun s => f (fun i => snocBool s true (τFwd i)))) =
        add (sumStates n (fun s => f (snocBool s false)))
          (sumStates n (fun s => f (snocBool s true)))
      have hBranch : ∀ (b : Bool),
          sumStates n (fun s => f (fun i => snocBool s b (τFwd i))) =
            sumStates n (fun s => f (snocBool s b)) := by
        intro b
        have hEq : sumStates n (fun s => f (fun i => snocBool s b (τFwd i))) =
            sumStates n (fun s => f (snocBool (fun j => s (τ'.forward j)) b)) :=
          sumStates_congr (fun s => hCong _ _ (fun i => by
            by_cases hi : i.val < n
            · let i' : Fin n := ⟨i.val, hi⟩
              have hiEq : i = i'.castSucc := Fin.ext rfl
              rw [hiEq]
              change (if h : (τFwd i'.castSucc).val < n then s ⟨(τFwd i'.castSucc).val, h⟩ else b) =
                if h : i'.castSucc.val < n then s (τ'.forward ⟨i'.castSucc.val, h⟩) else b
              rw [dite_eq_left (hτLt i'), dite_eq_left (show i'.castSucc.val < n from i'.isLt)]
              rfl
            · have hiLast : i = Fin.last n := Fin.ext (by have := i.isLt; change i.val = n; omega0)
              rw [hiLast, hτLast, snocBool_last, snocBool_last]))
        rw [hEq]
        exact sumStates_perm τ' (f := fun s => f (snocBool s b)) (fun s₁ s₂ hS => hCong _ _ (fun i => by
          change (if h : i.val < n then s₁ ⟨i.val, h⟩ else b) = if h : i.val < n then s₂ ⟨i.val, h⟩ else b
          by_cases hi : i.val < n
          · rw [dite_eq_left hi, dite_eq_left hi]; exact hS ⟨i.val, hi⟩
          · rw [dite_eq_right hi, dite_eq_right hi]))
      rw [hBranch false, hBranch true]

/-- Swapping bit `k` with `Fin.last n` preserves `stateExp`. -/
private theorem stateExp_swapLast {n : Nat} (k : Fin (n + 1)) (s : Fin (n + 1) → Bool) :
    stateExp (n + 1) (fun i =>
      if i = k then s (Fin.last n) else if i = Fin.last n then s k else s i) =
      stateExp (n + 1) s := by
  let w (b : Bool) : Int := if b then -1 else 1
  have hDiff : ∀ (m : Nat) (s₁ s₂ : Fin m → Bool) (j : Fin m),
      (∀ i, i ≠ j → s₁ i = s₂ i) →
      stateExp m s₁ + w (s₂ j) = stateExp m s₂ + w (s₁ j) := by
    intro m
    induction m with
    | zero => intro _ _ j _; exact False.elim (Nat.not_lt_zero j.val j.isLt)
    | succ m ih =>
        intro s₁ s₂ j hOther
        change (stateExp m (fun i => s₁ i.castSucc) + w (s₁ (Fin.last m))) + w (s₂ j) =
          (stateExp m (fun i => s₂ i.castSucc) + w (s₂ (Fin.last m))) + w (s₁ j)
        by_cases hj : j.val < m
        · let j' : Fin m := ⟨j.val, hj⟩
          have hjEq : j = j'.castSucc := Fin.ext rfl
          have hLastNe : Fin.last m ≠ j := fun h => by
            have hVal := congrArg Fin.val h; change m = j.val at hVal; omega0
          have hLastEq : s₁ (Fin.last m) = s₂ (Fin.last m) := hOther (Fin.last m) hLastNe
          have hRec := ih (fun i => s₁ i.castSucc) (fun i => s₂ i.castSucc) j' (fun i hi =>
            hOther i.castSucc (fun h => hi (Fin.ext (by
              have hv := congrArg Fin.val h; exact hv))))
          rw [hjEq, hLastEq]
          omega0
        · have hjLast : j = Fin.last m := Fin.ext (by have := j.isLt; change j.val = m; omega0)
          subst hjLast
          have hPrefix : stateExp m (fun i => s₁ i.castSucc) = stateExp m (fun i => s₂ i.castSucc) :=
            stateExp_congr (fun i => hOther i.castSucc (fun h => by
              have hVal := congrArg Fin.val h; have := i.isLt; change i.val = m at hVal; omega0))
          rw [hPrefix]
          omega0
  by_cases hk : k.val < n
  · let k' : Fin n := ⟨k.val, hk⟩
    have hkNeLast : k ≠ Fin.last n := fun h => by
      have hVal := congrArg Fin.val h; change k.val = n at hVal; omega0
    change stateExp n (fun i =>
        if i.castSucc = k then s (Fin.last n)
        else if i.castSucc = Fin.last n then s k
        else s i.castSucc) +
      w (if Fin.last n = k then s (Fin.last n) else if Fin.last n = Fin.last n then s k else s (Fin.last n)) =
      stateExp n (fun i => s i.castSucc) + w (s (Fin.last n))
    rw [ite_eq_right hkNeLast.symm, ite_eq_left rfl]
    have hRec := hDiff n
      (fun i => if i.castSucc = k then s (Fin.last n)
        else if i.castSucc = Fin.last n then s k else s i.castSucc)
      (fun i => s i.castSucc) k' (fun i hi => by
        have hiNeK : i.castSucc ≠ k := fun h => hi (Fin.ext (by
          have hv := congrArg Fin.val h; exact hv))
        have hiNeL : i.castSucc ≠ Fin.last n := fun h => by
          have hVal := congrArg Fin.val h; have := i.isLt; change i.val = n at hVal; omega0
        rw [ite_eq_right hiNeK, ite_eq_right hiNeL])
    have hk'Eq : k'.castSucc = k := Fin.ext rfl
    rw [hk'Eq, ite_eq_left rfl] at hRec
    exact hRec
  · have hkLast : k = Fin.last n := Fin.ext (by have := k.isLt; change k.val = n; omega0)
    subst hkLast
    refine stateExp_congr (fun i => ?_)
    by_cases hi : i = Fin.last n
    · subst hi; rw [ite_eq_left rfl]
    · rw [ite_eq_right hi, ite_eq_right hi]

/-- Any crossing-index permutation `σ : Bijection n n` preserves `stateExp`. -/
theorem stateExp_perm :
    ∀ {n : Nat} (σ : Bijection n n) (s : Fin n → Bool),
      stateExp n (fun i => s (σ.forward i)) = stateExp n s
  | 0, _, _ => rfl
  | n + 1, σ, s => by
      let k : Fin (n + 1) := σ.forward (Fin.last n)
      let swFwd (i : Fin (n + 1)) : Fin (n + 1) :=
        if i = k then Fin.last n else if i = Fin.last n then k else i
      have swInv : ∀ i, swFwd (swFwd i) = i := by
        intro i
        unfold swFwd
        by_cases h1 : i = k
        · subst h1; rw [ite_eq_left rfl]
          by_cases h2 : Fin.last n = k
          · rw [ite_eq_left h2]; exact h2
          · rw [ite_eq_right h2, ite_eq_left rfl]
        · rw [ite_eq_right h1]
          by_cases h2 : i = Fin.last n
          · subst h2; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      let τFwd (i : Fin (n + 1)) : Fin (n + 1) := swFwd (σ.forward i)
      let τBwd (j : Fin (n + 1)) : Fin (n + 1) := σ.backward (swFwd j)
      have hτLast : τFwd (Fin.last n) = Fin.last n := by
        unfold τFwd swFwd
        change (if k = k then Fin.last n else _) = Fin.last n
        rw [ite_eq_left rfl]
      have hτLt : ∀ i : Fin n, (τFwd i.castSucc).val < n := by
        intro i
        have hLt := (τFwd i.castSucc).isLt
        have hNe : τFwd i.castSucc ≠ Fin.last n := by
          intro hEq
          have h1 := congrArg swFwd hEq
          rw [swInv] at h1
          have h2 : swFwd (Fin.last n) = k := by
            unfold swFwd
            by_cases hk : Fin.last n = k
            · rw [ite_eq_left hk]; exact hk
            · rw [ite_eq_right hk, ite_eq_left rfl]
          rw [h2] at h1
          have h3 := congrArg σ.backward h1
          rw [σ.backward_forward, σ.backward_forward] at h3
          have hVal := congrArg Fin.val h3
          have hi := i.isLt
          change i.val = n at hVal
          omega0
        have hValNe : (τFwd i.castSucc).val ≠ n := fun h => hNe (Fin.ext h)
        omega0
      have hτBwdLt : ∀ j : Fin n, (τBwd j.castSucc).val < n := by
        intro j
        have hLt := (τBwd j.castSucc).isLt
        have hNe : τBwd j.castSucc ≠ Fin.last n := by
          intro hEq
          have h1 := congrArg σ.forward hEq
          rw [σ.forward_backward] at h1
          have h2 := congrArg swFwd h1
          rw [swInv] at h2
          have h3 : swFwd k = Fin.last n := by unfold swFwd; rw [ite_eq_left rfl]
          rw [h3] at h2
          have hVal := congrArg Fin.val h2
          have hj := j.isLt
          change j.val = n at hVal
          omega0
        have hValNe : (τBwd j.castSucc).val ≠ n := fun h => hNe (Fin.ext h)
        omega0
      let τ' : Bijection n n :=
        { forward := fun i => ⟨(τFwd i.castSucc).val, hτLt i⟩
          backward := fun j => ⟨(τBwd j.castSucc).val, hτBwdLt j⟩
          backward_forward := fun i => by
            apply Fin.ext
            change (σ.backward (swFwd ⟨(swFwd (σ.forward i.castSucc)).val, _⟩)).val = i.val
            have hCast : (⟨(swFwd (σ.forward i.castSucc)).val, by have := hτLt i; omega0⟩ : Fin (n + 1)) =
                swFwd (σ.forward i.castSucc) := Fin.ext rfl
            rw [hCast, swInv, σ.backward_forward]
            rfl
          forward_backward := fun j => by
            apply Fin.ext
            change (swFwd (σ.forward ⟨(σ.backward (swFwd j.castSucc)).val, _⟩)).val = j.val
            have hCast : (⟨(σ.backward (swFwd j.castSucc)).val, by have := hτBwdLt j; omega0⟩ : Fin (n + 1)) =
                σ.backward (swFwd j.castSucc) := Fin.ext rfl
            rw [hCast, σ.forward_backward, swInv]
            rfl }
      let sSw : Fin (n + 1) → Bool := fun j => s (swFwd j)
      have h1 : stateExp (n + 1) (fun i => s (σ.forward i)) = stateExp (n + 1) (fun i => sSw (τFwd i)) :=
        stateExp_congr (fun i => congrArg s (swInv (σ.forward i)).symm)
      rw [h1]
      have h2 : stateExp (n + 1) (fun i => sSw (τFwd i)) = stateExp (n + 1) sSw := by
        change stateExp n (fun i => sSw (τFwd i.castSucc)) + (if sSw (τFwd (Fin.last n)) then -1 else 1) =
          stateExp n (fun i => sSw i.castSucc) + (if sSw (Fin.last n) then -1 else 1)
        rw [hτLast]
        have hPre : stateExp n (fun i => sSw (τFwd i.castSucc)) =
            stateExp n (fun i => (fun j : Fin n => sSw j.castSucc) (τ'.forward i)) :=
          stateExp_congr (fun i => congrArg sSw (Fin.ext rfl))
        rw [hPre, stateExp_perm τ' (fun j : Fin n => sSw j.castSucc)]
      rw [h2]
      have h3 : stateExp (n + 1) sSw =
          stateExp (n + 1) (fun i => if i = k then s (Fin.last n) else if i = Fin.last n then s k else s i) :=
        stateExp_congr (fun i => by
          unfold sSw swFwd
          by_cases hA : i = k
          · rw [ite_eq_left hA, ite_eq_left hA]
          · rw [ite_eq_right hA, ite_eq_right hA]
            by_cases hB : i = Fin.last n
            · rw [ite_eq_left hB, ite_eq_left hB]
            · rw [ite_eq_right hB, ite_eq_right hB])
      rw [h3, stateExp_swapLast k s]

/-! ## Unknot, unlink, trivial circles, isomorphism, mirror, and span bounds -/

/-- The Kauffman bracket of the crossing-free unknot is `1`. -/
theorem bracket_unknot : bracket LinkDiagram.unknot = one := by
  unfold bracket LinkDiagram.unknot sumStates stateTerm totalCircles stateCircles
  rw [orbitCount_zero]
  exact one_mul one

/-- The Kauffman bracket of the `k`-component crossing-free unlink is `d^{k - 1}`. -/
theorem bracket_unlink (k : Nat) : bracket (LinkDiagram.unlink k) = pow kauffmanD (k - 1) := by
  unfold bracket LinkDiagram.unlink sumStates stateTerm totalCircles stateCircles
  rw [orbitCount_zero]
  change mul one (pow kauffmanD (k + 0 - 1)) = pow kauffmanD (k - 1)
  rw [one_mul, Nat.add_zero]

/-- Adding a crossing-free trivial circle to any nonempty diagram multiplies its bracket by `d = -A² - A⁻²`. -/
theorem bracket_addCircle (D : LinkDiagram) (hNonEmpty : 0 < D.crossings ∨ 0 < D.trivialCircles) :
    bracket D.addCircle = mul kauffmanD (bracket D) := by
  unfold bracket
  rw [← sumStates_mul_left]
  refine sumStates_congr (fun s => ?_)
  unfold stateTerm totalCircles
  have hCirclesEq : stateCircles D.addCircle s = stateCircles D s := rfl
  have hExpEq : stateExp D.addCircle.crossings s = stateExp D.crossings s := rfl
  have hTrivEq : D.addCircle.trivialCircles = D.trivialCircles + 1 := rfl
  rw [hCirclesEq, hExpEq, hTrivEq]
  have hTotPos : 0 < D.trivialCircles + stateCircles D s := by
    rcases hNonEmpty with hC | hT
    · have := stateCircles_pos_of_crossings_pos D hC s; omega0
    · omega0
  have hSub : D.trivialCircles + 1 + stateCircles D s - 1 = (D.trivialCircles + stateCircles D s - 1) + 1 := by
    omega0
  rw [hSub, pow_succ, mul_comm (varPow _) (mul kauffmanD _), mul_assoc,
      mul_comm (pow kauffmanD _) (varPow _)]

private theorem bijection_card_eq {n m : Nat} (b : Bijection n m) : n = m :=
  Nat.le_antisymm
    (Cardinality.fin_card_le_of_injective_direct b.forward (fun x y h => by
      have hB := congrArg b.backward h
      rw [b.backward_forward, b.backward_forward] at hB
      exact hB))
    (Cardinality.fin_card_le_of_injective_direct b.backward (fun x y h => by
      have hF := congrArg b.forward h
      rw [b.forward_backward, b.forward_backward] at hF
      exact hF))

/-- Diagram isomorphism (crossing relabeling) preserves the Kauffman bracket identically. -/
theorem bracket_iso {D₁ D₂ : LinkDiagram} (iso : LinkDiagram.Iso D₁ D₂) :
    bracket D₁ = bracket D₂ := by
  have hCross : D₁.crossings = D₂.crossings := bijection_card_eq iso.crossingPerm
  cases iso with
  | mk crossingPerm hTriv signsEq glueComm =>
      cases D₁ with
      | mk c₁ t₁ sgn₁ g₁ =>
          cases D₂ with
          | mk c₂ t₂ sgn₂ g₂ =>
              dsimp only at hCross hTriv crossingPerm signsEq glueComm
              subst hCross
              subst hTriv
              unfold bracket
              let D1 : LinkDiagram := ⟨c₁, t₁, sgn₁, g₁⟩
              let D2 : LinkDiagram := ⟨c₁, t₁, sgn₂, g₂⟩
              let crossingMapInv : Bijection c₁ c₁ :=
                { forward := crossingPerm.backward
                  backward := crossingPerm.forward
                  backward_forward := crossingPerm.forward_backward
                  forward_backward := crossingPerm.backward_forward }
              rw [← sumStates_perm crossingMapInv (f := stateTerm D2) (fun _ _ hEq => stateTerm_congr D2 hEq)]
              refine sumStates_congr (fun s => ?_)
              unfold stateTerm totalCircles
              rw [stateExp_perm crossingMapInv s]
              have hCirc : stateCircles D1 s = stateCircles D2 (fun i => s (crossingPerm.backward i)) := by
                unfold stateCircles
                apply congrArg (· / 2)
                let halfMap : Bijection (4 * c₁) (4 * c₁) :=
                  { forward := fun h =>
                      ⟨4 * (crossingPerm.forward ⟨h.val / 4, by have := h.isLt; omega0⟩).val + h.val % 4, by
                        have := (crossingPerm.forward ⟨h.val / 4, by have := h.isLt; omega0⟩).isLt; omega0⟩
                    backward := fun h =>
                      ⟨4 * (crossingPerm.backward ⟨h.val / 4, by have := h.isLt; omega0⟩).val + h.val % 4, by
                        have := (crossingPerm.backward ⟨h.val / 4, by have := h.isLt; omega0⟩).isLt; omega0⟩
                    backward_forward := fun h => by
                      apply Fin.ext
                      let q : Fin c₁ := ⟨h.val / 4, by have := h.isLt; omega0⟩
                      have hDiv : (4 * (crossingPerm.forward q).val + h.val % 4) / 4 =
                          (crossingPerm.forward q).val := by omega0
                      have hMod : (4 * (crossingPerm.forward q).val + h.val % 4) % 4 =
                          h.val % 4 := by omega0
                      change 4 * (crossingPerm.backward ⟨_, _⟩).val + _ = h.val
                      have hC : (⟨(4 * (crossingPerm.forward q).val + h.val % 4) / 4,
                          by have := (crossingPerm.forward q).isLt; omega0⟩ : Fin c₁) =
                          crossingPerm.forward q := Fin.ext hDiv
                      rw [hC, crossingPerm.backward_forward, hMod]
                      change 4 * (h.val / 4) + h.val % 4 = h.val
                      omega0
                    forward_backward := fun h => by
                      apply Fin.ext
                      let q : Fin c₁ := ⟨h.val / 4, by have := h.isLt; omega0⟩
                      have hDiv : (4 * (crossingPerm.backward q).val + h.val % 4) / 4 =
                          (crossingPerm.backward q).val := by omega0
                      have hMod : (4 * (crossingPerm.backward q).val + h.val % 4) % 4 =
                          h.val % 4 := by omega0
                      change 4 * (crossingPerm.forward ⟨_, _⟩).val + _ = h.val
                      have hC : (⟨(4 * (crossingPerm.backward q).val + h.val % 4) / 4,
                          by have := (crossingPerm.backward q).isLt; omega0⟩ : Fin c₁) =
                          crossingPerm.backward q := Fin.ext hDiv
                      rw [hC, crossingPerm.forward_backward, hMod]
                      change 4 * (h.val / 4) + h.val % 4 = h.val
                      omega0 }
                let liftPort := LinkDiagram.liftCrossingBijection crossingPerm
                have hHalfMapPort : ∀ (p : Fin (2 * c₁)),
                    halfMap.forward (inHalf p) = inHalf (liftPort.forward p) ∧
                    halfMap.forward (outHalf p) = outHalf (liftPort.forward p) := by
                  intro p
                  constructor
                  · apply Fin.ext
                    change 4 * (crossingPerm.forward ⟨(2 * p.val) / 4, _⟩).val + (2 * p.val) % 4 =
                      2 * (2 * (crossingPerm.forward (portCrossing p)).val + p.val % 2)
                    have hC : (⟨(2 * p.val) / 4, by have := p.isLt; omega0⟩ : Fin c₁) =
                        portCrossing p := Fin.ext (by change (2 * p.val) / 4 = p.val / 2; omega0)
                    rw [hC]; omega0
                  · apply Fin.ext
                    change 4 * (crossingPerm.forward ⟨(2 * p.val + 1) / 4, _⟩).val + (2 * p.val + 1) % 4 =
                      2 * (2 * (crossingPerm.forward (portCrossing p)).val + p.val % 2) + 1
                    have hC : (⟨(2 * p.val + 1) / 4, by have := p.isLt; omega0⟩ : Fin c₁) =
                        portCrossing p := Fin.ext (by change (2 * p.val + 1) / 4 = p.val / 2; omega0)
                    rw [hC]; omega0
                have hMapPortBwd : ∀ (p : Fin (2 * c₁)),
                    g₂.backward (liftPort.forward p) = liftPort.forward (g₁.backward p) := by
                  intro p
                  have hF := glueComm (g₁.backward p)
                  rw [g₁.forward_backward] at hF
                  have hB := congrArg g₂.backward hF
                  rw [g₂.backward_forward] at hB
                  exact hB.symm
                have hEdgeConj : ∀ h : Fin (4 * c₁),
                    edgeInvFwd D2 (halfMap.forward h) = halfMap.forward (edgeInvFwd D1 h) := by
                  intro h
                  let p : Fin (2 * c₁) := ⟨h.val / 2, by have := h.isLt; omega0⟩
                  by_cases hEven : h.val % 2 = 0
                  · have hIn : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
                    rw [hIn, (hHalfMapPort p).1, edgeInvFwd_in, edgeInvFwd_in,
                        (hHalfMapPort (g₁.backward p)).2, hMapPortBwd p]
                  · have hOut : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
                    rw [hOut, (hHalfMapPort p).2, edgeInvFwd_out, edgeInvFwd_out,
                        (hHalfMapPort (g₁.forward p)).1, glueComm p]
                have hSmoothConj : ∀ h : Fin (4 * c₁),
                    smoothInvFwd D2 (fun i => s (crossingPerm.backward i)) (halfMap.forward h) =
                      halfMap.forward (smoothInvFwd D1 s h) := by
                  intro h
                  let c : Fin c₁ := ⟨h.val / 4, by have := h.isLt; omega0⟩
                  let r := h.val % 4
                  have hr : r < 4 := by omega0
                  have hSub : h = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
                    Fin.ext (by change h.val = 4 * (h.val / 4) + h.val % 4; omega0)
                  rw [hSub]
                  have hMapEval : ∀ r0 : Nat, (hr0 : r0 < 4) →
                      halfMap.forward ⟨4 * c.val + r0, by have := c.isLt; omega0⟩ =
                        ⟨4 * (crossingPerm.forward c).val + r0,
                          by have := (crossingPerm.forward c).isLt; omega0⟩ := by
                    intro r0 hr0
                    apply Fin.ext
                    change 4 * (crossingPerm.forward ⟨(4 * c.val + r0) / 4, _⟩).val + (4 * c.val + r0) % 4 = _
                    have hC : (⟨(4 * c.val + r0) / 4, by have := c.isLt; omega0⟩ : Fin c₁) = c :=
                      Fin.ext (by change (4 * c.val + r0) / 4 = c.val; omega0)
                    have hM : (4 * c.val + r0) % 4 = r0 := by omega0
                    rw [hC, hM]
                  rw [hMapEval r hr]
                  let ori := isOrientedSmoothing (D1.signs c) (s c)
                  have hcD1 : c.val < D1.crossings := c.isLt
                  have hRhs : smoothInvFwd D1 s ⟨4 * c.val + r, by omega0⟩ =
                      ⟨4 * c.val + smoothOffset ori r, by have := smoothOffset_lt ori r; omega0⟩ :=
                    Fin.ext (smoothInvFwd_eval D1 s c r hr)
                  rw [hRhs, hMapEval _ (smoothOffset_lt ori r)]
                  apply Fin.ext
                  rw [smoothInvFwd_eval D2 (fun i => s (crossingPerm.backward i)) (crossingPerm.forward c) r hr]
                  have hSignEq : D2.signs (crossingPerm.forward c) = D1.signs c := signsEq c
                  rw [hSignEq, crossingPerm.backward_forward]
                exact orbitCount_conjugate halfMap (stateStep D1 s)
                  (stateStep D2 (fun i => s (crossingPerm.backward i)))
                  (fun h => by
                    show smoothInvFwd D2 (fun i => s (crossingPerm.backward i))
                        (edgeInvFwd D2 (halfMap.forward h)) =
                      halfMap.forward (smoothInvFwd D1 s (edgeInvFwd D1 h))
                    rw [hEdgeConj h, hSmoothConj])
              rw [hCirc]

/-- Helper half-edge offset swap `0 ↔ 2`, `1 ↔ 3`. -/
private def swapOffset (r : Nat) : Nat :=
  if r < 2 then r + 2 else r - 2

private theorem swapOffset_lt (r : Nat) (hr : r < 4) : swapOffset r < 4 := by
  unfold swapOffset
  by_cases h : r < 2
  · rw [ite_eq_left h]; omega0
  · rw [ite_eq_right h]; omega0

private theorem swapOffset_inv (r : Nat) (hr : r < 4) : swapOffset (swapOffset r) = r := by
  match r, hr with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | r + 4, hr => exact False.elim (by omega0)

private theorem swapOffset_smoothOffset (oriented : Bool) (r : Nat) (hr : r < 4) :
    smoothOffset oriented (swapOffset r) = swapOffset (smoothOffset oriented r) := by
  cases oriented <;> (
    match r, hr with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | r + 4, hr => exact False.elim (by omega0))

/-- Helper half-edge swap exchanging `inOver ↔ inUnder` and `outOver ↔ outUnder` at every crossing. -/
private def swapHalf (c : Nat) : Bijection (4 * c) (4 * c) where
  forward h :=
    ⟨4 * (h.val / 4) + swapOffset (h.val % 4), by
      have := h.isLt
      have := swapOffset_lt (h.val % 4) (by omega0)
      omega0⟩
  backward h :=
    ⟨4 * (h.val / 4) + swapOffset (h.val % 4), by
      have := h.isLt
      have := swapOffset_lt (h.val % 4) (by omega0)
      omega0⟩
  backward_forward h := by
    apply Fin.ext
    have hLt := swapOffset_lt (h.val % 4) (by omega0)
    have hDiv : (4 * (h.val / 4) + swapOffset (h.val % 4)) / 4 = h.val / 4 := by omega0
    have hMod : (4 * (h.val / 4) + swapOffset (h.val % 4)) % 4 = swapOffset (h.val % 4) := by omega0
    change 4 * ((4 * (h.val / 4) + swapOffset (h.val % 4)) / 4) +
      swapOffset ((4 * (h.val / 4) + swapOffset (h.val % 4)) % 4) = h.val
    rw [hDiv, hMod, swapOffset_inv (h.val % 4) (by omega0)]
    omega0
  forward_backward h := by
    apply Fin.ext
    have hLt := swapOffset_lt (h.val % 4) (by omega0)
    have hDiv : (4 * (h.val / 4) + swapOffset (h.val % 4)) / 4 = h.val / 4 := by omega0
    have hMod : (4 * (h.val / 4) + swapOffset (h.val % 4)) % 4 = swapOffset (h.val % 4) := by omega0
    change 4 * ((4 * (h.val / 4) + swapOffset (h.val % 4)) / 4) +
      swapOffset ((4 * (h.val / 4) + swapOffset (h.val % 4)) % 4) = h.val
    rw [hDiv, hMod, swapOffset_inv (h.val % 4) (by omega0)]
    omega0

/-- Mirroring a planar link diagram inverts the variable `A ↦ A⁻¹` in the Kauffman bracket. -/
theorem bracket_mirror (D : LinkDiagram) : bracket D.mirror = invertVar (bracket D) := by
  cases D with
  | mk n t sgn g =>
    let D : LinkDiagram := ⟨n, t, sgn, g⟩
    change bracket D.mirror = invertVar (bracket D)
    unfold bracket
    rw [invertVar_sumStates]
    have hFlip := sumStates_flip_all (f := stateTerm D.mirror) (fun _ _ hEq => stateTerm_congr D.mirror hEq)
    rw [← hFlip]
    change sumStates n (fun s : Fin n → Bool => stateTerm D.mirror (fun i => !(s i))) =
      sumStates n (fun s : Fin n → Bool => invertVar (stateTerm D s))
    refine sumStates_congr (fun s => ?_)
    unfold stateTerm totalCircles
    rw [invertVar_mul, invertVar_pow, invertVar_kauffmanD]
    have hExp : varPow (stateExp n (fun i => !(s i))) =
        invertVar (varPow (stateExp n s)) := by
      rw [stateExp_flip_all s]
      have hV1 : varPow (-(stateExp n s)) = monomial 1 (-(stateExp n s)) := ext (fun _ => rfl)
      have hV2 : varPow (stateExp n s) = monomial 1 (stateExp n s) := ext (fun _ => rfl)
      rw [hV1, hV2, invertVar_monomial]
    have hCirc : stateCircles D.mirror (fun i => !(s i)) = stateCircles D s := by
      unfold stateCircles
      apply congrArg (· / 2)
      symm
      have hSwapPort : ∀ p : Fin (2 * n),
          (swapHalf n).forward (inHalf p) = inHalf ((swapOverUnder n).forward p) ∧
          (swapHalf n).forward (outHalf p) = outHalf ((swapOverUnder n).forward p) := by
        intro p
        have hLt := p.isLt
        constructor
        · apply Fin.ext
          change 4 * ((2 * p.val) / 4) + swapOffset ((2 * p.val) % 4) =
            2 * (if h : p.val % 2 = 0 then (⟨p.val + 1, _⟩ : Fin (2 * n)) else ⟨p.val - 1, _⟩).val
          unfold swapOffset
          by_cases hEven : p.val % 2 = 0
          · have hLt2 : (2 * p.val) % 4 < 2 := by omega0
            rw [dite_eq_left hEven, ite_eq_left hLt2]
            change 4 * ((2 * p.val) / 4) + ((2 * p.val) % 4 + 2) = 2 * (p.val + 1)
            omega0
          · have hGe2 : ¬ ((2 * p.val) % 4 < 2) := by omega0
            rw [dite_eq_right hEven, ite_eq_right hGe2]
            change 4 * ((2 * p.val) / 4) + ((2 * p.val) % 4 - 2) = 2 * (p.val - 1)
            omega0
        · apply Fin.ext
          change 4 * ((2 * p.val + 1) / 4) + swapOffset ((2 * p.val + 1) % 4) =
            2 * (if h : p.val % 2 = 0 then (⟨p.val + 1, _⟩ : Fin (2 * n)) else ⟨p.val - 1, _⟩).val + 1
          unfold swapOffset
          by_cases hEven : p.val % 2 = 0
          · have hLt2 : (2 * p.val + 1) % 4 < 2 := by omega0
            rw [dite_eq_left hEven, ite_eq_left hLt2]
            change 4 * ((2 * p.val + 1) / 4) + ((2 * p.val + 1) % 4 + 2) = 2 * (p.val + 1) + 1
            omega0
          · have hGe2 : ¬ ((2 * p.val + 1) % 4 < 2) := by omega0
            rw [dite_eq_right hEven, ite_eq_right hGe2]
            change 4 * ((2 * p.val + 1) / 4) + ((2 * p.val + 1) % 4 - 2) = 2 * (p.val - 1) + 1
            omega0
      have hEdgeConj : ∀ h : Fin (4 * n),
          edgeInvFwd D.mirror ((swapHalf n).forward h) =
            (swapHalf n).forward (edgeInvFwd D h) := by
        intro h
        let p : Fin (2 * n) := ⟨h.val / 2, by have := h.isLt; omega0⟩
        let sw := swapOverUnder n
        by_cases hEven : h.val % 2 = 0
        · have hIn : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
          rw [hIn, (hSwapPort p).1]
          have h1 := edgeInvFwd_in D.mirror (sw.forward p)
          have h2 := edgeInvFwd_in D p
          change edgeInvFwd D.mirror (inHalf (sw.forward p)) = (swapHalf n).forward (edgeInvFwd D (inHalf p))
          rw [h1, h2, (hSwapPort (g.backward p)).2]
          apply congrArg outHalf
          change sw.forward (g.backward (sw.backward (sw.forward p))) = sw.forward (g.backward p)
          rw [sw.backward_forward]
        · have hOut : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
          rw [hOut, (hSwapPort p).2]
          have h1 := edgeInvFwd_out D.mirror (sw.forward p)
          have h2 := edgeInvFwd_out D p
          change edgeInvFwd D.mirror (outHalf (sw.forward p)) = (swapHalf n).forward (edgeInvFwd D (outHalf p))
          rw [h1, h2, (hSwapPort (g.forward p)).1]
          apply congrArg inHalf
          change sw.forward (g.forward (sw.backward (sw.forward p))) = sw.forward (g.forward p)
          rw [sw.backward_forward]
      have hSmoothConj : ∀ h : Fin (4 * n),
          smoothInvFwd D.mirror (fun i => !(s i)) ((swapHalf n).forward h) =
            (swapHalf n).forward (smoothInvFwd D s h) := by
        intro h
        let c : Fin n := ⟨h.val / 4, by have := h.isLt; omega0⟩
        let r := h.val % 4
        have hr : r < 4 := by omega0
        have hSub : h = ⟨4 * c.val + r, by have := c.isLt; omega0⟩ :=
          Fin.ext (by change h.val = 4 * (h.val / 4) + h.val % 4; omega0)
        rw [hSub]
        have hOriEq : isOrientedSmoothing (D.mirror.signs c) (!(s c)) = isOrientedSmoothing (D.signs c) (s c) := by
          change isOrientedSmoothing (sgn c).reverse (!(s c)) = isOrientedSmoothing (sgn c) (s c)
          cases sgn c <;> cases s c <;> rfl
        have hSwapEval : ∀ r0 : Nat, (hr0 : r0 < 4) →
            (swapHalf n).forward ⟨4 * c.val + r0, by have := c.isLt; omega0⟩ =
              ⟨4 * c.val + swapOffset r0, by have := c.isLt; have := swapOffset_lt r0 hr0; omega0⟩ := by
          intro r0 hr0
          apply Fin.ext
          change 4 * ((4 * c.val + r0) / 4) + swapOffset ((4 * c.val + r0) % 4) = 4 * c.val + swapOffset r0
          have hD : (4 * c.val + r0) / 4 = c.val := by omega0
          have hM : (4 * c.val + r0) % 4 = r0 := by omega0
          rw [hD, hM]
        let ori := isOrientedSmoothing (D.signs c) (s c)
        have hcD : c.val < D.crossings := c.isLt
        have hRhs : smoothInvFwd D s ⟨4 * c.val + r, by omega0⟩ =
            ⟨4 * c.val + smoothOffset ori r, by have := smoothOffset_lt ori r; omega0⟩ :=
          Fin.ext (smoothInvFwd_eval D s c r hr)
        rw [hSwapEval r hr, hRhs, hSwapEval _ (smoothOffset_lt ori r)]
        apply Fin.ext
        have hMir := smoothInvFwd_eval D.mirror (fun i => !(s i)) c (swapOffset r) (swapOffset_lt r hr)
        exact hMir.trans (by rw [hOriEq]; exact congrArg (4 * c.val + ·) (swapOffset_smoothOffset ori r hr))
      exact orbitCount_conjugate (swapHalf n) (stateStep D s) (stateStep D.mirror (fun i => !(s i)))
        (fun h => by
          show smoothInvFwd D.mirror (fun i => !(s i)) (edgeInvFwd D.mirror ((swapHalf n).forward h)) =
            (swapHalf n).forward (smoothInvFwd D s (edgeInvFwd D h))
          rw [hEdgeConj h, hSmoothConj])
    change mul (varPow (stateExp n (fun i => !(s i))))
        (pow kauffmanD (t + stateCircles D.mirror (fun i => !(s i)) - 1)) = _
    rw [hExp, hCirc]

/-- Support bound on every `sumStates` whose summands all lie in `[lo, hi]`. -/
theorem hasSupportIn_sumStates :
    ∀ {n : Nat} {f : (Fin n → Bool) → LaurentInt} {lo hi : Int},
      (∀ s, HasSupportIn (f s) lo hi) → HasSupportIn (sumStates n f) lo hi
  | 0, _, _, _, h => h _
  | _ + 1, _, _, _, h =>
      hasSupportIn_add
        (hasSupportIn_sumStates (fun s => h (snocBool s false)))
        (hasSupportIn_sumStates (fun s => h (snocBool s true)))

/-- Support bound for the Kauffman bracket of any diagram `D`. -/
theorem bracket_hasSupportIn (D : LinkDiagram) :
    HasSupportIn (bracket D)
      (-(Int.ofNat D.crossings) - 2 * Int.ofNat (D.trivialCircles + 2 * D.crossings))
      (Int.ofNat D.crossings + 2 * Int.ofNat (D.trivialCircles + 2 * D.crossings)) := by
  refine hasSupportIn_sumStates (fun s => ?_)
  unfold stateTerm totalCircles HasSupportIn
  have ⟨hLoE, hHiE⟩ := stateExp_bounds s
  have hCircLe : stateCircles D s ≤ 2 * D.crossings := stateCircles_le D s
  have hPowSup := hasSupportIn_kauffmanD_pow (D.trivialCircles + stateCircles D s - 1)
  have hVarSup : HasSupportIn (varPow (stateExp D.crossings s)) (-(Int.ofNat D.crossings)) (Int.ofNat D.crossings) := by
    have hEq : varPow (stateExp D.crossings s) = monomial 1 (stateExp D.crossings s) := ext (fun _ => rfl)
    rw [hEq]
    exact hasSupportIn_monomial (fun _ => hLoE) (fun _ => hHiE)
  have hMulSup := hasSupportIn_mul hVarSup hPowSup
  intro e he
  have ⟨h1, h2⟩ := hMulSup e he
  have hBound : Int.ofNat (D.trivialCircles + stateCircles D s - 1) ≤
      Int.ofNat (D.trivialCircles + 2 * D.crossings) := by
    change ((D.trivialCircles + stateCircles D s - 1 : Nat) : Int) ≤
      ((D.trivialCircles + 2 * D.crossings : Nat) : Int)
    omega0
  exact ⟨by omega0, by omega0⟩

/-- Upper bound on the Laurent span of the Kauffman bracket in terms of crossing and trivial-circle counts. -/
theorem bracket_span_le (D : LinkDiagram) :
    span (bracket D) ≤ 10 * D.crossings + 4 * D.trivialCircles := by
  have hSpan := span_le_of_hasSupportIn (bracket_hasSupportIn D)
  have hEq : ((Int.ofNat D.crossings + 2 * Int.ofNat (D.trivialCircles + 2 * D.crossings)) -
      (-(Int.ofNat D.crossings) - 2 * Int.ofNat (D.trivialCircles + 2 * D.crossings))).toNat =
      10 * D.crossings + 4 * D.trivialCircles := by
    have hInt : (Int.ofNat D.crossings + 2 * Int.ofNat (D.trivialCircles + 2 * D.crossings)) -
        (-(Int.ofNat D.crossings) - 2 * Int.ofNat (D.trivialCircles + 2 * D.crossings)) =
        Int.ofNat (10 * D.crossings + 4 * D.trivialCircles) := by
      change ((D.crossings : Int) + 2 * ((D.trivialCircles + 2 * D.crossings : Nat) : Int)) -
          (-(D.crossings : Int) - 2 * ((D.trivialCircles + 2 * D.crossings : Nat) : Int)) =
        ((10 * D.crossings + 4 * D.trivialCircles : Nat) : Int)
      omega0
    rw [hInt]
    rfl
  rw [← hEq]
  exact hSpan

/-! ## Disjoint union multiplicativity of the Kauffman bracket -/

private theorem stateExp_append :
    ∀ (n m : Nat) (s : Fin (n + m) → Bool),
      stateExp (n + m) s =
        stateExp n (fun i => s ⟨i.val, by have := i.isLt; omega0⟩) +
        stateExp m (fun j => s ⟨n + j.val, by have := j.isLt; omega0⟩)
  | n, 0, s => by
      have hCong : stateExp n s = stateExp n (fun i => s ⟨i.val, by have := i.isLt; omega0⟩) :=
        stateExp_congr (fun i => congrArg s (Fin.ext rfl))
      change stateExp n s = stateExp n _ + 0
      rw [hCong]; omega0
  | n, m + 1, s => by
      have ih := stateExp_append n m (fun i => s i.castSucc)
      change stateExp (n + m) (fun i => s i.castSucc) + (if s (Fin.last (n + m)) then -1 else 1) =
        stateExp n (fun i => s ⟨i.val, by have := i.isLt; omega0⟩) +
          (stateExp m (fun j => s ⟨n + j.val, by have := j.isLt; omega0⟩) +
            (if s ⟨n + m, by omega0⟩ then -1 else 1))
      rw [ih]
      have hLeft : stateExp n (fun i => s (⟨i.val, by have := i.isLt; omega0⟩ : Fin (n + m)).castSucc) =
          stateExp n (fun i => s ⟨i.val, by have := i.isLt; omega0⟩) :=
        stateExp_congr (fun i => congrArg s (Fin.ext rfl))
      have hRight : stateExp m (fun j => s (⟨n + j.val, by have := j.isLt; omega0⟩ : Fin (n + m)).castSucc) =
          stateExp m (fun j => s ⟨n + j.val, by have := j.isLt; omega0⟩) :=
        stateExp_congr (fun j => congrArg s (Fin.ext rfl))
      have hLast : Fin.last (n + m) = (⟨n + m, by omega0⟩ : Fin (n + m + 1)) := Fin.ext rfl
      rw [hLeft, hRight, hLast]
      omega0

private theorem sumStates_split_mul :
    ∀ (n m : Nat) (f : (Fin n → Bool) → LaurentInt) (g : (Fin m → Bool) → LaurentInt),
      (∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → f s₁ = f s₂) →
      (∀ s₁ s₂, (∀ i, s₁ i = s₂ i) → g s₁ = g s₂) →
      sumStates (n + m) (fun s =>
        mul (f (fun i => s ⟨i.val, by have := i.isLt; omega0⟩))
            (g (fun j => s ⟨n + j.val, by have := j.isLt; omega0⟩))) =
        mul (sumStates n f) (sumStates m g)
  | n, 0, f, g, hf, hg => by
      change sumStates n (fun s =>
          mul (f (fun i => s ⟨i.val, by have := i.isLt; omega0⟩))
              (g (fun j => s ⟨n + j.val, by have := j.isLt; omega0⟩))) =
        mul (sumStates n f) (g (fun j => False.elim (Nat.not_lt_zero j.val j.isLt)))
      rw [mul_comm, ← sumStates_mul_left]
      refine sumStates_congr (fun s => ?_)
      rw [mul_comm, hf _ s (fun i => congrArg s (Fin.ext rfl)),
          hg _ _ (fun j => False.elim (Nat.not_lt_zero j.val j.isLt))]
  | n, m + 1, f, g, hf, hg => by
      change add
          (sumStates (n + m) (fun s =>
            mul (f (fun i => snocBool s false ⟨i.val, by have := i.isLt; omega0⟩))
                (g (fun j => snocBool s false ⟨n + j.val, by have := j.isLt; omega0⟩))))
          (sumStates (n + m) (fun s =>
            mul (f (fun i => snocBool s true ⟨i.val, by have := i.isLt; omega0⟩))
                (g (fun j => snocBool s true ⟨n + j.val, by have := j.isLt; omega0⟩)))) =
        mul (sumStates n f)
          (add (sumStates m (fun s => g (snocBool s false)))
               (sumStates m (fun s => g (snocBool s true))))
      have hBranch : ∀ b : Bool,
          sumStates (n + m) (fun s =>
            mul (f (fun i => snocBool s b ⟨i.val, by have := i.isLt; omega0⟩))
                (g (fun j => snocBool s b ⟨n + j.val, by have := j.isLt; omega0⟩))) =
            mul (sumStates n f) (sumStates m (fun s => g (snocBool s b))) := by
        intro b
        have hEq : sumStates (n + m) (fun s =>
              mul (f (fun i => snocBool s b ⟨i.val, by have := i.isLt; omega0⟩))
                  (g (fun j => snocBool s b ⟨n + j.val, by have := j.isLt; omega0⟩))) =
            sumStates (n + m) (fun s =>
              mul (f (fun i => s ⟨i.val, by have := i.isLt; omega0⟩))
                  ((fun t => g (snocBool t b)) (fun j => s ⟨n + j.val, by have := j.isLt; omega0⟩))) :=
          sumStates_congr (fun s => by
            congr 1
            · exact hf _ _ (fun i => by
                have hiLt : i.val < n + m := by have := i.isLt; omega0
                exact dite_eq_left hiLt)
            · exact hg _ _ (fun j => by
                unfold snocBool
                by_cases hj : j.val < m
                · rw [dite_eq_left (by omega0 : n + j.val < n + m), dite_eq_left hj]
                · rw [dite_eq_right (by omega0 : ¬(n + j.val < n + m)), dite_eq_right hj]))
        rw [hEq]
        exact sumStates_split_mul n m f (fun t => g (snocBool t b)) hf
          (fun t₁ t₂ ht => hg _ _ (fun j => by
            unfold snocBool
            by_cases hj : j.val < m
            · rw [dite_eq_left hj, dite_eq_left hj]; exact ht ⟨j.val, hj⟩
            · rw [dite_eq_right hj, dite_eq_right hj]))
      rw [hBranch false, hBranch true, mul_add]

private theorem stateCircles_disjointUnion (D₁ D₂ : LinkDiagram)
    (s : Fin (D₁.crossings + D₂.crossings) → Bool) :
    stateCircles (LinkDiagram.disjointUnion D₁ D₂) s =
      stateCircles D₁ (fun i => s ⟨i.val, by have := i.isLt; omega0⟩) +
      stateCircles D₂ (fun j => s ⟨D₁.crossings + j.val, by have := j.isLt; omega0⟩) := by
  let s₁ : Fin D₁.crossings → Bool := fun i => s ⟨i.val, by have := i.isLt; omega0⟩
  let s₂ : Fin D₂.crossings → Bool := fun j => s ⟨D₁.crossings + j.val, by have := j.isLt; omega0⟩
  let D := LinkDiagram.disjointUnion D₁ D₂
  have hDC : D.crossings = D₁.crossings + D₂.crossings := rfl
  let castHalf : Bijection (4 * (D₁.crossings + D₂.crossings)) (4 * D₁.crossings + 4 * D₂.crossings) :=
    { forward := fun h => ⟨h.val, by have := h.isLt; omega0⟩
      backward := fun h => ⟨h.val, by have := h.isLt; omega0⟩
      backward_forward := fun _ => Fin.ext rfl
      forward_backward := fun _ => Fin.ext rfl }
  have hConj : ∀ h : Fin (4 * (D₁.crossings + D₂.crossings)),
      (bijectionSum (stateStep D₁ s₁) (stateStep D₂ s₂)).forward (castHalf.forward h) =
        castHalf.forward ((stateStep D s).forward h) := by
    intro h
    apply Fin.ext
    by_cases hLeft : h.val < 4 * D₁.crossings
    · let h1 : Fin (4 * D₁.crossings) := ⟨h.val, hLeft⟩
      have hCastEq : (bijectionSum (stateStep D₁ s₁) (stateStep D₂ s₂)).forward (castHalf.forward h) =
          ⟨((stateStep D₁ s₁).forward h1).val, by have := ((stateStep D₁ s₁).forward h1).isLt; omega0⟩ := by
        unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_left hLeft]
      rw [hCastEq]
      have hEdgeEq : (edgeInvFwd D h).val = (edgeInvFwd D₁ h1).val := by
        let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
        let p1 : Fin (2 * D₁.crossings) := ⟨h.val / 2, by omega0⟩
        by_cases hEven : h.val % 2 = 0
        · have hIn : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
          have hIn1 : h1 = inHalf p1 := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
          rw [hIn, hIn1, edgeInvFwd_in, edgeInvFwd_in]
          change 2 * (D.glue.backward p).val + 1 = 2 * (D₁.glue.backward p1).val + 1
          have hGlueB : (D.glue.backward p).val = (D₁.glue.backward p1).val := by
            unfold D LinkDiagram.disjointUnion Bijection.comp LinkDiagram.castSumPorts LinkDiagram.castSumPortsInv
              bijectionSum bijectionSumBwd
            dsimp only
            rw [dite_eq_left (by omega0 : h.val / 2 < 2 * D₁.crossings)]
          rw [hGlueB]
        · have hOut : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
          have hOut1 : h1 = outHalf p1 := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
          rw [hOut, hOut1, edgeInvFwd_out, edgeInvFwd_out]
          change 2 * (D.glue.forward p).val = 2 * (D₁.glue.forward p1).val
          have hGlueF : (D.glue.forward p).val = (D₁.glue.forward p1).val := by
            unfold D LinkDiagram.disjointUnion Bijection.comp LinkDiagram.castSumPorts LinkDiagram.castSumPortsInv
              bijectionSum bijectionSumFwd
            dsimp only
            rw [dite_eq_left (by omega0 : h.val / 2 < 2 * D₁.crossings)]
          rw [hGlueF]
      let e1 := edgeInvFwd D₁ h1
      let c1 : Fin D₁.crossings := ⟨e1.val / 4, by have := e1.isLt; omega0⟩
      let r1 := e1.val % 4
      have hr1 : r1 < 4 := by omega0
      have he1 : e1 = ⟨4 * c1.val + r1, by have := c1.isLt; omega0⟩ :=
        Fin.ext (by change e1.val = 4 * (e1.val / 4) + e1.val % 4; omega0)
      have he : edgeInvFwd D h = ⟨4 * c1.val + r1, by have := c1.isLt; omega0⟩ :=
        Fin.ext (hEdgeEq.trans (congrArg Fin.val he1))
      change (smoothInvFwd D₁ s₁ e1).val = (smoothInvFwd D s (edgeInvFwd D h)).val
      rw [he1, he, smoothInvFwd_eval D₁ s₁ c1 r1 hr1,
          smoothInvFwd_eval D s ⟨c1.val, by have := c1.isLt; omega0⟩ r1 hr1]
      have hSign : D.signs ⟨c1.val, by have := c1.isLt; omega0⟩ = D₁.signs c1 :=
        dite_eq_left c1.isLt
      rw [hSign]; rfl
    · let h2 : Fin (4 * D₂.crossings) := ⟨h.val - 4 * D₁.crossings, by have := h.isLt; omega0⟩
      have hCastEq : (bijectionSum (stateStep D₁ s₁) (stateStep D₂ s₂)).forward (castHalf.forward h) =
          ⟨4 * D₁.crossings + ((stateStep D₂ s₂).forward h2).val,
            by have := ((stateStep D₂ s₂).forward h2).isLt; omega0⟩ := by
        unfold bijectionSum bijectionSumFwd; dsimp only; rw [dite_eq_right hLeft]
      rw [hCastEq]
      have hEdgeEq : (edgeInvFwd D h).val = 4 * D₁.crossings + (edgeInvFwd D₂ h2).val := by
        let p : Fin (2 * D.crossings) := ⟨h.val / 2, by have := h.isLt; omega0⟩
        let p2 : Fin (2 * D₂.crossings) := ⟨h2.val / 2, by have := h2.isLt; omega0⟩
        have hP2Val : p2.val = h.val / 2 - 2 * D₁.crossings := by
          change (h.val - 4 * D₁.crossings) / 2 = h.val / 2 - 2 * D₁.crossings; omega0
        by_cases hEven : h.val % 2 = 0
        · have hEven2 : h2.val % 2 = 0 := by change (h.val - 4 * D₁.crossings) % 2 = 0; omega0
          have hIn : h = inHalf p := Fin.ext (by change h.val = 2 * (h.val / 2); omega0)
          have hIn2 : h2 = inHalf p2 := Fin.ext (by change h2.val = 2 * (h2.val / 2); omega0)
          rw [hIn, hIn2, edgeInvFwd_in, edgeInvFwd_in]
          change 2 * (D.glue.backward p).val + 1 = 4 * D₁.crossings + (2 * (D₂.glue.backward p2).val + 1)
          have hGlueB : (D.glue.backward p).val = 2 * D₁.crossings + (D₂.glue.backward p2).val := by
            unfold D LinkDiagram.disjointUnion Bijection.comp LinkDiagram.castSumPorts LinkDiagram.castSumPortsInv
              bijectionSum bijectionSumBwd
            dsimp only
            rw [dite_eq_right (by omega0 : ¬(h.val / 2 < 2 * D₁.crossings))]
            have hArg : (⟨h.val / 2 - 2 * D₁.crossings, by have := h.isLt; omega0⟩ : Fin (2 * D₂.crossings)) = p2 :=
              Fin.ext hP2Val.symm
            exact congrArg (fun q => 2 * D₁.crossings + (D₂.glue.backward q).val) hArg
          rw [hGlueB]; omega0
        · have hOdd2 : h2.val % 2 ≠ 0 := by change (h.val - 4 * D₁.crossings) % 2 ≠ 0; omega0
          have hOut : h = outHalf p := Fin.ext (by change h.val = 2 * (h.val / 2) + 1; omega0)
          have hOut2 : h2 = outHalf p2 := Fin.ext (by change h2.val = 2 * (h2.val / 2) + 1; omega0)
          rw [hOut, hOut2, edgeInvFwd_out, edgeInvFwd_out]
          change 2 * (D.glue.forward p).val = 4 * D₁.crossings + 2 * (D₂.glue.forward p2).val
          have hGlueF : (D.glue.forward p).val = 2 * D₁.crossings + (D₂.glue.forward p2).val := by
            unfold D LinkDiagram.disjointUnion Bijection.comp LinkDiagram.castSumPorts LinkDiagram.castSumPortsInv
              bijectionSum bijectionSumFwd
            dsimp only
            rw [dite_eq_right (by omega0 : ¬(h.val / 2 < 2 * D₁.crossings))]
            have hArg : (⟨h.val / 2 - 2 * D₁.crossings, by have := h.isLt; omega0⟩ : Fin (2 * D₂.crossings)) = p2 :=
              Fin.ext hP2Val.symm
            exact congrArg (fun q => 2 * D₁.crossings + (D₂.glue.forward q).val) hArg
          rw [hGlueF]; omega0
      let e2 := edgeInvFwd D₂ h2
      let c2 : Fin D₂.crossings := ⟨e2.val / 4, by have := e2.isLt; omega0⟩
      let r2 := e2.val % 4
      have hr2 : r2 < 4 := by omega0
      have he2Val : e2.val = 4 * c2.val + r2 := by
        change e2.val = 4 * (e2.val / 4) + e2.val % 4; omega0
      have he2 : e2 = ⟨4 * c2.val + r2, by have := c2.isLt; omega0⟩ := Fin.ext he2Val
      have he : edgeInvFwd D h = ⟨4 * (D₁.crossings + c2.val) + r2, by have := c2.isLt; omega0⟩ :=
        Fin.ext (by change (edgeInvFwd D h).val = 4 * (D₁.crossings + c2.val) + r2; rw [hEdgeEq, he2Val]; omega0)
      change 4 * D₁.crossings + (smoothInvFwd D₂ s₂ e2).val = (smoothInvFwd D s (edgeInvFwd D h)).val
      rw [he2, he, smoothInvFwd_eval D₂ s₂ c2 r2 hr2,
          smoothInvFwd_eval D s ⟨D₁.crossings + c2.val, by have := c2.isLt; omega0⟩ r2 hr2]
      have hSign : D.signs ⟨D₁.crossings + c2.val, by have := c2.isLt; omega0⟩ = D₂.signs c2 := by
        unfold D LinkDiagram.disjointUnion; dsimp only
        rw [dite_eq_right (by omega0 : ¬(D₁.crossings + c2.val < D₁.crossings))]
        have hSub : (⟨D₁.crossings + c2.val - D₁.crossings, by have := c2.isLt; omega0⟩ : Fin D₂.crossings) = c2 :=
          Fin.ext (by change D₁.crossings + c2.val - D₁.crossings = c2.val; omega0)
        rw [hSub]
      rw [hSign]
      change 4 * D₁.crossings + (4 * c2.val + smoothOffset (isOrientedSmoothing (D₂.signs c2) (s₂ c2)) r2) =
        4 * (D₁.crossings + c2.val) + smoothOffset (isOrientedSmoothing (D₂.signs c2) (s₂ c2)) r2
      omega0
  have hOrb : orbitCount (stateStep D s) = orbitCount (stateStep D₁ s₁) + orbitCount (stateStep D₂ s₂) := by
    have h1 := orbitCount_conjugate castHalf (stateStep D s)
      (bijectionSum (stateStep D₁ s₁) (stateStep D₂ s₂)) hConj
    rw [orbitCount_bijectionSum] at h1
    exact h1
  have hT := two_mul_stateCircles D s
  have hT1 := two_mul_stateCircles D₁ s₁
  have hT2 := two_mul_stateCircles D₂ s₂
  change stateCircles D s = stateCircles D₁ s₁ + stateCircles D₂ s₂
  omega0

/-- **Disjoint union formula for the Kauffman bracket**: for any two nonempty link diagrams
`D₁` and `D₂`, `bracket (disjointUnion D₁ D₂) = d · bracket D₁ · bracket D₂`. -/
theorem bracket_disjointUnion (D₁ D₂ : LinkDiagram)
    (h1 : 0 < D₁.crossings ∨ 0 < D₁.trivialCircles)
    (h2 : 0 < D₂.crossings ∨ 0 < D₂.trivialCircles) :
    bracket (LinkDiagram.disjointUnion D₁ D₂) = mul kauffmanD (mul (bracket D₁) (bracket D₂)) := by
  unfold bracket
  rw [← sumStates_split_mul D₁.crossings D₂.crossings (stateTerm D₁) (stateTerm D₂)
        (fun _ _ h => stateTerm_congr D₁ h) (fun _ _ h => stateTerm_congr D₂ h),
      ← sumStates_mul_left]
  refine sumStates_congr (fun (s : Fin (D₁.crossings + D₂.crossings) → Bool) => ?_)
  let s₁ : Fin D₁.crossings → Bool := fun i => s ⟨i.val, by have := i.isLt; omega0⟩
  let s₂ : Fin D₂.crossings → Bool := fun j => s ⟨D₁.crossings + j.val, by have := j.isLt; omega0⟩
  unfold stateTerm totalCircles
  change mul (varPow (stateExp (D₁.crossings + D₂.crossings) s))
      (pow kauffmanD (D₁.trivialCircles + D₂.trivialCircles +
        stateCircles (LinkDiagram.disjointUnion D₁ D₂) s - 1)) =
    mul kauffmanD (mul
      (mul (varPow (stateExp D₁.crossings s₁)) (pow kauffmanD (D₁.trivialCircles + stateCircles D₁ s₁ - 1)))
      (mul (varPow (stateExp D₂.crossings s₂)) (pow kauffmanD (D₂.trivialCircles + stateCircles D₂ s₂ - 1))))
  rw [stateExp_append D₁.crossings D₂.crossings s, ← varPow_mul, stateCircles_disjointUnion D₁ D₂ s]
  have hPos1 : 0 < D₁.trivialCircles + stateCircles D₁ s₁ := by
    rcases h1 with hC | hT
    · have := stateCircles_pos_of_crossings_pos D₁ hC s₁; omega0
    · omega0
  have hPos2 : 0 < D₂.trivialCircles + stateCircles D₂ s₂ := by
    rcases h2 with hC | hT
    · have := stateCircles_pos_of_crossings_pos D₂ hC s₂; omega0
    · omega0
  have hSub :
      D₁.trivialCircles + D₂.trivialCircles + (stateCircles D₁ s₁ + stateCircles D₂ s₂) - 1 =
        ((D₁.trivialCircles + stateCircles D₁ s₁ - 1) + (D₂.trivialCircles + stateCircles D₂ s₂ - 1)) + 1 := by
    omega0
  rw [hSub, pow_succ, pow_add]
  have hStep1 : mul (mul (varPow (stateExp D₁.crossings s₁)) (varPow (stateExp D₂.crossings s₂)))
      (mul kauffmanD (mul (pow kauffmanD (D₁.trivialCircles + stateCircles D₁ s₁ - 1))
        (pow kauffmanD (D₂.trivialCircles + stateCircles D₂ s₂ - 1)))) =
      mul kauffmanD (mul (mul (varPow (stateExp D₁.crossings s₁)) (varPow (stateExp D₂.crossings s₂)))
        (mul (pow kauffmanD (D₁.trivialCircles + stateCircles D₁ s₁ - 1))
          (pow kauffmanD (D₂.trivialCircles + stateCircles D₂ s₂ - 1)))) := by
    rw [← mul_assoc, mul_comm (mul (varPow _) (varPow _)) kauffmanD, mul_assoc]
  rw [hStep1]
  congr 1
  rw [mul_assoc (varPow (stateExp D₁.crossings s₁)),
      ← mul_assoc (varPow (stateExp D₂.crossings s₂)),
      mul_comm (varPow (stateExp D₂.crossings s₂)) (pow kauffmanD (D₁.trivialCircles + stateCircles D₁ s₁ - 1)),
      mul_assoc (pow kauffmanD (D₁.trivialCircles + stateCircles D₁ s₁ - 1)),
      ← mul_assoc (varPow (stateExp D₁.crossings s₁))]

end

end Purelib.Topology.Knot.Invariants.KauffmanBracket.Basic
