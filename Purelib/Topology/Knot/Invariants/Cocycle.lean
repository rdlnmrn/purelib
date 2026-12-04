module

public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Invariants.Quandle
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega

/-!
# Quandle 2-cocycles and Markov-invariant Boltzmann state-sum invariants

Defines finite quandle 2-cocycles `QuandleCocycle Q modulus` valued in
`ℤ / modulus ℤ`, executable Boltzmann weight evaluation along braid colorings,
and proves full Markov invariance (`Artin.Equivalent`, conjugation, and positive
or negative stabilization) of the exact weight-filtered coloring count
`cocycleCount`.

Includes the explicit non-coboundary mod-2 2-cocycle `tetrahedralCocycle` on
the four-element tetrahedral quandle `FiniteQuandle.tetrahedral`.
-/

namespace Purelib.Topology.Knot.Invariants.Cocycle

open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Invariants.Quandle

public section

/-! ## Modular addition/subtraction helpers for Boltzmann weights -/

private theorem mod_add_mul_right_c {a b m : Nat} (hPos : 0 < m) : (a + b * m) % m = a % m := by
  induction b with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ b ih =>
      have hDM1 := Division.mod_add_div (a + b * m) m
      have hDM2 := Division.mod_add_div (a + (b + 1) * m) m
      have hLt1 := Nat.mod_lt (a + b * m) hPos
      have hLt2 := Nat.mod_lt (a + (b + 1) * m) hPos
      have hStep : a + (b + 1) * m = (a + b * m) + m := by rw [Nat.succ_mul]; omega0
      have hQEq : (a + (b + 1) * m) / m = (a + b * m) / m + 1 := by
        have hEq : (a + (b + 1) * m) % m + m * ((a + (b + 1) * m) / m) =
            (a + b * m) % m + m * ((a + b * m) / m + 1) := by
          rw [Nat.mul_succ]; omega0
        by_cases hLt : (a + (b + 1) * m) / m < (a + b * m) / m + 1
        · have hMul := Nat.mul_le_mul_left m hLt
          rw [Nat.mul_succ] at hMul; omega0
        · by_cases hGt : (a + b * m) / m + 1 < (a + (b + 1) * m) / m
          · have hMul := Nat.mul_le_mul_left m hGt
            rw [Nat.mul_succ, Nat.mul_succ] at hMul; omega0
          · omega0
      rw [hQEq, Nat.mul_succ] at hDM2
      have hModEq : (a + (b + 1) * m) % m = (a + b * m) % m := by omega0
      exact hModEq.trans ih

private theorem mod_eq_of_congr {x y m : Nat} (hPos : 0 < m) (k₁ k₂ : Nat)
    (h : x + k₁ * m = y + k₂ * m) : x % m = y % m := by
  rw [← mod_add_mul_right_c (a := x) (b := k₁) hPos, h, mod_add_mul_right_c hPos]

private theorem mod_add_left {a b m : Nat} (hPos : 0 < m) : (a % m + b) % m = (a + b) % m := by
  have hDM := Division.mod_add_div a m
  exact mod_eq_of_congr hPos (a / m) 0 (by rw [Nat.zero_mul, Nat.mul_comm (a / m) m]; omega0)

private theorem mod_add_right {a b m : Nat} (hPos : 0 < m) : (a + b % m) % m = (a + b) % m := by
  have hDM := Division.mod_add_div b m
  exact mod_eq_of_congr hPos (b / m) 0 (by rw [Nat.zero_mul, Nat.mul_comm (b / m) m]; omega0)

/-- Modular addition on `Fin modulus`. -/
@[expose] def modAdd {modulus : Nat} (x y : Fin modulus) : Fin modulus :=
  ⟨(x.val + y.val) % modulus, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

/-- Modular negation on `Fin modulus`. -/
@[expose] def modNeg {modulus : Nat} (x : Fin modulus) : Fin modulus :=
  ⟨(modulus - x.val) % modulus, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

/-- Zero element of `Fin modulus`. -/
@[expose] def modZero {modulus : Nat} (hMod : 0 < modulus) : Fin modulus := ⟨0, hMod⟩

private theorem modAdd_assoc {modulus : Nat} (a b c : Fin modulus) :
    modAdd (modAdd a b) c = modAdd a (modAdd b c) := by
  have hMod : 0 < modulus := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  apply Fin.ext
  change ((a.val + b.val) % modulus + c.val) % modulus =
    (a.val + (b.val + c.val) % modulus) % modulus
  rw [mod_add_left hMod, mod_add_right hMod]
  congr 1; omega0

private theorem modAdd_comm {modulus : Nat} (a b : Fin modulus) :
    modAdd a b = modAdd b a := by
  apply Fin.ext
  change (a.val + b.val) % modulus = (b.val + a.val) % modulus
  congr 1; omega0

private theorem modAdd_zero_left {modulus : Nat} (hMod : 0 < modulus) (a : Fin modulus) :
    modAdd (modZero hMod) a = a := by
  apply Fin.ext
  change (0 + a.val) % modulus = a.val
  rw [Nat.zero_add, Remainder.mod_eq_of_lt a.isLt]

private theorem modAdd_zero_right {modulus : Nat} (hMod : 0 < modulus) (a : Fin modulus) :
    modAdd a (modZero hMod) = a := by
  rw [modAdd_comm, modAdd_zero_left]

private theorem modAdd_neg_right {modulus : Nat} (hMod : 0 < modulus) (a : Fin modulus) :
    modAdd a (modNeg a) = modZero hMod := by
  apply Fin.ext
  change (a.val + (modulus - a.val) % modulus) % modulus = 0
  rw [mod_add_right hMod]
  have ha := a.isLt
  have hEq : a.val + (modulus - a.val) = 0 + 1 * modulus := by omega0
  rw [hEq, mod_add_mul_right_c hMod, Remainder.mod_eq_of_lt hMod]

private theorem modAdd_neg_left {modulus : Nat} (hMod : 0 < modulus) (a : Fin modulus) :
    modAdd (modNeg a) a = modZero hMod := by
  rw [modAdd_comm, modAdd_neg_right]

private theorem modNeg_zero {modulus : Nat} (hMod : 0 < modulus) :
    modNeg (modZero hMod) = modZero hMod := by
  apply Fin.ext
  change (modulus - 0) % modulus = 0
  have hEq : modulus - 0 = 0 + 1 * modulus := by omega0
  rw [hEq, mod_add_mul_right_c hMod, Remainder.mod_eq_of_lt hMod]

private theorem modNeg_add {modulus : Nat} (a b : Fin modulus) :
    modNeg (modAdd a b) = modAdd (modNeg a) (modNeg b) := by
  have hMod : 0 < modulus := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hCancel : modAdd (modAdd a b) (modAdd (modNeg a) (modNeg b)) = modZero hMod := by
    rw [modAdd_assoc, ← modAdd_assoc b (modNeg a), modAdd_comm b (modNeg a),
      modAdd_assoc (modNeg a), modAdd_neg_right hMod, modAdd_zero_right, modAdd_neg_right hMod]
  have hAdd := congrArg (modAdd (modNeg (modAdd a b))) hCancel
  rw [← modAdd_assoc, modAdd_neg_left hMod, modAdd_zero_left, modAdd_zero_right] at hAdd
  exact hAdd.symm

/-! ## Finite quandle 2-cocycles -/

set_option genInjectivity false in
/-- A finite quandle 2-cocycle on `Q` with coefficients in `ℤ / modulus ℤ`. -/
structure QuandleCocycle {m : Nat} (Q : FiniteQuandle m) (modulus : Nat) (hMod : 0 < modulus) where
  /-- Local crossing Boltzmann weight `φ(a, b) ∈ Fin modulus`. -/
  weight : Fin m → Fin m → Fin modulus
  /-- Degeneracy (Reidemeister I): `φ(a, a) = 0`. -/
  degenerate : ∀ a : Fin m, weight a a = modZero hMod
  /-- 2-cocycle condition (Reidemeister III): `φ(a, b) + φ(a ▷ b, c) = φ(a, c) + φ(a ▷ c, b ▷ c)`. -/
  cocycle : ∀ a b c : Fin m,
    modAdd (weight a b) (weight (Q.op a b) c) =
      modAdd (weight a c) (weight (Q.op a c) (Q.op b c))

/-- Boltzmann weight contributed by one signed braid generator `g` acting on color tuple `v`. -/
@[expose] def generatorWeight {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (g : Generator strands) (v : Fin strands → Fin m) : Fin modulus :=
  match g.sign with
  | .positive => C.weight (v g.right) (v g.left)
  | .negative => modNeg (C.weight (Q.invOp (v g.left) (v g.right)) (v g.right))

/-- Total Boltzmann weight accumulated along a braid word acting on color tuple `v`. -/
@[expose] def wordWeight {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod) :
    Word strands → (Fin strands → Fin m) → Fin modulus
  | [], _ => modZero hMod
  | g :: rest, v =>
      modAdd (generatorWeight C g v) (wordWeight C rest (actGenerator Q g v))

/-- Boltzmann weights are additive under braid word concatenation. -/
theorem wordWeight_append {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (first second : Word strands) (v : Fin strands → Fin m) :
    wordWeight C (first ++ second) v =
      modAdd (wordWeight C first v) (wordWeight C second (actWord Q first v)) := by
  induction first generalizing v with
  | nil => exact (modAdd_zero_left hMod _).symm
  | cons g rest ih =>
      change modAdd (generatorWeight C g v) (wordWeight C (rest ++ second) (actGenerator Q g v)) =
        modAdd (modAdd (generatorWeight C g v) (wordWeight C rest (actGenerator Q g v)))
          (wordWeight C second (actWord Q rest (actGenerator Q g v)))
      rw [ih (actGenerator Q g v), modAdd_assoc]

/-- Pointwise equal color tuples yield equal `generatorWeight`. -/
theorem generatorWeight_congr {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (g : Generator strands) {v₁ v₂ : Fin strands → Fin m} (h : ∀ i, v₁ i = v₂ i) :
    generatorWeight C g v₁ = generatorWeight C g v₂ := by
  unfold generatorWeight
  cases g.sign <;> (dsimp only; rw [h g.left, h g.right])

/-- Pointwise equal color tuples yield equal `wordWeight`. -/
theorem wordWeight_congr {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (word : Word strands) {v₁ v₂ : Fin strands → Fin m} (h : ∀ i, v₁ i = v₂ i) :
    wordWeight C word v₁ = wordWeight C word v₂ := by
  induction word generalizing v₁ v₂ with
  | nil => rfl
  | cons g rest ih =>
      change modAdd (generatorWeight C g v₁) (wordWeight C rest (actGenerator Q g v₁)) =
        modAdd (generatorWeight C g v₂) (wordWeight C rest (actGenerator Q g v₂))
      rw [generatorWeight_congr C g h, ih (fun j => actGenerator_congr Q g h j)]

/-- Cancelling pair `[g, g.reverse]` contributes zero Boltzmann weight (Reidemeister II). -/
theorem wordWeight_cancel {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (g : Generator strands) (v : Fin strands → Fin m) :
    wordWeight C [g, g.reverse] v = modZero hMod := by
  have hRevL : g.reverse.left = g.left := Fin.ext rfl
  have hRevR : g.reverse.right = g.right := Fin.ext rfl
  change modAdd (generatorWeight C g v)
      (modAdd (generatorWeight C g.reverse (actGenerator Q g v)) (modZero hMod)) = modZero hMod
  rw [modAdd_zero_right]
  unfold generatorWeight
  cases hs : g.sign with
  | positive =>
      have hRS : g.reverse.sign = .negative := by unfold Generator.reverse; rw [hs]; rfl
      rw [hRS, hRevL, hRevR]
      dsimp only
      have hL : actGenerator Q g v g.left = Q.op (v g.right) (v g.left) := by
        unfold actGenerator; rw [hs]; dsimp only; exact ite_eq_left rfl
      have hR : actGenerator Q g v g.right = v g.left := by
        unfold actGenerator; rw [hs]; dsimp only; rw [ite_eq_right g.left_ne_right.symm, ite_eq_left rfl]
      rw [hL, hR, Q.inv_right, modAdd_neg_right]
  | negative =>
      have hRS : g.reverse.sign = .positive := by unfold Generator.reverse; rw [hs]; rfl
      rw [hRS, hRevL, hRevR]
      dsimp only
      have hL : actGenerator Q g v g.left = v g.right := by
        unfold actGenerator; rw [hs]; dsimp only; exact ite_eq_left rfl
      have hR : actGenerator Q g v g.right = Q.invOp (v g.left) (v g.right) := by
        unfold actGenerator; rw [hs]; dsimp only; rw [ite_eq_right g.left_ne_right.symm, ite_eq_left rfl]
      rw [hL, hR, modAdd_neg_left]

/-- Far-commuting generators yield equal Boltzmann weight in either order. -/
theorem wordWeight_far {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (first second : Generator strands)
    (sep : first.index.val + 1 < second.index.val ∨ second.index.val + 1 < first.index.val)
    (v : Fin strands → Fin m) :
    wordWeight C [first, second] v = wordWeight C [second, first] v := by
  have ⟨dLL, dLR, dRL, dRR⟩ := Artin.Generator.disjoint_of_far first second sep
  have hOut (g : Generator strands) (w : Fin strands → Fin m) (j : Fin strands)
      (hL : j ≠ g.left) (hR : j ≠ g.right) : actGenerator Q g w j = w j := by
    unfold actGenerator; cases g.sign <;> (dsimp only; rw [ite_eq_right hL, ite_eq_right hR])
  change modAdd (generatorWeight C first v)
      (modAdd (generatorWeight C second (actGenerator Q first v)) (modZero hMod)) =
    modAdd (generatorWeight C second v)
      (modAdd (generatorWeight C first (actGenerator Q second v)) (modZero hMod))
  rw [modAdd_zero_right, modAdd_zero_right]
  have h1 : generatorWeight C second (actGenerator Q first v) = generatorWeight C second v := by
    unfold generatorWeight
    cases second.sign <;> (dsimp only; rw [hOut first v second.left dLL.symm dRL.symm,
      hOut first v second.right dLR.symm dRR.symm])
  have h2 : generatorWeight C first (actGenerator Q second v) = generatorWeight C first v := by
    unfold generatorWeight
    cases first.sign <;> (dsimp only; rw [hOut second v first.left dLL dLR,
      hOut second v first.right dRL dRR])
  rw [h1, h2, modAdd_comm]

/-- Adjacent Artin braid relation preserves total Boltzmann weight (Reidemeister III). -/
theorem wordWeight_artin {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (index : Fin (strands - 2)) (sign : CrossingSign) (v : Fin strands → Fin m) :
    wordWeight C [Artin.Generator.lower index sign, Artin.Generator.upper index sign,
      Artin.Generator.lower index sign] v =
    wordWeight C [Artin.Generator.upper index sign, Artin.Generator.lower index sign,
      Artin.Generator.upper index sign] v := by
  let g0 := Artin.Generator.lower index sign
  let g1 := Artin.Generator.upper index sign
  let p0 : Fin strands := g0.left
  let p1 : Fin strands := g0.right
  let p2 : Fin strands := g1.right
  have h1L : g1.left = p1 := (Artin.Generator.lower_right_eq_upper_left index sign).symm
  have h01 : p0 ≠ p1 := g0.left_ne_right
  have h12 : p1 ≠ p2 := by rw [← h1L]; exact g1.left_ne_right
  have h02 : p0 ≠ p2 := Artin.Generator.lower_left_ne_upper_right index sign
  have h1Lp0 : p0 ≠ g1.left := by rw [h1L]; exact h01
  have hOut (g : Generator strands) (w : Fin strands → Fin m) (j : Fin strands)
      (hL : j ≠ g.left) (hR : j ≠ g.right) : actGenerator Q g w j = w j := by
    unfold actGenerator; cases g.sign <;> (dsimp only; rw [ite_eq_right hL, ite_eq_right hR])
  cases sign with
  | positive =>
      have s0 : g0.sign = .positive := rfl
      have s1 : g1.sign = .positive := rfl
      let l1 := actGenerator Q g0 v
      let l2 := actGenerator Q g1 l1
      let r1 := actGenerator Q g1 v
      let r2 := actGenerator Q g0 r1
      have hl1_0 : l1 p0 = Q.op (v p1) (v p0) := by
        unfold l1 actGenerator; rw [s0]; dsimp only; exact ite_eq_left rfl
      have hl1_1 : l1 p1 = v p0 := by
        unfold l1 actGenerator; rw [s0]; dsimp only; rw [ite_eq_right h01.symm, ite_eq_left rfl]
      have hl1_2 : l1 p2 = v p2 := hOut g0 v p2 h02.symm h12.symm
      have hl2_0 : l2 p0 = Q.op (v p1) (v p0) := (hOut g1 l1 p0 h1Lp0 h02).trans hl1_0
      have hl2_1 : l2 p1 = Q.op (v p2) (v p0) := by
        unfold l2 actGenerator; rw [s1]; dsimp only; rw [h1L, ite_eq_left rfl, hl1_2, hl1_1]
      have hr1_0 : r1 p0 = v p0 := hOut g1 v p0 h1Lp0 h02
      have hr1_1 : r1 p1 = Q.op (v p2) (v p1) := by
        unfold r1 actGenerator; rw [s1]; dsimp only; rw [h1L, ite_eq_left rfl]
      have hr1_2 : r1 p2 = v p1 := by
        unfold r1 actGenerator; rw [s1]; dsimp only; rw [h1L, ite_eq_right h12.symm, ite_eq_left rfl]
      have hr2_1 : r2 p1 = v p0 := by
        unfold r2 actGenerator; rw [s0]; dsimp only; rw [ite_eq_right h01.symm, ite_eq_left rfl, hr1_0]
      have hr2_2 : r2 p2 = v p1 := (hOut g0 r1 p2 h02.symm h12.symm).trans hr1_2
      change modAdd (generatorWeight C g0 v)
          (modAdd (generatorWeight C g1 l1)
            (modAdd (generatorWeight C g0 l2) (modZero hMod))) =
        modAdd (generatorWeight C g1 v)
          (modAdd (generatorWeight C g0 r1)
            (modAdd (generatorWeight C g1 r2) (modZero hMod)))
      rw [modAdd_zero_right, modAdd_zero_right]
      have hwL1 : generatorWeight C g0 v = C.weight (v p1) (v p0) := by
        unfold generatorWeight; rw [s0]
      have hwL2 : generatorWeight C g1 l1 = C.weight (v p2) (v p0) := by
        unfold generatorWeight; rw [s1]; dsimp only; rw [h1L, hl1_2, hl1_1]
      have hwL3 : generatorWeight C g0 l2 = C.weight (Q.op (v p2) (v p0)) (Q.op (v p1) (v p0)) := by
        unfold generatorWeight; rw [s0]; dsimp only; rw [hl2_1, hl2_0]
      have hwR1 : generatorWeight C g1 v = C.weight (v p2) (v p1) := by
        unfold generatorWeight; rw [s1]; dsimp only; rw [h1L]
      have hwR2 : generatorWeight C g0 r1 = C.weight (Q.op (v p2) (v p1)) (v p0) := by
        unfold generatorWeight; rw [s0]; dsimp only; rw [hr1_1, hr1_0]
      have hwR3 : generatorWeight C g1 r2 = C.weight (v p1) (v p0) := by
        unfold generatorWeight; rw [s1]; dsimp only; rw [h1L, hr2_2, hr2_1]
      rw [hwL1, hwL2, hwL3, hwR1, hwR2, hwR3]
      rw [← C.cocycle (v p2) (v p1) (v p0), modAdd_comm (C.weight (v p1) (v p0)), modAdd_assoc]
  | negative =>
      have s0 : g0.sign = .negative := rfl
      have s1 : g1.sign = .negative := rfl
      let l1 := actGenerator Q g0 v
      let l2 := actGenerator Q g1 l1
      let r1 := actGenerator Q g1 v
      let r2 := actGenerator Q g0 r1
      have hl1_0 : l1 p0 = v p1 := by
        unfold l1 actGenerator; rw [s0]; dsimp only; exact ite_eq_left rfl
      have hl1_1 : l1 p1 = Q.invOp (v p0) (v p1) := by
        unfold l1 actGenerator; rw [s0]; dsimp only; rw [ite_eq_right h01.symm, ite_eq_left rfl]
      have hl1_2 : l1 p2 = v p2 := hOut g0 v p2 h02.symm h12.symm
      have hl2_0 : l2 p0 = v p1 := (hOut g1 l1 p0 h1Lp0 h02).trans hl1_0
      have hl2_1 : l2 p1 = v p2 := by
        unfold l2 actGenerator; rw [s1]; dsimp only; rw [h1L, ite_eq_left rfl, hl1_2]
      have hr1_0 : r1 p0 = v p0 := hOut g1 v p0 h1Lp0 h02
      have hr1_1 : r1 p1 = v p2 := by
        unfold r1 actGenerator; rw [s1]; dsimp only; rw [h1L, ite_eq_left rfl]
      have hr1_2 : r1 p2 = Q.invOp (v p1) (v p2) := by
        unfold r1 actGenerator; rw [s1]; dsimp only; rw [h1L, ite_eq_right h12.symm, ite_eq_left rfl]
      have hr2_1 : r2 p1 = Q.invOp (v p0) (v p2) := by
        unfold r2 actGenerator; rw [s0]; dsimp only
        rw [ite_eq_right h01.symm, ite_eq_left rfl, hr1_0, hr1_1]
      have hr2_2 : r2 p2 = Q.invOp (v p1) (v p2) := (hOut g0 r1 p2 h02.symm h12.symm).trans hr1_2
      change modAdd (generatorWeight C g0 v)
          (modAdd (generatorWeight C g1 l1)
            (modAdd (generatorWeight C g0 l2) (modZero hMod))) =
        modAdd (generatorWeight C g1 v)
          (modAdd (generatorWeight C g0 r1)
            (modAdd (generatorWeight C g1 r2) (modZero hMod)))
      rw [modAdd_zero_right, modAdd_zero_right]
      have hwL1 : generatorWeight C g0 v = modNeg (C.weight (Q.invOp (v p0) (v p1)) (v p1)) := by
        unfold generatorWeight; rw [s0]
      have hwL2 : generatorWeight C g1 l1 =
          modNeg (C.weight (Q.invOp (Q.invOp (v p0) (v p1)) (v p2)) (v p2)) := by
        unfold generatorWeight; rw [s1]; dsimp only; rw [h1L, hl1_1, hl1_2]
      have hwL3 : generatorWeight C g0 l2 = modNeg (C.weight (Q.invOp (v p1) (v p2)) (v p2)) := by
        unfold generatorWeight; rw [s0]; dsimp only; rw [hl2_0, hl2_1]
      have hwR1 : generatorWeight C g1 v = modNeg (C.weight (Q.invOp (v p1) (v p2)) (v p2)) := by
        unfold generatorWeight; rw [s1]; dsimp only; rw [h1L]
      have hwR2 : generatorWeight C g0 r1 = modNeg (C.weight (Q.invOp (v p0) (v p2)) (v p2)) := by
        unfold generatorWeight; rw [s0]; dsimp only; rw [hr1_0, hr1_1]
      have hwR3 : generatorWeight C g1 r2 =
          modNeg (C.weight (Q.invOp (Q.invOp (v p0) (v p2)) (Q.invOp (v p1) (v p2)))
            (Q.invOp (v p1) (v p2))) := by
        unfold generatorWeight; rw [s1]; dsimp only; rw [h1L, hr2_1, hr2_2]
      rw [hwL1, hwL2, hwL3, hwR1, hwR2, hwR3]
      let x := Q.invOp (Q.invOp (v p0) (v p1)) (v p2)
      let y := Q.invOp (v p1) (v p2)
      let z := v p2
      have hCoc := C.cocycle x y z
      have hXY : Q.op x y = Q.invOp (v p0) (v p2) := by
        have hInvDist := Q.inv_selfDist (v p0) (v p1) (v p2)
        change Q.op (Q.invOp (Q.invOp (v p0) (v p1)) (v p2)) (Q.invOp (v p1) (v p2)) = _
        rw [hInvDist, Q.right_inv]
      have hXZ : Q.op x z = Q.invOp (v p0) (v p1) := Q.right_inv (Q.invOp (v p0) (v p1)) (v p2)
      have hYZ : Q.op y z = v p1 := Q.right_inv (v p1) (v p2)
      rw [hXY, hXZ, hYZ] at hCoc
      have hNegCoc := congrArg (modNeg) hCoc
      rw [modNeg_add, modNeg_add] at hNegCoc
      have hDist : Q.invOp (Q.invOp (v p0) (v p2)) (Q.invOp (v p1) (v p2)) = x :=
        (Q.inv_selfDist (v p0) (v p1) (v p2)).symm
      rw [hDist]
      change modAdd (modNeg (C.weight (Q.invOp (v p0) (v p1)) (v p1)))
          (modAdd (modNeg (C.weight x z)) (modNeg (C.weight y z))) =
        modAdd (modNeg (C.weight y z))
          (modAdd (modNeg (C.weight (Q.invOp (v p0) (v p2)) z))
            (modNeg (C.weight x y)))
      rw [← modAdd_assoc, modAdd_comm (modNeg (C.weight (Q.invOp (v p0) (v p1)) (v p1))),
        ← hNegCoc, modAdd_comm (modNeg (C.weight x y)),
        modAdd_comm _ (modNeg (C.weight y z))]

/-- Every local Artin rewrite preserves Boltzmann weight. -/
theorem wordWeight_rewrite {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    {left right : Word strands} (rwStep : Artin.Rewrite left right) (v : Fin strands → Fin m) :
    wordWeight C left v = wordWeight C right v := by
  cases rwStep with
  | cancel before after g =>
      rw [wordWeight_append C (before ++ [g, g.reverse]) after,
        wordWeight_append C before [g, g.reverse],
        wordWeight_append C before after,
        wordWeight_cancel C g, modAdd_zero_right]
      congr 1
      apply wordWeight_congr C after
      intro j
      rw [actWord_append Q before [g, g.reverse] v j]
      exact actGenerator_cancel Q g (actWord Q before v) j
  | far before after g₁ g₂ sep =>
      rw [wordWeight_append C (before ++ [g₁, g₂]) after,
        wordWeight_append C before [g₁, g₂],
        wordWeight_append C (before ++ [g₂, g₁]) after,
        wordWeight_append C before [g₂, g₁],
        wordWeight_far C g₁ g₂ sep]
      congr 1
      apply wordWeight_congr C after
      intro j
      rw [actWord_append Q before [g₁, g₂] v j, actWord_append Q before [g₂, g₁] v j]
      exact actGenerator_far Q g₁ g₂ sep (actWord Q before v) j
  | artin before after index sign =>
      rw [wordWeight_append C (before ++ _) after,
        wordWeight_append C before _,
        wordWeight_append C (before ++ _) after,
        wordWeight_append C before _,
        wordWeight_artin C index sign]
      congr 1
      apply wordWeight_congr C after
      intro j
      rw [actWord_append Q before _ v j, actWord_append Q before _ v j]
      exact actWord_artin Q index sign (actWord Q before v) j

/-- Every Artin word equivalence preserves Boltzmann weight. -/
theorem wordWeight_artinEquiv {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    {left right : Word strands} (equiv : Artin.Equivalent left right) (v : Fin strands → Fin m) :
    wordWeight C left v = wordWeight C right v := by
  induction equiv with
  | refl _ => rfl
  | step rwStep => exact wordWeight_rewrite C rwStep v
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Word followed by its inverse contributes zero total Boltzmann weight. -/
theorem wordWeight_inverse_sum {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (word : Word strands) (v : Fin strands → Fin m) :
    modAdd (wordWeight C word v) (wordWeight C word.inverse (actWord Q word v)) = modZero hMod := by
  rw [← wordWeight_append C word word.inverse v]
  exact wordWeight_artinEquiv C (Artin.Equivalent.append_inverse word) v

/-- Lifting a word preserves its Boltzmann weight on extended tuples. -/
private theorem wordWeight_lift {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (word : Word strands) (v : Fin (strands + 1) → Fin m) :
    wordWeight C (Markov.liftWord word) v = wordWeight C word (fun i => v i.castSucc) := by
  induction word generalizing v with
  | nil => rfl
  | cons g rest ih =>
      change modAdd (generatorWeight C (Markov.liftGenerator g) v)
          (wordWeight C (Markov.liftWord rest) (actGenerator Q (Markov.liftGenerator g) v)) =
        modAdd (generatorWeight C g (fun i => v i.castSucc))
          (wordWeight C rest (actGenerator Q g (fun i => v i.castSucc)))
      have hGen : generatorWeight C (Markov.liftGenerator g) v =
          generatorWeight C g (fun i => v i.castSucc) := by
        have hL : (Markov.liftGenerator g).left = g.left.castSucc := Fin.ext rfl
        have hR : (Markov.liftGenerator g).right = g.right.castSucc := Fin.ext rfl
        have hS : (Markov.liftGenerator g).sign = g.sign := rfl
        unfold generatorWeight
        rw [hS, hL, hR]
      rw [hGen, ih]
      congr 1
      apply wordWeight_congr C rest
      intro i
      have hL : (Markov.liftGenerator g).left = g.left.castSucc := Fin.ext rfl
      have hR : (Markov.liftGenerator g).right = g.right.castSucc := Fin.ext rfl
      have hS : (Markov.liftGenerator g).sign = g.sign := rfl
      unfold actGenerator
      rw [hS, hL, hR]
      cases g.sign <;> dsimp only
      · by_cases hiL : i = g.left
        · have hc : i.castSucc = g.left.castSucc := congrArg Fin.castSucc hiL
          rw [ite_eq_left hc, ite_eq_left hiL]
        · have hnc : i.castSucc ≠ g.left.castSucc := fun h =>
            hiL (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          rw [ite_eq_right hnc, ite_eq_right hiL]
          by_cases hiR : i = g.right
          · have hc : i.castSucc = g.right.castSucc := congrArg Fin.castSucc hiR
            rw [ite_eq_left hc, ite_eq_left hiR]
          · have hnc2 : i.castSucc ≠ g.right.castSucc := fun h =>
              hiR (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
            rw [ite_eq_right hnc2, ite_eq_right hiR]
      · by_cases hiL : i = g.left
        · have hc : i.castSucc = g.left.castSucc := congrArg Fin.castSucc hiL
          rw [ite_eq_left hc, ite_eq_left hiL]
        · have hnc : i.castSucc ≠ g.left.castSucc := fun h =>
            hiL (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
          rw [ite_eq_right hnc, ite_eq_right hiL]
          by_cases hiR : i = g.right
          · have hc : i.castSucc = g.right.castSucc := congrArg Fin.castSucc hiR
            rw [ite_eq_left hc, ite_eq_left hiR]
          · have hnc2 : i.castSucc ≠ g.right.castSucc := fun h =>
              hiR (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
            rw [ite_eq_right hnc2, ite_eq_right hiR]

/-! ## Executable Markov-invariant cocycle state-sum counts -/

/-- Exact executable count of valid `Q`-colorings of `closure` whose Boltzmann weight equals `target`. -/
@[expose] def cocycleCount {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (closure : Braid.Closure) (target : Fin modulus) : Nat :=
  countPred (m ^ closure.strands) (fun k =>
    let v := decodeTuple closure.strands k
    isFixedTuple Q closure.word v && decide (wordWeight C closure.word v = target))

/-- Complete state-sum spectrum `[cocycleCount 0, ..., cocycleCount (modulus - 1)]`. -/
@[expose] def cocycleSpectrum {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (closure : Braid.Closure) : List Nat :=
  List.ofFn (fun r : Fin modulus => cocycleCount C closure r)

private theorem and_eq_true_iff {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | true =>
      cases b with
      | false => exact ⟨fun h => (by cases h), fun h => (by cases h.2)⟩
      | true => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- Artin equivalence preserves `cocycleCount`. -/
theorem cocycleCount_artin {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    {left right : Word strands} (equiv : Artin.Equivalent left right) (target : Fin modulus) :
    cocycleCount C ⟨strands, left⟩ target = cocycleCount C ⟨strands, right⟩ target := by
  unfold cocycleCount
  refine countPred_eq_of_bijection
    (fun k hk => ⟨k, by
      have ⟨hFix, hW⟩ := and_eq_true_iff.mp hk
      apply and_eq_true_iff.mpr
      refine ⟨(isFixedTuple_eq_true_iff Q right _).mpr (fun i =>
          (actWord_artinEquiv Q equiv _ i).symm.trans ((isFixedTuple_eq_true_iff Q left _).mp hFix i)), ?_⟩
      exact decide_eq_true ((wordWeight_artinEquiv C equiv _).symm.trans (of_decide_eq_true hW))⟩)
    (fun k hk => ⟨k, by
      have ⟨hFix, hW⟩ := and_eq_true_iff.mp hk
      apply and_eq_true_iff.mpr
      refine ⟨(isFixedTuple_eq_true_iff Q left _).mpr (fun i =>
          (actWord_artinEquiv Q equiv _ i).trans ((isFixedTuple_eq_true_iff Q right _).mp hFix i)), ?_⟩
      exact decide_eq_true ((wordWeight_artinEquiv C equiv _).trans (of_decide_eq_true hW))⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Markov conjugation preserves `cocycleCount`. -/
theorem cocycleCount_conjugate {m strands modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (conj word : Word strands) (target : Fin modulus) :
    cocycleCount C ⟨strands, word⟩ target =
      cocycleCount C ⟨strands, conj ++ word ++ conj.inverse⟩ target := by
  unfold cocycleCount
  let fwd (k : Fin (m ^ strands))
      (hk : (isFixedTuple Q word (decodeTuple strands k) &&
        decide (wordWeight C word (decodeTuple strands k) = target)) = true) :
      { j : Fin (m ^ strands) //
        (isFixedTuple Q (conj ++ word ++ conj.inverse) (decodeTuple strands j) &&
          decide (wordWeight C (conj ++ word ++ conj.inverse) (decodeTuple strands j) = target)) = true } :=
    let v := decodeTuple strands k
    let v' := actWord Q conj.inverse v
    let j := encodeTuple strands v'
    ⟨j, by
      have ⟨hFixB, hWB⟩ := and_eq_true_iff.mp hk
      have hFix := (isFixedTuple_eq_true_iff Q word v).mp hFixB
      have hW : wordWeight C word v = target := of_decide_eq_true hWB
      have hDec : ∀ x, decodeTuple strands j x = v' x := decodeTuple_encodeTuple strands v'
      have h1 : ∀ x, actWord Q conj v' x = v x := actWord_inverse_left Q conj v
      have hMid : ∀ x, actWord Q (conj ++ word) v' x = v x := fun x => by
        rw [actWord_append Q conj word v' x]
        exact (actWord_congr Q word h1 x).trans (hFix x)
      apply and_eq_true_iff.mpr
      refine ⟨(isFixedTuple_eq_true_iff Q _ _).mpr (fun i => by
          rw [actWord_congr Q _ hDec i, hDec i, actWord_append Q (conj ++ word) conj.inverse]
          exact actWord_congr Q conj.inverse hMid i), ?_⟩
      apply decide_eq_true
      rw [wordWeight_congr C _ hDec, wordWeight_append C (conj ++ word) conj.inverse,
        wordWeight_append C conj word, wordWeight_congr C word h1,
        wordWeight_congr C conj.inverse hMid, hW]
      have hCancel := wordWeight_inverse_sum C conj v'
      rw [wordWeight_congr C conj.inverse h1] at hCancel
      rw [modAdd_comm (wordWeight C conj v') target, modAdd_assoc, hCancel, modAdd_zero_right]⟩
  let bwd (j : Fin (m ^ strands))
      (hj : (isFixedTuple Q (conj ++ word ++ conj.inverse) (decodeTuple strands j) &&
        decide (wordWeight C (conj ++ word ++ conj.inverse) (decodeTuple strands j) = target)) = true) :
      { k : Fin (m ^ strands) //
        (isFixedTuple Q word (decodeTuple strands k) &&
          decide (wordWeight C word (decodeTuple strands k) = target)) = true } :=
    let w := decodeTuple strands j
    let w' := actWord Q conj w
    let k := encodeTuple strands w'
    ⟨k, by
      have ⟨hFixB, hWB⟩ := and_eq_true_iff.mp hj
      have hFix := (isFixedTuple_eq_true_iff Q (conj ++ word ++ conj.inverse) w).mp hFixB
      have hW : wordWeight C (conj ++ word ++ conj.inverse) w = target := of_decide_eq_true hWB
      have hDec : ∀ x, decodeTuple strands k x = w' x := decodeTuple_encodeTuple strands w'
      have hApply : ∀ x, actWord Q conj.inverse (actWord Q word w') x = w x := fun x => by
        have hx := hFix x
        rw [actWord_append Q (conj ++ word) conj.inverse w x] at hx
        exact (actWord_congr Q conj.inverse (fun y => (actWord_append Q conj word w y).symm) x).trans hx
      have hWFix : ∀ i, actWord Q word w' i = w' i := fun i => by
        have hUndo := actWord_congr Q conj hApply i
        rw [actWord_inverse_left Q conj (actWord Q word w') i] at hUndo
        exact hUndo
      apply and_eq_true_iff.mpr
      refine ⟨(isFixedTuple_eq_true_iff Q word _).mpr (fun i => by
          rw [actWord_congr Q word hDec i, hDec i]; exact hWFix i), ?_⟩
      apply decide_eq_true
      rw [wordWeight_congr C word hDec]
      rw [wordWeight_append C (conj ++ word) conj.inverse w,
        wordWeight_append C conj word w] at hW
      have hMidW : ∀ x, actWord Q (conj ++ word) w x = w' x := fun x => by
        rw [actWord_append Q conj word w x]; exact hWFix x
      rw [wordWeight_congr C conj.inverse hMidW] at hW
      have hCancel := wordWeight_inverse_sum C conj w
      rw [modAdd_comm (wordWeight C conj w) (wordWeight C word w'), modAdd_assoc,
        hCancel, modAdd_zero_right] at hW
      exact hW⟩
  refine countPred_eq_of_bijection fwd bwd (fun k _ => ?_) (fun j _ => ?_)
  · dsimp only [fwd, bwd]
    have hEq : encodeTuple strands (actWord Q conj (decodeTuple strands
        (encodeTuple strands (actWord Q conj.inverse (decodeTuple strands k))))) =
        encodeTuple strands (decodeTuple strands k) :=
      encodeTuple_congr strands _ _ (fun i => by
        rw [actWord_congr Q conj (decodeTuple_encodeTuple strands _) i,
          actWord_inverse_left Q conj _ i])
    exact hEq.trans (encodeTuple_decodeTuple strands k)
  · dsimp only [fwd, bwd]
    have hEq : encodeTuple strands (actWord Q conj.inverse (decodeTuple strands
        (encodeTuple strands (actWord Q conj (decodeTuple strands j))))) =
        encodeTuple strands (decodeTuple strands j) :=
      encodeTuple_congr strands _ _ (fun i => by
        rw [actWord_congr Q conj.inverse (decodeTuple_encodeTuple strands _) i,
          actWord_inverse_right Q conj _ i])
    exact hEq.trans (encodeTuple_decodeTuple strands j)

/-- Positive or negative Markov stabilization preserves `cocycleCount`. -/
theorem cocycleCount_stabilize {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    (closure : Braid.Closure) (nonempty : 0 < closure.strands) (sign : CrossingSign)
    (target : Fin modulus) :
    cocycleCount C closure target =
      cocycleCount C (Markov.stabilize closure nonempty sign) target := by
  let n := closure.strands
  let w := closure.word
  let top : Fin n := ⟨n - 1, by omega0⟩
  let stabGen := Markov.stabilizeGenerator n nonempty sign
  have hStabL : stabGen.left = top.castSucc := Fin.ext rfl
  have hStabR : stabGen.right = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega0)
  have hStabS : stabGen.sign = sign := rfl
  have hStabOther : ∀ (u : Fin (n + 1) → Fin m) (i : Fin n), i ≠ top →
      actGenerator Q stabGen u i.castSucc = u i.castSucc := fun u i hi => by
    unfold actGenerator
    have hNotL : i.castSucc ≠ stabGen.left := fun h =>
      hi (Fin.ext (by have hv := congrArg Fin.val h; rw [hStabL] at hv; exact hv))
    have hNotR : i.castSucc ≠ stabGen.right := fun h => by
      have hv := congrArg Fin.val h; rw [hStabR] at hv; change i.val = n at hv; have := i.isLt; omega0
    cases stabGen.sign <;> (dsimp only; rw [ite_eq_right hNotL, ite_eq_right hNotR])
  have hStabDegWeight (u : Fin (n + 1) → Fin m) (hEq : u top.castSucc = u (Fin.last n)) :
      generatorWeight C stabGen u = modZero hMod := by
    unfold generatorWeight
    rw [hStabS, hStabL, hStabR, hEq]
    cases sign
    · exact C.degenerate (u (Fin.last n))
    · dsimp only; rw [Q.inv_idempotent, C.degenerate, modNeg_zero]
  let extendTuple (v : Fin n → Fin m) (s : Fin (n + 1)) : Fin m :=
    if h : s.val < n then v ⟨s.val, h⟩ else v top
  have extend_castSucc (v : Fin n → Fin m) (i : Fin n) : extendTuple v i.castSucc = v i :=
    dite_eq_left i.isLt
  have extend_last (v : Fin n → Fin m) : extendTuple v (Fin.last n) = v top :=
    dite_eq_right (Nat.lt_irrefl n)
  let fwd (k : Fin (m ^ n))
      (hk : (isFixedTuple Q w (decodeTuple n k) &&
        decide (wordWeight C w (decodeTuple n k) = target)) = true) :
      { j : Fin (m ^ (n + 1)) //
        (isFixedTuple Q (Markov.stabilizeWord nonempty sign w) (decodeTuple (n + 1) j) &&
          decide (wordWeight C (Markov.stabilizeWord nonempty sign w)
            (decodeTuple (n + 1) j) = target)) = true } :=
    let v := decodeTuple n k
    let v' := extendTuple v
    let j := encodeTuple (n + 1) v'
    ⟨j, by
      have ⟨hFixB, hWB⟩ := and_eq_true_iff.mp hk
      have hFix := (isFixedTuple_eq_true_iff Q w v).mp hFixB
      have hW : wordWeight C w v = target := of_decide_eq_true hWB
      have hDec := decodeTuple_encodeTuple (n + 1) v'
      let u := actWord Q (Markov.liftWord w) v'
      have huOld : ∀ i : Fin n, u i.castSucc = v i := fun i =>
        ((actWord_lift Q w v').1 i).trans ((actWord_congr Q w (extend_castSucc v) i).trans (hFix i))
      have huLast : u (Fin.last n) = v top := (actWord_lift Q w v').2.trans (extend_last v)
      apply and_eq_true_iff.mpr
      constructor
      · apply (isFixedTuple_eq_true_iff Q _ _).mpr
        intro s
        rw [actWord_congr Q _ hDec s, hDec s]
        change actWord Q (Markov.liftWord w ++ [stabGen]) v' s = v' s
        rw [actWord_append Q (Markov.liftWord w) [stabGen]]
        change actGenerator Q stabGen u s = v' s
        by_cases hs : s.val < n
        · let i : Fin n := ⟨s.val, hs⟩
          have hsEq : s = i.castSucc := Fin.ext rfl
          rw [hsEq]
          have hvI : v' i.castSucc = v i := extend_castSucc v i
          rw [hvI]
          by_cases hTop : i = top
          · rw [hTop]
            unfold actGenerator
            rw [hStabS, hStabL, hStabR]
            cases sign <;> dsimp only
            · rw [ite_eq_left rfl, huLast, huOld top, Q.idempotent]
            · rw [ite_eq_left rfl, huLast]
          · exact (hStabOther u i hTop).trans (huOld i)
        · have hsEq : s = Fin.last n := Fin.ext (by have := s.isLt; change s.val = n; omega0)
          rw [hsEq]
          have hvL : v' (Fin.last n) = v top := extend_last v
          rw [hvL]
          unfold actGenerator
          rw [hStabS, hStabL, hStabR]
          have hNeLR : Fin.last n ≠ top.castSucc := by
            rw [← hStabL, ← hStabR]; exact stabGen.left_ne_right.symm
          cases sign <;> dsimp only
          · rw [ite_eq_right hNeLR, ite_eq_left rfl, huOld top]
          · rw [ite_eq_right hNeLR, ite_eq_left rfl, huOld top, huLast, Q.inv_idempotent]
      · apply decide_eq_true
        rw [wordWeight_congr C _ hDec]
        change wordWeight C (Markov.liftWord w ++ [stabGen]) v' = target
        rw [wordWeight_append C (Markov.liftWord w) [stabGen] v', wordWeight_lift C w v',
          wordWeight_congr C w (extend_castSucc v), hW]
        change modAdd target (modAdd (generatorWeight C stabGen u) (modZero hMod)) = target
        rw [modAdd_zero_right, hStabDegWeight u ((huOld top).trans huLast.symm), modAdd_zero_right]⟩
  let bwd (j : Fin (m ^ (n + 1)))
      (hj : (isFixedTuple Q (Markov.stabilizeWord nonempty sign w) (decodeTuple (n + 1) j) &&
        decide (wordWeight C (Markov.stabilizeWord nonempty sign w)
          (decodeTuple (n + 1) j) = target)) = true) :
      { k : Fin (m ^ n) //
        (isFixedTuple Q w (decodeTuple n k) &&
          decide (wordWeight C w (decodeTuple n k) = target)) = true } :=
    let v' := decodeTuple (n + 1) j
    let v : Fin n → Fin m := fun i => v' i.castSucc
    let k := encodeTuple n v
    ⟨k, by
      have ⟨hFixB, hWB⟩ := and_eq_true_iff.mp hj
      have hFix := (isFixedTuple_eq_true_iff Q _ v').mp hFixB
      have hW : wordWeight C (Markov.stabilizeWord nonempty sign w) v' = target := of_decide_eq_true hWB
      have ⟨_, hOldFix, hUEq⟩ := stab_fixed_top_eq Q nonempty sign w v' hFix
      have hDec := decodeTuple_encodeTuple n v
      apply and_eq_true_iff.mpr
      refine ⟨(isFixedTuple_eq_true_iff Q w _).mpr (fun i => by
          rw [actWord_congr Q w hDec i, hDec i]; exact hOldFix i), ?_⟩
      apply decide_eq_true
      rw [wordWeight_congr C w hDec]
      change wordWeight C (Markov.liftWord w ++ [stabGen]) v' = target at hW
      rw [wordWeight_append C (Markov.liftWord w) [stabGen] v', wordWeight_lift C w v'] at hW
      change modAdd (wordWeight C w v)
          (modAdd (generatorWeight C stabGen (actWord Q (Markov.liftWord w) v')) (modZero hMod)) =
        target at hW
      rw [modAdd_zero_right, hStabDegWeight _ hUEq, modAdd_zero_right] at hW
      exact hW⟩
  refine countPred_eq_of_bijection fwd bwd (fun k _ => ?_) (fun j hj => ?_)
  · dsimp only [fwd, bwd]
    have hEq : encodeTuple n (fun i => decodeTuple (n + 1)
        (encodeTuple (n + 1) (extendTuple (decodeTuple n k))) i.castSucc) =
        encodeTuple n (decodeTuple n k) :=
      encodeTuple_congr n _ _ (fun i => by
        rw [decodeTuple_encodeTuple (n + 1), extend_castSucc])
    exact hEq.trans (encodeTuple_decodeTuple n k)
  · dsimp only [fwd, bwd]
    have hFixB := (and_eq_true_iff.mp hj).1
    have hTopEq := (stab_fixed_top_eq Q nonempty sign w (decodeTuple (n + 1) j)
      ((isFixedTuple_eq_true_iff Q _ _).mp hFixB)).1
    have hEq : encodeTuple (n + 1) (extendTuple (decodeTuple n
        (encodeTuple n (fun i => decodeTuple (n + 1) j i.castSucc)))) =
        encodeTuple (n + 1) (decodeTuple (n + 1) j) :=
      encodeTuple_congr (n + 1) _ _ (fun s => by
        by_cases hs : s.val < n
        · let i : Fin n := ⟨s.val, hs⟩
          have hsEq : s = i.castSucc := Fin.ext rfl
          rw [hsEq, extend_castSucc, decodeTuple_encodeTuple n]
        · have hsEq : s = Fin.last n := Fin.ext (by have := s.isLt; change s.val = n; omega0)
          rw [hsEq, extend_last, decodeTuple_encodeTuple n, ← hTopEq])
    exact hEq.trans (encodeTuple_decodeTuple (n + 1) j)

/-- Full Markov invariance of quandle 2-cocycle state-sum counts. -/
theorem cocycleCount_markov {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    {left right : Braid.Closure} (equiv : Markov.Equivalent left right) (target : Fin modulus) :
    cocycleCount C left target = cocycleCount C right target := by
  induction equiv with
  | refl _ => rfl
  | step move =>
      match move with
      | .artin hArtin => exact cocycleCount_artin C hArtin target
      | .conjugate conj word => exact cocycleCount_conjugate C conj word target
      | .stabilize c nonempty sign => exact cocycleCount_stabilize C c nonempty sign target
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Non-equivalence certificate from distinct quandle 2-cocycle state-sum counts. -/
theorem not_markovEquivalent_of_cocycleCount_ne {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    {left right : Braid.Closure} (target : Fin modulus)
    (hNe : cocycleCount C left target ≠ cocycleCount C right target) :
    ¬ Markov.Equivalent left right :=
  fun equiv => hNe (cocycleCount_markov C equiv target)

/-- Full Markov invariance of the entire quandle 2-cocycle state-sum spectrum. -/
theorem cocycleSpectrum_markov {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    {left right : Braid.Closure} (equiv : Markov.Equivalent left right) :
    cocycleSpectrum C left = cocycleSpectrum C right :=
  OfFn.Basic.ofFn_congr (fun r => cocycleCount_markov C equiv r)

/-- Non-equivalence certificate from distinct quandle 2-cocycle state-sum spectra. -/
theorem not_markovEquivalent_of_cocycleSpectrum_ne {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod)
    {left right : Braid.Closure}
    (hNe : cocycleSpectrum C left ≠ cocycleSpectrum C right) :
    ¬ Markov.Equivalent left right :=
  fun equiv => hNe (cocycleSpectrum_markov C equiv)

private theorem filter_const_false {α : Type} :
    ∀ xs : List α, xs.filter (fun _ => false) = []
  | [] => rfl
  | _ :: rest => by rw [Filter.filter_cons]; exact filter_const_false rest

/-- The unknot `⟨1, []⟩` has all `m` colorings concentrated at Boltzmann weight `0`. -/
theorem cocycleCount_unknot {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod) (target : Fin modulus) :
    cocycleCount C ⟨1, []⟩ target = if target = modZero hMod then m else 0 := by
  unfold cocycleCount
  cases decEq target (modZero hMod) with
  | isTrue hEq =>
      rw [ite_eq_left hEq]
      have hPow1 : m ^ 1 = m := Nat.one_mul m
      have hBi : countPred (m ^ 1) (fun k =>
          isFixedTuple Q [] (decodeTuple 1 k) &&
            decide (wordWeight C [] (decodeTuple 1 k) = target)) =
          countPred m (fun _ => true) :=
        countPred_eq_of_bijection
          (fun k _ => ⟨⟨k.val, Nat.lt_of_lt_of_eq k.isLt hPow1⟩, rfl⟩)
          (fun a _ => ⟨⟨a.val, Nat.lt_of_lt_of_eq a.isLt hPow1.symm⟩,
            and_eq_true_iff.mpr
              ⟨(isFixedTuple_eq_true_iff Q [] _).mpr (fun _ => rfl),
               decide_eq_true hEq.symm⟩⟩)
          (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl)
      exact hBi.trans (countPred_const_true m)
  | isFalse hNe =>
      rw [ite_eq_right hNe]
      have hBi : countPred (m ^ 1) (fun k =>
          isFixedTuple Q [] (decodeTuple 1 k) &&
            decide (wordWeight C [] (decodeTuple 1 k) = target)) =
          countPred 0 (fun _ => false) :=
        countPred_eq_of_bijection
          (fun k hk =>
            let hW : modZero hMod = target := of_decide_eq_true (and_eq_true_iff.mp hk).2
            False.elim (hNe hW.symm))
          (fun j _ => Fin.elim0 j)
          (fun k hk =>
            let hW : modZero hMod = target := of_decide_eq_true (and_eq_true_iff.mp hk).2
            False.elim (hNe hW.symm))
          (fun j _ => Fin.elim0 j)
      exact hBi.trans (by unfold countPred filterFin; rw [filter_const_false]; rfl)

private theorem foldl_add_shift :
    ∀ (xs : List Nat) (acc : Nat), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => (Nat.add_zero acc).symm
  | x :: rest, acc => by
      change rest.foldl (· + ·) (acc + x) = acc + rest.foldl (· + ·) (0 + x)
      rw [foldl_add_shift rest (acc + x), foldl_add_shift rest (0 + x), Nat.zero_add, Nat.add_assoc]

private theorem sum_ofFn_zero {k : Nat} :
    (List.ofFn (fun _ : Fin k => (0 : Nat))).foldl (· + ·) 0 = 0 := by
  induction k with
  | zero => rw [List.ofFn_zero]; rfl
  | succ k ih =>
      rw [OfFn.Basic.ofFn_succ]
      change (List.ofFn (fun _ : Fin k => (0 : Nat))).foldl (· + ·) (0 + 0) = 0
      exact ih

private theorem sum_ofFn_add_indicator :
    ∀ (k : Nat) (target : Fin k) (f : Fin k → Nat),
      (List.ofFn (fun r : Fin k => if target = r then f r + 1 else f r)).foldl (· + ·) 0 =
        (List.ofFn f).foldl (· + ·) 0 + 1
  | 0, target, _ => Fin.elim0 target
  | k + 1, target, f => by
      rw [OfFn.Basic.ofFn_succ, OfFn.Basic.ofFn_succ]
      change (List.ofFn (fun i : Fin k =>
          if target = i.succ then f i.succ + 1 else f i.succ)).foldl (· + ·)
            (0 + (if target = 0 then f 0 + 1 else f 0)) =
        (List.ofFn (fun i : Fin k => f i.succ)).foldl (· + ·) (0 + f 0) + 1
      rw [foldl_add_shift (List.ofFn (fun i : Fin k =>
            if target = i.succ then f i.succ + 1 else f i.succ)),
          foldl_add_shift (List.ofFn (fun i : Fin k => f i.succ)),
          Nat.zero_add, Nat.zero_add]
      rcases target with ⟨tv, htv⟩
      cases tv with
      | zero =>
          have hEq0 : (⟨0, htv⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
          rw [ite_eq_left hEq0]
          have hTail : List.ofFn (fun i : Fin k =>
              if (⟨0, htv⟩ : Fin (k + 1)) = i.succ then f i.succ + 1 else f i.succ) =
              List.ofFn (fun i : Fin k => f i.succ) :=
            OfFn.Basic.ofFn_congr (fun i =>
              ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h)))
          rw [hTail, Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc]
      | succ tv' =>
          let t : Fin k := ⟨tv', Nat.lt_of_succ_lt_succ htv⟩
          have hNe0 : (⟨tv' + 1, htv⟩ : Fin (k + 1)) ≠ 0 := fun h =>
            Nat.noConfusion (congrArg Fin.val h)
          rw [ite_eq_right hNe0]
          have hTail : List.ofFn (fun i : Fin k =>
              if (⟨tv' + 1, htv⟩ : Fin (k + 1)) = i.succ then f i.succ + 1 else f i.succ) =
              List.ofFn (fun i : Fin k => if t = i then f i.succ + 1 else f i.succ) :=
            OfFn.Basic.ofFn_congr (fun i => by
              cases Nat.decEq t.val i.val with
              | isTrue hEqVal =>
                  have hEq : t = i := Fin.ext hEqVal
                  have hEqS : (⟨tv' + 1, htv⟩ : Fin (k + 1)) = i.succ :=
                    Fin.ext (congrArg Nat.succ hEqVal)
                  rw [ite_eq_left hEqS, ite_eq_left hEq]
              | isFalse hNeVal =>
                  have hNe : t ≠ i := fun h => hNeVal (congrArg Fin.val h)
                  have hNeS : (⟨tv' + 1, htv⟩ : Fin (k + 1)) ≠ i.succ := fun h =>
                    hNeVal (Nat.succ.inj (congrArg Fin.val h))
                  rw [ite_eq_right hNeS, ite_eq_right hNe])
          rw [hTail, sum_ofFn_add_indicator k t (fun i => f i.succ)]
          exact (Nat.add_assoc (f 0) _ 1).symm

private theorem sum_filter_partition {α : Type} {modulus : Nat}
    (p : α → Bool) (w : α → Fin modulus) :
    ∀ xs : List α,
      (List.ofFn (fun r : Fin modulus =>
        (xs.filter (fun x => p x && decide (w x = r))).length)).foldl (· + ·) 0 =
        (xs.filter p).length
  | [] => sum_ofFn_zero
  | x :: rest => by
      rw [Filter.filter_cons]
      cases hp : p x with
      | false =>
          have hCong : List.ofFn (fun r : Fin modulus =>
              ((x :: rest).filter (fun y => p y && decide (w y = r))).length) =
              List.ofFn (fun r : Fin modulus =>
                (rest.filter (fun y => p y && decide (w y = r))).length) :=
            OfFn.Basic.ofFn_congr (fun r => by
              rw [Filter.filter_cons, hp]; rfl)
          rw [hCong]
          exact sum_filter_partition p w rest
      | true =>
          have hCong : List.ofFn (fun r : Fin modulus =>
              ((x :: rest).filter (fun y => p y && decide (w y = r))).length) =
              List.ofFn (fun r : Fin modulus =>
                if w x = r then
                  (rest.filter (fun y => p y && decide (w y = r))).length + 1
                else
                  (rest.filter (fun y => p y && decide (w y = r))).length) :=
            OfFn.Basic.ofFn_congr (fun r => by
              rw [Filter.filter_cons, hp]
              change ((if decide (w x = r) then x :: rest.filter _ else rest.filter _).length) = _
              cases decEq (w x) r with
              | isTrue hEq => rw [decide_eq_true hEq, ite_eq_left hEq]; rfl
              | isFalse hNe => rw [decide_eq_false hNe, ite_eq_right hNe]; rfl)
          rw [hCong, sum_ofFn_add_indicator modulus (w x), sum_filter_partition p w rest]
          rfl

/-- **Partition identity**: summing the quandle 2-cocycle state-sum spectrum across all weights
`r ∈ ℤ / modulus ℤ` recovers the exact underlying quandle coloring count `coloringCount Q c`. -/
theorem cocycleSpectrum_sum_eq_coloringCount {m modulus : Nat} {hMod : 0 < modulus}
    {Q : FiniteQuandle m} (C : QuandleCocycle Q modulus hMod) (closure : Braid.Closure) :
    (cocycleSpectrum C closure).foldl (· + ·) 0 = coloringCount Q closure := by
  unfold cocycleSpectrum cocycleCount coloringCount countPred filterFin
  exact sum_filter_partition
    (fun k => isFixedTuple Q closure.word (decodeTuple closure.strands k))
    (fun k => wordWeight C closure.word (decodeTuple closure.strands k))
    (List.ofFn fun i : Fin (m ^ closure.strands) => i)

/-! ## Explicit non-coboundary 2-cocycle on the tetrahedral quandle `Q_4` -/

/-- Explicit non-coboundary `ℤ / 2ℤ`-valued 2-cocycle on `FiniteQuandle.tetrahedral`:
`φ(a, b) = 1` iff `a ≠ b ∧ a < 3 ∧ b < 3`, and `0` otherwise. -/
@[expose] def tetrahedralCocycle : QuandleCocycle FiniteQuandle.tetrahedral 2 (by decide) where
  weight a b :=
    if a.val ≠ b.val ∧ a.val < 3 ∧ b.val < 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  degenerate := by decide
  cocycle := by decide

end

end Purelib.Topology.Knot.Invariants.Cocycle
