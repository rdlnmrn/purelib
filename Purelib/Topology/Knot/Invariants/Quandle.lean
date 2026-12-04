module

public import Purelib.Topology.Knot.Braid.Artin
public import Purelib.Topology.Knot.Braid.Basic
public import Purelib.Topology.Knot.Braid.Markov
public import Purelib.Topology.Knot.Closure.Orbits
import Purelib.Data.Fin.Bijection.Transposition
import Purelib.Data.Fin.Cardinality
import Purelib.Data.List.Filter
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Remainder
import Purelib.Tactic.QuotientFreeOmega

/-!
# Finite quandles, braid quandle actions, and Markov-invariant coloring counts

Defines constructive finite quandles on `Fin m`, including trivial quandles,
dihedral quandles `FiniteQuandle.dihedral m` (Fox `m`-colorings), linear Alexander
quandles, and the four-element tetrahedral quandle `FiniteQuandle.tetrahedral`.

Defines the executable right quandle action of any braid word on color tuples
`Fin n → Fin m`, exact coloring enumeration via mixed-radix encoding `Fin (m ^ n)`,
and proves full Markov invariance (`Artin.Equivalent`, conjugation, and positive
or negative stabilization) of `coloringCount`.
-/

namespace Purelib.Topology.Knot.Invariants.Quandle

open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection
open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Topology.Knot.Braid
open Purelib.Topology.Knot.Braid.Artin
open Purelib.Topology.Knot.Braid.Markov
open Purelib.Topology.Knot.Closure.Labeling
open Purelib.Topology.Knot.Closure.Orbits

public section

/-! ## Finite quandles -/

set_option genInjectivity false in
/-- A constructive finite quandle on `Fin m`: a binary operation `op` (`a ▷ b`) with explicit
right inverse `invOp` (`a ▷⁻¹ b`) satisfying idempotence, right invertibility, and
right self-distributivity. -/
structure FiniteQuandle (m : Nat) where
  /-- Right quandle action `a ▷ b`. -/
  op : Fin m → Fin m → Fin m
  /-- Right inverse operation `a ▷⁻¹ b`. -/
  invOp : Fin m → Fin m → Fin m
  /-- Idempotence (Reidemeister I): `a ▷ a = a`. -/
  idempotent : ∀ a : Fin m, op a a = a
  /-- Right cancellation (Reidemeister II): `(a ▷ b) ▷⁻¹ b = a`. -/
  inv_right : ∀ a b : Fin m, invOp (op a b) b = a
  /-- Right inverse law (Reidemeister II): `(a ▷⁻¹ b) ▷ b = a`. -/
  right_inv : ∀ a b : Fin m, op (invOp a b) b = a
  /-- Right self-distributivity (Reidemeister III): `(a ▷ b) ▷ c = (a ▷ c) ▷ (b ▷ c)`. -/
  selfDist : ∀ a b c : Fin m, op (op a b) c = op (op a c) (op b c)

namespace FiniteQuandle

/-- The inverse operation is also idempotent: `a ▷⁻¹ a = a`. -/
theorem inv_idempotent {m : Nat} (Q : FiniteQuandle m) (a : Fin m) :
    Q.invOp a a = a := by
  have h := congrArg (fun x => Q.invOp x a) (Q.idempotent a)
  rw [Q.inv_right] at h
  exact h.symm

/-- Cancellation on the right: if `a ▷ c = b ▷ c`, then `a = b`. -/
theorem op_cancel_right {m : Nat} (Q : FiniteQuandle m) {a b c : Fin m}
    (h : Q.op a c = Q.op b c) : a = b := by
  have hInv := congrArg (fun x => Q.invOp x c) h
  rw [Q.inv_right, Q.inv_right] at hInv
  exact hInv

/-- Cancellation of `invOp` on the right: if `a ▷⁻¹ c = b ▷⁻¹ c`, then `a = b`. -/
theorem invOp_cancel_right {m : Nat} (Q : FiniteQuandle m) {a b c : Fin m}
    (h : Q.invOp a c = Q.invOp b c) : a = b := by
  have hOp := congrArg (fun x => Q.op x c) h
  rw [Q.right_inv, Q.right_inv] at hOp
  exact hOp

/-- Mixed self-distributivity: `(a ▷⁻¹ b) ▷ c = (a ▷ c) ▷⁻¹ (b ▷ c)`. -/
theorem op_invOp_dist {m : Nat} (Q : FiniteQuandle m) (a b c : Fin m) :
    Q.op (Q.invOp a b) c = Q.invOp (Q.op a c) (Q.op b c) := by
  apply Q.op_cancel_right (c := Q.op b c)
  rw [Q.right_inv, ← Q.selfDist, Q.right_inv]

/-- Inverse right self-distributivity: `(a ▷⁻¹ b) ▷⁻¹ c = (a ▷⁻¹ c) ▷⁻¹ (b ▷⁻¹ c)`. -/
theorem inv_selfDist {m : Nat} (Q : FiniteQuandle m) (a b c : Fin m) :
    Q.invOp (Q.invOp a b) c = Q.invOp (Q.invOp a c) (Q.invOp b c) := by
  apply Q.op_cancel_right (c := c)
  rw [Q.right_inv]
  apply Q.op_cancel_right (c := b)
  rw [Q.right_inv]
  have hStep := Q.op_invOp_dist (Q.invOp a c) (Q.invOp b c) c
  rw [Q.right_inv, Q.right_inv] at hStep
  rw [hStep, Q.right_inv]

/-- The trivial quandle on `Fin m` with `a ▷ b = a`. -/
@[expose] def trivial (m : Nat) : FiniteQuandle m where
  op a _ := a
  invOp a _ := a
  idempotent _ := rfl
  inv_right _ _ := rfl
  right_inv _ _ := rfl
  selfDist _ _ _ := rfl

private theorem mod_add_mul_right {a b m : Nat} (hPos : 0 < m) : (a + b * m) % m = a % m := by
  induction b with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ b ih =>
      have hDM1 := Division.mod_add_div (a + b * m) m
      have hDM2 := Division.mod_add_div (a + (b + 1) * m) m
      have hLt1 := Nat.mod_lt (a + b * m) hPos
      have hLt2 := Nat.mod_lt (a + (b + 1) * m) hPos
      have hStep : a + (b + 1) * m = (a + b * m) + m := by
        rw [Nat.succ_mul]; omega0
      have hQEq : (a + (b + 1) * m) / m = (a + b * m) / m + 1 := by
        have hEq : (a + (b + 1) * m) % m + m * ((a + (b + 1) * m) / m) =
            (a + b * m) % m + m * ((a + b * m) / m + 1) := by
          rw [Nat.mul_succ]; omega0
        by_cases hLt : (a + (b + 1) * m) / m < (a + b * m) / m + 1
        · have hLe : (a + (b + 1) * m) / m + 1 ≤ (a + b * m) / m + 1 := hLt
          have hMul : m * ((a + (b + 1) * m) / m + 1) ≤ m * ((a + b * m) / m + 1) :=
            Nat.mul_le_mul_left m hLe
          rw [Nat.mul_succ] at hMul
          omega0
        · by_cases hGt : (a + b * m) / m + 1 < (a + (b + 1) * m) / m
          · have hLe : (a + b * m) / m + 2 ≤ (a + (b + 1) * m) / m := hGt
            have hMul : m * ((a + b * m) / m + 2) ≤ m * ((a + (b + 1) * m) / m) :=
              Nat.mul_le_mul_left m hLe
            rw [Nat.mul_succ, Nat.mul_succ] at hMul
            omega0
          · omega0
      rw [hQEq, Nat.mul_succ] at hDM2
      have hModEq : (a + (b + 1) * m) % m = (a + b * m) % m := by omega0
      exact hModEq.trans ih

private theorem mod_eq_of_congr_mul {x y m : Nat} (hPos : 0 < m)
    (k₁ k₂ : Nat) (h : x + k₁ * m = y + k₂ * m) : x % m = y % m := by
  have h1 := mod_add_mul_right (a := x) (b := k₁) hPos
  have h2 := mod_add_mul_right (a := y) (b := k₂) hPos
  rw [← h1, h, h2]

private theorem mod_add_left_mod {a b m : Nat} (hPos : 0 < m) :
    (a % m + b) % m = (a + b) % m := by
  have hDM := Division.mod_add_div a m
  exact mod_eq_of_congr_mul hPos (a / m) 0 (by rw [Nat.zero_mul, Nat.mul_comm (a / m) m]; omega0)

private theorem mod_add_right_mod {a b m : Nat} (hPos : 0 < m) :
    (a + b % m) % m = (a + b) % m := by
  have hDM := Division.mod_add_div b m
  exact mod_eq_of_congr_mul hPos (b / m) 0 (by rw [Nat.zero_mul, Nat.mul_comm (b / m) m]; omega0)

private theorem add_mul_direct (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih]; omega0

private theorem mod_mul_left_mod {a b m : Nat} (hPos : 0 < m) :
    ((a % m) * b) % m = (a * b) % m := by
  have hDM := Division.mod_add_div a m
  have hEq : (a % m) * b + ((a / m) * b) * m = a * b + 0 * m := by
    have hDist : (a % m + m * (a / m)) * b = (a % m) * b + (m * (a / m)) * b :=
      add_mul_direct (a % m) (m * (a / m)) b
    rw [hDM] at hDist
    have hAssoc : (m * (a / m)) * b = ((a / m) * b) * m := by
      rw [Nat.mul_comm m (a / m), Nat.mul_assoc, Nat.mul_comm m b, ← Nat.mul_assoc]
    rw [hAssoc] at hDist
    rw [Nat.zero_mul, Nat.add_zero]
    exact hDist.symm
  exact mod_eq_of_congr_mul hPos ((a / m) * b) 0 hEq

private theorem mod_mul_right_mod {a b m : Nat} (hPos : 0 < m) :
    (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_comm a (b % m), mod_mul_left_mod hPos, Nat.mul_comm b a]

/-- The dihedral quandle `R_m` (`a ▷ b = (2 * b + m - a) % m`) whose colorings are classical
Fox `m`-colorings. Involutory (`invOp = op`) for every `m`. -/
@[expose] def dihedral (m : Nat) : FiniteQuandle m where
  op a b := ⟨(2 * b.val + m - a.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
  invOp a b := ⟨(2 * b.val + m - a.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
  idempotent a := by
    have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    apply Fin.ext
    change (2 * a.val + m - a.val) % m = a.val
    have ha := a.isLt
    have hEq : 2 * a.val + m - a.val = a.val + 1 * m := by omega0
    rw [hEq, mod_add_mul_right hPos, Remainder.mod_eq_of_lt ha]
  inv_right a b := by
    have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    apply Fin.ext
    change (2 * b.val + m - (2 * b.val + m - a.val) % m) % m = a.val
    have ha := a.isLt
    have hModLt := Nat.mod_lt (2 * b.val + m - a.val) hPos
    have hDM := Division.mod_add_div (2 * b.val + m - a.val) m
    have hEq : (2 * b.val + m - (2 * b.val + m - a.val) % m) + 0 * m =
        a.val + ((2 * b.val + m - a.val) / m) * m := by
      rw [Nat.zero_mul, Nat.mul_comm _ m]; omega0
    exact (mod_eq_of_congr_mul hPos 0 _ hEq).trans (Remainder.mod_eq_of_lt ha)
  right_inv a b := by
    have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    apply Fin.ext
    change (2 * b.val + m - (2 * b.val + m - a.val) % m) % m = a.val
    have ha := a.isLt
    have hModLt := Nat.mod_lt (2 * b.val + m - a.val) hPos
    have hDM := Division.mod_add_div (2 * b.val + m - a.val) m
    have hEq : (2 * b.val + m - (2 * b.val + m - a.val) % m) + 0 * m =
        a.val + ((2 * b.val + m - a.val) / m) * m := by
      rw [Nat.zero_mul, Nat.mul_comm _ m]; omega0
    exact (mod_eq_of_congr_mul hPos 0 _ hEq).trans (Remainder.mod_eq_of_lt ha)
  selfDist a b c := by
    have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    apply Fin.ext
    change (2 * c.val + m - (2 * b.val + m - a.val) % m) % m =
      (2 * ((2 * c.val + m - b.val) % m) + m - (2 * c.val + m - a.val) % m) % m
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    have hDMx := Division.mod_add_div (2 * b.val + m - a.val) m
    have hDMy := Division.mod_add_div (2 * c.val + m - b.val) m
    have hDMz := Division.mod_add_div (2 * c.val + m - a.val) m
    have hLtx := Nat.mod_lt (2 * b.val + m - a.val) hPos
    have hLty := Nat.mod_lt (2 * c.val + m - b.val) hPos
    have hLtz := Nat.mod_lt (2 * c.val + m - a.val) hPos
    have hEq : (2 * c.val + m - (2 * b.val + m - a.val) % m) +
        (2 + (2 * c.val + m - a.val) / m) * m =
        (2 * ((2 * c.val + m - b.val) % m) + m - (2 * c.val + m - a.val) % m) +
        ((2 * b.val + m - a.val) / m + 2 * ((2 * c.val + m - b.val) / m)) * m := by
      have hMul1 : (2 + (2 * c.val + m - a.val) / m) * m =
          2 * m + m * ((2 * c.val + m - a.val) / m) := by
        rw [add_mul_direct, Nat.mul_comm ((2 * c.val + m - a.val) / m) m]
      have hMul2 : ((2 * b.val + m - a.val) / m + 2 * ((2 * c.val + m - b.val) / m)) * m =
          m * ((2 * b.val + m - a.val) / m) + 2 * (m * ((2 * c.val + m - b.val) / m)) := by
        rw [add_mul_direct, Nat.mul_comm ((2 * b.val + m - a.val) / m) m,
          Nat.mul_assoc 2, Nat.mul_comm ((2 * c.val + m - b.val) / m) m]
      rw [hMul1, hMul2]
      omega0
    exact mod_eq_of_congr_mul hPos _ _ hEq

/-- The linear Alexander quandle over `ℤ / mℤ` with unit multiplier `t` (`t * tInv ≡ 1 mod m`):
`a ▷ b = (t * a + (m + 1 - t % m) * b) % m`. -/
@[expose] def alexander (m : Nat) (t tInv : Nat)
    (hUnit : (t * tInv) % m = 1 % m) : FiniteQuandle m where
  op a b := ⟨(t * a.val + (m + 1 - t % m) * b.val) % m,
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
  invOp a b := ⟨(tInv * a.val + (m + 1 - tInv % m) * b.val) % m,
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
  idempotent a := by
    have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    apply Fin.ext
    change (t * a.val + (m + 1 - t % m) * a.val) % m = a.val
    have ha := a.isLt
    have hLt := Nat.mod_lt t hPos
    have hDM := Division.mod_add_div t m
    have hEq : t * a.val + (m + 1 - t % m) * a.val + 0 * m =
        a.val + ((t / m + 1) * a.val) * m := by
      have h1 : t * a.val + (m + 1 - t % m) * a.val = (t + (m + 1 - t % m)) * a.val :=
        (add_mul_direct _ _ _).symm
      have h2 : t + (m + 1 - t % m) = 1 + (t / m + 1) * m := by
        rw [add_mul_direct, Nat.one_mul, Nat.mul_comm (t / m) m]; omega0
      rw [h1, h2, add_mul_direct, Nat.one_mul, Nat.zero_mul, Nat.add_zero,
        Nat.mul_assoc, Nat.mul_comm m a.val, ← Nat.mul_assoc]
    exact (mod_eq_of_congr_mul hPos 0 _ hEq).trans (Remainder.mod_eq_of_lt ha)
  inv_right a b := by
    have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    apply Fin.ext
    change (tInv * ((t * a.val + (m + 1 - t % m) * b.val) % m) + (m + 1 - tInv % m) * b.val) % m = a.val
    have ha := a.isLt
    rw [← mod_add_left_mod hPos, mod_mul_right_mod hPos, mod_add_left_mod hPos]
    have hLtT := Nat.mod_lt t hPos
    have hLtI := Nat.mod_lt tInv hPos
    have hDMT := Division.mod_add_div t m
    have hDMI := Division.mod_add_div tInv m
    have hUnitComm : (tInv * t) % m = 1 % m := by rw [Nat.mul_comm]; exact hUnit
    have hDMU := Division.mod_add_div (tInv * t) m
    have hDM1 := Division.mod_add_div 1 m
    have hSum : tInv * (t * a.val + (m + 1 - t % m) * b.val) + (m + 1 - tInv % m) * b.val =
        (tInv * t) * a.val + (tInv * (m + 1 - t % m) + (m + 1 - tInv % m)) * b.val := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_assoc, ← add_mul_direct]
    rw [hSum]
    have hCoeffB : (tInv * (m + 1 - t % m) + (m + 1 - tInv % m)) % m = 0 := by
      have h1 : tInv * (m + 1 - t % m) + (m + 1 - tInv % m) + (tInv * (t % m) + tInv % m) =
          tInv * (m + 1) + (m + 1) := by
        have hD : tInv * (m + 1 - t % m) + tInv * (t % m) = tInv * (m + 1) := by
          rw [← Nat.mul_add]; congr 1; omega0
        omega0
      have h2 : (tInv * (t % m) + tInv % m) % m = (1 + tInv) % m := by
        rw [← mod_add_left_mod hPos, mod_mul_right_mod hPos, hUnitComm,
          mod_add_left_mod hPos, mod_add_right_mod hPos]
      have h3 : (tInv * (m + 1) + (m + 1)) % m = (1 + tInv) % m := by
        have hExp : tInv * (m + 1) + (m + 1) = (1 + tInv) + (tInv + 1) * m := by
          rw [Nat.mul_succ, add_mul_direct, Nat.one_mul]; omega0
        rw [hExp, mod_add_mul_right hPos]
      let L := tInv * (m + 1 - t % m) + (m + 1 - tInv % m)
      let R := tInv * (t % m) + tInv % m
      have hLR : (L + R) % m = R % m := by
        change (tInv * (m + 1 - t % m) + (m + 1 - tInv % m) + (tInv * (t % m) + tInv % m)) % m = _
        rw [h1, h3, h2]
      have hLtL := Nat.mod_lt L hPos
      have hLtR := Nat.mod_lt R hPos
      have hModL : L % m = 0 := by
        by_cases hZero : L % m = 0
        · exact hZero
        · have hSumMod : (L % m + R % m) % m = R % m := by
            rw [mod_add_left_mod hPos, mod_add_right_mod hPos, hLR]
          by_cases hLtSum : L % m + R % m < m
          · rw [Remainder.mod_eq_of_lt hLtSum] at hSumMod; omega0
          · have hDM' := Division.mod_add_div (L % m + R % m) m
            have hQGe : 1 ≤ (L % m + R % m) / m := by
              by_cases hqz : (L % m + R % m) / m = 0
              · rw [hqz, Nat.mul_zero] at hDM'; have := Nat.mod_lt (L % m + R % m) hPos; omega0
              · exact Nat.pos_of_ne_zero hqz
            have hQLt : (L % m + R % m) / m < 2 := by
              by_cases hq2 : 2 ≤ (L % m + R % m) / m
              · have hMul := Nat.mul_le_mul_left m hq2; omega0
              · omega0
            have hQ1 : (L % m + R % m) / m = 1 := by omega0
            rw [hQ1, Nat.mul_one, hSumMod] at hDM'
            omega0
      exact hModL
    rw [← mod_add_right_mod hPos, ← mod_mul_left_mod hPos, hCoeffB, Nat.zero_mul,
      Remainder.mod_eq_of_lt hPos, Nat.add_zero, ← mod_mul_left_mod hPos, hUnitComm,
      mod_mul_left_mod hPos, Nat.one_mul, Remainder.mod_eq_of_lt ha]
  right_inv a b := by
    have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    apply Fin.ext
    change (t * ((tInv * a.val + (m + 1 - tInv % m) * b.val) % m) + (m + 1 - t % m) * b.val) % m = a.val
    have ha := a.isLt
    rw [← mod_add_left_mod hPos, mod_mul_right_mod hPos, mod_add_left_mod hPos]
    have hLtT := Nat.mod_lt t hPos
    have hLtI := Nat.mod_lt tInv hPos
    have hSum : t * (tInv * a.val + (m + 1 - tInv % m) * b.val) + (m + 1 - t % m) * b.val =
        (t * tInv) * a.val + (t * (m + 1 - tInv % m) + (m + 1 - t % m)) * b.val := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_assoc, ← add_mul_direct]
    rw [hSum]
    have hCoeffB : (t * (m + 1 - tInv % m) + (m + 1 - t % m)) % m = 0 := by
      have h1 : t * (m + 1 - tInv % m) + (m + 1 - t % m) + (t * (tInv % m) + t % m) =
          t * (m + 1) + (m + 1) := by
        have hD : t * (m + 1 - tInv % m) + t * (tInv % m) = t * (m + 1) := by
          rw [← Nat.mul_add]; congr 1; omega0
        omega0
      have h2 : (t * (tInv % m) + t % m) % m = (1 + t) % m := by
        rw [← mod_add_left_mod hPos, mod_mul_right_mod hPos, hUnit,
          mod_add_left_mod hPos, mod_add_right_mod hPos]
      have h3 : (t * (m + 1) + (m + 1)) % m = (1 + t) % m := by
        have hExp : t * (m + 1) + (m + 1) = (1 + t) + (t + 1) * m := by
          rw [Nat.mul_succ, add_mul_direct, Nat.one_mul]; omega0
        rw [hExp, mod_add_mul_right hPos]
      let L := t * (m + 1 - tInv % m) + (m + 1 - t % m)
      let R := t * (tInv % m) + t % m
      have hLR : (L + R) % m = R % m := by
        change (t * (m + 1 - tInv % m) + (m + 1 - t % m) + (t * (tInv % m) + t % m)) % m = _
        rw [h1, h3, h2]
      have hLtL := Nat.mod_lt L hPos
      have hLtR := Nat.mod_lt R hPos
      by_cases hZero : L % m = 0
      · exact hZero
      · have hSumMod : (L % m + R % m) % m = R % m := by
          rw [mod_add_left_mod hPos, mod_add_right_mod hPos, hLR]
        by_cases hLtSum : L % m + R % m < m
        · rw [Remainder.mod_eq_of_lt hLtSum] at hSumMod; omega0
        · have hDM' := Division.mod_add_div (L % m + R % m) m
          have hQGe : 1 ≤ (L % m + R % m) / m := by
            by_cases hqz : (L % m + R % m) / m = 0
            · rw [hqz, Nat.mul_zero] at hDM'; have := Nat.mod_lt (L % m + R % m) hPos; omega0
            · exact Nat.pos_of_ne_zero hqz
          have hQLt : (L % m + R % m) / m < 2 := by
            by_cases hq2 : 2 ≤ (L % m + R % m) / m
            · have hMul := Nat.mul_le_mul_left m hq2; omega0
            · omega0
          have hQ1 : (L % m + R % m) / m = 1 := by omega0
          rw [hQ1, Nat.mul_one, hSumMod] at hDM'
          omega0
    rw [← mod_add_right_mod hPos, ← mod_mul_left_mod hPos, hCoeffB, Nat.zero_mul,
      Remainder.mod_eq_of_lt hPos, Nat.add_zero, ← mod_mul_left_mod hPos, hUnit,
      mod_mul_left_mod hPos, Nat.one_mul, Remainder.mod_eq_of_lt ha]
  selfDist a b c := by
    have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    apply Fin.ext
    let s := m + 1 - t % m
    change (t * ((t * a.val + s * b.val) % m) + s * c.val) % m =
      (t * ((t * a.val + s * c.val) % m) + s * ((t * b.val + s * c.val) % m)) % m
    have hModL : (t * ((t * a.val + s * b.val) % m) + s * c.val) % m =
        (t * (t * a.val + s * b.val) + s * c.val) % m := by
      rw [← mod_add_left_mod hPos, mod_mul_right_mod hPos, mod_add_left_mod hPos]
    have hModR : (t * ((t * a.val + s * c.val) % m) + s * ((t * b.val + s * c.val) % m)) % m =
        (t * (t * a.val + s * c.val) + s * (t * b.val + s * c.val)) % m := by
      rw [← mod_add_left_mod hPos, mod_mul_right_mod hPos, mod_add_left_mod hPos,
        ← mod_add_right_mod hPos, mod_mul_right_mod hPos, mod_add_right_mod hPos]
    rw [hModL, hModR]
    have hLt := Nat.mod_lt t hPos
    have hDM := Division.mod_add_div t m
    have hTS : t + s = 1 + (t / m + 1) * m := by
      have hs : s = m + 1 - t % m := rfl
      rw [add_mul_direct, Nat.one_mul, Nat.mul_comm (t / m) m]; omega0
    have hLHS : t * (t * a.val + s * b.val) + s * c.val =
        (t * (t * a.val) + t * (s * b.val)) + s * c.val := by
      rw [Nat.mul_add]
    have hRHS : t * (t * a.val + s * c.val) + s * (t * b.val + s * c.val) =
        (t * (t * a.val) + t * (s * b.val)) + (t + s) * (s * c.val) := by
      rw [Nat.mul_add, Nat.mul_add, add_mul_direct]
      have hSwap : s * (t * b.val) = t * (s * b.val) := by
        rw [← Nat.mul_assoc, Nat.mul_comm s t, Nat.mul_assoc]
      rw [hSwap]
      omega0
    rw [hLHS, hRHS, hTS, add_mul_direct, Nat.one_mul]
    have hEq : ((t * (t * a.val) + t * (s * b.val)) + s * c.val) + ((t / m + 1) * (s * c.val)) * m =
        ((t * (t * a.val) + t * (s * b.val)) + (s * c.val + (t / m + 1) * m * (s * c.val))) + 0 * m := by
      have hPerm : ((t / m + 1) * (s * c.val)) * m = (t / m + 1) * m * (s * c.val) := by
        rw [Nat.mul_assoc (t / m + 1) (s * c.val) m, Nat.mul_comm (s * c.val) m,
          ← Nat.mul_assoc (t / m + 1) m (s * c.val)]
      rw [Nat.zero_mul, Nat.add_zero, hPerm]
      omega0
    exact mod_eq_of_congr_mul hPos _ 0 hEq

/-- The 4-element tetrahedral quandle `Q_4` (the conjugacy class of 3-cycles in `A_4`, or the
Alexander quandle `𝔽_4[t] / (t² + t + 1)`). Non-involutory and non-dihedral. -/
@[expose] def tetrahedral : FiniteQuandle 4 where
  op a b :=
    match a.val, b.val with
    | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨3, by decide⟩ | 0, _ => ⟨1, by decide⟩
    | 1, 0 => ⟨3, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨0, by decide⟩ | 1, _ => ⟨2, by decide⟩
    | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨3, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, _ => ⟨0, by decide⟩
    | _, 0 => ⟨2, by decide⟩ | _, 1 => ⟨0, by decide⟩ | _, 2 => ⟨1, by decide⟩ | _, _ => ⟨3, by decide⟩
  invOp a b :=
    match a.val, b.val with
    | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨3, by decide⟩ | 0, 2 => ⟨1, by decide⟩ | 0, _ => ⟨2, by decide⟩
    | 1, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨3, by decide⟩ | 1, _ => ⟨0, by decide⟩
    | 2, 0 => ⟨3, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, _ => ⟨1, by decide⟩
    | _, 0 => ⟨1, by decide⟩ | _, 1 => ⟨2, by decide⟩ | _, 2 => ⟨0, by decide⟩ | _, _ => ⟨3, by decide⟩
  idempotent := by decide
  inv_right := by decide
  right_inv := by decide
  selfDist := by decide

end FiniteQuandle

/-! ## Mixed-radix encoding of color tuples and exact subset-bijection counting -/

/-- Helper: `k / m < m ^ n` whenever `k < m ^ (n + 1)`. -/
theorem div_lt_pow_of_lt_pow_succ {m n k : Nat} (hk : k < m ^ (n + 1)) : k / m < m ^ n := by
  have hDM := Division.mod_add_div k m
  have hk' : k < m * m ^ n := Nat.lt_of_lt_of_eq hk (by rw [Nat.pow_succ, Nat.mul_comm])
  by_cases hGe : m ^ n ≤ k / m
  · have hMul := Nat.mul_le_mul_left m hGe; omega0
  · omega0

/-- Helper: `head + m * tail < m ^ (n + 1)` whenever `head < m` and `tail < m ^ n`. -/
theorem add_mul_lt_pow_succ {m n head tail : Nat} (hh : head < m) (ht : tail < m ^ n) :
    head + m * tail < m ^ (n + 1) := by
  have hMul : m * (tail + 1) ≤ m * (m ^ n) := Nat.mul_le_mul_left m ht
  rw [Nat.mul_succ] at hMul
  have hLt : head + m * tail < m * m ^ n := by omega0
  exact Nat.lt_of_lt_of_eq hLt (by rw [Nat.pow_succ, Nat.mul_comm])

/-- A positive power bound `k < m ^ (n + 1)` witnesses `0 < m`. -/
theorem pos_of_lt_pow_succ {m n k : Nat} (h : k < m ^ (n + 1)) : 0 < m := by
  cases m with
  | zero =>
      rw [Nat.pow_succ, Nat.mul_zero] at h
      exact False.elim (Nat.not_lt_zero k h)
  | succ m' => exact Nat.succ_pos m'

/-- Decode a mixed-radix index `k : Fin (m ^ n)` into a color tuple `Fin n → Fin m`. -/
@[expose] def decodeTuple {m : Nat} : (n : Nat) → Fin (m ^ n) → Fin n → Fin m
  | 0, _, i => Fin.elim0 i
  | n + 1, k, i =>
      if h0 : i.val = 0 then ⟨k.val % m, Nat.mod_lt k.val (pos_of_lt_pow_succ k.isLt)⟩
      else decodeTuple n ⟨k.val / m, div_lt_pow_of_lt_pow_succ k.isLt⟩
        ⟨i.val - 1, by have := i.isLt; omega0⟩

/-- Encode a color tuple `v : Fin n → Fin m` into its unique mixed-radix index in `Fin (m ^ n)`. -/
@[expose] def encodeTuple {m : Nat} : (n : Nat) → (Fin n → Fin m) → Fin (m ^ n)
  | 0, _ => ⟨0, Nat.zero_lt_one⟩
  | n + 1, v =>
      let tail := encodeTuple n (fun i => v i.succ)
      let head := v ⟨0, Nat.zero_lt_succ n⟩
      ⟨head.val + m * tail.val, add_mul_lt_pow_succ head.isLt tail.isLt⟩

/-- Pointwise equal tuples encode to the same mixed-radix index. -/
theorem encodeTuple_congr {m : Nat} :
    ∀ (n : Nat) (f g : Fin n → Fin m), (∀ i, f i = g i) → encodeTuple n f = encodeTuple n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      apply Fin.ext
      change (f ⟨0, Nat.zero_lt_succ n⟩).val + m * (encodeTuple n (fun i => f i.succ)).val =
        (g ⟨0, Nat.zero_lt_succ n⟩).val + m * (encodeTuple n (fun i => g i.succ)).val
      rw [h ⟨0, Nat.zero_lt_succ n⟩, encodeTuple_congr n _ _ (fun i => h i.succ)]

/-- Decoding an encoded tuple recovers every coordinate pointwise. -/
theorem decodeTuple_encodeTuple {m : Nat} :
    ∀ (n : Nat) (v : Fin n → Fin m) (i : Fin n),
      decodeTuple n (encodeTuple n v) i = v i
  | 0, _, i => Fin.elim0 i
  | n + 1, v, i => by
      unfold decodeTuple encodeTuple
      let tail := encodeTuple n (fun j => v j.succ)
      let head := v ⟨0, Nat.zero_lt_succ n⟩
      have hPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) head.isLt
      have hMod : (head.val + m * tail.val) % m = head.val := by
        rw [Nat.mul_comm m tail.val, FiniteQuandle.mod_add_mul_right hPos, Remainder.mod_eq_of_lt head.isLt]
      have hDiv : (head.val + m * tail.val) / m = tail.val := by
        have hDM := Division.mod_add_div (head.val + m * tail.val) m
        rw [hMod] at hDM
        have hEq : m * ((head.val + m * tail.val) / m) = m * tail.val := by omega0
        exact Nat.eq_of_mul_eq_mul_left hPos hEq
      by_cases h0 : i.val = 0
      · rw [dite_eq_left h0]
        apply Fin.ext
        have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
        rw [hi0]
        exact hMod
      · rw [dite_eq_right h0]
        have hTailEq : (⟨(head.val + m * tail.val) / m,
            div_lt_pow_of_lt_pow_succ (add_mul_lt_pow_succ head.isLt tail.isLt)⟩ : Fin (m ^ n)) = tail :=
          Fin.ext hDiv
        have hRec := decodeTuple_encodeTuple n (fun j => v j.succ) ⟨i.val - 1, by have := i.isLt; omega0⟩
        have hIdx : (⟨i.val - 1, by have := i.isLt; omega0⟩ : Fin n).succ = i :=
          Fin.ext (by change i.val - 1 + 1 = i.val; omega0)
        rw [hIdx] at hRec
        have hStep : decodeTuple n ⟨(head.val + m * tail.val) / m,
            div_lt_pow_of_lt_pow_succ (add_mul_lt_pow_succ head.isLt tail.isLt)⟩
            ⟨i.val - 1, by have := i.isLt; omega0⟩ =
            decodeTuple n tail ⟨i.val - 1, by have := i.isLt; omega0⟩ := by
          rw [hTailEq]
        exact hStep.trans hRec

/-- Encoding a decoded index recovers the exact original index in `Fin (m ^ n)`. -/
theorem encodeTuple_decodeTuple {m : Nat} :
    ∀ (n : Nat) (k : Fin (m ^ n)), encodeTuple n (decodeTuple n k) = k
  | 0, k => Fin.ext (by
      have hk : k.val < 1 := Nat.lt_of_lt_of_eq k.isLt (Nat.pow_zero m)
      change 0 = k.val; omega0)
  | n + 1, k => by
      apply Fin.ext
      have hHead : (decodeTuple (n + 1) k ⟨0, Nat.zero_lt_succ n⟩).val = k.val % m := by
        unfold decodeTuple; rw [dite_eq_left rfl]
      have hTailCong : encodeTuple n (fun i => decodeTuple (n + 1) k i.succ) =
          encodeTuple n (decodeTuple n ⟨k.val / m, div_lt_pow_of_lt_pow_succ k.isLt⟩) :=
        encodeTuple_congr n _ _ (fun i => by
          have hNe : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
          change (if h0 : i.succ.val = 0 then _ else
            decodeTuple n ⟨k.val / m, div_lt_pow_of_lt_pow_succ k.isLt⟩ ⟨i.succ.val - 1, _⟩) =
            decodeTuple n ⟨k.val / m, div_lt_pow_of_lt_pow_succ k.isLt⟩ i
          rw [dite_eq_right hNe]
          rfl)
      change (decodeTuple (n + 1) k ⟨0, Nat.zero_lt_succ n⟩).val +
          m * (encodeTuple n (fun i => decodeTuple (n + 1) k i.succ)).val = k.val
      rw [hHead, hTailCong, encodeTuple_decodeTuple n ⟨k.val / m, div_lt_pow_of_lt_pow_succ k.isLt⟩]
      exact Division.mod_add_div k.val m

/-- Filter the canonical list of all indices in `Fin N` by a boolean predicate `p`. -/
@[expose] def filterFin (N : Nat) (p : Fin N → Bool) : List (Fin N) :=
  (List.ofFn fun i : Fin N => i).filter p

/-- Count how many indices `i : Fin N` satisfy `p i = true`. -/
@[expose] def countPred (N : Nat) (p : Fin N → Bool) : Nat :=
  (filterFin N p).length

private theorem filter_nodup {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, List.Pairwise.cons hx htail => by
      have ih := filter_nodup (p := p) htail
      rw [Filter.filter_cons]
      cases p x with
      | false => exact ih
      | true =>
          refine List.Pairwise.cons (fun y hy => ?_) ih
          exact hx y (Filter.mem_filter.mp hy).1

private theorem nodup_getElem_inj {α : Type} :
    ∀ {xs : List α}, xs.Nodup → ∀ (i j : Fin xs.length),
      xs[i.val]'i.isLt = xs[j.val]'j.isLt → i = j
  | [], _, i, _, _ => Fin.elim0 i
  | x :: xs, List.Pairwise.cons hx htail, i, j, hEq => by
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' =>
              exact False.elim (hx (xs[j'.val]'j'.isLt) (List.getElem_mem j'.isLt) hEq)
      | succ i' =>
          cases j using Fin.cases with
          | zero =>
              exact False.elim (hx (xs[i'.val]'i'.isLt) (List.getElem_mem i'.isLt) hEq.symm)
          | succ j' =>
              exact congrArg Fin.succ (nodup_getElem_inj htail i' j' hEq)

private def locateInList {N : Nat} (target : Fin N) :
    (xs : List (Fin N)) → target ∈ xs → { idx : Fin xs.length // xs[idx.val]'idx.isLt = target }
  | [], h => False.elim (by cases h)
  | x :: xs, h =>
      if hEq : x = target then
        ⟨⟨0, Nat.zero_lt_succ xs.length⟩, hEq⟩
      else
        have hTail : target ∈ xs := by
          cases h with
          | head => exact False.elim (hEq rfl)
          | tail _ ht => exact ht
        let sub := locateInList target xs hTail
        ⟨⟨sub.1.val + 1, Nat.succ_lt_succ sub.1.isLt⟩, sub.2⟩

/-- Exact subset-injection inequality: an explicit injection from `{i : Fin N₁ // p₁ i = true}`
into `{j : Fin N₂ // p₂ j = true}` implies `countPred N₁ p₁ ≤ countPred N₂ p₂`. -/
theorem countPred_le_of_inj {N₁ N₂ : Nat} {p₁ : Fin N₁ → Bool} {p₂ : Fin N₂ → Bool}
    (fwd : (i : Fin N₁) → p₁ i = true → { j : Fin N₂ // p₂ j = true })
    (hInj : ∀ (i₁ i₂ : Fin N₁) (h₁ : p₁ i₁ = true) (h₂ : p₁ i₂ = true),
      (fwd i₁ h₁).1 = (fwd i₂ h₂).1 → i₁ = i₂) :
    countPred N₁ p₁ ≤ countPred N₂ p₂ := by
  let xs := filterFin N₁ p₁
  let ys := filterFin N₂ p₂
  have hxNodup : xs.Nodup := filter_nodup (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ h => h))
  have hxPred : ∀ idx : Fin xs.length, p₁ (xs[idx.val]'idx.isLt) = true := fun idx =>
    (Filter.mem_filter.mp (List.getElem_mem idx.isLt)).2
  let mapIdx (idx : Fin xs.length) : Fin ys.length :=
    let res := fwd (xs[idx.val]'idx.isLt) (hxPred idx)
    have hMem : res.1 ∈ ys :=
      Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨res.1, rfl⟩, res.2⟩
    (locateInList res.1 ys hMem).1
  have mapInj : Function.Injective mapIdx := by
    intro a b hab
    let ra := fwd (xs[a.val]'a.isLt) (hxPred a)
    let rb := fwd (xs[b.val]'b.isLt) (hxPred b)
    have hMa : ra.1 ∈ ys := Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨ra.1, rfl⟩, ra.2⟩
    have hMb : rb.1 ∈ ys := Filter.mem_filter.mpr ⟨OfFn.Basic.mem_ofFn.mpr ⟨rb.1, rfl⟩, rb.2⟩
    have hEa := (locateInList ra.1 ys hMa).2
    have hEb := (locateInList rb.1 ys hMb).2
    have hValEq : ys[(mapIdx a).val]'(mapIdx a).isLt = ys[(mapIdx b).val]'(mapIdx b).isLt := by
      congr 1; exact congrArg Fin.val hab
    have hREq : ra.1 = rb.1 := hEa.symm.trans (hValEq.trans hEb)
    have hXEq : xs[a.val]'a.isLt = xs[b.val]'b.isLt := hInj _ _ _ _ hREq
    exact nodup_getElem_inj hxNodup a b hXEq
  exact Cardinality.fin_card_le_of_injective_direct mapIdx mapInj

/-- Exact subset-bijection principle: two boolean predicates on finite domains `Fin N₁`, `Fin N₂`
whose satisfying subsets admit explicit mutual-inverse maps have equal `countPred`. -/
theorem countPred_eq_of_bijection {N₁ N₂ : Nat} {p₁ : Fin N₁ → Bool} {p₂ : Fin N₂ → Bool}
    (fwd : (i : Fin N₁) → p₁ i = true → { j : Fin N₂ // p₂ j = true })
    (bwd : (j : Fin N₂) → p₂ j = true → { i : Fin N₁ // p₁ i = true })
    (hLeft : ∀ (i : Fin N₁) (hi : p₁ i = true), (bwd (fwd i hi).1 (fwd i hi).2).1 = i)
    (hRight : ∀ (j : Fin N₂) (hj : p₂ j = true), (fwd (bwd j hj).1 (bwd j hj).2).1 = j) :
    countPred N₁ p₁ = countPred N₂ p₂ := by
  have h1 : countPred N₁ p₁ ≤ countPred N₂ p₂ :=
    countPred_le_of_inj fwd (fun i₁ i₂ h₁ h₂ hEq => by
      have hSub : fwd i₁ h₁ = fwd i₂ h₂ := Subtype.ext hEq
      have hB : (bwd (fwd i₁ h₁).1 (fwd i₁ h₁).2).1 = (bwd (fwd i₂ h₂).1 (fwd i₂ h₂).2).1 := by
        rw [hSub]
      rw [hLeft i₁ h₁, hLeft i₂ h₂] at hB
      exact hB)
  have h2 : countPred N₂ p₂ ≤ countPred N₁ p₁ :=
    countPred_le_of_inj bwd (fun j₁ j₂ h₁ h₂ hEq => by
      have hSub : bwd j₁ h₁ = bwd j₂ h₂ := Subtype.ext hEq
      have hF : (fwd (bwd j₁ h₁).1 (bwd j₁ h₁).2).1 = (fwd (bwd j₂ h₂).1 (bwd j₂ h₂).2).1 := by
        rw [hSub]
      rw [hRight j₁ h₁, hRight j₂ h₂] at hF
      exact hF)
  exact Nat.le_antisymm h1 h2

/-! ## Braid quandle action and Markov-invariant coloring counts -/

/-- Action of a single signed braid generator on a color tuple `Fin strands → Fin m`. -/
@[expose] def actGenerator {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (v : Fin strands → Fin m) (i : Fin strands) : Fin m :=
  match g.sign with
  | .positive =>
      if i = g.left then Q.op (v g.right) (v g.left)
      else if i = g.right then v g.left
      else v i
  | .negative =>
      if i = g.left then v g.right
      else if i = g.right then Q.invOp (v g.left) (v g.right)
      else v i

/-- Action of a braid word (applied sequentially from head to tail) on a color tuple. -/
@[expose] def actWord {m strands : Nat} (Q : FiniteQuandle m) :
    Word strands → (Fin strands → Fin m) → (Fin strands → Fin m)
  | [], v => v
  | g :: rest, v => actWord Q rest (actGenerator Q g v)

/-- Action of concatenated braid words composes sequentially. -/
theorem actWord_append {m strands : Nat} (Q : FiniteQuandle m)
    (first second : Word strands) (v : Fin strands → Fin m) (i : Fin strands) :
    actWord Q (first ++ second) v i = actWord Q second (actWord Q first v) i := by
  induction first generalizing v with
  | nil => rfl
  | cons g rest ih => exact ih (actGenerator Q g v)

/-- Pointwise equal input tuples produce pointwise equal outputs under `actGenerator`. -/
theorem actGenerator_congr {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) {v₁ v₂ : Fin strands → Fin m}
    (h : ∀ i, v₁ i = v₂ i) (i : Fin strands) :
    actGenerator Q g v₁ i = actGenerator Q g v₂ i := by
  unfold actGenerator
  cases g.sign with
  | positive =>
      dsimp only
      by_cases hL : i = g.left
      · rw [ite_eq_left hL, ite_eq_left hL, h g.right, h g.left]
      · rw [ite_eq_right hL, ite_eq_right hL]
        by_cases hR : i = g.right
        · rw [ite_eq_left hR, ite_eq_left hR, h g.left]
        · rw [ite_eq_right hR, ite_eq_right hR, h i]
  | negative =>
      dsimp only
      by_cases hL : i = g.left
      · rw [ite_eq_left hL, ite_eq_left hL, h g.right]
      · rw [ite_eq_right hL, ite_eq_right hL]
        by_cases hR : i = g.right
        · rw [ite_eq_left hR, ite_eq_left hR, h g.left, h g.right]
        · rw [ite_eq_right hR, ite_eq_right hR, h i]

/-- Pointwise equal input tuples produce pointwise equal outputs under `actWord`. -/
theorem actWord_congr {m strands : Nat} (Q : FiniteQuandle m)
    (word : Word strands) {v₁ v₂ : Fin strands → Fin m}
    (h : ∀ i, v₁ i = v₂ i) (i : Fin strands) :
    actWord Q word v₁ i = actWord Q word v₂ i := by
  induction word generalizing v₁ v₂ with
  | nil => exact h i
  | cons g rest ih => exact ih (fun j => actGenerator_congr Q g h j)

/-- Applying a generator followed by its reverse restores the color tuple pointwise (Reidemeister II). -/
theorem actGenerator_cancel {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (v : Fin strands → Fin m) (i : Fin strands) :
    actGenerator Q g.reverse (actGenerator Q g v) i = v i := by
  have hNe := g.left_ne_right
  have hRevL : g.reverse.left = g.left := Fin.ext rfl
  have hRevR : g.reverse.right = g.right := Fin.ext rfl
  unfold actGenerator
  cases hSign : g.sign with
  | positive =>
      have hRS : g.reverse.sign = .negative := by unfold Generator.reverse; rw [hSign]; rfl
      rw [hRS, hRevL, hRevR]
      dsimp only
      by_cases hL : i = g.left
      · rw [ite_eq_left hL, ite_eq_right hNe.symm, ite_eq_left rfl, hL]
      · rw [ite_eq_right hL]
        by_cases hR : i = g.right
        · rw [ite_eq_left hR, ite_eq_left rfl, ite_eq_right hNe.symm, ite_eq_left rfl,
            Q.inv_right, hR]
        · rw [ite_eq_right hR, ite_eq_right hL, ite_eq_right hR]
  | negative =>
      have hRS : g.reverse.sign = .positive := by unfold Generator.reverse; rw [hSign]; rfl
      rw [hRS, hRevL, hRevR]
      dsimp only
      by_cases hL : i = g.left
      · rw [ite_eq_left hL, ite_eq_right hNe.symm, ite_eq_left rfl, ite_eq_left rfl,
          Q.right_inv, hL]
      · rw [ite_eq_right hL]
        by_cases hR : i = g.right
        · rw [ite_eq_left hR, ite_eq_left rfl, hR]
        · rw [ite_eq_right hR, ite_eq_right hL, ite_eq_right hR]

private theorem actGenerator_pos_left {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (hs : g.sign = .positive) (v : Fin strands → Fin m) :
    actGenerator Q g v g.left = Q.op (v g.right) (v g.left) := by
  unfold actGenerator; rw [hs]; dsimp only; exact ite_eq_left rfl

private theorem actGenerator_pos_right {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (hs : g.sign = .positive) (v : Fin strands → Fin m) :
    actGenerator Q g v g.right = v g.left := by
  unfold actGenerator; rw [hs]; dsimp only
  rw [ite_eq_right g.left_ne_right.symm, ite_eq_left rfl]

private theorem actGenerator_neg_left {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (hs : g.sign = .negative) (v : Fin strands → Fin m) :
    actGenerator Q g v g.left = v g.right := by
  unfold actGenerator; rw [hs]; dsimp only; exact ite_eq_left rfl

private theorem actGenerator_neg_right {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (hs : g.sign = .negative) (v : Fin strands → Fin m) :
    actGenerator Q g v g.right = Q.invOp (v g.left) (v g.right) := by
  unfold actGenerator; rw [hs]; dsimp only
  rw [ite_eq_right g.left_ne_right.symm, ite_eq_left rfl]

private theorem actGenerator_other {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (v : Fin strands → Fin m) (i : Fin strands)
    (hL : i ≠ g.left) (hR : i ≠ g.right) :
    actGenerator Q g v i = v i := by
  unfold actGenerator
  cases g.sign <;> (dsimp only; rw [ite_eq_right hL, ite_eq_right hR])

/-- Disjoint (far-commuting) generators commute under `actGenerator`. -/
theorem actGenerator_far {m strands : Nat} (Q : FiniteQuandle m)
    (first second : Generator strands)
    (sep : first.index.val + 1 < second.index.val ∨ second.index.val + 1 < first.index.val)
    (v : Fin strands → Fin m) (i : Fin strands) :
    actGenerator Q second (actGenerator Q first v) i =
      actGenerator Q first (actGenerator Q second v) i := by
  have ⟨dLL, dLR, dRL, dRR⟩ := Artin.Generator.disjoint_of_far first second sep
  by_cases h1L : i = first.left
  · rw [h1L, actGenerator_other Q second _ _ dLL dLR]
    cases hs : first.sign
    · rw [actGenerator_pos_left Q first hs, actGenerator_pos_left Q first hs,
        actGenerator_other Q second v first.right dRL dRR,
        actGenerator_other Q second v first.left dLL dLR]
    · rw [actGenerator_neg_left Q first hs, actGenerator_neg_left Q first hs,
        actGenerator_other Q second v first.right dRL dRR]
  · by_cases h1R : i = first.right
    · rw [h1R, actGenerator_other Q second _ _ dRL dRR]
      cases hs : first.sign
      · rw [actGenerator_pos_right Q first hs, actGenerator_pos_right Q first hs,
          actGenerator_other Q second v first.left dLL dLR]
      · rw [actGenerator_neg_right Q first hs, actGenerator_neg_right Q first hs,
          actGenerator_other Q second v first.left dLL dLR,
          actGenerator_other Q second v first.right dRL dRR]
    · rw [actGenerator_other Q first _ i h1L h1R]
      by_cases h2L : i = second.left
      · rw [h2L]
        cases hs : second.sign
        · rw [actGenerator_pos_left Q second hs, actGenerator_pos_left Q second hs,
            actGenerator_other Q first v second.right dLR.symm dRR.symm,
            actGenerator_other Q first v second.left dLL.symm dRL.symm]
        · rw [actGenerator_neg_left Q second hs, actGenerator_neg_left Q second hs,
            actGenerator_other Q first v second.right dLR.symm dRR.symm]
      · by_cases h2R : i = second.right
        · rw [h2R]
          cases hs : second.sign
          · rw [actGenerator_pos_right Q second hs, actGenerator_pos_right Q second hs,
              actGenerator_other Q first v second.left dLL.symm dRL.symm]
          · rw [actGenerator_neg_right Q second hs, actGenerator_neg_right Q second hs,
              actGenerator_other Q first v second.left dLL.symm dRL.symm,
              actGenerator_other Q first v second.right dLR.symm dRR.symm]
        · rw [actGenerator_other Q second _ i h2L h2R,
            actGenerator_other Q second _ i h2L h2R,
            actGenerator_other Q first v i h1L h1R]

/-- Adjacent Artin braid relation (`σ_k σ_{k+1} σ_k = σ_{k+1} σ_k σ_{k+1}`) holds pointwise
under `actWord` for every finite quandle (Reidemeister III). -/
theorem actWord_artin {m strands : Nat} (Q : FiniteQuandle m)
    (index : Fin (strands - 2)) (sign : CrossingSign)
    (v : Fin strands → Fin m) (i : Fin strands) :
    actWord Q [Artin.Generator.lower index sign, Artin.Generator.upper index sign,
      Artin.Generator.lower index sign] v i =
    actWord Q [Artin.Generator.upper index sign, Artin.Generator.lower index sign,
      Artin.Generator.upper index sign] v i := by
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
  cases sign with
  | positive =>
      have s0 : g0.sign = .positive := rfl
      have s1 : g1.sign = .positive := rfl
      change actGenerator Q g0 (actGenerator Q g1 (actGenerator Q g0 v)) i =
        actGenerator Q g1 (actGenerator Q g0 (actGenerator Q g1 v)) i
      let l1 := actGenerator Q g0 v
      let l2 := actGenerator Q g1 l1
      let r1 := actGenerator Q g1 v
      let r2 := actGenerator Q g0 r1
      have hl1_0 : l1 p0 = Q.op (v p1) (v p0) := actGenerator_pos_left Q g0 s0 v
      have hl1_1 : l1 p1 = v p0 := actGenerator_pos_right Q g0 s0 v
      have hl1_2 : l1 p2 = v p2 := actGenerator_other Q g0 v p2 h02.symm h12.symm
      have hl2_0 : l2 p0 = Q.op (v p1) (v p0) :=
        (actGenerator_other Q g1 l1 p0 h1Lp0 h02).trans hl1_0
      have hl2_1 : l2 p1 = Q.op (v p2) (v p0) := by
        have h := actGenerator_pos_left Q g1 s1 l1; rw [h1L] at h; exact h.trans (by rw [hl1_2, hl1_1])
      have hl2_2 : l2 p2 = v p0 := by
        have h := actGenerator_pos_right Q g1 s1 l1; rw [h1L] at h; exact h.trans hl1_1
      have hr1_0 : r1 p0 = v p0 := actGenerator_other Q g1 v p0 h1Lp0 h02
      have hr1_1 : r1 p1 = Q.op (v p2) (v p1) := by
        have h := actGenerator_pos_left Q g1 s1 v; rw [h1L] at h; exact h
      have hr1_2 : r1 p2 = v p1 := by
        have h := actGenerator_pos_right Q g1 s1 v; rw [h1L] at h; exact h
      have hr2_0 : r2 p0 = Q.op (Q.op (v p2) (v p1)) (v p0) := by
        exact (actGenerator_pos_left Q g0 s0 r1).trans (by rw [hr1_1, hr1_0])
      have hr2_1 : r2 p1 = v p0 := (actGenerator_pos_right Q g0 s0 r1).trans hr1_0
      have hr2_2 : r2 p2 = v p1 := (actGenerator_other Q g0 r1 p2 h02.symm h12.symm).trans hr1_2
      by_cases hi0 : i = p0
      · rw [hi0]
        change actGenerator Q g0 l2 p0 = actGenerator Q g1 r2 p0
        rw [actGenerator_pos_left Q g0 s0 l2, hl2_1, hl2_0,
          actGenerator_other Q g1 r2 p0 h1Lp0 h02, hr2_0]
        exact (Q.selfDist (v p2) (v p1) (v p0)).symm
      · by_cases hi1 : i = p1
        · rw [hi1]
          change actGenerator Q g0 l2 p1 = actGenerator Q g1 r2 p1
          rw [actGenerator_pos_right Q g0 s0 l2, hl2_0]
          have h := actGenerator_pos_left Q g1 s1 r2; rw [h1L] at h; rw [h, hr2_2, hr2_1]
        · by_cases hi2 : i = p2
          · rw [hi2]
            change actGenerator Q g0 l2 p2 = actGenerator Q g1 r2 p2
            rw [actGenerator_other Q g0 l2 p2 h02.symm h12.symm, hl2_2]
            have h := actGenerator_pos_right Q g1 s1 r2; rw [h1L] at h; rw [h, hr2_1]
          · have h1Li : i ≠ g1.left := by rw [h1L]; exact hi1
            change actGenerator Q g0 (actGenerator Q g1 (actGenerator Q g0 v)) i =
              actGenerator Q g1 (actGenerator Q g0 (actGenerator Q g1 v)) i
            rw [actGenerator_other Q g0 _ i hi0 hi1,
              actGenerator_other Q g1 _ i h1Li hi2,
              actGenerator_other Q g0 v i hi0 hi1,
              actGenerator_other Q g1 _ i h1Li hi2,
              actGenerator_other Q g0 _ i hi0 hi1,
              actGenerator_other Q g1 v i h1Li hi2]
  | negative =>
      have s0 : g0.sign = .negative := rfl
      have s1 : g1.sign = .negative := rfl
      change actGenerator Q g0 (actGenerator Q g1 (actGenerator Q g0 v)) i =
        actGenerator Q g1 (actGenerator Q g0 (actGenerator Q g1 v)) i
      let l1 := actGenerator Q g0 v
      let l2 := actGenerator Q g1 l1
      let r1 := actGenerator Q g1 v
      let r2 := actGenerator Q g0 r1
      have hl1_0 : l1 p0 = v p1 := actGenerator_neg_left Q g0 s0 v
      have hl1_1 : l1 p1 = Q.invOp (v p0) (v p1) := actGenerator_neg_right Q g0 s0 v
      have hl1_2 : l1 p2 = v p2 := actGenerator_other Q g0 v p2 h02.symm h12.symm
      have hl2_0 : l2 p0 = v p1 :=
        (actGenerator_other Q g1 l1 p0 h1Lp0 h02).trans hl1_0
      have hl2_1 : l2 p1 = v p2 := by
        have h := actGenerator_neg_left Q g1 s1 l1; rw [h1L] at h; exact h.trans hl1_2
      have hl2_2 : l2 p2 = Q.invOp (Q.invOp (v p0) (v p1)) (v p2) := by
        have h := actGenerator_neg_right Q g1 s1 l1; rw [h1L] at h; exact h.trans (by rw [hl1_1, hl1_2])
      have hr1_0 : r1 p0 = v p0 := actGenerator_other Q g1 v p0 h1Lp0 h02
      have hr1_1 : r1 p1 = v p2 := by
        have h := actGenerator_neg_left Q g1 s1 v; rw [h1L] at h; exact h
      have hr1_2 : r1 p2 = Q.invOp (v p1) (v p2) := by
        have h := actGenerator_neg_right Q g1 s1 v; rw [h1L] at h; exact h
      have hr2_0 : r2 p0 = v p2 := (actGenerator_neg_left Q g0 s0 r1).trans hr1_1
      have hr2_1 : r2 p1 = Q.invOp (v p0) (v p2) :=
        (actGenerator_neg_right Q g0 s0 r1).trans (by rw [hr1_0, hr1_1])
      have hr2_2 : r2 p2 = Q.invOp (v p1) (v p2) :=
        (actGenerator_other Q g0 r1 p2 h02.symm h12.symm).trans hr1_2
      by_cases hi0 : i = p0
      · rw [hi0]
        change actGenerator Q g0 l2 p0 = actGenerator Q g1 r2 p0
        rw [actGenerator_neg_left Q g0 s0 l2, hl2_1,
          actGenerator_other Q g1 r2 p0 h1Lp0 h02, hr2_0]
      · by_cases hi1 : i = p1
        · rw [hi1]
          change actGenerator Q g0 l2 p1 = actGenerator Q g1 r2 p1
          rw [actGenerator_neg_right Q g0 s0 l2, hl2_0, hl2_1]
          have h := actGenerator_neg_left Q g1 s1 r2; rw [h1L] at h; rw [h, hr2_2]
        · by_cases hi2 : i = p2
          · rw [hi2]
            change actGenerator Q g0 l2 p2 = actGenerator Q g1 r2 p2
            rw [actGenerator_other Q g0 l2 p2 h02.symm h12.symm, hl2_2]
            have h := actGenerator_neg_right Q g1 s1 r2; rw [h1L] at h; rw [h, hr2_1, hr2_2]
            exact Q.inv_selfDist (v p0) (v p1) (v p2)
          · have h1Li : i ≠ g1.left := by rw [h1L]; exact hi1
            change actGenerator Q g0 (actGenerator Q g1 (actGenerator Q g0 v)) i =
              actGenerator Q g1 (actGenerator Q g0 (actGenerator Q g1 v)) i
            rw [actGenerator_other Q g0 _ i hi0 hi1,
              actGenerator_other Q g1 _ i h1Li hi2,
              actGenerator_other Q g0 v i hi0 hi1,
              actGenerator_other Q g1 _ i h1Li hi2,
              actGenerator_other Q g0 _ i hi0 hi1,
              actGenerator_other Q g1 v i h1Li hi2]

/-- Every local Artin rewrite preserves `actWord` pointwise. -/
theorem actWord_rewrite {m strands : Nat} (Q : FiniteQuandle m)
    {left right : Word strands} (rwStep : Artin.Rewrite left right)
    (v : Fin strands → Fin m) (i : Fin strands) :
    actWord Q left v i = actWord Q right v i := by
  cases rwStep with
  | cancel before after g =>
      rw [actWord_append Q (before ++ [g, g.reverse]) after, actWord_append Q before after]
      apply actWord_congr Q after
      intro j
      rw [actWord_append Q before [g, g.reverse] v j]
      change actGenerator Q g.reverse (actGenerator Q g (actWord Q before v)) j = actWord Q before v j
      exact actGenerator_cancel Q g (actWord Q before v) j
  | far before after g₁ g₂ sep =>
      rw [actWord_append Q (before ++ [g₁, g₂]) after, actWord_append Q (before ++ [g₂, g₁]) after]
      apply actWord_congr Q after
      intro j
      rw [actWord_append Q before [g₁, g₂] v j, actWord_append Q before [g₂, g₁] v j]
      change actGenerator Q g₂ (actGenerator Q g₁ (actWord Q before v)) j =
        actGenerator Q g₁ (actGenerator Q g₂ (actWord Q before v)) j
      exact actGenerator_far Q g₁ g₂ sep (actWord Q before v) j
  | artin before after index sign =>
      rw [actWord_append Q (before ++ _) after, actWord_append Q (before ++ _) after]
      apply actWord_congr Q after
      intro j
      rw [actWord_append Q before _ v j, actWord_append Q before _ v j]
      exact actWord_artin Q index sign (actWord Q before v) j

/-- Every Artin word equivalence preserves `actWord` pointwise. -/
theorem actWord_artinEquiv {m strands : Nat} (Q : FiniteQuandle m)
    {left right : Word strands} (equiv : Artin.Equivalent left right)
    (v : Fin strands → Fin m) (i : Fin strands) :
    actWord Q left v i = actWord Q right v i := by
  induction equiv with
  | refl _ => rfl
  | step rwStep => exact actWord_rewrite Q rwStep v i
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Acting by `word` followed by `word.inverse` restores the color tuple pointwise. -/
theorem actWord_inverse_right {m strands : Nat} (Q : FiniteQuandle m)
    (word : Word strands) (v : Fin strands → Fin m) (i : Fin strands) :
    actWord Q word.inverse (actWord Q word v) i = v i := by
  have hEq : actWord Q (word ++ word.inverse) v i = actWord Q [] v i :=
    actWord_artinEquiv Q (Artin.Equivalent.append_inverse word) v i
  rw [actWord_append] at hEq
  exact hEq

/-- Acting by `word.inverse` followed by `word` restores the color tuple pointwise. -/
theorem actWord_inverse_left {m strands : Nat} (Q : FiniteQuandle m)
    (word : Word strands) (v : Fin strands → Fin m) (i : Fin strands) :
    actWord Q word (actWord Q word.inverse v) i = v i := by
  have h := actWord_inverse_right Q word.inverse v i
  rw [Word.inverse_inverse] at h
  exact h

/-- Boolean check that `v : Fin strands → Fin m` is fixed by `actWord Q word`. -/
@[expose] def isFixedTuple {m strands : Nat} (Q : FiniteQuandle m)
    (word : Word strands) (v : Fin strands → Fin m) : Bool :=
  let rec go : (k : Nat) → Bool
    | 0 => true
    | k + 1 =>
        if h : k < strands then
          decide (actWord Q word v ⟨k, h⟩ = v ⟨k, h⟩) && go k
        else go k
  go strands

private theorem isFixedTuple_go_eq_true {m strands : Nat} (Q : FiniteQuandle m)
    (word : Word strands) (v : Fin strands → Fin m) :
    ∀ (k : Nat), k ≤ strands →
      (isFixedTuple.go Q word v k = true ↔ ∀ i : Fin strands, i.val < k → actWord Q word v i = v i)
  | 0, _ => ⟨fun _ i hi => False.elim (Nat.not_lt_zero _ hi), fun _ => rfl⟩
  | k + 1, hk => by
      have ih := isFixedTuple_go_eq_true Q word v k (by omega0)
      unfold isFixedTuple.go
      have hLt : k < strands := by omega0
      rw [dite_eq_left hLt]
      constructor
      · intro h i hi
        cases hCur : decide (actWord Q word v ⟨k, hLt⟩ = v ⟨k, hLt⟩) with
        | false => rw [hCur] at h; cases h
        | true =>
            rw [hCur] at h
            by_cases hiK : i.val = k
            · have hiEq : i = ⟨k, hLt⟩ := Fin.ext hiK
              rw [hiEq]
              exact of_decide_eq_true hCur
            · exact ih.mp h i (by omega0)
      · intro hAll
        have hK := hAll ⟨k, hLt⟩ (Nat.lt_succ_self k)
        have hDec : decide (actWord Q word v ⟨k, hLt⟩ = v ⟨k, hLt⟩) = true := decide_eq_true hK
        have hTail : isFixedTuple.go Q word v k = true :=
          ih.mpr (fun i hi => hAll i (Nat.lt_succ_of_lt hi))
        rw [hDec, hTail]; rfl

/-- `isFixedTuple Q word v = true` iff `actWord Q word v i = v i` for all strands `i`. -/
theorem isFixedTuple_eq_true_iff {m strands : Nat} (Q : FiniteQuandle m)
    (word : Word strands) (v : Fin strands → Fin m) :
    isFixedTuple Q word v = true ↔ ∀ i : Fin strands, actWord Q word v i = v i := by
  unfold isFixedTuple
  have h := isFixedTuple_go_eq_true Q word v strands (Nat.le_refl strands)
  exact ⟨fun ht i => h.mp ht i i.isLt, fun hall => h.mpr (fun i _ => hall i)⟩

/-- Exact executable number of valid `Q`-colorings of a finite braid closure. -/
@[expose] def coloringCount {m : Nat} (Q : FiniteQuandle m)
    (closure : Braid.Closure) : Nat :=
  countPred (m ^ closure.strands)
    (fun k => isFixedTuple Q closure.word (decodeTuple closure.strands k))

/-- Lifting a generator preserves `actGenerator` on old strands and fixes the new top strand. -/
private theorem actGenerator_lift {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (v : Fin (strands + 1) → Fin m) :
    (∀ i : Fin strands,
      actGenerator Q (Markov.liftGenerator g) v i.castSucc =
        actGenerator Q g (fun j => v j.castSucc) i) ∧
    actGenerator Q (Markov.liftGenerator g) v (Fin.last strands) = v (Fin.last strands) := by
  have hL : (Markov.liftGenerator g).left = g.left.castSucc := Fin.ext rfl
  have hR : (Markov.liftGenerator g).right = g.right.castSucc := Fin.ext rfl
  have hS : (Markov.liftGenerator g).sign = g.sign := rfl
  have hLastL : Fin.last strands ≠ (Markov.liftGenerator g).left := fun h => by
    have hv := congrArg Fin.val h; change strands = g.index.val at hv; have := g.index.isLt; omega0
  have hLastR : Fin.last strands ≠ (Markov.liftGenerator g).right := fun h => by
    have hv := congrArg Fin.val h; change strands = g.index.val + 1 at hv; have := g.index.isLt; omega0
  constructor
  · intro i
    by_cases hiL : i = g.left
    · rw [hiL]
      have hLiftL : g.left.castSucc = (Markov.liftGenerator g).left := hL.symm
      rw [hLiftL]
      cases hs : g.sign
      · have hsL : (Markov.liftGenerator g).sign = .positive := hS.trans hs
        rw [actGenerator_pos_left Q _ hsL, actGenerator_pos_left Q g hs, hL, hR]
      · have hsL : (Markov.liftGenerator g).sign = .negative := hS.trans hs
        rw [actGenerator_neg_left Q _ hsL, actGenerator_neg_left Q g hs, hR]
    · by_cases hiR : i = g.right
      · rw [hiR]
        have hLiftR : g.right.castSucc = (Markov.liftGenerator g).right := hR.symm
        rw [hLiftR]
        cases hs : g.sign
        · have hsL : (Markov.liftGenerator g).sign = .positive := hS.trans hs
          rw [actGenerator_pos_right Q _ hsL, actGenerator_pos_right Q g hs, hL]
        · have hsL : (Markov.liftGenerator g).sign = .negative := hS.trans hs
          rw [actGenerator_neg_right Q _ hsL, actGenerator_neg_right Q g hs, hL, hR]
      · have hNotL : i.castSucc ≠ (Markov.liftGenerator g).left := fun h =>
          hiL (Fin.ext (by have hv := congrArg Fin.val h; rw [hL] at hv; exact hv))
        have hNotR : i.castSucc ≠ (Markov.liftGenerator g).right := fun h =>
          hiR (Fin.ext (by have hv := congrArg Fin.val h; rw [hR] at hv; exact hv))
        rw [actGenerator_other Q _ v _ hNotL hNotR, actGenerator_other Q g _ i hiL hiR]
  · exact actGenerator_other Q _ v _ hLastL hLastR

/-- Lifting a word preserves `actWord` on old strands and fixes the appended strand `Fin.last strands`. -/
theorem actWord_lift {m strands : Nat} (Q : FiniteQuandle m)
    (word : Word strands) (v : Fin (strands + 1) → Fin m) :
    (∀ i : Fin strands,
      actWord Q (Markov.liftWord word) v i.castSucc =
        actWord Q word (fun j => v j.castSucc) i) ∧
    actWord Q (Markov.liftWord word) v (Fin.last strands) = v (Fin.last strands) := by
  induction word generalizing v with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | cons g rest ih =>
      have hStep := actGenerator_lift Q g v
      have hRec := ih (actGenerator Q (Markov.liftGenerator g) v)
      refine ⟨fun i => ?_, ?_⟩
      · change actWord Q (Markov.liftWord rest) (actGenerator Q (Markov.liftGenerator g) v) i.castSucc =
          actWord Q rest (actGenerator Q g (fun j => v j.castSucc)) i
        rw [hRec.1 i]
        exact actWord_congr Q rest hStep.1 i
      · change actWord Q (Markov.liftWord rest) (actGenerator Q (Markov.liftGenerator g) v) (Fin.last strands) = _
        rw [hRec.2, hStep.2]

/-- Artin equivalence preserves `coloringCount`. -/
theorem coloringCount_artin {m strands : Nat} (Q : FiniteQuandle m)
    {left right : Word strands} (equiv : Artin.Equivalent left right) :
    coloringCount Q ⟨strands, left⟩ = coloringCount Q ⟨strands, right⟩ := by
  unfold coloringCount
  have hPred : ∀ k : Fin (m ^ strands),
      isFixedTuple Q left (decodeTuple strands k) =
        isFixedTuple Q right (decodeTuple strands k) := by
    intro k
    cases hL : isFixedTuple Q left (decodeTuple strands k) with
    | true =>
        have hFixL := (isFixedTuple_eq_true_iff Q left _).mp hL
        have hFixR : ∀ i, actWord Q right (decodeTuple strands k) i = decodeTuple strands k i :=
          fun i => (actWord_artinEquiv Q equiv _ i).symm.trans (hFixL i)
        exact ((isFixedTuple_eq_true_iff Q right _).mpr hFixR).symm
    | false =>
        cases hR : isFixedTuple Q right (decodeTuple strands k) with
        | false => rfl
        | true =>
            have hFixR := (isFixedTuple_eq_true_iff Q right _).mp hR
            have hFixL : ∀ i, actWord Q left (decodeTuple strands k) i = decodeTuple strands k i :=
              fun i => (actWord_artinEquiv Q equiv _ i).trans (hFixR i)
            have hT := (isFixedTuple_eq_true_iff Q left _).mpr hFixL
            rw [hL] at hT; cases hT
  exact countPred_eq_of_bijection
    (fun k hk => ⟨k, (hPred k).symm.trans hk⟩)
    (fun k hk => ⟨k, (hPred k).trans hk⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Markov conjugation preserves `coloringCount`. -/
theorem coloringCount_conjugate {m strands : Nat} (Q : FiniteQuandle m)
    (conj word : Word strands) :
    coloringCount Q ⟨strands, word⟩ =
      coloringCount Q ⟨strands, conj ++ word ++ conj.inverse⟩ := by
  unfold coloringCount
  let fwd (k : Fin (m ^ strands))
      (hk : isFixedTuple Q word (decodeTuple strands k) = true) :
      { j : Fin (m ^ strands) //
        isFixedTuple Q (conj ++ word ++ conj.inverse) (decodeTuple strands j) = true } :=
    let v := decodeTuple strands k
    let v' := actWord Q conj.inverse v
    let j := encodeTuple strands v'
    ⟨j, (isFixedTuple_eq_true_iff Q _ _).mpr (fun i => by
      have hDec : ∀ x, decodeTuple strands j x = v' x := decodeTuple_encodeTuple strands v'
      rw [actWord_congr Q _ hDec i, hDec i, actWord_append Q (conj ++ word) conj.inverse]
      have hMid : ∀ x, actWord Q (conj ++ word) v' x = v x := fun x => by
        rw [actWord_append Q conj word v' x]
        have h1 : ∀ y, actWord Q conj v' y = v y := actWord_inverse_left Q conj v
        exact (actWord_congr Q word h1 x).trans ((isFixedTuple_eq_true_iff Q word v).mp hk x)
      exact actWord_congr Q conj.inverse hMid i)⟩
  let bwd (j : Fin (m ^ strands))
      (hj : isFixedTuple Q (conj ++ word ++ conj.inverse) (decodeTuple strands j) = true) :
      { k : Fin (m ^ strands) //
        isFixedTuple Q word (decodeTuple strands k) = true } :=
    let w := decodeTuple strands j
    let w' := actWord Q conj w
    let k := encodeTuple strands w'
    ⟨k, (isFixedTuple_eq_true_iff Q _ _).mpr (fun i => by
      have hDec : ∀ x, decodeTuple strands k x = w' x := decodeTuple_encodeTuple strands w'
      rw [actWord_congr Q _ hDec i, hDec i]
      have hFix := (isFixedTuple_eq_true_iff Q (conj ++ word ++ conj.inverse) w).mp hj
      have hApply : ∀ x, actWord Q conj.inverse (actWord Q word w') x = w x := fun x => by
        have hx := hFix x
        rw [actWord_append Q (conj ++ word) conj.inverse w x] at hx
        exact (actWord_congr Q conj.inverse (fun y => (actWord_append Q conj word w y).symm) x).trans hx
      have hUndo := actWord_congr Q conj hApply i
      rw [actWord_inverse_left Q conj (actWord Q word w') i] at hUndo
      exact hUndo)⟩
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

/-- Positive or negative Markov stabilization preserves `coloringCount` for every finite quandle. -/
theorem coloringCount_stabilize {m : Nat} (Q : FiniteQuandle m)
    (closure : Braid.Closure) (nonempty : 0 < closure.strands) (sign : CrossingSign) :
    coloringCount Q closure = coloringCount Q (Markov.stabilize closure nonempty sign) := by
  let n := closure.strands
  let w := closure.word
  let top : Fin n := ⟨n - 1, by omega0⟩
  let stabGen := Markov.stabilizeGenerator n nonempty sign
  have hStabL : stabGen.left = top.castSucc := Fin.ext rfl
  have hStabR : stabGen.right = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega0)
  have hStabS : stabGen.sign = sign := rfl
  have hStabOther : ∀ (u : Fin (n + 1) → Fin m) (i : Fin n), i ≠ top →
      actGenerator Q stabGen u i.castSucc = u i.castSucc := fun u i hi => by
    have hNotL : i.castSucc ≠ stabGen.left := fun h =>
      hi (Fin.ext (by have hv := congrArg Fin.val h; rw [hStabL] at hv; exact hv))
    have hNotR : i.castSucc ≠ stabGen.right := fun h => by
      have hv := congrArg Fin.val h; rw [hStabR] at hv; change i.val = n at hv; have := i.isLt; omega0
    exact actGenerator_other Q stabGen u i.castSucc hNotL hNotR
  let extendTuple (v : Fin n → Fin m) (s : Fin (n + 1)) : Fin m :=
    if h : s.val < n then v ⟨s.val, h⟩ else v top
  have extend_castSucc (v : Fin n → Fin m) (i : Fin n) : extendTuple v i.castSucc = v i :=
    dite_eq_left i.isLt
  have extend_last (v : Fin n → Fin m) : extendTuple v (Fin.last n) = v top :=
    dite_eq_right (Nat.lt_irrefl n)
  let fwd (k : Fin (m ^ n)) (hk : isFixedTuple Q w (decodeTuple n k) = true) :
      { j : Fin (m ^ (n + 1)) //
        isFixedTuple Q (Markov.stabilizeWord nonempty sign w) (decodeTuple (n + 1) j) = true } :=
    let v := decodeTuple n k
    let v' := extendTuple v
    let j := encodeTuple (n + 1) v'
    ⟨j, (isFixedTuple_eq_true_iff Q _ _).mpr (fun s => by
      have hFix := (isFixedTuple_eq_true_iff Q w v).mp hk
      have hDec := decodeTuple_encodeTuple (n + 1) v'
      rw [actWord_congr Q _ hDec s, hDec s]
      change actWord Q (Markov.liftWord w ++ [stabGen]) v' s = v' s
      rw [actWord_append Q (Markov.liftWord w) [stabGen]]
      let u := actWord Q (Markov.liftWord w) v'
      change actGenerator Q stabGen u s = v' s
      have huOld : ∀ i : Fin n, u i.castSucc = v i := fun i =>
        ((actWord_lift Q w v').1 i).trans ((actWord_congr Q w (extend_castSucc v) i).trans (hFix i))
      have huLast : u (Fin.last n) = v top :=
        (actWord_lift Q w v').2.trans (extend_last v)
      by_cases hs : s.val < n
      · let i : Fin n := ⟨s.val, hs⟩
        have hsEq : s = i.castSucc := Fin.ext rfl
        rw [hsEq]
        have hvI : v' i.castSucc = v i := extend_castSucc v i
        rw [hvI]
        by_cases hTop : i = top
        · rw [hTop]
          have hLiftL : top.castSucc = stabGen.left := hStabL.symm
          rw [hLiftL]
          cases sign with
          | positive =>
              rw [actGenerator_pos_left Q stabGen hStabS u, hStabR, hStabL, huLast, huOld top, Q.idempotent]
          | negative =>
              rw [actGenerator_neg_left Q stabGen hStabS u, hStabR, huLast]
        · exact (hStabOther u i hTop).trans (huOld i)
      · have hsEq : s = Fin.last n := Fin.ext (by have := s.isLt; change s.val = n; omega0)
        rw [hsEq]
        have hvL : v' (Fin.last n) = v top := extend_last v
        rw [hvL]
        have hLiftR : Fin.last n = stabGen.right := hStabR.symm
        rw [hLiftR]
        cases sign with
        | positive =>
            rw [actGenerator_pos_right Q stabGen hStabS u, hStabL, huOld top]
        | negative =>
            rw [actGenerator_neg_right Q stabGen hStabS u, hStabL, hStabR, huOld top, huLast, Q.inv_idempotent])⟩
  have stab_fixed_top_eq (v' : Fin (n + 1) → Fin m)
      (hFix : ∀ s : Fin (n + 1), actWord Q (Markov.stabilizeWord nonempty sign w) v' s = v' s) :
      v' (Fin.last n) = v' top.castSucc ∧
      (∀ i : Fin n, actWord Q w (fun j => v' j.castSucc) i = v' i.castSucc) := by
    let u := actWord Q (Markov.liftWord w) v'
    have huOld : ∀ i : Fin n, u i.castSucc = actWord Q w (fun j => v' j.castSucc) i :=
      (actWord_lift Q w v').1
    have huLast : u (Fin.last n) = v' (Fin.last n) := (actWord_lift Q w v').2
    have hGen : ∀ s, actGenerator Q stabGen u s = v' s := fun s => by
      have hs := hFix s
      change actWord Q (Markov.liftWord w ++ [stabGen]) v' s = v' s at hs
      rw [actWord_append] at hs
      exact hs
    have hTopEq : v' (Fin.last n) = v' top.castSucc ∧ u top.castSucc = v' top.castSucc := by
      have hTopF := hGen top.castSucc
      have hLastF := hGen (Fin.last n)
      unfold actGenerator at hTopF hLastF
      rw [hStabS, hStabL, hStabR] at hTopF hLastF
      have hNeLR : Fin.last n ≠ top.castSucc := by
        rw [← hStabL, ← hStabR]; exact stabGen.left_ne_right.symm
      cases sign with
      | positive =>
          dsimp only at hTopF hLastF
          rw [ite_eq_left rfl, huLast] at hTopF
          rw [ite_eq_right hNeLR, ite_eq_left rfl] at hLastF
          have huTop : u top.castSucc = v' (Fin.last n) := hLastF
          rw [huTop, Q.idempotent] at hTopF
          exact ⟨hTopF, huTop.trans hTopF⟩
      | negative =>
          dsimp only at hTopF hLastF
          rw [ite_eq_left rfl, huLast] at hTopF
          rw [ite_eq_right hNeLR, ite_eq_left rfl, huLast] at hLastF
          have hInv : Q.invOp (u top.castSucc) (v' (Fin.last n)) = v' (Fin.last n) := hLastF
          have hOp := congrArg (fun x => Q.op x (v' (Fin.last n))) hInv
          rw [Q.right_inv, Q.idempotent] at hOp
          exact ⟨hTopF, hOp.trans hTopF⟩
    refine ⟨hTopEq.1, fun i => ?_⟩
    rw [← huOld i]
    by_cases hTop : i = top
    · rw [hTop]; exact hTopEq.2
    · exact (hStabOther u i hTop).symm.trans (hGen i.castSucc)
  let bwd (j : Fin (m ^ (n + 1)))
      (hj : isFixedTuple Q (Markov.stabilizeWord nonempty sign w) (decodeTuple (n + 1) j) = true) :
      { k : Fin (m ^ n) // isFixedTuple Q w (decodeTuple n k) = true } :=
    let v' := decodeTuple (n + 1) j
    let v : Fin n → Fin m := fun i => v' i.castSucc
    let k := encodeTuple n v
    ⟨k, (isFixedTuple_eq_true_iff Q w _).mpr (fun i => by
      have hDec := decodeTuple_encodeTuple n v
      rw [actWord_congr Q w hDec i, hDec i]
      exact (stab_fixed_top_eq v' ((isFixedTuple_eq_true_iff Q _ v').mp hj)).2 i)⟩
  refine countPred_eq_of_bijection fwd bwd (fun k _ => ?_) (fun j hj => ?_)
  · dsimp only [fwd, bwd]
    have hEq : encodeTuple n (fun i => decodeTuple (n + 1)
        (encodeTuple (n + 1) (extendTuple (decodeTuple n k))) i.castSucc) =
        encodeTuple n (decodeTuple n k) :=
      encodeTuple_congr n _ _ (fun i => by
        rw [decodeTuple_encodeTuple (n + 1), extend_castSucc])
    exact hEq.trans (encodeTuple_decodeTuple n k)
  · dsimp only [fwd, bwd]
    have hTopEq := (stab_fixed_top_eq (decodeTuple (n + 1) j)
      ((isFixedTuple_eq_true_iff Q _ _).mp hj)).1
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

/-- Any fixed tuple of a stabilized braid has equal colors on its top two strands and restricts to
a fixed tuple of the original braid. -/
theorem stab_fixed_top_eq {m n : Nat} (Q : FiniteQuandle m)
    (nonempty : 0 < n) (sign : CrossingSign) (w : Word n) (v' : Fin (n + 1) → Fin m)
    (hFix : ∀ s : Fin (n + 1), actWord Q (Markov.stabilizeWord nonempty sign w) v' s = v' s) :
    let top : Fin n := ⟨n - 1, by omega0⟩
    v' (Fin.last n) = v' top.castSucc ∧
    (∀ i : Fin n, actWord Q w (fun j => v' j.castSucc) i = v' i.castSucc) ∧
    actWord Q (Markov.liftWord w) v' top.castSucc = actWord Q (Markov.liftWord w) v' (Fin.last n) := by
  let top : Fin n := ⟨n - 1, by omega0⟩
  let stabGen := Markov.stabilizeGenerator n nonempty sign
  have hStabL : stabGen.left = top.castSucc := Fin.ext rfl
  have hStabR : stabGen.right = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega0)
  have hStabS : stabGen.sign = sign := rfl
  have hStabOther : ∀ (u : Fin (n + 1) → Fin m) (i : Fin n), i ≠ top →
      actGenerator Q stabGen u i.castSucc = u i.castSucc := fun u i hi => by
    have hNotL : i.castSucc ≠ stabGen.left := fun h =>
      hi (Fin.ext (by have hv := congrArg Fin.val h; rw [hStabL] at hv; exact hv))
    have hNotR : i.castSucc ≠ stabGen.right := fun h => by
      have hv := congrArg Fin.val h; rw [hStabR] at hv; change i.val = n at hv; have := i.isLt; omega0
    exact actGenerator_other Q stabGen u i.castSucc hNotL hNotR
  let u := actWord Q (Markov.liftWord w) v'
  have huOld : ∀ i : Fin n, u i.castSucc = actWord Q w (fun j => v' j.castSucc) i :=
    (actWord_lift Q w v').1
  have huLast : u (Fin.last n) = v' (Fin.last n) := (actWord_lift Q w v').2
  have hGen : ∀ s, actGenerator Q stabGen u s = v' s := fun s => by
    have hs := hFix s
    change actWord Q (Markov.liftWord w ++ [stabGen]) v' s = v' s at hs
    rw [actWord_append] at hs
    exact hs
  have hTopEq : v' (Fin.last n) = v' top.castSucc ∧ u top.castSucc = v' top.castSucc := by
    have hTopF := hGen top.castSucc
    have hLastF := hGen (Fin.last n)
    unfold actGenerator at hTopF hLastF
    rw [hStabS, hStabL, hStabR] at hTopF hLastF
    have hNeLR : Fin.last n ≠ top.castSucc := by
      rw [← hStabL, ← hStabR]; exact stabGen.left_ne_right.symm
    cases sign with
    | positive =>
        dsimp only at hTopF hLastF
        rw [ite_eq_left rfl, huLast] at hTopF
        rw [ite_eq_right hNeLR, ite_eq_left rfl] at hLastF
        have huTop : u top.castSucc = v' (Fin.last n) := hLastF
        rw [huTop, Q.idempotent] at hTopF
        exact ⟨hTopF, huTop.trans hTopF⟩
    | negative =>
        dsimp only at hTopF hLastF
        rw [ite_eq_left rfl, huLast] at hTopF
        rw [ite_eq_right hNeLR, ite_eq_left rfl, huLast] at hLastF
        have hInv : Q.invOp (u top.castSucc) (v' (Fin.last n)) = v' (Fin.last n) := hLastF
        have hOp := congrArg (fun x => Q.op x (v' (Fin.last n))) hInv
        rw [Q.right_inv, Q.idempotent] at hOp
        exact ⟨hTopF, hOp.trans hTopF⟩
  refine ⟨hTopEq.1, fun i => ?_, hTopEq.2.trans (hTopEq.1.symm.trans huLast.symm)⟩
  rw [← huOld i]
  by_cases hTop : i = top
  · rw [hTop]; exact hTopEq.2
  · exact (hStabOther u i hTop).symm.trans (hGen i.castSucc)

/-- Full Markov invariance: any two Markov-equivalent braid closures have the exact same
`Q`-coloring count for every finite quandle `Q`. -/
theorem coloringCount_markov {m : Nat} (Q : FiniteQuandle m)
    {left right : Braid.Closure} (equiv : Markov.Equivalent left right) :
    coloringCount Q left = coloringCount Q right := by
  induction equiv with
  | refl _ => rfl
  | step move =>
      match move with
      | .artin hArtin => exact coloringCount_artin Q hArtin
      | .conjugate conj word => exact coloringCount_conjugate Q conj word
      | .stabilize c nonempty sign => exact coloringCount_stabilize Q c nonempty sign
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Convenient Fox `m`-coloring count of a braid closure (using `FiniteQuandle.dihedral m`). -/
@[expose] def foxColoringCount (m : Nat) (closure : Braid.Closure) : Nat :=
  coloringCount (FiniteQuandle.dihedral m) closure

/-- Fox `m`-coloring count is a full Markov invariant of braid closures. -/
theorem foxColoringCount_markov (m : Nat)
    {left right : Braid.Closure} (equiv : Markov.Equivalent left right) :
    foxColoringCount m left = foxColoringCount m right :=
  coloringCount_markov (FiniteQuandle.dihedral m) equiv

/-- Non-equivalence certificate: distinct `Q`-coloring counts constructively refute `Markov.Equivalent`. -/
theorem not_markovEquivalent_of_coloringCount_ne {m : Nat} (Q : FiniteQuandle m)
    {left right : Braid.Closure} (hNe : coloringCount Q left ≠ coloringCount Q right) :
    ¬ Markov.Equivalent left right :=
  fun equiv => hNe (coloringCount_markov Q equiv)

/-! ## Unknot count, monochromatic lower bound, and trivial-quandle component count -/

private theorem filter_const_true {α : Type} :
    ∀ xs : List α, xs.filter (fun _ => true) = xs
  | [] => rfl
  | x :: rest => by
      rw [Filter.filter_cons]
      exact congrArg (x :: ·) (filter_const_true rest)

private theorem length_ofFn_direct {α : Type} :
    ∀ (n : Nat) (f : Fin n → α), (List.ofFn f).length = n
  | 0, f => by rw [List.ofFn_zero]; rfl
  | n + 1, f => by
      rw [OfFn.Basic.ofFn_succ]
      exact congrArg Nat.succ (length_ofFn_direct n (fun i => f i.succ))

/-- Counting the constantly-true predicate on `Fin N` yields `N`. -/
theorem countPred_const_true (N : Nat) : countPred N (fun _ => true) = N := by
  unfold countPred filterFin
  rw [filter_const_true, length_ofFn_direct]

/-- Every constant (monochromatic) tuple is fixed by every braid generator. -/
theorem actGenerator_const {m strands : Nat} (Q : FiniteQuandle m)
    (g : Generator strands) (a : Fin m) (i : Fin strands) :
    actGenerator Q g (fun _ => a) i = a := by
  unfold actGenerator
  cases g.sign with
  | positive =>
      dsimp only
      cases decEq i g.left with
      | isTrue hL => rw [ite_eq_left hL, Q.idempotent]
      | isFalse hL =>
          rw [ite_eq_right hL]
          cases decEq i g.right with
          | isTrue hR => rw [ite_eq_left hR]
          | isFalse hR => rw [ite_eq_right hR]
  | negative =>
      dsimp only
      cases decEq i g.left with
      | isTrue hL => rw [ite_eq_left hL]
      | isFalse hL =>
          rw [ite_eq_right hL]
          cases decEq i g.right with
          | isTrue hR => rw [ite_eq_left hR, Q.inv_idempotent]
          | isFalse hR => rw [ite_eq_right hR]

/-- Every constant (monochromatic) tuple is fixed by every braid word. -/
theorem actWord_const {m strands : Nat} (Q : FiniteQuandle m)
    (word : Word strands) (a : Fin m) (i : Fin strands) :
    actWord Q word (fun _ => a) i = a := by
  induction word generalizing i with
  | nil => rfl
  | cons g rest ih =>
      change actWord Q rest (actGenerator Q g (fun _ => a)) i = a
      exact (actWord_congr Q rest (actGenerator_const Q g a) i).trans (ih i)

/-- The unknot `⟨1, []⟩` admits exactly `m` colorings by any finite quandle `Q` of order `m`. -/
theorem coloringCount_unknot {m : Nat} (Q : FiniteQuandle m) :
    coloringCount Q ⟨1, []⟩ = m := by
  unfold coloringCount
  have hPow1 : m ^ 1 = m := Nat.one_mul m
  have hBi : countPred (m ^ 1) (fun k => isFixedTuple Q [] (decodeTuple 1 k)) =
      countPred m (fun _ => true) := by
    refine countPred_eq_of_bijection
      (fun k _ => ⟨⟨k.val, Nat.lt_of_lt_of_eq k.isLt hPow1⟩, rfl⟩)
      (fun a _ => ⟨⟨a.val, Nat.lt_of_lt_of_eq a.isLt hPow1.symm⟩,
        (isFixedTuple_eq_true_iff Q [] _).mpr (fun _ => rfl)⟩)
      (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl)
  exact hBi.trans (countPred_const_true m)

/-- Every nonempty braid closure admits at least `m` monochromatic `Q`-colorings. -/
theorem coloringCount_ge_card {m : Nat} (Q : FiniteQuandle m)
    {c : Braid.Closure} (hPos : 0 < c.strands) :
    m ≤ coloringCount Q c := by
  refine Nat.le_trans (Nat.le_of_eq (countPred_const_true m).symm) ?_
  unfold coloringCount
  refine countPred_le_of_inj
    (fun a _ => ⟨encodeTuple c.strands (fun _ => a),
      (isFixedTuple_eq_true_iff Q c.word _).mpr (fun i => by
        rw [actWord_congr Q c.word (decodeTuple_encodeTuple c.strands (fun _ => a)) i,
            decodeTuple_encodeTuple c.strands (fun _ => a) i]
        exact actWord_const Q c.word a i)⟩)
    (fun a₁ a₂ _ _ hEq => by
      have hDec := congrArg (fun k => decodeTuple c.strands k ⟨0, hPos⟩) hEq
      rw [decodeTuple_encodeTuple c.strands (fun _ => a₁) ⟨0, hPos⟩,
          decodeTuple_encodeTuple c.strands (fun _ => a₂) ⟨0, hPos⟩] at hDec
      exact hDec)

private theorem actGenerator_trivial {m strands : Nat} (g : Generator strands)
    (v : Fin strands → Fin m) (i : Fin strands) :
    actGenerator (FiniteQuandle.trivial m) g v i = v (g.permutation.backward i) := by
  have hSwap : g.permutation.backward i = Transposition.swapIndices g.left g.right i := rfl
  rw [hSwap]
  unfold actGenerator Transposition.swapIndices
  cases g.sign with
  | positive =>
      dsimp only
      cases decEq i g.left with
      | isTrue hL => rw [ite_eq_left hL, ite_eq_left hL]; rfl
      | isFalse hL =>
          rw [ite_eq_right hL, ite_eq_right hL]
          cases decEq i g.right with
          | isTrue hR => rw [ite_eq_left hR, ite_eq_left hR]
          | isFalse hR => rw [ite_eq_right hR, ite_eq_right hR]
  | negative =>
      dsimp only
      cases decEq i g.left with
      | isTrue hL => rw [ite_eq_left hL, ite_eq_left hL]
      | isFalse hL =>
          rw [ite_eq_right hL, ite_eq_right hL]
          cases decEq i g.right with
          | isTrue hR => rw [ite_eq_left hR, ite_eq_left hR]; rfl
          | isFalse hR => rw [ite_eq_right hR, ite_eq_right hR]

private theorem actWord_trivial {m strands : Nat} :
    ∀ (w : Word strands) (v : Fin strands → Fin m) (i : Fin strands),
      actWord (FiniteQuandle.trivial m) w v i = v (w.permutation.backward i)
  | [], _, _ => rfl
  | g :: rest, v, i => by
      change actWord (FiniteQuandle.trivial m) rest
          (actGenerator (FiniteQuandle.trivial m) g v) i =
        v (g.permutation.backward ((Word.permutation rest).backward i))
      rw [actWord_trivial rest (actGenerator (FiniteQuandle.trivial m) g v) i,
          actGenerator_trivial g v]

private def findStrandAux {c : Braid.Closure} {k : Nat} (L : ComponentLabeling c k)
    (comp : Fin k) :
    ∀ (r : Nat), r ≤ c.strands →
      (∃ s : Fin c.strands, s.val < r ∧ L.componentOfStrand s = comp) →
      { s : Fin c.strands // L.componentOfStrand s = comp }
  | 0, _, h => False.elim (let ⟨s, hs, _⟩ := h; Nat.not_lt_zero s.val hs)
  | r + 1, hr, h =>
      let cand : Fin c.strands := ⟨r, hr⟩
      match decEq (L.componentOfStrand cand) comp with
      | isTrue hEq => ⟨cand, hEq⟩
      | isFalse hNe =>
          findStrandAux L comp r (Nat.le_of_succ_le hr) (by
            rcases h with ⟨s, hs, hComp⟩
            cases decEq s.val r with
            | isTrue hEq =>
                have hsEq : s = cand := Fin.ext hEq
                rw [hsEq] at hComp
                exact False.elim (hNe hComp)
            | isFalse hNotR =>
                clear hNe
                exact ⟨s, by omega0, hComp⟩)

private def pickStrand {c : Braid.Closure} {k : Nat} (L : ComponentLabeling c k)
    (comp : Fin k) : { s : Fin c.strands // L.componentOfStrand s = comp } :=
  findStrandAux L comp c.strands (Nat.le_refl c.strands) (by
    rcases L.represented comp with ⟨s, hs⟩
    exact ⟨s, s.isLt, hs⟩)

private theorem const_along_iterate {m n : Nat} (p : Bijection n n)
    (v : Fin n → Fin m) (hInv : ∀ i, v (p.forward i) = v i) :
    ∀ (steps : Nat) (s : Fin n), v (iterateForward p steps s) = v s
  | 0, _ => rfl
  | steps + 1, s => by
      rw [iterateForward_succ, hInv, const_along_iterate p v hInv steps s]

/-- **Trivial-quandle coloring count**: for every `m : Nat` and every braid closure `c`,
the number of colorings of `c` by the trivial quandle on `Fin m` is `m ^ componentCount c`. -/
theorem coloringCount_trivial (m : Nat) (c : Braid.Closure) :
    coloringCount (FiniteQuandle.trivial m) c = m ^ componentCount c := by
  let L := canonicalLabeling c
  let k := componentCount c
  let n := c.strands
  let fwd (t : Fin (m ^ k)) (_ : true = true) :
      { j : Fin (m ^ n) // isFixedTuple (FiniteQuandle.trivial m) c.word (decodeTuple n j) = true } :=
    let u := decodeTuple k t
    let v : Fin n → Fin m := fun s => u (L.componentOfStrand s)
    ⟨encodeTuple n v, (isFixedTuple_eq_true_iff _ c.word _).mpr (fun i => by
      rw [actWord_congr _ c.word (decodeTuple_encodeTuple n v) i,
          decodeTuple_encodeTuple n v i, actWord_trivial c.word v i]
      dsimp only [v]
      have hPres := L.preserved (c.permutation.backward i)
      rw [c.permutation.forward_backward i] at hPres
      exact congrArg u hPres.symm)⟩
  let bwd (j : Fin (m ^ n))
      (_ : isFixedTuple (FiniteQuandle.trivial m) c.word (decodeTuple n j) = true) :
      { t : Fin (m ^ k) // true = true } :=
    let v := decodeTuple n j
    let u : Fin k → Fin m := fun comp => v (pickStrand L comp).1
    ⟨encodeTuple k u, rfl⟩
  have hBi : countPred (m ^ k) (fun _ => true) =
      countPred (m ^ n) (fun j => isFixedTuple (FiniteQuandle.trivial m) c.word (decodeTuple n j)) := by
    refine countPred_eq_of_bijection fwd bwd (fun t _ => ?_) (fun j hj => ?_)
    · dsimp only [fwd, bwd]
      have hEq : encodeTuple k (fun comp => decodeTuple n
          (encodeTuple n (fun s => decodeTuple k t (L.componentOfStrand s))) (pickStrand L comp).1) =
          encodeTuple k (decodeTuple k t) :=
        encodeTuple_congr k _ _ (fun comp => by
          rw [decodeTuple_encodeTuple n, (pickStrand L comp).2])
      exact hEq.trans (encodeTuple_decodeTuple k t)
    · dsimp only [fwd, bwd]
      have hFixBack : ∀ i : Fin n,
          decodeTuple n j (c.permutation.backward i) = decodeTuple n j i := fun i => by
        have h := (isFixedTuple_eq_true_iff _ c.word (decodeTuple n j)).mp hj i
        rw [actWord_trivial] at h
        exact h
      have hFixFwd : ∀ i : Fin n,
          decodeTuple n j (c.permutation.forward i) = decodeTuple n j i := fun i => by
        have h := hFixBack (c.permutation.forward i)
        rw [c.permutation.backward_forward i] at h
        exact h.symm
      have hEq : encodeTuple n (fun s => decodeTuple k
          (encodeTuple k (fun comp => decodeTuple n j (pickStrand L comp).1))
          (L.componentOfStrand s)) = encodeTuple n (decodeTuple n j) :=
        encodeTuple_congr n _ _ (fun s => by
          rw [decodeTuple_encodeTuple k]
          let rep := pickStrand L (L.componentOfStrand s)
          rcases L.separated rep.1 s rep.2 with ⟨steps, hReach⟩
          have hEqS := const_along_iterate c.permutation (decodeTuple n j) hFixFwd steps.val rep.1
          rw [hReach] at hEqS
          exact hEqS.symm)
      exact hEq.trans (encodeTuple_decodeTuple n j)
  exact hBi.symm.trans (countPred_const_true (m ^ k))

end

end Purelib.Topology.Knot.Invariants.Quandle
