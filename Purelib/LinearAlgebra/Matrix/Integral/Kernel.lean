module

import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Order
import Purelib.Tactic.QuotientFreeOmega

/-!
# Constructive fraction-free integer linear kernels

Provides finite integer sums `sumFinInt`, index-swap involutions `swapIdx`, and the
constructive fraction-free underdetermined homogeneous linear system theorem
`exists_nontrivial_kernel_of_lt`: every `r × m` integer matrix with `r < m` admits an
explicit nonzero integer kernel vector `x : Fin m → Int`.
-/

namespace Purelib.LinearAlgebra.Matrix.Integral.Kernel

open Purelib.Data.Int

public section

/-- Prepend an element `a` to a `Fin m`-indexed function. -/
@[expose] def finCons {m : Nat} {α : Type} (a : α) (f : Fin m → α) (i : Fin (m + 1)) : α :=
  match i with
  | ⟨0, _⟩ => a
  | ⟨k + 1, hk⟩ => f ⟨k, Nat.lt_of_succ_lt_succ hk⟩

private theorem int_add_zero_s (a : Int) : a + 0 = a := by omega0
private theorem int_mul_zero_s (a : Int) : a * 0 = 0 := by
  rw [Arithmetic.mul_comm]; exact Arithmetic.zero_mul a

/-- Every integer square `a * a` is nonnegative. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a :=
  Order.mul_self_nonneg a

/-- Every nonzero integer has strictly positive square. -/
theorem int_sq_pos {a : Int} (hNe : a ≠ 0) : 0 < a * a :=
  Order.mul_self_pos hNe

/-- The product of two strictly positive integers is strictly positive. -/
theorem int_mul_pos_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Order.mul_pos ha hb

/-- The product of two nonnegative integers is nonnegative. -/
theorem int_mul_nonneg_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Order.mul_nonneg ha hb

/-- The product of a nonpositive and a nonnegative integer is nonpositive. -/
theorem int_mul_nonpos_nonneg {a b : Int} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by
  have h1 : 0 ≤ (-a) * b := int_mul_nonneg_nonneg (by omega0) hb
  rw [Arithmetic.neg_mul] at h1
  omega0

/-- Truncated integer division toward zero by a natural divisor `m`, defined directly via
`Nat.div` without calling `Int.tdiv`. -/
@[expose] def truncDivNat (a : Int) (m : Nat) : Int :=
  match a with
  | Int.ofNat n => Int.ofNat (n / m)
  | Int.negSucc k => -(Int.ofNat ((k + 1) / m))

/-- Truncated division of `0` by any natural number is `0`. -/
theorem truncDivNat_zero (m : Nat) : truncDivNat 0 m = 0 := by
  change Int.ofNat (0 / m) = 0
  rw [Nat.zero_div]; rfl

/-- Exact truncated integer division by `1` is the identity. -/
theorem truncDivNat_one (x : Int) : truncDivNat x 1 = x := by
  cases x with
  | ofNat n =>
      change Int.ofNat (n / 1) = Int.ofNat n
      rw [Nat.div_one]
  | negSucc n =>
      change -(Int.ofNat ((n + 1) / 1)) = Int.negSucc n
      rw [Nat.div_one]
      rfl

/-- Truncated integer division by a natural divisor commutes with negation. -/
theorem truncDivNat_neg_left (a : Int) (m : Nat) :
    truncDivNat (-a) m = -(truncDivNat a m) := by
  cases a with
  | ofNat n =>
      cases n with
      | zero =>
          change truncDivNat 0 m = -(truncDivNat 0 m)
          rw [truncDivNat_zero]; rfl
      | succ k => rfl
  | negSucc k =>
      change Int.ofNat ((k + 1) / m) = -(-(Int.ofNat ((k + 1) / m)))
      omega0

/-- Exact truncated division cancellation when a natural divisor `g` divides `a.natAbs`. -/
theorem mul_truncDivNat_of_dvd {a : Int} {g : Nat} (hDvd : g ∣ a.natAbs) :
    (g : Int) * truncDivNat a g = a := by
  cases a with
  | ofNat n =>
      change Int.ofNat (g * (n / g)) = Int.ofNat n
      exact congrArg Int.ofNat (Nat.mul_div_cancel' hDvd)
  | negSucc n =>
      have hDvd' : g ∣ (n + 1) := hDvd
      change Int.ofNat g * (-(Int.ofNat ((n + 1) / g))) = Int.negSucc n
      rw [Arithmetic.mul_neg]
      change -(Int.ofNat (g * ((n + 1) / g))) = Int.negSucc n
      rw [Nat.mul_div_cancel' hDvd']
      rfl

/-- Exact Euclidean integer division by `1` is the identity. -/
theorem ediv_one (x : Int) : Int.ediv x 1 = x := by
  cases x with
  | ofNat n =>
      change Int.ofNat (n / 1) = Int.ofNat n
      rw [Nat.div_one]
  | negSucc n =>
      change Int.negSucc (n / 1) = Int.negSucc n
      rw [Nat.div_one]

/-- Exact finite sum `∑_{i : Fin k} f i` of integers. -/
@[expose] def sumFinInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFinInt (fun i => f i.succ)

/-- Split off the `0`-th term of a finite integer sum over `Fin (m + 1)`. -/
theorem sumFinInt_succ_eq {m : Nat} (f : Fin (m + 1) → Int) :
    sumFinInt f = f ⟨0, Nat.zero_lt_succ m⟩ + sumFinInt (fun i : Fin m => f i.succ) := rfl

/-- Congruence for finite integer sums over `Fin k`. -/
theorem sumFinInt_congr : ∀ {k : Nat} {f g : Fin k → Int},
    (∀ i, f i = g i) → sumFinInt f = sumFinInt g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f ⟨0, _⟩ + sumFinInt (fun i => f i.succ) = g ⟨0, _⟩ + sumFinInt (fun i => g i.succ)
      rw [h ⟨0, _⟩, sumFinInt_congr (fun i => h i.succ)]

/-- Finite integer sum of zeros is zero. -/
theorem sumFinInt_zero : ∀ {k : Nat}, sumFinInt (fun _ : Fin k => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
      change (0 : Int) + sumFinInt (fun _ => (0 : Int)) = 0
      rw [sumFinInt_zero]; rfl

/-- Finite integer sum distributes over pointwise addition. -/
theorem sumFinInt_add : ∀ {k : Nat} (f g : Fin k → Int),
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      change (f ⟨0, _⟩ + g ⟨0, _⟩) + sumFinInt (fun i => f i.succ + g i.succ) =
        (f ⟨0, _⟩ + sumFinInt (fun i => f i.succ)) + (g ⟨0, _⟩ + sumFinInt (fun i => g i.succ))
      rw [sumFinInt_add (fun i => f i.succ) (fun i => g i.succ)]
      omega0

/-- Finite integer sum commutes with negation. -/
theorem sumFinInt_neg : ∀ {k : Nat} (f : Fin k → Int),
    sumFinInt (fun i => -f i) = -sumFinInt f
  | 0, _ => rfl
  | _ + 1, f => by
      change -f ⟨0, _⟩ + sumFinInt (fun i => -f i.succ) =
        -(f ⟨0, _⟩ + sumFinInt (fun i => f i.succ))
      rw [sumFinInt_neg (fun i => f i.succ)]
      omega0

/-- Finite integer sum distributes over pointwise subtraction. -/
theorem sumFinInt_sub {k : Nat} (f g : Fin k → Int) :
    sumFinInt (fun i => f i - g i) = sumFinInt f - sumFinInt g := by
  change sumFinInt (fun i => f i + (-g i)) = sumFinInt f + (-sumFinInt g)
  rw [sumFinInt_add, sumFinInt_neg]

/-- Left scalar multiplication pulls out of `sumFinInt`. -/
theorem sumFinInt_mul_left : ∀ {k : Nat} (c : Int) (f : Fin k → Int),
    sumFinInt (fun i => c * f i) = c * sumFinInt f
  | 0, c, _ => (int_mul_zero_s c).symm
  | _ + 1, c, f => by
      change c * f ⟨0, _⟩ + sumFinInt (fun i => c * f i.succ) =
        c * (f ⟨0, _⟩ + sumFinInt (fun i => f i.succ))
      rw [sumFinInt_mul_left c (fun i => f i.succ), Arithmetic.mul_add]

/-- Right scalar multiplication pulls out of `sumFinInt`. -/
theorem sumFinInt_mul_right : ∀ {k : Nat} (f : Fin k → Int) (c : Int),
    sumFinInt (fun i => f i * c) = sumFinInt f * c
  | 0, _, c => (Arithmetic.zero_mul c).symm
  | _ + 1, f, c => by
      change f ⟨0, _⟩ * c + sumFinInt (fun i => f i.succ * c) =
        (f ⟨0, _⟩ + sumFinInt (fun i => f i.succ)) * c
      rw [sumFinInt_mul_right (fun i => f i.succ) c, Arithmetic.add_mul]

/-- Fubini swap of nested finite integer sums. -/
theorem sumFinInt_swap : ∀ {k m : Nat} (f : Fin k → Fin m → Int),
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
      sumFinInt (fun j => sumFinInt (fun i => f i j))
  | 0, _, _ => (sumFinInt_zero).symm
  | _ + 1, _, f => by
      change sumFinInt (fun j => f ⟨0, _⟩ j) +
          sumFinInt (fun i => sumFinInt (fun j => f i.succ j)) =
        sumFinInt (fun j => f ⟨0, _⟩ j + sumFinInt (fun i => f i.succ j))
      rw [sumFinInt_swap (fun i j => f i.succ j), ← sumFinInt_add]

/-- A finite sum of nonnegative integers is nonnegative. -/
theorem sumFinInt_nonneg : ∀ {k : Nat} {f : Fin k → Int},
    (∀ i, 0 ≤ f i) → 0 ≤ sumFinInt f
  | 0, _, _ => Int.le_refl 0
  | _ + 1, f, h => by
      change 0 ≤ f ⟨0, Nat.zero_lt_succ _⟩ + sumFinInt (fun i => f i.succ)
      have h0 := h ⟨0, Nat.zero_lt_succ _⟩
      have hRest := sumFinInt_nonneg (fun i => h i.succ)
      omega0

/-- A finite sum of nonpositive integers is nonpositive. -/
theorem sumFinInt_nonpos : ∀ {k : Nat} {f : Fin k → Int},
    (∀ i, f i ≤ 0) → sumFinInt f ≤ 0
  | 0, _, _ => Int.le_refl 0
  | _ + 1, f, h => by
      change f ⟨0, Nat.zero_lt_succ _⟩ + sumFinInt (fun i => f i.succ) ≤ 0
      have h0 := h ⟨0, Nat.zero_lt_succ _⟩
      have hRest := sumFinInt_nonpos (fun i => h i.succ)
      omega0

/-- A finite sum of nonnegative integers with a positive entry is positive. -/
theorem sumFinInt_pos_of_exists : ∀ {k : Nat} {f : Fin k → Int},
    (∀ i, 0 ≤ f i) → (∃ i, 0 < f i) → 0 < sumFinInt f
  | 0, _, _, ⟨i, _⟩ => Fin.elim0 i
  | m + 1, f, hNonneg, ⟨⟨idx, hIdx⟩, hPos⟩ => by
      change 0 < f ⟨0, Nat.zero_lt_succ m⟩ + sumFinInt (fun i => f i.succ)
      cases idx with
      | zero =>
          have hRest := sumFinInt_nonneg (fun i => hNonneg i.succ)
          omega0
      | succ j =>
          have h0 := hNonneg ⟨0, Nat.zero_lt_succ m⟩
          have hRest := sumFinInt_pos_of_exists (fun i => hNonneg i.succ)
            ⟨⟨j, Nat.lt_of_succ_lt_succ hIdx⟩, hPos⟩
          omega0

/-- Casting the index bound preserves `sumFinInt`. -/
theorem sumFinInt_cast {m n : Nat} (h : m = n) (f : Fin n → Int) :
    sumFinInt (fun i : Fin m => f ⟨i.val, h ▸ i.isLt⟩) = sumFinInt f := by
  cases h; rfl

/-- Splitting `sumFinInt` over `Fin (p + q)`. -/
theorem sumFinInt_split : ∀ {p q : Nat} (f : Fin (p + q) → Int),
    sumFinInt f =
      sumFinInt (fun a : Fin p => f ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right p q)⟩) +
      sumFinInt (fun b : Fin q => f ⟨p + b.val, Nat.add_lt_add_left b.isLt p⟩)
  | 0, q, f => by
      have h1 : sumFinInt (fun b : Fin q => f ⟨0 + b.val, Nat.add_lt_add_left b.isLt 0⟩) =
          sumFinInt (fun b : Fin q => f ⟨b.val, (Nat.zero_add q).symm ▸ b.isLt⟩) :=
        sumFinInt_congr (fun b => congrArg f (Fin.ext (Nat.zero_add b.val)))
      rw [h1, sumFinInt_cast (Nat.zero_add q).symm f]
      exact (Arithmetic.zero_add _).symm
  | p + 1, q, f => by
      have hCast := (sumFinInt_cast (Nat.succ_add p q).symm f).symm
      rw [hCast]
      change f ⟨0, _⟩ + sumFinInt (fun i : Fin (p + q) => f ⟨i.val + 1, _⟩) =
        (f ⟨0, _⟩ + sumFinInt (fun a : Fin p => f ⟨a.val + 1, _⟩)) +
        sumFinInt (fun b : Fin q => f ⟨p + 1 + b.val, _⟩)
      have ih := sumFinInt_split (p := p) (q := q)
        (fun i : Fin (p + q) => f ⟨i.val + 1, by
          have hi := i.isLt; omega0⟩)
      rw [ih]
      have hL : sumFinInt (fun a : Fin p =>
          f ⟨(⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right p q)⟩ : Fin (p + q)).val + 1,
            by have ha := a.isLt; omega0⟩) =
          sumFinInt (fun a : Fin p => f ⟨a.val + 1, by have ha := a.isLt; omega0⟩) := rfl
      have hR : sumFinInt (fun b : Fin q =>
          f ⟨(⟨p + b.val, Nat.add_lt_add_left b.isLt p⟩ : Fin (p + q)).val + 1,
            by have hb := b.isLt; omega0⟩) =
          sumFinInt (fun b : Fin q => f ⟨p + 1 + b.val, Nat.add_lt_add_left b.isLt (p + 1)⟩) :=
        sumFinInt_congr (fun b => congrArg f (Fin.ext (show p + b.val + 1 = p + 1 + b.val by omega0)))
      rw [hL, hR]
      omega0

/-- A Kronecker-delta sum over `Fin k` equals its single value. -/
theorem sumFinInt_single : ∀ {k : Nat} (p : Fin k) (a : Int),
    sumFinInt (fun i : Fin k => if i.val = p.val then a else 0) = a
  | 0, p, _ => Fin.elim0 p
  | m + 1, ⟨idx, hIdx⟩, a => by
      cases idx with
      | zero =>
          change (if 0 = 0 then a else 0) +
            sumFinInt (fun i : Fin m => if i.val + 1 = 0 then a else 0) = a
          rw [ite_eq_left rfl]
          have hZ : sumFinInt (fun i : Fin m => if i.val + 1 = 0 then a else 0) = 0 :=
            (sumFinInt_congr (fun i => ite_eq_right (fun h => Nat.noConfusion h))).trans sumFinInt_zero
          rw [hZ, int_add_zero_s]
      | succ j =>
          change (if 0 = j + 1 then a else 0) +
            sumFinInt (fun i : Fin m => if i.val + 1 = j + 1 then a else 0) = a
          rw [ite_eq_right (fun h => Nat.noConfusion h), Arithmetic.zero_add]
          have hCongr : sumFinInt (fun i : Fin m => if i.val + 1 = j + 1 then a else 0) =
              sumFinInt (fun i : Fin m => if i.val = j then a else 0) :=
            sumFinInt_congr (fun i => by
              cases decEq i.val j with
              | isTrue hEq => rw [ite_eq_left (congrArg Nat.succ hEq), ite_eq_left hEq]
              | isFalse hNe =>
                  have hNe' : i.val + 1 ≠ j + 1 := fun h => hNe (Nat.succ.inj h)
                  rw [ite_eq_right hNe', ite_eq_right hNe])
          rw [hCongr]
          exact sumFinInt_single ⟨j, Nat.lt_of_succ_lt_succ hIdx⟩ a

/-- Updating one entry of `sumFinInt` shifts the sum by the entry difference. -/
theorem sumFinInt_replace : ∀ {k : Nat} (q : Fin k) (a : Int) (g : Fin k → Int),
    sumFinInt (fun i : Fin k => if i.val = q.val then a else g i) + g q = a + sumFinInt g
  | 0, q, _, _ => Fin.elim0 q
  | m + 1, ⟨idx, hIdx⟩, a, g => by
      cases idx with
      | zero =>
          change ((if 0 = 0 then a else g ⟨0, _⟩) +
            sumFinInt (fun i : Fin m => if i.val + 1 = 0 then a else g i.succ)) + g ⟨0, _⟩ =
            a + (g ⟨0, _⟩ + sumFinInt (fun i : Fin m => g i.succ))
          rw [ite_eq_left rfl]
          have hRest : sumFinInt (fun i : Fin m => if i.val + 1 = 0 then a else g i.succ) =
              sumFinInt (fun i : Fin m => g i.succ) :=
            sumFinInt_congr (fun i => ite_eq_right (fun h => Nat.noConfusion h))
          rw [hRest]
          omega0
      | succ j =>
          change ((if 0 = j + 1 then a else g ⟨0, _⟩) +
            sumFinInt (fun i : Fin m => if i.val + 1 = j + 1 then a else g i.succ)) +
            g ⟨j + 1, hIdx⟩ = a + (g ⟨0, _⟩ + sumFinInt (fun i : Fin m => g i.succ))
          rw [ite_eq_right (fun h => Nat.noConfusion h)]
          have hCongr : sumFinInt (fun i : Fin m => if i.val + 1 = j + 1 then a else g i.succ) =
              sumFinInt (fun i : Fin m => if i.val = j then a else g i.succ) :=
            sumFinInt_congr (fun i => by
              cases decEq i.val j with
              | isTrue hEq => rw [ite_eq_left (congrArg Nat.succ hEq), ite_eq_left hEq]
              | isFalse hNe =>
                  have hNe' : i.val + 1 ≠ j + 1 := fun h => hNe (Nat.succ.inj h)
                  rw [ite_eq_right hNe', ite_eq_right hNe])
          rw [hCongr]
          have ih := sumFinInt_replace ⟨j, Nat.lt_of_succ_lt_succ hIdx⟩ a (fun i => g i.succ)
          change (sumFinInt (fun i : Fin m => if i.val = j then a else g i.succ)) + g ⟨j + 1, hIdx⟩ =
            a + sumFinInt (fun i : Fin m => g i.succ) at ih
          omega0

/-- Involution swapping index `0` and index `p` in `Fin (m + 1)`. -/
@[expose] def swapIdx {m : Nat} (p : Fin (m + 1)) (x : Fin (m + 1)) : Fin (m + 1) :=
  if x.val = 0 then p else if x.val = p.val then ⟨0, Nat.zero_lt_succ m⟩ else x

/-- `swapIdx p` is an involution. -/
theorem swapIdx_invol {m : Nat} (p x : Fin (m + 1)) : swapIdx p (swapIdx p x) = x := by
  unfold swapIdx
  cases decEq x.val 0 with
  | isTrue hx0 =>
      rw [ite_eq_left hx0]
      cases decEq p.val 0 with
      | isTrue hp0 =>
          rw [ite_eq_left hp0]
          exact Fin.ext (hp0.trans hx0.symm)
      | isFalse hp0 =>
          rw [ite_eq_right hp0, ite_eq_left rfl]
          exact Fin.ext hx0.symm
  | isFalse hx0 =>
      rw [ite_eq_right hx0]
      cases decEq x.val p.val with
      | isTrue hxp =>
          rw [ite_eq_left hxp, ite_eq_left rfl]
          exact Fin.ext hxp.symm
      | isFalse hxp =>
          rw [ite_eq_right hxp, ite_eq_right hx0, ite_eq_right hxp]

/-- Reindexing `sumFinInt` by `swapIdx p` preserves the sum. -/
theorem sumFinInt_swapIdx {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → Int) :
    sumFinInt (fun i => f (swapIdx p i)) = sumFinInt f := by
  rcases p with ⟨pv, hpv⟩
  cases pv with
  | zero =>
      refine sumFinInt_congr (fun i => congrArg f ?_)
      unfold swapIdx
      cases decEq i.val 0 with
      | isTrue hi0 => rw [ite_eq_left hi0]; exact Fin.ext hi0.symm
      | isFalse hi0 => rw [ite_eq_right hi0, ite_eq_right hi0]
  | succ q =>
      change f (swapIdx ⟨q + 1, hpv⟩ ⟨0, Nat.zero_lt_succ m⟩) +
          sumFinInt (fun j : Fin m => f (swapIdx ⟨q + 1, hpv⟩ j.succ)) =
        f ⟨0, Nat.zero_lt_succ m⟩ + sumFinInt (fun j : Fin m => f j.succ)
      have h0 : swapIdx ⟨q + 1, hpv⟩ ⟨0, Nat.zero_lt_succ m⟩ = ⟨q + 1, hpv⟩ := by
        unfold swapIdx; rw [ite_eq_left rfl]
      rw [h0]
      have hTail : sumFinInt (fun j : Fin m => f (swapIdx ⟨q + 1, hpv⟩ j.succ)) =
          sumFinInt (fun j : Fin m => if j.val = q then f ⟨0, Nat.zero_lt_succ m⟩ else f j.succ) := by
        refine sumFinInt_congr (fun j => ?_)
        change f (if j.val + 1 = 0 then ⟨q + 1, hpv⟩
          else if j.val + 1 = q + 1 then ⟨0, Nat.zero_lt_succ m⟩ else j.succ) = _
        rw [ite_eq_right (fun h => Nat.noConfusion h)]
        cases decEq j.val q with
        | isTrue hEq => rw [ite_eq_left (congrArg Nat.succ hEq), ite_eq_left hEq]
        | isFalse hNe =>
            have hNe' : j.val + 1 ≠ q + 1 := fun h => hNe (Nat.succ.inj h)
            rw [ite_eq_right hNe', ite_eq_right hNe]
      rw [hTail]
      have hRep := sumFinInt_replace ⟨q, Nat.lt_of_succ_lt_succ hpv⟩
        (f ⟨0, Nat.zero_lt_succ m⟩) (fun j : Fin m => f j.succ)
      change (sumFinInt (fun j : Fin m => if j.val = q then f ⟨0, Nat.zero_lt_succ m⟩ else f j.succ)) +
          f ⟨q + 1, hpv⟩ = f ⟨0, Nat.zero_lt_succ m⟩ + sumFinInt (fun j : Fin m => f j.succ) at hRep
      change f ⟨q + 1, hpv⟩ + sumFinInt (fun j : Fin m =>
          if j.val = q then f ⟨0, Nat.zero_lt_succ m⟩ else f j.succ) =
        f ⟨0, Nat.zero_lt_succ m⟩ + sumFinInt (fun j : Fin m => f j.succ)
      omega0

/-! ### Constructive fraction-free integer kernel lemma (`r < m`) -/

/-- Find a nonzero entry below index `k` in an integer vector `v : Fin m → Int`. -/
@[expose] def findNonzeroVecAux {m : Nat} (v : Fin m → Int) :
    (k : Nat) → k ≤ m → Option (Fin m)
  | 0, _ => none
  | k + 1, hk =>
      match findNonzeroVecAux v k (Nat.le_of_succ_le hk) with
      | some p => some p
      | none => if v ⟨k, hk⟩ = 0 then none else some ⟨k, hk⟩

/-- Any index returned by `findNonzeroVecAux` has a nonzero entry. -/
theorem findNonzeroVecAux_some {m : Nat} (v : Fin m → Int) :
    ∀ (k : Nat) (hk : k ≤ m) (p : Fin m),
      findNonzeroVecAux v k hk = some p → v p ≠ 0
  | 0, _, _, h => by cases h
  | k + 1, hk, p, h => by
      change (match findNonzeroVecAux v k (Nat.le_of_succ_le hk) with
        | some q => some q
        | none => if v ⟨k, hk⟩ = 0 then none else some ⟨k, hk⟩) = some p at h
      cases hRec : findNonzeroVecAux v k (Nat.le_of_succ_le hk) with
      | some q =>
          rw [hRec] at h; cases h
          exact findNonzeroVecAux_some v k (Nat.le_of_succ_le hk) p hRec
      | none =>
          rw [hRec] at h
          cases decEq (v ⟨k, hk⟩) 0 with
          | isTrue hz => rw [ite_eq_left hz] at h; cases h
          | isFalse hne => rw [ite_eq_right hne] at h; cases h; exact hne

/-- If `findNonzeroVecAux` returns `none`, all scanned entries vanish. -/
theorem findNonzeroVecAux_none {m : Nat} (v : Fin m → Int) :
    ∀ (k : Nat) (hk : k ≤ m),
      findNonzeroVecAux v k hk = none → ∀ i : Fin m, i.val < k → v i = 0
  | 0, _, _, i, hi => False.elim (Nat.not_lt_zero i.val hi)
  | k + 1, hk, h, i, hi => by
      change (match findNonzeroVecAux v k (Nat.le_of_succ_le hk) with
        | some q => some q
        | none => if v ⟨k, hk⟩ = 0 then none else some ⟨k, hk⟩) = none at h
      cases hRec : findNonzeroVecAux v k (Nat.le_of_succ_le hk) with
      | some _ => rw [hRec] at h; cases h
      | none =>
          rw [hRec] at h
          cases Nat.decLt i.val k with
          | isTrue hik => exact findNonzeroVecAux_none v k (Nat.le_of_succ_le hk) hRec i hik
          | isFalse hge =>
              have hEq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega0)
              rw [hEq]
              cases decEq (v ⟨k, hk⟩) 0 with
              | isTrue hz => exact hz
              | isFalse hne => rw [ite_eq_right hne] at h; cases h

/-- **Constructive fraction-free underdetermined kernel theorem**: any `r × m` integer
linear system with `r < m` admits an explicit nonzero integer kernel vector `x : Fin m → Int`. -/
theorem exists_nontrivial_kernel_of_lt :
    ∀ {r m : Nat} (M : Fin r → Fin m → Int), r < m →
      ∃ x : Fin m → Int, (∃ j : Fin m, x j ≠ 0) ∧
        ∀ i : Fin r, sumFinInt (fun j : Fin m => M i j * x j) = 0
  | 0, m, _, hLt => by
      refine ⟨fun j => if j.val = 0 then 1 else 0,
        ⟨⟨0, hLt⟩, by dsimp only; rw [ite_eq_left rfl]; decide⟩,
        fun i => Fin.elim0 i⟩
  | r + 1, 0, _, hLt => False.elim (Nat.not_lt_zero _ hLt)
  | r + 1, m + 1, M, hLt => by
      have hRm : r < m := Nat.lt_of_succ_lt_succ hLt
      cases hFind : findNonzeroVecAux (M ⟨0, Nat.zero_lt_succ r⟩) (m + 1) (Nat.le_refl _) with
      | none =>
          have hRow0 : ∀ j : Fin (m + 1), M ⟨0, Nat.zero_lt_succ r⟩ j = 0 := fun j =>
            findNonzeroVecAux_none (M ⟨0, Nat.zero_lt_succ r⟩) (m + 1) (Nat.le_refl _) hFind j j.isLt
          have hRm1 : r < m + 1 := Nat.lt_trans hRm (Nat.lt_succ_self m)
          rcases exists_nontrivial_kernel_of_lt (fun i j => M i.succ j) hRm1 with ⟨x, hNz, hKer⟩
          refine ⟨x, hNz, fun i => ?_⟩
          rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero =>
              exact (sumFinInt_congr (fun j => by
                rw [hRow0 j, Arithmetic.zero_mul])).trans sumFinInt_zero
          | succ i' => exact hKer ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
      | some p =>
          have hpNe : M ⟨0, Nat.zero_lt_succ r⟩ p ≠ 0 :=
            findNonzeroVecAux_some (M ⟨0, Nat.zero_lt_succ r⟩) (m + 1) (Nat.le_refl _) p hFind
          let N : Fin (r + 1) → Fin (m + 1) → Int := fun i j => M i (swapIdx p j)
          have hN00 : N ⟨0, Nat.zero_lt_succ r⟩ ⟨0, Nat.zero_lt_succ m⟩ ≠ 0 := by
            change M ⟨0, Nat.zero_lt_succ r⟩ (swapIdx p ⟨0, Nat.zero_lt_succ m⟩) ≠ 0
            have hSw : swapIdx p ⟨0, Nat.zero_lt_succ m⟩ = p := by unfold swapIdx; rw [ite_eq_left rfl]
            rw [hSw]; exact hpNe
          let c0 := N ⟨0, Nat.zero_lt_succ r⟩ ⟨0, Nat.zero_lt_succ m⟩
          let N' : Fin r → Fin m → Int := fun i j =>
            c0 * N i.succ j.succ - N i.succ ⟨0, Nat.zero_lt_succ m⟩ * N ⟨0, Nat.zero_lt_succ r⟩ j.succ
          rcases exists_nontrivial_kernel_of_lt N' hRm with ⟨y, ⟨j0, hj0⟩, hKer'⟩
          let z0 : Int := -sumFinInt (fun j : Fin m => N ⟨0, Nat.zero_lt_succ r⟩ j.succ * y j)
          let z : Fin (m + 1) → Int := finCons z0 (fun j => c0 * y j)
          let x : Fin (m + 1) → Int := fun j => z (swapIdx p j)
          have hzKer : ∀ i : Fin (r + 1), sumFinInt (fun j : Fin (m + 1) => N i j * z j) = 0 := by
            intro i
            rcases i with ⟨iv, hiv⟩
            cases iv with
            | zero =>
                change c0 * z0 + sumFinInt (fun j : Fin m =>
                  N ⟨0, Nat.zero_lt_succ r⟩ j.succ * (c0 * y j)) = 0
                have hTerm : sumFinInt (fun j : Fin m =>
                    N ⟨0, Nat.zero_lt_succ r⟩ j.succ * (c0 * y j)) =
                    c0 * sumFinInt (fun j : Fin m => N ⟨0, Nat.zero_lt_succ r⟩ j.succ * y j) := by
                  rw [← sumFinInt_mul_left]
                  refine sumFinInt_congr (fun j => ?_)
                  rw [← Arithmetic.mul_assoc, Arithmetic.mul_comm _ c0, Arithmetic.mul_assoc]
                rw [hTerm]
                change c0 * (-sumFinInt (fun j : Fin m => N ⟨0, Nat.zero_lt_succ r⟩ j.succ * y j)) +
                  c0 * sumFinInt (fun j : Fin m => N ⟨0, Nat.zero_lt_succ r⟩ j.succ * y j) = 0
                rw [Arithmetic.mul_neg, Arithmetic.neg_add_cancel]
            | succ i' =>
                let ii : Fin r := ⟨i', Nat.lt_of_succ_lt_succ hiv⟩
                change N ii.succ ⟨0, Nat.zero_lt_succ m⟩ * z0 +
                  sumFinInt (fun j : Fin m => N ii.succ j.succ * (c0 * y j)) = 0
                have hLeft : N ii.succ ⟨0, Nat.zero_lt_succ m⟩ * z0 =
                    -sumFinInt (fun j : Fin m =>
                      (N ii.succ ⟨0, Nat.zero_lt_succ m⟩ * N ⟨0, Nat.zero_lt_succ r⟩ j.succ) * y j) := by
                  change N ii.succ ⟨0, Nat.zero_lt_succ m⟩ *
                    (-sumFinInt (fun j : Fin m => N ⟨0, Nat.zero_lt_succ r⟩ j.succ * y j)) = _
                  rw [Arithmetic.mul_neg, ← sumFinInt_mul_left]
                  exact congrArg Neg.neg (sumFinInt_congr (fun j => (Arithmetic.mul_assoc _ _ _).symm))
                have hRight : sumFinInt (fun j : Fin m => N ii.succ j.succ * (c0 * y j)) =
                    sumFinInt (fun j : Fin m => (c0 * N ii.succ j.succ) * y j) :=
                  sumFinInt_congr (fun j => by
                    rw [← Arithmetic.mul_assoc, Arithmetic.mul_comm _ c0])
                rw [hLeft, hRight, Arithmetic.add_comm]
                change sumFinInt (fun j : Fin m => (c0 * N ii.succ j.succ) * y j) -
                  sumFinInt (fun j : Fin m =>
                    (N ii.succ ⟨0, Nat.zero_lt_succ m⟩ * N ⟨0, Nat.zero_lt_succ r⟩ j.succ) * y j) = 0
                rw [← sumFinInt_sub]
                have hEq : sumFinInt (fun j : Fin m =>
                    (c0 * N ii.succ j.succ) * y j -
                    (N ii.succ ⟨0, Nat.zero_lt_succ m⟩ * N ⟨0, Nat.zero_lt_succ r⟩ j.succ) * y j) =
                    sumFinInt (fun j : Fin m => N' ii j * y j) :=
                  sumFinInt_congr (fun j => (Arithmetic.sub_mul _ _ _).symm)
                rw [hEq]
                exact hKer' ii
          refine ⟨x, ⟨swapIdx p j0.succ, ?_⟩, fun i => ?_⟩
          · change z (swapIdx p (swapIdx p j0.succ)) ≠ 0
            rw [swapIdx_invol]
            exact Arithmetic.mul_ne_zero hN00 hj0
          · have hSwap := sumFinInt_swapIdx p (fun j => M i j * x j)
            rw [← hSwap]
            have hCongr : sumFinInt (fun j => M i (swapIdx p j) * x (swapIdx p j)) =
                sumFinInt (fun j => N i j * z j) :=
              sumFinInt_congr (fun j => by
                change M i (swapIdx p j) * z (swapIdx p (swapIdx p j)) = M i (swapIdx p j) * z j
                rw [swapIdx_invol])
            rw [hCongr]
            exact hzKer i


end

end Purelib.LinearAlgebra.Matrix.Integral.Kernel
