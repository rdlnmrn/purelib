module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.RingDet
public import Purelib.Algebra.Ring.Basic
public import Purelib.Data.Vector.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Truncated polynomials and universal monic splitting rings

Constructs:
1. The finite truncated polynomial ring `TruncPoly R D` (`R[Y]/(Y^{D+1})`) over
   any `[CommRing R]`, with exact degree bounds, evaluation below the truncation
   degree, and unit leading-coefficient persistence under finite products.
2. The monic quotient ring `MonicQuot R n c` (`R[T]/(T^{n+1} + ∑ c_i T^i)`) via
   the companion matrix, iterated universal splitting rings `SplitWitness R n c`,
   and the Bézout unit lemma certifying invertible root differences.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_succ sumFin_congr sumFin_add sumFin_mul_left sumFin_mul_right sumFin_ite_eq)
open Purelib.Data.Fin (skipIndex)
open Purelib.Data.List.OfFn.Basic (ofFn_succ)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)

/-! ## Section 1: Truncated polynomial ring `TruncPoly R D` -/

set_option genInjectivity false in
/-- Truncated polynomial `∑_{i ≤ D} vec i * Y^i` in `R[Y]/(Y^{D+1})`. -/
structure TruncPoly (R : Type*) (D : Nat) where
  /-- Coefficient vector of length `D + 1`. -/
  vec : Purelib.Data.Vector R (D + 1)

/-- Coefficient `i` of a truncated polynomial. -/
@[expose] def TruncPoly.coeff {R : Type*} {D : Nat} (p : TruncPoly R D) (i : Fin (D + 1)) : R :=
  p.vec i

theorem TruncPoly.ext {R : Type*} {D : Nat} {a b : TruncPoly R D}
    (h : ∀ i : Fin (D + 1), a.coeff i = b.coeff i) : a = b := by
  cases a; cases b
  exact congrArg TruncPoly.mk (vector_ext h)

/-- Construct a truncated polynomial from its coefficient function. -/
@[expose] def TruncPoly.ofFn {R : Type*} {D : Nat} (f : Fin (D + 1) → R) : TruncPoly R D :=
  ⟨vectorOfFn f⟩

@[simp] theorem TruncPoly.coeff_ofFn {R : Type*} {D : Nat} (f : Fin (D + 1) → R) (i : Fin (D + 1)) :
    (TruncPoly.ofFn f).coeff i = f i :=
  vectorOfFn_apply f i

/-- Zero truncated polynomial. -/
@[expose] def TruncPoly.zero {R : Type*} [Zero R] {D : Nat} : TruncPoly R D :=
  TruncPoly.ofFn fun _ => 0

/-- Constant truncated polynomial `c`. -/
@[expose] def TruncPoly.const {R : Type*} [Zero R] {D : Nat} (c : R) : TruncPoly R D :=
  TruncPoly.ofFn fun i => if i.val = 0 then c else 0

/-- Indeterminate `Y` in `R[Y]/(Y^{D+1})` (zero if `D = 0`). -/
@[expose] def TruncPoly.varY {R : Type*} [Zero R] [One R] {D : Nat} : TruncPoly R D :=
  TruncPoly.ofFn fun i => if i.val = 1 then 1 else 0

/-- Pointwise addition of truncated polynomials. -/
@[expose] def TruncPoly.add {R : Type*} [Add R] {D : Nat} (a b : TruncPoly R D) : TruncPoly R D :=
  TruncPoly.ofFn fun i => a.coeff i + b.coeff i

/-- Pointwise negation of truncated polynomials. -/
@[expose] def TruncPoly.neg {R : Type*} [Neg R] {D : Nat} (a : TruncPoly R D) : TruncPoly R D :=
  TruncPoly.ofFn fun i => -a.coeff i

/-- Cauchy product in `R[Y]/(Y^{D+1})`. -/
@[expose] def TruncPoly.mul {R : Type*} [CommRing R] {D : Nat} (a b : TruncPoly R D) : TruncPoly R D :=
  TruncPoly.ofFn fun k =>
    sumFin fun i : Fin (k.val + 1) =>
      a.coeff ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ *
        b.coeff ⟨k.val - i.val, by omega0⟩

private theorem sumFin_rev {R : Type*} [CommRing R] :
    {m : Nat} → (f : Fin m → R) →
      sumFin (fun i : Fin m => f ⟨m - 1 - i.val, by omega0⟩) = sumFin f
  | 0, _ => rfl
  | m + 1, f => by
      have hSplitLast : ∀ {t : Nat} (g : Fin (t + 1) → R),
          sumFin g = sumFin (fun i : Fin t => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + g ⟨t, Nat.lt_succ_self t⟩ := by
        intro t
        induction t with
        | zero => intro g; rw [sumFin_succ]; change g 0 + 0 = 0 + g 0; ring1
        | succ t iht =>
            intro g
            rw [sumFin_succ, iht (fun i => g i.succ),
              sumFin_succ (fun i : Fin (t + 1) => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
            change g 0 + (sumFin (fun i : Fin t =>
                g ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
                g ⟨t + 1, Nat.lt_succ_self (t + 1)⟩) =
              (g 0 + sumFin (fun i : Fin t =>
                g ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩)) +
                g ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
            ring1
      rw [sumFin_succ, hSplitLast f]
      have hLast : (⟨m + 1 - 1 - (0 : Fin (m + 1)).val, by omega0⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (by change m + 1 - 1 - 0 = m; omega0)
      rw [hLast]
      have hTail : sumFin (fun i : Fin m => f ⟨m + 1 - 1 - i.succ.val, by omega0⟩) =
          sumFin (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) := by
        have hEq : sumFin (fun i : Fin m => f ⟨m + 1 - 1 - i.succ.val, by omega0⟩) =
            sumFin (fun i : Fin m =>
              (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨m - 1 - i.val, by omega0⟩) := by
          apply sumFin_congr; intro i
          congr 1; apply Fin.ext; change m + 1 - 1 - (i.val + 1) = m - 1 - i.val; omega0
        rw [hEq]
        exact sumFin_rev (fun j : Fin m => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      rw [hTail, add_comm]

private theorem sumFin_tri_swap {R : Type*} [CommRing R] :
    (k : Nat) → (F : (a b c : Nat) → a + b + c = k → R) →
      sumFin (fun p : Fin (k + 1) =>
        sumFin fun i : Fin (p.val + 1) => F i.val (p.val - i.val) (k - p.val) (by omega0)) =
      sumFin (fun i : Fin (k + 1) =>
        sumFin fun j : Fin (k - i.val + 1) => F i.val j.val (k - i.val - j.val) (by omega0)) := by
  intro k
  induction k with
  | zero =>
      intro F
      rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
      change (F 0 0 0 _ + 0) + 0 = (F 0 0 0 _ + 0) + 0; rfl
  | succ k ih =>
      intro F
      -- Split off `p = k + 1` on LHS and `j = k + 1 - i` on RHS, or split off `i = 0` on both sides!
      have hSplitLHS : ∀ (p : Fin (k + 2)),
          sumFin (fun i : Fin (p.val + 1) => F i.val (p.val - i.val) (k + 1 - p.val) (by omega0)) =
            F 0 p.val (k + 1 - p.val) (by omega0) +
            if hp : p.val = 0 then 0
            else sumFin fun i : Fin p.val => F (i.val + 1) (p.val - 1 - i.val) (k + 1 - p.val) (by omega0) := by
        intro p
        rcases p with ⟨pv, hpv⟩
        cases pv with
        | zero =>
            rw [sumFin_succ, dite_eq_left rfl]; rfl
        | succ pv' =>
            rw [sumFin_succ, dite_eq_right (Nat.succ_ne_zero pv')]
            congr 1; apply sumFin_congr; intro i
            have hS : pv' + 1 - (i.val + 1) = pv' - i.val := by omega0
            have hC : ∀ (b1 b2 : Nat) (h1 : i.val + 1 + b1 + (k + 1 - (pv' + 1)) = k + 1)
                (h2 : i.val + 1 + b2 + (k + 1 - (pv' + 1)) = k + 1),
                b1 = b2 → F (i.val + 1) b1 _ h1 = F (i.val + 1) b2 _ h2 := by
              intro b1 b2 _ _ h; subst h; rfl
            exact hC _ _ _ _ hS
      rw [sumFin_succ (fun i : Fin (k + 2) =>
        sumFin fun j : Fin (k + 1 - i.val + 1) => F i.val j.val (k + 1 - i.val - j.val) (by omega0))]
      have hL : sumFin (fun p : Fin (k + 2) =>
            sumFin fun i : Fin (p.val + 1) => F i.val (p.val - i.val) (k + 1 - p.val) (by omega0)) =
          sumFin (fun p : Fin (k + 2) => F 0 p.val (k + 1 - p.val) (by omega0)) +
          sumFin (fun p : Fin (k + 1) =>
            sumFin fun i : Fin (p.val + 1) => F (i.val + 1) (p.val - i.val) (k - p.val) (by omega0)) := by
        calc sumFin (fun p : Fin (k + 2) =>
              sumFin fun i : Fin (p.val + 1) => F i.val (p.val - i.val) (k + 1 - p.val) (by omega0))
            = sumFin (fun p : Fin (k + 2) =>
                F 0 p.val (k + 1 - p.val) (by omega0) +
                if hp : p.val = 0 then 0
                else sumFin fun i : Fin p.val => F (i.val + 1) (p.val - 1 - i.val) (k + 1 - p.val) (by omega0)) := by
              apply sumFin_congr; exact hSplitLHS
          _ = sumFin (fun p : Fin (k + 2) => F 0 p.val (k + 1 - p.val) (by omega0)) +
              sumFin (fun p : Fin (k + 2) =>
                if hp : p.val = 0 then 0
                else sumFin fun i : Fin p.val => F (i.val + 1) (p.val - 1 - i.val) (k + 1 - p.val) (by omega0)) :=
              sumFin_add _ _
          _ = _ := by
              congr 1
              rw [sumFin_succ]
              have h0Eq : (0 : Fin (k + 2)).val = 0 := rfl
              rw [dite_eq_left h0Eq, zero_add]
              apply sumFin_congr; intro p
              have hpNe : p.succ.val ≠ 0 := Nat.succ_ne_zero p.val
              rw [dite_eq_right hpNe]
              apply sumFin_congr; intro i
              have h1 : k + 1 - (p.val + 1) = k - p.val := by omega0
              have h2 : p.val + 1 - 1 - i.val = p.val - i.val := by omega0
              have hC : ∀ (b1 b2 c1 c2 : Nat) (h1 : i.val + 1 + b1 + c1 = k + 1)
                  (h2 : i.val + 1 + b2 + c2 = k + 1),
                  b1 = b2 → c1 = c2 → F (i.val + 1) b1 c1 h1 = F (i.val + 1) b2 c2 h2 := by
                intro b1 b2 c1 c2 _ _ hb hc; subst hb; subst hc; rfl
              exact hC _ _ _ _ _ _ h2 h1
      rw [hL]
      have hHead : sumFin (fun p : Fin (k + 2) => F 0 p.val (k + 1 - p.val) (by omega0)) =
          sumFin (fun j : Fin (k + 1 - (0 : Fin (k + 2)).val + 1) =>
            F (0 : Fin (k + 2)).val j.val (k + 1 - (0 : Fin (k + 2)).val - j.val) (by omega0)) := by
        apply sumFin_congr; intro j
        have hC : ∀ (c1 c2 : Nat) (h1 : 0 + j.val + c1 = k + 1) (h2 : 0 + j.val + c2 = k + 1),
            c1 = c2 → F 0 j.val c1 h1 = F 0 j.val c2 h2 := by
          intro c1 c2 _ _ hc; subst hc; rfl
        exact hC _ _ _ _ (by change k + 1 - j.val = k + 1 - 0 - j.val; omega0)
      have hTail : sumFin (fun p : Fin (k + 1) =>
            sumFin fun i : Fin (p.val + 1) => F (i.val + 1) (p.val - i.val) (k - p.val) (by omega0)) =
          sumFin (fun i : Fin (k + 1) =>
            sumFin fun j : Fin (k + 1 - i.succ.val + 1) =>
              F i.succ.val j.val (k + 1 - i.succ.val - j.val) (by omega0)) := by
        have hIH := ih (fun a b c h => F (a + 1) b c (by omega0))
        rw [hIH]
        apply sumFin_congr; intro i
        have hE : k - i.val = k + 1 - i.succ.val := by change k - i.val = k + 1 - (i.val + 1); omega0
        have hEqSum : ∀ (m1 m2 : Nat) (hm : m1 = m2) (g1 : Fin (m1 + 1) → R) (g2 : Fin (m2 + 1) → R),
            (∀ j : Fin (m1 + 1), g1 j = g2 ⟨j.val, hm ▸ j.isLt⟩) → sumFin g1 = sumFin g2 := by
          intro m1 m2 hm; subst hm; intro g1 g2 hg; exact sumFin_congr hg
        apply hEqSum _ _ hE
        intro j
        have hC : ∀ (c1 c2 : Nat) (h1 : i.val + 1 + j.val + c1 = k + 1) (h2 : i.val + 1 + j.val + c2 = k + 1),
            c1 = c2 → F (i.val + 1) j.val c1 h1 = F (i.val + 1) j.val c2 h2 := by
          intro c1 c2 _ _ hc; subst hc; rfl
        exact hC _ _ _ _ (by change k - i.val - j.val = k + 1 - (i.val + 1) - j.val; omega0)
      rw [hHead, hTail]

/-- `CommRing` instance on `TruncPoly R D` (`R[Y]/(Y^{D+1})`). -/
instance instCommRingTruncPoly {R : Type*} [CommRing R] {D : Nat} : CommRing (TruncPoly R D) :=
  @Purelib.Algebra.Ring.commRingOfAxioms (TruncPoly R D)
    ⟨TruncPoly.add⟩ ⟨TruncPoly.mul⟩ ⟨TruncPoly.neg⟩ ⟨TruncPoly.zero⟩ ⟨TruncPoly.const 1⟩
    (fun a b c => TruncPoly.ext fun i => by
      change ((TruncPoly.add (TruncPoly.add a b) c).coeff i) = (TruncPoly.add a (TruncPoly.add b c)).coeff i
      unfold TruncPoly.add
      rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn]; ring1)
    (fun a => TruncPoly.ext fun i => by
      change (TruncPoly.add TruncPoly.zero a).coeff i = a.coeff i
      unfold TruncPoly.add TruncPoly.zero
      rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn]; ring1)
    (fun a => TruncPoly.ext fun i => by
      change (TruncPoly.add (TruncPoly.neg a) a).coeff i = TruncPoly.zero.coeff i
      unfold TruncPoly.add TruncPoly.neg TruncPoly.zero
      rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn]; ring1)
    (fun a b c => TruncPoly.ext fun k => by
      change (TruncPoly.mul (TruncPoly.mul a b) c).coeff k = (TruncPoly.mul a (TruncPoly.mul b c)).coeff k
      unfold TruncPoly.mul
      rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn]
      have hL0 : sumFin (fun p : Fin (k.val + 1) =>
            (TruncPoly.ofFn fun t : Fin (D + 1) => sumFin fun i : Fin (t.val + 1) =>
              a.coeff ⟨i.val, Nat.lt_of_lt_of_le i.isLt t.isLt⟩ * b.coeff ⟨t.val - i.val, by omega0⟩).coeff
                ⟨p.val, Nat.lt_of_lt_of_le p.isLt k.isLt⟩ * c.coeff ⟨k.val - p.val, by omega0⟩) =
          sumFin (fun p : Fin (k.val + 1) =>
            sumFin (fun i : Fin (p.val + 1) =>
              a.coeff ⟨i.val, by omega0⟩ * b.coeff ⟨p.val - i.val, by omega0⟩) *
                c.coeff ⟨k.val - p.val, by omega0⟩) := by
        apply sumFin_congr; intro p; rw [TruncPoly.coeff_ofFn]
      have hR0 : sumFin (fun i : Fin (k.val + 1) =>
            a.coeff ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ *
            (TruncPoly.ofFn fun t : Fin (D + 1) => sumFin fun j : Fin (t.val + 1) =>
              b.coeff ⟨j.val, Nat.lt_of_lt_of_le j.isLt t.isLt⟩ * c.coeff ⟨t.val - j.val, by omega0⟩).coeff
                ⟨k.val - i.val, by omega0⟩) =
          sumFin (fun i : Fin (k.val + 1) =>
            a.coeff ⟨i.val, by omega0⟩ * sumFin (fun j : Fin (k.val - i.val + 1) =>
              b.coeff ⟨j.val, by omega0⟩ * c.coeff ⟨k.val - i.val - j.val, by omega0⟩)) := by
        apply sumFin_congr; intro i; rw [TruncPoly.coeff_ofFn]
      rw [hL0, hR0]
      have hL : sumFin (fun p : Fin (k.val + 1) =>
            sumFin (fun i : Fin (p.val + 1) =>
              a.coeff ⟨i.val, by omega0⟩ * b.coeff ⟨p.val - i.val, by omega0⟩) * c.coeff ⟨k.val - p.val, by omega0⟩) =
          sumFin (fun p : Fin (k.val + 1) =>
            sumFin fun i : Fin (p.val + 1) =>
              a.coeff ⟨i.val, by omega0⟩ * b.coeff ⟨p.val - i.val, by omega0⟩ *
                c.coeff ⟨k.val - p.val, by omega0⟩) := by
        apply sumFin_congr; intro p; exact (sumFin_mul_right _ _).symm
      have hR : sumFin (fun i : Fin (k.val + 1) =>
            a.coeff ⟨i.val, by omega0⟩ * sumFin (fun j : Fin (k.val - i.val + 1) =>
              b.coeff ⟨j.val, by omega0⟩ * c.coeff ⟨k.val - i.val - j.val, by omega0⟩)) =
          sumFin (fun i : Fin (k.val + 1) =>
            sumFin fun j : Fin (k.val - i.val + 1) =>
              a.coeff ⟨i.val, by omega0⟩ *
                (b.coeff ⟨j.val, by omega0⟩ * c.coeff ⟨k.val - i.val - j.val, by omega0⟩)) := by
        apply sumFin_congr; intro i; exact (sumFin_mul_left _ _).symm
      rw [hL, hR]
      have hSwap := sumFin_tri_swap k.val (fun u v w h =>
        a.coeff ⟨u, by omega0⟩ * b.coeff ⟨v, by omega0⟩ * c.coeff ⟨w, by omega0⟩)
      rw [hSwap]
      apply sumFin_congr; intro i; apply sumFin_congr; intro j; ring1)
    (fun a b => TruncPoly.ext fun k => by
      change (TruncPoly.mul a b).coeff k = (TruncPoly.mul b a).coeff k
      unfold TruncPoly.mul
      rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn]
      rw [← sumFin_rev (fun i : Fin (k.val + 1) =>
        b.coeff ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ * a.coeff ⟨k.val - i.val, by omega0⟩)]
      apply sumFin_congr; intro i
      have h1 : k.val + 1 - 1 - i.val = k.val - i.val := by omega0
      have h2 : k.val - (k.val + 1 - 1 - i.val) = i.val := by omega0
      have hA : (⟨k.val - (k.val + 1 - 1 - i.val), by omega0⟩ : Fin (D + 1)) =
          ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ := Fin.ext h2
      have hB : (⟨k.val + 1 - 1 - i.val, by omega0⟩ : Fin (D + 1)) = ⟨k.val - i.val, by omega0⟩ := Fin.ext h1
      change a.coeff _ * b.coeff _ =
        b.coeff ⟨k.val + 1 - 1 - i.val, by omega0⟩ * a.coeff ⟨k.val - (k.val + 1 - 1 - i.val), by omega0⟩
      rw [hA, hB, mul_comm])
    (fun a => TruncPoly.ext fun k => by
      change (TruncPoly.mul (TruncPoly.const 1) a).coeff k = a.coeff k
      unfold TruncPoly.mul TruncPoly.const
      rw [TruncPoly.coeff_ofFn]
      have hS0 : sumFin (fun i : Fin (k.val + 1) =>
            (TruncPoly.ofFn fun j : Fin (D + 1) => if j.val = 0 then (1 : R) else 0).coeff
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ * a.coeff ⟨k.val - i.val, by omega0⟩) =
          sumFin (fun i : Fin (k.val + 1) =>
            (if i.val = 0 then (1 : R) else 0) * a.coeff ⟨k.val - i.val, by omega0⟩) := by
        apply sumFin_congr; intro i; rw [TruncPoly.coeff_ofFn]
      rw [hS0, sumFin_succ]
      have h0Eq : (0 : Fin (k.val + 1)).val = 0 := rfl
      rw [ite_eq_left h0Eq, one_mul]
      have hRest : sumFin (fun i : Fin k.val =>
          (if i.succ.val = 0 then (1 : R) else 0) * a.coeff ⟨k.val - i.succ.val, by omega0⟩) = 0 := by
        apply sumFin_zero'; intro i
        have hS : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
        rw [ite_eq_right hS, zero_mul]
      rw [hRest, add_zero]
      congr 1)
    (fun a b c => TruncPoly.ext fun k => by
      change (TruncPoly.mul a (TruncPoly.add b c)).coeff k =
        (TruncPoly.add (TruncPoly.mul a b) (TruncPoly.mul a c)).coeff k
      unfold TruncPoly.mul TruncPoly.add
      rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn, ← sumFin_add]
      apply sumFin_congr; intro i; rw [TruncPoly.coeff_ofFn]; ring1)
    (fun a b => TruncPoly.add a (TruncPoly.neg b))
    (fun _ _ => rfl)

@[simp] theorem TruncPoly.coeff_zero {R : Type*} [CommRing R] {D : Nat} (i : Fin (D + 1)) :
    (0 : TruncPoly R D).coeff i = 0 := by
  change (vectorOfFn fun _ : Fin (D + 1) => (0 : R)) i = 0; exact vectorOfFn_apply _ i

@[simp] theorem TruncPoly.coeff_const {R : Type*} [Zero R] {D : Nat} (c : R) (i : Fin (D + 1)) :
    (TruncPoly.const (D := D) c).coeff i = if i.val = 0 then c else 0 := by
  change (vectorOfFn fun j : Fin (D + 1) => if j.val = 0 then c else 0) i = _; exact vectorOfFn_apply _ i

@[simp] theorem TruncPoly.coeff_one {R : Type*} [CommRing R] {D : Nat} (i : Fin (D + 1)) :
    (1 : TruncPoly R D).coeff i = if i.val = 0 then 1 else 0 := by
  change (vectorOfFn fun j : Fin (D + 1) => if j.val = 0 then (1 : R) else 0) i = _; exact vectorOfFn_apply _ i

@[simp] theorem TruncPoly.coeff_varY {R : Type*} [Zero R] [One R] {D : Nat} (i : Fin (D + 1)) :
    (TruncPoly.varY (D := D) : TruncPoly R D).coeff i = if i.val = 1 then 1 else 0 := by
  change (vectorOfFn fun j : Fin (D + 1) => if j.val = 1 then (1 : R) else 0) i = _; exact vectorOfFn_apply _ i

@[simp] theorem TruncPoly.coeff_add {R : Type*} [CommRing R] {D : Nat}
    (a b : TruncPoly R D) (i : Fin (D + 1)) :
    (a + b).coeff i = a.coeff i + b.coeff i := by
  change (vectorOfFn fun j : Fin (D + 1) => a.coeff j + b.coeff j) i = _; exact vectorOfFn_apply _ i

@[simp] theorem TruncPoly.coeff_neg {R : Type*} [CommRing R] {D : Nat}
    (a : TruncPoly R D) (i : Fin (D + 1)) :
    (-a).coeff i = -a.coeff i := by
  change (vectorOfFn fun j : Fin (D + 1) => -a.coeff j) i = _; exact vectorOfFn_apply _ i

@[simp] theorem TruncPoly.coeff_mul {R : Type*} [CommRing R] {D : Nat}
    (a b : TruncPoly R D) (k : Fin (D + 1)) :
    (a * b).coeff k = sumFin fun i : Fin (k.val + 1) =>
      a.coeff ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ * b.coeff ⟨k.val - i.val, by omega0⟩ := by
  change (vectorOfFn fun t : Fin (D + 1) => sumFin fun i : Fin (t.val + 1) =>
      a.coeff ⟨i.val, Nat.lt_of_lt_of_le i.isLt t.isLt⟩ * b.coeff ⟨t.val - i.val, by omega0⟩) k = _
  exact vectorOfFn_apply _ k

/-- Coefficientwise map of `TruncPoly R D` along any function `φ : R → S`. -/
@[expose] def TruncPoly.map {R S : Type*} {D : Nat} (φ : R → S) (p : TruncPoly R D) : TruncPoly S D :=
  TruncPoly.ofFn fun i => φ (p.coeff i)

@[simp] theorem TruncPoly.coeff_map {R S : Type*} {D : Nat} (φ : R → S) (p : TruncPoly R D) (i : Fin (D + 1)) :
    (TruncPoly.map φ p).coeff i = φ (p.coeff i) := by
  change (vectorOfFn fun j : Fin (D + 1) => φ (p.coeff j)) i = _; exact vectorOfFn_apply _ i

theorem TruncPoly.map_zero {R S : Type*} [Zero R] [Zero S] {D : Nat} (φ : R → S) (h0 : φ 0 = 0) :
    TruncPoly.map φ (TruncPoly.zero : TruncPoly R D) = TruncPoly.zero :=
  TruncPoly.ext fun i => by
    rw [TruncPoly.coeff_map]; unfold TruncPoly.zero
    rw [TruncPoly.coeff_ofFn, TruncPoly.coeff_ofFn, h0]

theorem TruncPoly.map_one {R S : Type*} [CommRing R] [CommRing S] {D : Nat} (φ : R → S)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    TruncPoly.map φ (1 : TruncPoly R D) = 1 :=
  TruncPoly.ext fun i => by
    rw [TruncPoly.coeff_map, TruncPoly.coeff_one, TruncPoly.coeff_one]
    by_cases h : i.val = 0
    · rw [ite_eq_left h, ite_eq_left h, h1]
    · rw [ite_eq_right h, ite_eq_right h, h0]

theorem TruncPoly.map_add {R S : Type*} [CommRing R] [CommRing S] {D : Nat} (φ : R → S)
    (hAdd : ∀ a b, φ (a + b) = φ a + φ b) (a b : TruncPoly R D) :
    TruncPoly.map φ (a + b) = TruncPoly.map φ a + TruncPoly.map φ b :=
  TruncPoly.ext fun i => by
    rw [TruncPoly.coeff_map, TruncPoly.coeff_add, TruncPoly.coeff_add, TruncPoly.coeff_map, TruncPoly.coeff_map]
    exact hAdd (a.coeff i) (b.coeff i)

theorem TruncPoly.map_neg {R S : Type*} [CommRing R] [CommRing S] {D : Nat} (φ : R → S)
    (hNeg : ∀ a, φ (-a) = -φ a) (a : TruncPoly R D) :
    TruncPoly.map φ (-a) = -TruncPoly.map φ a :=
  TruncPoly.ext fun i => by
    rw [TruncPoly.coeff_map, TruncPoly.coeff_neg, TruncPoly.coeff_neg, TruncPoly.coeff_map]
    exact hNeg (a.coeff i)

theorem TruncPoly.map_mul {R S : Type*} [CommRing R] [CommRing S] {D : Nat} (φ : R → S)
    (h0 : φ 0 = 0) (hAdd : ∀ a b, φ (a + b) = φ a + φ b) (hMul : ∀ a b, φ (a * b) = φ a * φ b)
    (a b : TruncPoly R D) :
    TruncPoly.map φ (a * b) = TruncPoly.map φ a * TruncPoly.map φ b := by
  have hSum : ∀ {m : Nat} (f : Fin m → R), φ (sumFin f) = sumFin (fun i => φ (f i)) := by
    intro m f
    induction m with
    | zero => exact h0
    | succ m ih => rw [sumFin_succ, sumFin_succ, hAdd, ih]
  apply TruncPoly.ext; intro k
  rw [TruncPoly.coeff_map, TruncPoly.coeff_mul, TruncPoly.coeff_mul, hSum]
  apply sumFin_congr; intro i
  rw [TruncPoly.coeff_map, TruncPoly.coeff_map]
  exact hMul _ _

/-- Degree bound `deg p ≤ bound` inside `TruncPoly R D`. -/
@[expose] def TruncPoly.HasDegLe {R : Type*} [Zero R] {D : Nat} (p : TruncPoly R D) (bound : Nat) : Prop :=
  ∀ i : Fin (D + 1), bound < i.val → p.coeff i = 0

/-- Evaluate a truncated polynomial `p : TruncPoly R D` at `x : R`. -/
@[expose] def TruncPoly.eval {R : Type*} [CommRing R] {D : Nat} (p : TruncPoly R D) (x : R) : R :=
  sumFin fun i : Fin (D + 1) => p.coeff i * x ^ i.val

theorem TruncPoly.eval_const {R : Type*} [CommRing R] {D : Nat} (c x : R) :
    (TruncPoly.const (D := D) c).eval x = c := by
  unfold TruncPoly.eval
  rw [sumFin_succ]
  have h0 : (TruncPoly.const (D := D) c).coeff 0 * x ^ (0 : Fin (D + 1)).val = c := by
    rw [TruncPoly.coeff_const]
    have h0Eq : (0 : Fin (D + 1)).val = 0 := rfl
    rw [ite_eq_left h0Eq]; change c * x ^ 0 = c; rw [pow_zero, mul_one]
  have hTail : sumFin (fun i : Fin D => (TruncPoly.const (D := D) c).coeff i.succ * x ^ i.succ.val) = 0 := by
    apply sumFin_zero'; intro i
    rw [TruncPoly.coeff_const]
    have hS : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
    rw [ite_eq_right hS, zero_mul]
  rw [h0, hTail, add_zero]

theorem TruncPoly.eval_one {R : Type*} [CommRing R] {D : Nat} (x : R) :
    (1 : TruncPoly R D).eval x = 1 :=
  TruncPoly.eval_const 1 x

theorem TruncPoly.eval_varY {R : Type*} [CommRing R] {D : Nat} (hD : 1 ≤ D) (x : R) :
    (TruncPoly.varY (D := D) : TruncPoly R D).eval x = x := by
  unfold TruncPoly.eval
  calc sumFin (fun i : Fin (D + 1) => (TruncPoly.varY (D := D) : TruncPoly R D).coeff i * x ^ i.val)
      = sumFin (fun i : Fin (D + 1) => if i = ⟨1, by omega0⟩ then x else 0) := by
        apply sumFin_congr; intro i
        rw [TruncPoly.coeff_varY]
        by_cases h : i = ⟨1, by omega0⟩
        · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; change (1 : R) * x ^ 1 = x; rw [pow_one, one_mul]
        · have hNe : i.val ≠ 1 := fun hv => h (Fin.ext hv)
          rw [ite_eq_right hNe, ite_eq_right h, zero_mul]
    _ = x := sumFin_ite_eq ⟨1, by omega0⟩ (fun _ => x)

theorem TruncPoly.eval_add {R : Type*} [CommRing R] {D : Nat} (a b : TruncPoly R D) (x : R) :
    (a + b).eval x = a.eval x + b.eval x := by
  unfold TruncPoly.eval
  rw [← sumFin_add]; apply sumFin_congr; intro i
  rw [TruncPoly.coeff_add]; ring1

theorem TruncPoly.eval_neg {R : Type*} [CommRing R] {D : Nat} (a : TruncPoly R D) (x : R) :
    (-a).eval x = -a.eval x := by
  have hSum : ∀ {m : Nat} (f : Fin m → R), sumFin (fun i => -f i) = -sumFin f := by
    intro m f
    induction m with
    | zero => change (0 : R) = -0; ring1
    | succ m ih => rw [sumFin_succ, sumFin_succ, ih]; ring1
  unfold TruncPoly.eval
  rw [← hSum]; apply sumFin_congr; intro i
  rw [TruncPoly.coeff_neg]; ring1

theorem TruncPoly.hasDegLe_add {R : Type*} [CommRing R] {D m n : Nat} {a b : TruncPoly R D}
    (ha : a.HasDegLe m) (hb : b.HasDegLe n) : (a + b).HasDegLe (max m n) := by
  intro i hi
  rw [TruncPoly.coeff_add]
  have hm : m < i.val := by
    change (if m ≤ n then n else m) < i.val at hi
    by_cases h : m ≤ n
    · rw [ite_eq_left h] at hi; omega0
    · rw [ite_eq_right h] at hi; omega0
  have hn : n < i.val := by
    change (if m ≤ n then n else m) < i.val at hi
    by_cases h : m ≤ n
    · rw [ite_eq_left h] at hi; omega0
    · rw [ite_eq_right h] at hi; omega0
  rw [ha i hm, hb i hn, add_zero]

theorem TruncPoly.hasDegLe_neg {R : Type*} [CommRing R] {D m : Nat} {a : TruncPoly R D}
    (ha : a.HasDegLe m) : (-a).HasDegLe m := by
  intro i hi; rw [TruncPoly.coeff_neg, ha i hi, neg_zero]

theorem TruncPoly.hasDegLe_mul {R : Type*} [CommRing R] {D m n : Nat} {a b : TruncPoly R D}
    (ha : a.HasDegLe m) (hb : b.HasDegLe n) : (a * b).HasDegLe (m + n) := by
  intro k hk
  rw [TruncPoly.coeff_mul]
  apply sumFin_zero'; intro i
  by_cases h1 : m < i.val
  · rw [ha ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ h1, zero_mul]
  · rw [hb ⟨k.val - i.val, by omega0⟩ (by change n < k.val - i.val; omega0), mul_zero]

/-- Product of truncated polynomials below the truncation degree preserves evaluation. -/
theorem TruncPoly.eval_mul_of_hasDegLe {R : Type*} [CommRing R] {D m n : Nat}
    {a b : TruncPoly R D} (ha : a.HasDegLe m) (hb : b.HasDegLe n) (hSum : m + n ≤ D) (x : R) :
    (a * b).eval x = a.eval x * b.eval x := by
  unfold TruncPoly.eval
  have hLHS : sumFin (fun k : Fin (D + 1) => (a * b).coeff k * x ^ k.val) =
      sumFin (fun i : Fin (D + 1) =>
        sumFin fun j : Fin (D - i.val + 1) =>
          a.coeff i * x ^ i.val * (b.coeff ⟨j.val, by omega0⟩ * x ^ j.val)) := by
    have hPush : sumFin (fun k : Fin (D + 1) => (a * b).coeff k * x ^ k.val) =
        sumFin (fun k : Fin (D + 1) =>
          sumFin fun i : Fin (k.val + 1) =>
            a.coeff ⟨i.val, Nat.lt_of_lt_of_le i.isLt k.isLt⟩ * x ^ i.val *
              (b.coeff ⟨k.val - i.val, by omega0⟩ * x ^ (k.val - i.val))) := by
      apply sumFin_congr; intro k
      rw [TruncPoly.coeff_mul, ← sumFin_mul_right]
      apply sumFin_congr; intro i
      have hPow : x ^ k.val = x ^ i.val * x ^ (k.val - i.val) := by
        rw [← pow_add]; congr 1; omega0
      rw [hPow]; ring1
    rw [hPush]
    have hSw := sumFin_tri_swap D (fun u v _ h =>
      a.coeff ⟨u, by omega0⟩ * x ^ u * (b.coeff ⟨v, by omega0⟩ * x ^ v))
    exact hSw
  rw [hLHS]
  have hRHS : sumFin (fun i : Fin (D + 1) => a.coeff i * x ^ i.val) *
      sumFin (fun j : Fin (D + 1) => b.coeff j * x ^ j.val) =
      sumFin (fun i : Fin (D + 1) =>
        sumFin fun j : Fin (D + 1) => a.coeff i * x ^ i.val * (b.coeff j * x ^ j.val)) := by
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro i
    exact (sumFin_mul_left _ _).symm
  rw [hRHS]
  apply sumFin_congr; intro i
  by_cases hi : m < i.val
  · rw [sumFin_zero' _ (fun j => by rw [ha i hi, zero_mul, zero_mul]),
        sumFin_zero' _ (fun j => by rw [ha i hi, zero_mul, zero_mul])]
  · have hSplit : ∀ {t s : Nat} (hs : s ≤ t) (g : Fin t → R),
        (∀ j : Fin t, s ≤ j.val → g j = 0) →
        sumFin (fun j : Fin s => g ⟨j.val, Nat.lt_of_lt_of_le j.isLt hs⟩) = sumFin g := by
      intro t
      induction t with
      | zero =>
          intro s hs _ _
          have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
          subst hs0; rfl
      | succ t iht =>
          intro s hs g hg0
          cases s with
          | zero =>
              symm; apply sumFin_zero'; intro j; exact hg0 j (Nat.zero_le _)
          | succ s' =>
              rw [sumFin_succ, sumFin_succ]
              congr 1
              exact iht (Nat.le_of_succ_le_succ hs) (fun j => g j.succ)
                (fun j hj => hg0 j.succ (Nat.succ_le_succ hj))
    exact hSplit (by omega0 : D - i.val + 1 ≤ D + 1)
      (fun j : Fin (D + 1) => a.coeff i * x ^ i.val * (b.coeff j * x ^ j.val))
      (fun j hj => by rw [hb j (by omega0), zero_mul, mul_zero])

/-- Leading coefficient of a product of bounded-degree truncated polynomials equals the product
of their leading coefficients. -/
theorem TruncPoly.coeff_mul_top {R : Type*} [CommRing R] {D m n : Nat}
    {a b : TruncPoly R D} (ha : a.HasDegLe m) (hb : b.HasDegLe n) (hSum : m + n ≤ D) :
    (a * b).coeff ⟨m + n, Nat.lt_succ_of_le hSum⟩ =
      a.coeff ⟨m, by omega0⟩ * b.coeff ⟨n, by omega0⟩ := by
  rw [TruncPoly.coeff_mul]
  calc sumFin (fun i : Fin (m + n + 1) =>
        a.coeff ⟨i.val, by omega0⟩ * b.coeff ⟨m + n - i.val, by omega0⟩)
      = sumFin (fun i : Fin (m + n + 1) =>
          if i = ⟨m, by omega0⟩ then a.coeff ⟨m, by omega0⟩ * b.coeff ⟨n, by omega0⟩ else 0) := by
        apply sumFin_congr; intro i
        by_cases hi : i = ⟨m, by omega0⟩
        · subst hi; rw [ite_eq_left rfl]
          congr 2; exact Fin.ext (by change m + n - m = n; omega0)
        · rw [ite_eq_right hi]
          have hNe : i.val ≠ m := fun hv => hi (Fin.ext hv)
          by_cases hlt : i.val < m
          · rw [hb ⟨m + n - i.val, by omega0⟩ (by change n < m + n - i.val; omega0), mul_zero]
          · rw [ha ⟨i.val, by omega0⟩ (by change m < i.val; omega0), zero_mul]
    _ = a.coeff ⟨m, by omega0⟩ * b.coeff ⟨n, by omega0⟩ :=
        sumFin_ite_eq ⟨m, by omega0⟩ (fun _ => _)

/-- Finite sum of natural numbers indexed by `Fin m`. -/
@[expose] def sumFinNat : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinNat fun i => f i.succ

private theorem le_sumFinNat : {k : Nat} → (g : Fin k → Nat) → (i : Fin k) → g i ≤ sumFinNat g
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => Nat.le_add_right _ _
  | _ + 1, g, ⟨iv' + 1, hiv⟩ =>
      Nat.le_trans (le_sumFinNat (fun t => g t.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩) (Nat.le_add_left _ _)

/-- Finite product of truncated polynomials with unit leading coefficients has a unit leading coefficient. -/
theorem TruncPoly.prodFin_unit_leading {R : Type*} [CommRing R] {D : Nat} :
    {m : Nat} → (f : Fin m → TruncPoly R D) → (degs : Fin m → Nat) →
      (hSum : sumFinNat degs ≤ D) →
      (∀ j : Fin m, (f j).HasDegLe (degs j)) →
      (∀ j : Fin m, ∃ inv : R, inv * (f j).coeff ⟨degs j, by
        have := le_sumFinNat degs j; omega0⟩ = 1) →
      (ringProdFin f).HasDegLe (sumFinNat degs) ∧
      ∃ inv : R, inv * (ringProdFin f).coeff ⟨sumFinNat degs, Nat.lt_succ_of_le hSum⟩ = 1
  | 0, _, _, _, _, _ =>
      ⟨fun i hi => by
          change (1 : TruncPoly R D).coeff i = 0
          rw [TruncPoly.coeff_one, ite_eq_right (by change i.val ≠ 0; omega0)],
       ⟨1, by
          change (1 : R) * (1 : TruncPoly R D).coeff ⟨0, Nat.zero_lt_succ D⟩ = 1
          rw [TruncPoly.coeff_one, ite_eq_left rfl, mul_one]⟩⟩
  | m + 1, f, degs, hSum, hDegs, hUnits => by
      have hTailSum : sumFinNat (fun i : Fin m => degs i.succ) ≤ D := by
        change degs 0 + sumFinNat (fun i : Fin m => degs i.succ) ≤ D at hSum; omega0
      have hRec := TruncPoly.prodFin_unit_leading (fun i : Fin m => f i.succ) (fun i : Fin m => degs i.succ)
        hTailSum (fun i => hDegs i.succ) (fun i => hUnits i.succ)
      have hDegProd : (f 0 * ringProdFin fun i : Fin m => f i.succ).HasDegLe
          (degs 0 + sumFinNat fun i : Fin m => degs i.succ) :=
        TruncPoly.hasDegLe_mul (hDegs 0) hRec.1
      change (f 0 * ringProdFin fun i : Fin m => f i.succ).HasDegLe
          (degs 0 + sumFinNat fun i : Fin m => degs i.succ) ∧ _
      refine ⟨hDegProd, ?_⟩
      obtain ⟨inv0, hInv0⟩ := hUnits 0
      obtain ⟨invT, hInvT⟩ := hRec.2
      refine ⟨inv0 * invT, ?_⟩
      have hSum' : degs 0 + sumFinNat (fun i : Fin m => degs i.succ) ≤ D := hSum
      have hTop := TruncPoly.coeff_mul_top (hDegs 0) hRec.1 hSum'
      change (inv0 * invT) * (f 0 * ringProdFin fun i : Fin m => f i.succ).coeff
        ⟨degs 0 + sumFinNat fun i : Fin m => degs i.succ, Nat.lt_succ_of_le hSum'⟩ = 1
      rw [hTop]
      calc (inv0 * invT) * ((f 0).coeff ⟨degs 0, _⟩ * (ringProdFin fun i : Fin m => f i.succ).coeff _)
          = (inv0 * (f 0).coeff ⟨degs 0, _⟩) * (invT * (ringProdFin fun i : Fin m => f i.succ).coeff _) := by ring1
        _ = 1 * 1 := by rw [hInv0, hInvT]
        _ = 1 := mul_one 1

/-- Matrix determinant of bounded-degree truncated polynomials preserves evaluation below `D`. -/
theorem TruncPoly.eval_ringDet_of_hasDegLe {R : Type*} [CommRing R] {D : Nat} :
    {n : Nat} → (b : Nat) → (M : Fin n → Fin n → TruncPoly R D) →
      (∀ i j : Fin n, (M i j).HasDegLe b) → (n * b ≤ D) →
      (ringDet M).HasDegLe (n * b) ∧
      ∀ x : R, (ringDet M).eval x = ringDet (fun i j => (M i j).eval x)
  | 0, _, _, _, _ =>
      ⟨fun i hi => by
          change (1 : TruncPoly R D).coeff i = 0
          rw [TruncPoly.coeff_one, ite_eq_right (by omega0)],
       fun x => TruncPoly.eval_one x⟩
  | n + 1, b, M, hDeg, hBound => by
      have hSubBound : n * b ≤ D := by
        have hMul : (n + 1) * b = n * b + b := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm]
        omega0
      have hMulEq : (n + 1) * b = b + n * b := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_comm, Nat.add_comm]
      have hSub : ∀ row : Fin (n + 1),
          (ringDet (ringFirstColMinor M row)).HasDegLe (n * b) ∧
          ∀ x : R, (ringDet (ringFirstColMinor M row)).eval x =
            ringDet (fun i j => (ringFirstColMinor M row i j).eval x) := fun row =>
        TruncPoly.eval_ringDet_of_hasDegLe b (ringFirstColMinor M row)
          (fun i j => hDeg (skipIndex row i) j.succ) hSubBound
      have hOneDeg : (1 : TruncPoly R D).HasDegLe 0 := fun i hi => by
        rw [TruncPoly.coeff_one, ite_eq_right (by omega0)]
      have hSignDeg : ∀ (k : Nat), ((-1 : TruncPoly R D) ^ k).HasDegLe 0 := by
        intro k
        induction k with
        | zero => rw [pow_zero]; exact hOneDeg
        | succ k ih => rw [pow_succ]; exact TruncPoly.hasDegLe_mul ih (TruncPoly.hasDegLe_neg hOneDeg)
      have hSignEval : ∀ (k : Nat) (x : R), ((-1 : TruncPoly R D) ^ k).eval x = (-1 : R) ^ k := by
        intro k x
        induction k with
        | zero => rw [pow_zero, pow_zero]; exact TruncPoly.eval_one x
        | succ k ih =>
            rw [pow_succ, pow_succ]
            rw [TruncPoly.eval_mul_of_hasDegLe (hSignDeg k) (TruncPoly.hasDegLe_neg hOneDeg) (Nat.zero_le D), ih,
              TruncPoly.eval_neg, TruncPoly.eval_one]
      have hTermDeg : ∀ row : Fin (n + 1),
          ((-1 : TruncPoly R D) ^ row.val * M row 0 * ringDet (ringFirstColMinor M row)).HasDegLe ((n + 1) * b) := by
        intro row
        have h1 : ((-1 : TruncPoly R D) ^ row.val * M row 0).HasDegLe (0 + b) :=
          TruncPoly.hasDegLe_mul (hSignDeg row.val) (hDeg row 0)
        have h2 := TruncPoly.hasDegLe_mul h1 (hSub row).1
        rw [Nat.zero_add, ← hMulEq] at h2; exact h2
      have hSumDeg : ∀ {m : Nat} (g : Fin m → TruncPoly R D) (bound : Nat),
          (∀ r, (g r).HasDegLe bound) → (sumFin g).HasDegLe bound := by
        intro m
        induction m with
        | zero => intro _ _ _ i _; exact TruncPoly.coeff_zero i
        | succ m ih =>
            intro g bound hg
            rw [sumFin_succ]
            have h := TruncPoly.hasDegLe_add (hg 0) (ih (fun r => g r.succ) bound (fun r => hg r.succ))
            have hMax : max bound bound = bound := by
              change (if bound ≤ bound then bound else bound) = bound; rw [ite_eq_left (Nat.le_refl _)]
            rw [hMax] at h; exact h
      have hSumEval : ∀ {m : Nat} (g : Fin m → TruncPoly R D) (x : R),
          (sumFin g).eval x = sumFin (fun r => (g r).eval x) := by
        intro m
        induction m with
        | zero =>
            intro _ x
            unfold TruncPoly.eval
            exact sumFin_zero' _ fun i => by
              change (0 : TruncPoly R D).coeff i * x ^ i.val = 0
              rw [TruncPoly.coeff_zero, zero_mul]
        | succ m ih =>
            intro g x
            rw [sumFin_succ, sumFin_succ, TruncPoly.eval_add, ih]
      refine ⟨hSumDeg _ _ hTermDeg, fun x => ?_⟩
      change TruncPoly.eval (sumFin fun row : Fin (n + 1) =>
          (-1 : TruncPoly R D) ^ row.val * M row 0 * ringDet (ringFirstColMinor M row)) x = _
      rw [hSumEval]
      apply sumFin_congr; intro row
      have h1Deg : ((-1 : TruncPoly R D) ^ row.val * M row 0).HasDegLe b := by
        have h := TruncPoly.hasDegLe_mul (hSignDeg row.val) (hDeg row 0)
        rw [Nat.zero_add] at h; exact h
      rw [TruncPoly.eval_mul_of_hasDegLe h1Deg (hSub row).1 (by omega0),
        TruncPoly.eval_mul_of_hasDegLe (hSignDeg row.val) (hDeg row 0) (by omega0),
        hSignEval row.val x, (hSub row).2 x]
      rfl

/-! ## Section 2: Monic quotient ring `MonicQuot R n c` via companion matrix -/

/-- Apply an `n × n` matrix to a vector `v : Fin n → R`. -/
@[expose] def ringMatVec {R : Type*} [CommRing R] {n : Nat}
    (M : Fin n → Fin n → R) (v : Fin n → R) : Fin n → R :=
  fun i => sumFin fun j : Fin n => M i j * v j

theorem ringMatVec_mul {R : Type*} [CommRing R] {n : Nat}
    (A B : Fin n → Fin n → R) (v : Fin n → R) (i : Fin n) :
    ringMatVec (ringMatMul A B) v i = ringMatVec A (ringMatVec B v) i := by
  unfold ringMatVec ringMatMul
  have hL : sumFin (fun j : Fin n => sumFin (fun k : Fin n => A i k * B k j) * v j) =
      sumFin (fun j : Fin n => sumFin (fun k : Fin n => A i k * B k j * v j)) := by
    apply sumFin_congr; intro j; exact (sumFin_mul_right _ _).symm
  have hR : sumFin (fun k : Fin n => A i k * sumFin (fun j : Fin n => B k j * v j)) =
      sumFin (fun k : Fin n => sumFin (fun j : Fin n => A i k * (B k j * v j))) := by
    apply sumFin_congr; intro k; exact (sumFin_mul_left _ _).symm
  rw [hL, hR]
  have hSwap : ∀ {a b : Nat} (f : Fin a → Fin b → R),
      sumFin (fun r => sumFin (fun s => f r s)) = sumFin (fun s => sumFin (fun r => f r s)) := by
    intro a
    induction a with
    | zero => intro b _; change (0 : R) = sumFin (fun _ : Fin b => (0 : R)); exact (sumFin_zero' _ fun _ => rfl).symm
    | succ a iha =>
        intro b f
        rw [sumFin_succ, iha (fun r s => f r.succ s), ← sumFin_add]
        apply sumFin_congr; intro s; rw [sumFin_succ]
  rw [hSwap]
  apply sumFin_congr; intro k; apply sumFin_congr; intro j; ring1

private theorem ringMatPow_comm_base {R : Type*} [CommRing R] {n : Nat}
    (C : Fin n → Fin n → R) :
    (k : Nat) → ∀ i j : Fin n, ringMatMul (ringMatPow C k) C i j = ringMatMul C (ringMatPow C k) i j
  | 0, i, j => by
      change ringMatMul ringMatId C i j = ringMatMul C ringMatId i j
      rw [ringMatMul_id_left, ringMatMul_id_right]
  | k + 1, i, j => by
      change ringMatMul (ringMatMul (ringMatPow C k) C) C i j = ringMatMul C (ringMatMul (ringMatPow C k) C) i j
      rw [← ringMatMul_assoc]
      change sumFin (fun t => ringMatMul (ringMatPow C k) C i t * C t j) =
        sumFin (fun t => ringMatMul C (ringMatPow C k) i t * C t j)
      apply sumFin_congr; intro t
      rw [ringMatPow_comm_base C k i t]

private theorem evalAscMatrix_comm_base {R : Type*} [CommRing R] {n : Nat}
    (C : Fin n → Fin n → R) (ls : List R) :
    ∀ i j : Fin n, ringMatMul (evalAscMatrix ls C) C i j = ringMatMul C (evalAscMatrix ls C) i j := by
  induction ls with
  | nil =>
      intro i j; unfold evalAscMatrix ringMatMul
      rw [sumFin_zero' _ fun _ => zero_mul _, sumFin_zero' _ fun _ => mul_zero _]
  | cons a as ih =>
      intro i j
      unfold evalAscMatrix ringMatAdd ringMatSmul
      have hL : ringMatMul (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) C i j =
          a * C i j + ringMatMul C (ringMatMul (evalAscMatrix as C) C) i j := by
        calc ringMatMul (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) C i j
            = sumFin (fun k : Fin n => a * (ringMatId i k * C k j)) +
              sumFin (fun k : Fin n => ringMatMul C (evalAscMatrix as C) i k * C k j) := by
              unfold ringMatMul; rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
          _ = a * ringMatMul ringMatId C i j + ringMatMul (ringMatMul C (evalAscMatrix as C)) C i j := by
              rw [sumFin_mul_left]; rfl
          _ = a * C i j + ringMatMul C (ringMatMul (evalAscMatrix as C) C) i j := by
              rw [ringMatMul_id_left, ringMatMul_assoc]
      have hR : ringMatMul C (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) i j =
          a * C i j + ringMatMul C (ringMatMul C (evalAscMatrix as C)) i j := by
        calc ringMatMul C (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) i j
            = sumFin (fun k : Fin n => a * (C i k * ringMatId k j)) +
              sumFin (fun k : Fin n => C i k * ringMatMul C (evalAscMatrix as C) k j) := by
              unfold ringMatMul; rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
          _ = a * ringMatMul C ringMatId i j + ringMatMul C (ringMatMul C (evalAscMatrix as C)) i j := by
              rw [sumFin_mul_left]; rfl
          _ = a * C i j + ringMatMul C (ringMatMul C (evalAscMatrix as C)) i j := by
              rw [ringMatMul_id_right]
      rw [hL, hR]; congr 1
      change sumFin (fun k : Fin n => C i k * ringMatMul (evalAscMatrix as C) C k j) =
        sumFin (fun k : Fin n => C i k * ringMatMul C (evalAscMatrix as C) k j)
      apply sumFin_congr; intro k; rw [ih k j]

private theorem evalAscMatrix_comm {R : Type*} [CommRing R] {n : Nat}
    (C : Fin n → Fin n → R) (l1 l2 : List R) :
    ∀ i j : Fin n,
      ringMatMul (evalAscMatrix l1 C) (evalAscMatrix l2 C) i j =
        ringMatMul (evalAscMatrix l2 C) (evalAscMatrix l1 C) i j := by
  induction l1 with
  | nil =>
      intro i j; unfold evalAscMatrix ringMatMul
      rw [sumFin_zero' _ fun _ => zero_mul _, sumFin_zero' _ fun _ => mul_zero _]
  | cons a as ih =>
      intro i j
      let B := evalAscMatrix l2 C
      have hBC : ∀ r s, ringMatMul B C r s = ringMatMul C B r s := evalAscMatrix_comm_base C l2
      change ringMatMul (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) B i j =
        ringMatMul B (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) i j
      have hL : ringMatMul (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) B i j =
          a * B i j + ringMatMul C (ringMatMul (evalAscMatrix as C) B) i j := by
        calc ringMatMul (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) B i j
            = sumFin (fun k : Fin n => a * (ringMatId i k * B k j)) +
              sumFin (fun k : Fin n => ringMatMul C (evalAscMatrix as C) i k * B k j) := by
              unfold ringMatMul; rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
          _ = a * ringMatMul ringMatId B i j + ringMatMul (ringMatMul C (evalAscMatrix as C)) B i j := by
              rw [sumFin_mul_left]; rfl
          _ = _ := by rw [ringMatMul_id_left, ringMatMul_assoc]
      have hR : ringMatMul B (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) i j =
          a * B i j + ringMatMul (ringMatMul B C) (evalAscMatrix as C) i j := by
        calc ringMatMul B (fun r s => a * ringMatId r s + ringMatMul C (evalAscMatrix as C) r s) i j
            = sumFin (fun k : Fin n => a * (B i k * ringMatId k j)) +
              sumFin (fun k : Fin n => B i k * ringMatMul C (evalAscMatrix as C) k j) := by
              unfold ringMatMul; rw [← sumFin_add]; apply sumFin_congr; intro k; ring1
          _ = a * ringMatMul B ringMatId i j + ringMatMul B (ringMatMul C (evalAscMatrix as C)) i j := by
              rw [sumFin_mul_left]; rfl
          _ = _ := by rw [ringMatMul_id_right, ← ringMatMul_assoc]
      rw [hL, hR]; congr 1
      have h1 : ringMatMul C (ringMatMul (evalAscMatrix as C) B) i j =
          ringMatMul C (ringMatMul B (evalAscMatrix as C)) i j := by
        change sumFin (fun k : Fin n => C i k * ringMatMul (evalAscMatrix as C) B k j) =
          sumFin (fun k : Fin n => C i k * ringMatMul B (evalAscMatrix as C) k j)
        apply sumFin_congr; intro k; rw [ih k j]
      rw [h1, ← ringMatMul_assoc]
      change sumFin (fun k : Fin n => ringMatMul C B i k * evalAscMatrix as C k j) =
        sumFin (fun k : Fin n => ringMatMul B C i k * evalAscMatrix as C k j)
      apply sumFin_congr; intro k; rw [hBC i k]

private theorem companion_col0_pow {R : Type*} [CommRing R] {m : Nat} (c : Fin (m + 1) → R) :
    (k : Nat) → (hk : k ≤ m) → ∀ i : Fin (m + 1),
      ringMatPow (companionMatrix c) k i 0 = if i.val = k then 1 else 0
  | 0, _, i => by
      change (if i = 0 then (1 : R) else 0) = if i.val = 0 then 1 else 0
      by_cases hi : i = 0
      · subst hi; rw [ite_eq_left rfl]; change (1 : R) = if (0 : Nat) = 0 then 1 else 0; rw [ite_eq_left rfl]
      · have hNe : i.val ≠ 0 := fun h => hi (Fin.ext h)
        rw [ite_eq_right hi, ite_eq_right hNe]
  | k + 1, hk, i => by
      have ih := companion_col0_pow c k (Nat.le_of_succ_le hk)
      have hComm := ringMatPow_comm_base (companionMatrix c) k i 0
      change ringMatMul (ringMatPow (companionMatrix c) k) (companionMatrix c) i 0 = _
      rw [hComm]
      unfold ringMatMul
      calc sumFin (fun t : Fin (m + 1) => companionMatrix c i t * ringMatPow (companionMatrix c) k t 0)
          = sumFin (fun t : Fin (m + 1) => if t = ⟨k, by omega0⟩ then companionMatrix c i ⟨k, by omega0⟩ else 0) := by
            apply sumFin_congr; intro t
            rw [ih t]
            by_cases ht : t = ⟨k, by omega0⟩
            · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
            · rw [ite_eq_right (fun h => ht (Fin.ext h)), ite_eq_right ht, mul_zero]
        _ = companionMatrix c i ⟨k, by omega0⟩ := sumFin_ite_eq ⟨k, by omega0⟩ (fun _ => _)
        _ = if i.val = k + 1 then 1 else 0 := by
            unfold companionMatrix
            rw [ite_eq_right (by change k + 1 ≠ m + 1; omega0)]

/-- Any matrix commuting with `companionMatrix c` is uniquely determined by its column `0`. -/
private theorem companion_comm_unique {R : Type*} [CommRing R] {m : Nat} (c : Fin (m + 1) → R)
    (A B : Fin (m + 1) → Fin (m + 1) → R)
    (hAC : ∀ i j, ringMatMul A (companionMatrix c) i j = ringMatMul (companionMatrix c) A i j)
    (hBC : ∀ i j, ringMatMul B (companionMatrix c) i j = ringMatMul (companionMatrix c) B i j)
    (hCol0 : ∀ i, A i 0 = B i 0) : ∀ i j, A i j = B i j := by
  have hPowComm : ∀ (M : Fin (m + 1) → Fin (m + 1) → R),
      (∀ i j, ringMatMul M (companionMatrix c) i j = ringMatMul (companionMatrix c) M i j) →
      ∀ (k : Nat) (i j : Fin (m + 1)),
        ringMatMul M (ringMatPow (companionMatrix c) k) i j =
          ringMatMul (ringMatPow (companionMatrix c) k) M i j := by
    intro M hMC k
    induction k with
    | zero =>
        intro i j
        change ringMatMul M ringMatId i j = ringMatMul ringMatId M i j
        rw [ringMatMul_id_right, ringMatMul_id_left]
    | succ k ih =>
        intro i j
        change ringMatMul M (ringMatMul (ringMatPow (companionMatrix c) k) (companionMatrix c)) i j =
          ringMatMul (ringMatMul (ringMatPow (companionMatrix c) k) (companionMatrix c)) M i j
        have h1 : ringMatMul (ringMatMul M (ringMatPow (companionMatrix c) k)) (companionMatrix c) i j =
            ringMatMul (ringMatMul (ringMatPow (companionMatrix c) k) M) (companionMatrix c) i j := by
          change sumFin (fun t => ringMatMul M (ringMatPow (companionMatrix c) k) i t * companionMatrix c t j) =
            sumFin (fun t => ringMatMul (ringMatPow (companionMatrix c) k) M i t * companionMatrix c t j)
          apply sumFin_congr; intro t; rw [ih i t]
        rw [← ringMatMul_assoc, h1, ringMatMul_assoc, ringMatMul_assoc]
        change sumFin (fun t => ringMatPow (companionMatrix c) k i t * ringMatMul M (companionMatrix c) t j) =
          sumFin (fun t => ringMatPow (companionMatrix c) k i t * ringMatMul (companionMatrix c) M t j)
        apply sumFin_congr; intro t; rw [hMC t j]
  have hColJ : ∀ (M : Fin (m + 1) → Fin (m + 1) → R) (i j : Fin (m + 1)),
      M i j = ringMatMul M (ringMatPow (companionMatrix c) j.val) i 0 := fun M i j => by
    unfold ringMatMul
    symm
    calc sumFin (fun t : Fin (m + 1) => M i t * ringMatPow (companionMatrix c) j.val t 0)
        = sumFin (fun t : Fin (m + 1) => if t = j then M i j else 0) := by
          apply sumFin_congr; intro t
          rw [companion_col0_pow c j.val (Nat.le_of_lt_succ j.isLt) t]
          by_cases ht : t = j
          · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · rw [ite_eq_right (fun h => ht (Fin.ext h)), ite_eq_right ht, mul_zero]
      _ = M i j := sumFin_ite_eq j (fun _ => M i j)
  intro i j
  rw [hColJ A i j, hColJ B i j, hPowComm A hAC j.val i 0, hPowComm B hBC j.val i 0]
  unfold ringMatMul; apply sumFin_congr; intro t; rw [hCol0 t]

private theorem evalAscMatrix_ofFn_col0 {R : Type*} [CommRing R] {m : Nat} (c : Fin (m + 1) → R)
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) :
    evalAscMatrix (List.ofFn v) (companionMatrix c) i 0 = v i := by
  have hGen : ∀ (k : Nat) (hk : k ≤ m + 1) (w : Fin k → R) (i : Fin (m + 1)),
      evalAscMatrix (List.ofFn w) (companionMatrix c) i 0 =
        if hi : i.val < k then w ⟨i.val, hi⟩ else 0 := by
    intro k
    induction k with
    | zero =>
        intro _ _ i
        rw [dite_eq_right (Nat.not_lt_zero i.val)]; rfl
    | succ k ih =>
        intro hk w i
        rw [ofFn_succ]
        unfold evalAscMatrix ringMatAdd ringMatSmul ringMatId
        have hSub := ih (Nat.le_of_succ_le hk) (fun t => w t.succ)
        have hMulC : ringMatMul (companionMatrix c)
            (evalAscMatrix (List.ofFn fun t => w t.succ) (companionMatrix c)) i 0 =
            if hi : 0 < i.val ∧ i.val < k + 1 then w ⟨i.val, hi.2⟩ else 0 := by
          unfold ringMatMul
          calc sumFin (fun t : Fin (m + 1) =>
                companionMatrix c i t * evalAscMatrix (List.ofFn fun s => w s.succ) (companionMatrix c) t 0)
              = sumFin (fun t : Fin (m + 1) =>
                  if hi : 0 < i.val ∧ i.val < k + 1 then
                    if t = ⟨i.val - 1, by omega0⟩ then w ⟨i.val, hi.2⟩ else 0
                  else 0) := by
                apply sumFin_congr; intro t
                rw [hSub t]
                by_cases htk : t.val < k
                · rw [dite_eq_left htk]
                  unfold companionMatrix
                  rw [ite_eq_right (by change t.val + 1 ≠ m + 1; omega0)]
                  by_cases hit : i.val = t.val + 1
                  · have hCond : 0 < i.val ∧ i.val < k + 1 := ⟨by omega0, by omega0⟩
                    have htEq : t = ⟨i.val - 1, by omega0⟩ := Fin.ext (by change t.val = i.val - 1; omega0)
                    rw [ite_eq_left hit, one_mul, dite_eq_left hCond, ite_eq_left htEq]
                    congr 1; exact Fin.ext (by change t.val + 1 = i.val; omega0)
                  · rw [ite_eq_right hit, zero_mul]
                    by_cases hCond : 0 < i.val ∧ i.val < k + 1
                    · have htNe : t ≠ ⟨i.val - 1, by omega0⟩ := fun h => by
                        have := congrArg Fin.val h; change t.val = i.val - 1 at this; omega0
                      rw [dite_eq_left hCond, ite_eq_right htNe]
                    · rw [dite_eq_right hCond]
                · rw [dite_eq_right htk, mul_zero]
                  by_cases hCond : 0 < i.val ∧ i.val < k + 1
                  · have htNe : t ≠ ⟨i.val - 1, by omega0⟩ := fun h => by
                      have := congrArg Fin.val h; change t.val = i.val - 1 at this; omega0
                    rw [dite_eq_left hCond, ite_eq_right htNe]
                  · rw [dite_eq_right hCond]
            _ = if hi : 0 < i.val ∧ i.val < k + 1 then w ⟨i.val, hi.2⟩ else 0 := by
                by_cases hCond : 0 < i.val ∧ i.val < k + 1
                · rw [dite_eq_left hCond]
                  calc sumFin (fun t : Fin (m + 1) =>
                        if h : 0 < i.val ∧ i.val < k + 1 then
                          if t = ⟨i.val - 1, by omega0⟩ then w ⟨i.val, h.2⟩ else 0
                        else 0)
                      = sumFin (fun t : Fin (m + 1) =>
                          if t = ⟨i.val - 1, by omega0⟩ then w ⟨i.val, hCond.2⟩ else 0) := by
                        apply sumFin_congr; intro t; rw [dite_eq_left hCond]
                    _ = w ⟨i.val, hCond.2⟩ := sumFin_ite_eq ⟨i.val - 1, by omega0⟩ (fun _ => _)
                · rw [dite_eq_right hCond]
                  apply sumFin_zero'; intro t; rw [dite_eq_right hCond]
        rw [hMulC]
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
            have h0 : (⟨0, hiv⟩ : Fin (m + 1)) = 0 := rfl
            rw [ite_eq_left h0, mul_one, dite_eq_right (fun h => Nat.not_lt_zero 0 h.1),
              add_zero, dite_eq_left (Nat.zero_lt_succ k)]; rfl
        | succ iv' =>
            rw [ite_eq_right (fun h => Nat.noConfusion (congrArg Fin.val h)), mul_zero, zero_add]
            by_cases hlt : iv' + 1 < k + 1
            · rw [dite_eq_left ⟨Nat.zero_lt_succ iv', hlt⟩, dite_eq_left hlt]
            · rw [dite_eq_right (fun h => hlt h.2), dite_eq_right hlt]
  have h := hGen (m + 1) (Nat.le_refl _) v i
  rw [dite_eq_left i.isLt] at h; exact h

set_option genInjectivity false in
/-- Monic quotient ring `R[T]/(T^{m+1} + ∑ c_i T^i)` represented as vectors of length `m + 1`. -/
structure MonicQuot (R : Type*) (m : Nat) (c : Fin (m + 1) → R) where
  /-- Coordinate vector in the power basis `1, T, ..., T^m`. -/
  vec : Purelib.Data.Vector R (m + 1)

theorem MonicQuot.ext {R : Type*} {m : Nat} {c : Fin (m + 1) → R} {a b : MonicQuot R m c}
    (h : ∀ i : Fin (m + 1), a.vec i = b.vec i) : a = b := by
  cases a; cases b; exact congrArg MonicQuot.mk (vector_ext h)

/-- Left-multiplication matrix of an element `a : MonicQuot R m c`. -/
@[expose] def MonicQuot.toMat {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (a : MonicQuot R m c) : Fin (m + 1) → Fin (m + 1) → R :=
  evalAscMatrix (List.ofFn fun i : Fin (m + 1) => a.vec i) (companionMatrix c)

/-- Multiplication in `MonicQuot R m c`. -/
@[expose] def MonicQuot.mul {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (a b : MonicQuot R m c) : MonicQuot R m c :=
  ⟨vectorOfFn fun i => sumFin fun j : Fin (m + 1) => a.toMat i j * b.vec j⟩

private theorem MonicQuot.toMat_mul {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (a b : MonicQuot R m c) :
    ∀ i j : Fin (m + 1), (a.mul b).toMat i j = ringMatMul a.toMat b.toMat i j := by
  apply companion_comm_unique c
  · exact evalAscMatrix_comm_base (companionMatrix c) _
  · intro i j
    rw [ringMatMul_assoc]
    have h1 : ringMatMul a.toMat (ringMatMul b.toMat (companionMatrix c)) i j =
        ringMatMul a.toMat (ringMatMul (companionMatrix c) b.toMat) i j := by
      change sumFin (fun t => a.toMat i t * ringMatMul b.toMat (companionMatrix c) t j) =
        sumFin (fun t => a.toMat i t * ringMatMul (companionMatrix c) b.toMat t j)
      apply sumFin_congr; intro t; exact congrArg (a.toMat i t * ·) (evalAscMatrix_comm_base (companionMatrix c) _ t j)
    rw [h1, ← ringMatMul_assoc, ← ringMatMul_assoc]
    change sumFin (fun t => ringMatMul a.toMat (companionMatrix c) i t * b.toMat t j) =
      sumFin (fun t => ringMatMul (companionMatrix c) a.toMat i t * b.toMat t j)
    apply sumFin_congr; intro t; exact congrArg (· * b.toMat t j) (evalAscMatrix_comm_base (companionMatrix c) _ i t)
  · intro i
    rw [MonicQuot.toMat, evalAscMatrix_ofFn_col0]
    unfold MonicQuot.mul; rw [vectorOfFn_apply]
    change sumFin (fun j : Fin (m + 1) => a.toMat i j * b.vec j) =
      sumFin (fun j : Fin (m + 1) => a.toMat i j * b.toMat j 0)
    apply sumFin_congr; intro j
    congr 1; exact (evalAscMatrix_ofFn_col0 c _ j).symm

/-- Canonical scalar embedding `R → MonicQuot R m c`. -/
@[expose] def MonicQuot.ofBase {R : Type*} [Zero R] {m : Nat} {c : Fin (m + 1) → R} (r : R) :
    MonicQuot R m c :=
  ⟨vectorOfFn fun i => if i.val = 0 then r else 0⟩

private theorem MonicQuot.toMat_ofBase {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (r : R) : ∀ i j : Fin (m + 1), (MonicQuot.ofBase (c := c) r).toMat i j = ringMatSmul r ringMatId i j := by
  apply companion_comm_unique c
  · exact evalAscMatrix_comm_base (companionMatrix c) _
  · intro i j
    unfold ringMatMul ringMatSmul ringMatId
    calc sumFin (fun k : Fin (m + 1) => r * (if i = k then (1 : R) else 0) * companionMatrix c k j)
        = sumFin (fun k : Fin (m + 1) => if k = i then r * companionMatrix c i j else 0) := by
          apply sumFin_congr; intro k
          by_cases hk : k = i
          · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · rw [ite_eq_right (fun h => hk h.symm), ite_eq_right hk, mul_zero, zero_mul]
      _ = r * companionMatrix c i j := sumFin_ite_eq i (fun _ => _)
      _ = sumFin (fun k : Fin (m + 1) => if k = j then r * companionMatrix c i j else 0) :=
          (sumFin_ite_eq j (fun _ => _)).symm
      _ = sumFin (fun k : Fin (m + 1) => companionMatrix c i k * (r * if k = j then (1 : R) else 0)) := by
          apply sumFin_congr; intro k
          by_cases hk : k = j
          · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_comm]
          · rw [ite_eq_right hk, ite_eq_right hk, mul_zero, mul_zero]
  · intro i
    rw [MonicQuot.toMat, evalAscMatrix_ofFn_col0]
    unfold MonicQuot.ofBase ringMatSmul ringMatId
    rw [vectorOfFn_apply]
    by_cases hi : i = 0
    · subst hi; rw [ite_eq_left rfl]; change (if (0 : Nat) = 0 then r else 0) = r * 1; rw [ite_eq_left rfl, mul_one]
    · have hNe : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [ite_eq_right hNe, ite_eq_right hi, mul_zero]

/-- `CommRing` instance on `MonicQuot R m c`. -/
instance instCommRingMonicQuot {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} :
    CommRing (MonicQuot R m c) :=
  @Purelib.Algebra.Ring.commRingOfAxioms (MonicQuot R m c)
    ⟨fun a b => ⟨vectorOfFn fun i => a.vec i + b.vec i⟩⟩
    ⟨MonicQuot.mul⟩
    ⟨fun a => ⟨vectorOfFn fun i => -a.vec i⟩⟩
    ⟨⟨vectorOfFn fun _ => 0⟩⟩
    ⟨MonicQuot.ofBase 1⟩
    (fun a b d => MonicQuot.ext fun i => by
      change (vectorOfFn fun k => (vectorOfFn fun j => a.vec j + b.vec j) k + d.vec k) i =
        (vectorOfFn fun k => a.vec k + (vectorOfFn fun j => b.vec j + d.vec j) k) i
      rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]; ring1)
    (fun a => MonicQuot.ext fun i => by
      change (vectorOfFn fun k => (vectorOfFn fun _ => (0 : R)) k + a.vec k) i = a.vec i
      rw [vectorOfFn_apply, vectorOfFn_apply]; ring1)
    (fun a => MonicQuot.ext fun i => by
      change (vectorOfFn fun k => (vectorOfFn fun j => -a.vec j) k + a.vec k) i = (vectorOfFn fun _ => (0 : R)) i
      rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]; ring1)
    (fun a b d => MonicQuot.ext fun i => by
      change (vectorOfFn fun k => sumFin fun j : Fin (m + 1) => (a.mul b).toMat k j * d.vec j) i =
        (vectorOfFn fun k => sumFin fun j : Fin (m + 1) => a.toMat k j * (b.mul d).vec j) i
      rw [vectorOfFn_apply, vectorOfFn_apply]
      have hL : sumFin (fun j : Fin (m + 1) => (a.mul b).toMat i j * d.vec j) =
          ringMatVec (ringMatMul a.toMat b.toMat) (fun j => d.vec j) i := by
        unfold ringMatVec; apply sumFin_congr; intro j; rw [MonicQuot.toMat_mul a b i j]
      rw [hL, ringMatVec_mul]
      unfold ringMatVec; apply sumFin_congr; intro j
      congr 1
      change (sumFin fun k : Fin (m + 1) => b.toMat j k * d.vec k) =
        (vectorOfFn fun r : Fin (m + 1) => sumFin fun k : Fin (m + 1) => b.toMat r k * d.vec k) j
      exact (vectorOfFn_apply (fun r : Fin (m + 1) => sumFin fun k : Fin (m + 1) => b.toMat r k * d.vec k) j).symm)
    (fun a b => MonicQuot.ext fun i => by
      change (a.mul b).vec i = (b.mul a).vec i
      have h1 : (a.mul b).vec i = (a.mul b).toMat i 0 := (evalAscMatrix_ofFn_col0 c _ i).symm
      have h2 : (b.mul a).vec i = (b.mul a).toMat i 0 := (evalAscMatrix_ofFn_col0 c _ i).symm
      rw [h1, h2, MonicQuot.toMat_mul, MonicQuot.toMat_mul]
      exact evalAscMatrix_comm (companionMatrix c) _ _ i 0)
    (fun a => MonicQuot.ext fun i => by
      change (MonicQuot.mul (MonicQuot.ofBase 1) a).vec i = a.vec i
      unfold MonicQuot.mul; rw [vectorOfFn_apply]
      calc sumFin (fun j : Fin (m + 1) => (MonicQuot.ofBase 1).toMat i j * a.vec j)
          = sumFin (fun j : Fin (m + 1) => if j = i then a.vec i else 0) := by
            apply sumFin_congr; intro j
            rw [MonicQuot.toMat_ofBase 1 i j]
            unfold ringMatSmul ringMatId
            by_cases hj : j = i
            · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, one_mul]
            · rw [ite_eq_right (fun h => hj h.symm), ite_eq_right hj, mul_zero, zero_mul]
        _ = a.vec i := sumFin_ite_eq i (fun _ => a.vec i))
    (fun a b d => MonicQuot.ext fun i => by
      change (MonicQuot.mul a ⟨vectorOfFn fun k => b.vec k + d.vec k⟩).vec i =
        (vectorOfFn fun k => (a.mul b).vec k + (a.mul d).vec k) i
      unfold MonicQuot.mul; rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply, ← sumFin_add]
      apply sumFin_congr; intro j; rw [vectorOfFn_apply]; ring1)
    (fun a b => ⟨vectorOfFn fun i => a.vec i - b.vec i⟩)
    (fun a b => MonicQuot.ext fun i => by
      change (vectorOfFn fun k => a.vec k - b.vec k) i =
        (vectorOfFn fun k => a.vec k + (vectorOfFn fun j => -b.vec j) k) i
      rw [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]; ring1)

@[simp] theorem MonicQuot.vec_zero {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} (i : Fin (m + 1)) :
    (0 : MonicQuot R m c).vec i = 0 := by
  change (vectorOfFn fun _ : Fin (m + 1) => (0 : R)) i = 0; exact vectorOfFn_apply _ i

@[simp] theorem MonicQuot.vec_ofBase {R : Type*} [Zero R] {m : Nat} {c : Fin (m + 1) → R}
    (r : R) (i : Fin (m + 1)) :
    (MonicQuot.ofBase (c := c) r).vec i = if i.val = 0 then r else 0 := by
  change (vectorOfFn fun j : Fin (m + 1) => if j.val = 0 then r else 0) i = _; exact vectorOfFn_apply _ i

@[simp] theorem MonicQuot.vec_one {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} (i : Fin (m + 1)) :
    (1 : MonicQuot R m c).vec i = if i.val = 0 then 1 else 0 := by
  change (vectorOfFn fun j : Fin (m + 1) => if j.val = 0 then (1 : R) else 0) i = _; exact vectorOfFn_apply _ i

@[simp] theorem MonicQuot.vec_add {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (a b : MonicQuot R m c) (i : Fin (m + 1)) :
    (a + b).vec i = a.vec i + b.vec i := by
  change (vectorOfFn fun j : Fin (m + 1) => a.vec j + b.vec j) i = _; exact vectorOfFn_apply _ i

@[simp] theorem MonicQuot.vec_neg {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (a : MonicQuot R m c) (i : Fin (m + 1)) :
    (-a).vec i = -a.vec i := by
  change (vectorOfFn fun j : Fin (m + 1) => -a.vec j) i = _; exact vectorOfFn_apply _ i

@[simp] theorem MonicQuot.vec_mul {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (a b : MonicQuot R m c) (i : Fin (m + 1)) :
    (a * b).vec i = sumFin fun j : Fin (m + 1) => a.toMat i j * b.vec j := by
  change (vectorOfFn fun k : Fin (m + 1) => sumFin fun j : Fin (m + 1) => a.toMat k j * b.vec j) i = _
  exact vectorOfFn_apply _ i

theorem MonicQuot.one_ne_zero {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (h1 : (1 : R) ≠ 0) : (1 : MonicQuot R m c) ≠ 0 := by
  intro hEq
  have h0 := congrArg (fun x : MonicQuot R m c => x.vec 0) hEq
  rw [MonicQuot.vec_one, MonicQuot.vec_zero] at h0
  have h0Eq : (0 : Fin (m + 1)).val = 0 := rfl
  rw [ite_eq_left h0Eq] at h0
  exact h1 h0

theorem MonicQuot.ofBase_zero {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} :
    MonicQuot.ofBase (c := c) (0 : R) = 0 :=
  MonicQuot.ext fun i => by
    rw [MonicQuot.vec_ofBase, MonicQuot.vec_zero]
    by_cases h : i.val = 0 <;> [rw [ite_eq_left h]; rw [ite_eq_right h]]

theorem MonicQuot.ofBase_one {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} :
    MonicQuot.ofBase (c := c) (1 : R) = 1 := rfl

theorem MonicQuot.ofBase_add {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} (a b : R) :
    MonicQuot.ofBase (c := c) (a + b) = MonicQuot.ofBase a + MonicQuot.ofBase b :=
  MonicQuot.ext fun i => by
    rw [MonicQuot.vec_ofBase, MonicQuot.vec_add, MonicQuot.vec_ofBase, MonicQuot.vec_ofBase]
    by_cases h : i.val = 0
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]

theorem MonicQuot.ofBase_neg {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} (a : R) :
    MonicQuot.ofBase (c := c) (-a) = -MonicQuot.ofBase a :=
  MonicQuot.ext fun i => by
    rw [MonicQuot.vec_ofBase, MonicQuot.vec_neg, MonicQuot.vec_ofBase]
    by_cases h : i.val = 0
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, neg_zero]

theorem MonicQuot.ofBase_mul {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} (a b : R) :
    MonicQuot.ofBase (c := c) (a * b) = MonicQuot.ofBase a * MonicQuot.ofBase b :=
  MonicQuot.ext fun i => by
    rw [MonicQuot.vec_ofBase, MonicQuot.vec_mul]
    calc (if i.val = 0 then a * b else 0)
        = sumFin (fun j : Fin (m + 1) => if j = 0 then (if i = 0 then a * b else 0) else 0) := by
          rw [sumFin_ite_eq 0 (fun _ => _)]
          by_cases hi : i = 0
          · subst hi; rw [ite_eq_left rfl]; change (if (0 : Nat) = 0 then a * b else 0) = a * b; rw [ite_eq_left rfl]
          · have hNe : i.val ≠ 0 := fun h => hi (Fin.ext h)
            rw [ite_eq_right hNe, ite_eq_right hi]
      _ = sumFin fun j : Fin (m + 1) => (MonicQuot.ofBase (c := c) a).toMat i j * (MonicQuot.ofBase b).vec j := by
          apply sumFin_congr; intro j
          rw [MonicQuot.toMat_ofBase a i j, MonicQuot.vec_ofBase]
          unfold ringMatSmul ringMatId
          by_cases hj : j = 0
          · subst hj; rw [ite_eq_left rfl]
            have h0Eq : (0 : Fin (m + 1)).val = 0 := rfl
            rw [ite_eq_left h0Eq]
            by_cases hi : i = 0
            · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
            · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]
          · have hNe : j.val ≠ 0 := fun h => hj (Fin.ext h)
            rw [ite_eq_right hj, ite_eq_right hNe, mul_zero]

/-- Canonical adjoined root `T` in `MonicQuot R m c = R[T]/(T^{m+1} + ∑ c_i T^i)`. -/
@[expose] def MonicQuot.gen {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} :
    MonicQuot R m c :=
  ⟨vectorOfFn fun i => companionMatrix c i 0⟩

private theorem MonicQuot.toMat_gen {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} :
    ∀ i j : Fin (m + 1), (MonicQuot.gen (c := c)).toMat i j = companionMatrix c i j := by
  apply companion_comm_unique c
  · exact evalAscMatrix_comm_base (companionMatrix c) _
  · intro _ _; rfl
  · intro i; rw [MonicQuot.toMat, evalAscMatrix_ofFn_col0]
    change (vectorOfFn fun k : Fin (m + 1) => companionMatrix c k 0) i = _
    exact vectorOfFn_apply _ i

private theorem MonicQuot.gen_pow_vec {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R} :
    (k : Nat) → ∀ i : Fin (m + 1), ((MonicQuot.gen (c := c)) ^ k).vec i = ringMatPow (companionMatrix c) k i 0
  | 0, i => by
      rw [pow_zero, MonicQuot.vec_one]
      change (if i.val = 0 then (1 : R) else 0) = if i = 0 then 1 else 0
      by_cases hi : i = 0
      · subst hi; rw [ite_eq_left rfl]; change (if (0 : Nat) = 0 then (1 : R) else 0) = 1; rw [ite_eq_left rfl]
      · have hNe : i.val ≠ 0 := fun h => hi (Fin.ext h)
        rw [ite_eq_right hNe, ite_eq_right hi]
  | k + 1, i => by
      rw [pow_succ, mul_comm, MonicQuot.vec_mul]
      change sumFin (fun j : Fin (m + 1) => (MonicQuot.gen (c := c)).toMat i j * ((MonicQuot.gen (c := c)) ^ k).vec j) =
        ringMatMul (ringMatPow (companionMatrix c) k) (companionMatrix c) i 0
      rw [ringMatPow_comm_base (companionMatrix c) k i 0]
      unfold ringMatMul
      apply sumFin_congr; intro j
      rw [MonicQuot.toMat_gen, MonicQuot.gen_pow_vec k j]

/-- Coordinate readout of `∑_{i : Fin (m+1)} ofBase (v i) * gen ^ i` in `MonicQuot R m c`. -/
theorem MonicQuot.sum_ofBase_gen_pow_vec {R : Type*} [CommRing R] {m : Nat} {c : Fin (m + 1) → R}
    (v : Fin (m + 1) → R) (r : Fin (m + 1)) :
    (sumFin fun i : Fin (m + 1) => MonicQuot.ofBase (c := c) (v i) * (MonicQuot.gen (c := c)) ^ i.val).vec r = v r := by
  have hSumVec : ∀ {k : Nat} (f : Fin k → MonicQuot R m c),
      (sumFin f).vec r = sumFin (fun j => (f j).vec r) := by
    intro k
    induction k with
    | zero => intro _; exact MonicQuot.vec_zero r
    | succ k ih =>
        intro f
        rw [sumFin_succ, sumFin_succ, MonicQuot.vec_add, ih (fun j => f j.succ)]
  rw [hSumVec]
  have hTerm : ∀ i : Fin (m + 1),
      (MonicQuot.ofBase (c := c) (v i) * (MonicQuot.gen (c := c)) ^ i.val).vec r =
        if i = r then v r else 0 := by
    intro i
    rw [MonicQuot.vec_mul]
    calc sumFin (fun j : Fin (m + 1) =>
          (MonicQuot.ofBase (c := c) (v i)).toMat r j * ((MonicQuot.gen (c := c)) ^ i.val).vec j)
        = sumFin (fun j : Fin (m + 1) => if j = r then v i * (if r.val = i.val then 1 else 0) else 0) := by
          apply sumFin_congr; intro j
          rw [MonicQuot.toMat_ofBase (v i) r j, MonicQuot.gen_pow_vec i.val j,
            companion_col0_pow c i.val (Nat.le_of_lt_succ i.isLt) j]
          unfold ringMatSmul ringMatId
          by_cases hj : j = r
          · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · rw [ite_eq_right (fun h => hj h.symm), ite_eq_right hj, mul_zero, zero_mul]
      _ = v i * (if r.val = i.val then 1 else 0) := sumFin_ite_eq r (fun _ => _)
      _ = if i = r then v r else 0 := by
          by_cases hir : i = r
          · subst hir; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · rw [ite_eq_right (fun h => hir (Fin.ext h.symm)), ite_eq_right hir, mul_zero]
  calc _ = sumFin (fun i : Fin (m + 1) => if i = r then v r else 0) := sumFin_congr hTerm
    _ = v r := sumFin_ite_eq r (fun _ => v r)

/-- The generator `T` of `MonicQuot R m c` satisfies `T^{m+1} + ∑ c_i T^i = 0`. -/
theorem MonicQuot.gen_is_root {R : Type*} [CommRing R] {m : Nat} (c : Fin (m + 1) → R) :
    (MonicQuot.gen (c := c)) ^ (m + 1) +
      sumFin (fun i : Fin (m + 1) => MonicQuot.ofBase (c := c) (c i) * (MonicQuot.gen (c := c)) ^ i.val) = 0 := by
  apply MonicQuot.ext; intro r
  rw [MonicQuot.vec_add, MonicQuot.vec_zero, MonicQuot.gen_pow_vec (m + 1) r,
    MonicQuot.sum_ofBase_gen_pow_vec c r]
  have hTop : ringMatPow (companionMatrix c) (m + 1) r 0 = -c r := by
    change ringMatMul (ringMatPow (companionMatrix c) m) (companionMatrix c) r 0 = -c r
    rw [ringMatPow_comm_base (companionMatrix c) m r 0]
    unfold ringMatMul
    calc sumFin (fun t : Fin (m + 1) => companionMatrix c r t * ringMatPow (companionMatrix c) m t 0)
        = sumFin (fun t : Fin (m + 1) =>
            if t = ⟨m, Nat.lt_succ_self m⟩ then companionMatrix c r ⟨m, Nat.lt_succ_self m⟩ else 0) := by
          apply sumFin_congr; intro t
          rw [companion_col0_pow c m (Nat.le_refl m) t]
          by_cases ht : t = ⟨m, Nat.lt_succ_self m⟩
          · subst ht; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
          · rw [ite_eq_right (fun h => ht (Fin.ext h)), ite_eq_right ht, mul_zero]
      _ = companionMatrix c r ⟨m, Nat.lt_succ_self m⟩ := sumFin_ite_eq ⟨m, Nat.lt_succ_self m⟩ (fun _ => _)
      _ = -c r := by unfold companionMatrix; rw [ite_eq_left rfl]
  rw [hTop]; ring1

/-! ## Section 3: Universal monic splitting ring and Bézout distinct-root units -/

set_option genInjectivity false in
/-- Non-degeneracy, ring-homomorphism and monic splitting laws for a universal splitting witness. -/
structure SplitWitnessLaws.{u} (R : Type u) [CommRing R] (n : Nat) (c : Fin n → R)
    (Carrier : Type u) [CommRing Carrier] (hom : R → Carrier) (roots : Fin n → Carrier) : Prop where
  /-- Non-degeneracy `1 ≠ 0` in `Carrier`. -/
  one_ne_zero : (1 : Carrier) ≠ 0
  /-- `hom` preserves `0`. -/
  hom_zero : hom 0 = 0
  /-- `hom` preserves `1`. -/
  hom_one : hom 1 = 1
  /-- `hom` preserves `+`. -/
  hom_add : ∀ a b, hom (a + b) = hom a + hom b
  /-- `hom` preserves `-`. -/
  hom_neg : ∀ a, hom (-a) = -hom a
  /-- `hom` preserves `*`. -/
  hom_mul : ∀ a b, hom (a * b) = hom a * hom b
  /-- Exact monic factorization: `hom (c i)` matches `newtonCoeff roots n _ i`. -/
  splits : ∀ i : Fin n, hom (c i) = newtonCoeff roots n (Nat.le_refl n) i.val

set_option genInjectivity false in
/-- Universal splitting ring over `[CommRing R]` for a monic degree-`n` polynomial `X^n + ∑ c_i X^i`. -/
structure SplitWitness.{u} (R : Type u) [CommRing R] (n : Nat) (c : Fin n → R) where
  /-- Extension commutative ring carrier. -/
  Carrier : Type u
  /-- `CommRing` structure on `Carrier`. -/
  commRing : CommRing Carrier
  /-- Ring homomorphism `R → Carrier`. -/
  hom : R → Carrier
  /-- The `n` universal roots in `Carrier`. -/
  roots : Fin n → Carrier
  /-- Non-degeneracy, ring-homomorphism and monic splitting laws for the witness. -/
  laws : @SplitWitnessLaws R _ n c Carrier commRing hom roots

namespace SplitWitness

/-- Non-degeneracy `1 ≠ 0` in `Carrier`. -/
theorem one_ne_zero {R : Type*} [CommRing R] {n : Nat} {c : Fin n → R} (W : SplitWitness R n c) :
    let := W.commRing; (1 : W.Carrier) ≠ 0 :=
  let := W.commRing; W.laws.one_ne_zero

/-- `hom` preserves `0`. -/
theorem hom_zero {R : Type*} [CommRing R] {n : Nat} {c : Fin n → R} (W : SplitWitness R n c) :
    let := W.commRing; W.hom 0 = 0 :=
  let := W.commRing; W.laws.hom_zero

/-- `hom` preserves `1`. -/
theorem hom_one {R : Type*} [CommRing R] {n : Nat} {c : Fin n → R} (W : SplitWitness R n c) :
    let := W.commRing; W.hom 1 = 1 :=
  let := W.commRing; W.laws.hom_one

/-- `hom` preserves `+`. -/
theorem hom_add {R : Type*} [CommRing R] {n : Nat} {c : Fin n → R} (W : SplitWitness R n c) :
    let := W.commRing; ∀ a b, W.hom (a + b) = W.hom a + W.hom b :=
  let := W.commRing; W.laws.hom_add

/-- `hom` preserves `-`. -/
theorem hom_neg {R : Type*} [CommRing R] {n : Nat} {c : Fin n → R} (W : SplitWitness R n c) :
    let := W.commRing; ∀ a, W.hom (-a) = -W.hom a :=
  let := W.commRing; W.laws.hom_neg

/-- `hom` preserves `*`. -/
theorem hom_mul {R : Type*} [CommRing R] {n : Nat} {c : Fin n → R} (W : SplitWitness R n c) :
    let := W.commRing; ∀ a b, W.hom (a * b) = W.hom a * W.hom b :=
  let := W.commRing; W.laws.hom_mul

/-- Exact monic factorization: `hom (c i)` matches `newtonCoeff roots n _ i`. -/
theorem splits {R : Type*} [CommRing R] {n : Nat} {c : Fin n → R} (W : SplitWitness R n c) :
    ∀ i : Fin n, W.hom (c i) = @newtonCoeff W.Carrier W.commRing n W.roots n (Nat.le_refl n) i.val :=
  let := W.commRing; W.laws.splits

end SplitWitness

/-- Downward Horner helper for synthetic division of a monic polynomial. -/
private def syntheticQuotDown {S : Type*} [CommRing S] {m : Nat} (c : Fin (m + 1) → S) (t : S) :
    (step : Nat) → step ≤ m → S
  | 0, _ => 1
  | s + 1, hs => c ⟨m - s, by omega0⟩ + t * syntheticQuotDown c t s (Nat.le_of_succ_le hs)

/-- Synthetic-division cofactor coefficients `q : Fin m → S` when `X^{m+1} + ∑ c_i X^i` has root `t : S`. -/
private def syntheticQuot {S : Type*} [CommRing S] {m : Nat} (c : Fin (m + 1) → S) (t : S)
    (k : Nat) (hk : k ≤ m) : S :=
  syntheticQuotDown c t (m - k) (by omega0)

private theorem syntheticQuot_rec {S : Type*} [CommRing S] {m : Nat} (c : Fin (m + 1) → S) (t : S) :
    (k : Nat) → (hk : k < m) →
      syntheticQuot c t k (Nat.le_of_lt hk) =
        c ⟨k + 1, Nat.succ_lt_succ hk⟩ + t * syntheticQuot c t (k + 1) hk := by
  intro k hk
  unfold syntheticQuot
  have hDiff : m - k = (m - (k + 1)) + 1 := by omega0
  have hEq : ∀ (d1 d2 : Nat) (h1 : d1 ≤ m) (h2 : d2 ≤ m), d1 = d2 →
      syntheticQuotDown c t d1 h1 = syntheticQuotDown c t d2 h2 := by
    intro d1 d2 _ _ h; subst h; rfl
  rw [hEq (m - k) ((m - (k + 1)) + 1) (by omega0) (by omega0) hDiff]
  change c ⟨m - (m - (k + 1)), by omega0⟩ + t * syntheticQuotDown c t (m - (k + 1)) (by omega0) =
    c ⟨k + 1, Nat.succ_lt_succ hk⟩ + t * syntheticQuotDown c t (m - (k + 1)) (by omega0)
  congr 1
  congr 1; exact Fin.ext (by change m - (m - (k + 1)) = k + 1; omega0)

private theorem syntheticQuot_top {S : Type*} [CommRing S] {m : Nat} (c : Fin (m + 1) → S) (t : S) :
    syntheticQuot c t m (Nat.le_refl m) = 1 := by
  unfold syntheticQuot
  have h0 : m - m = 0 := by omega0
  have hEq : ∀ (d : Nat) (h : d ≤ m), d = 0 → syntheticQuotDown c t d h = 1 := by
    intro d _ h; subst h; rfl
  exact hEq (m - m) (by omega0) h0

private theorem syntheticQuot_zero_mul {S : Type*} [CommRing S] {m : Nat} (c : Fin (m + 1) → S) (t : S)
    (hRoot : t ^ (m + 1) + sumFin (fun i : Fin (m + 1) => c i * t ^ i.val) = 0) :
    -(t * syntheticQuot c t 0 (Nat.zero_le m)) = c 0 := by
  -- By induction on `k ≤ m`: `t^(k+1) * q_k = t^(m+1) + ∑_{j=k+1}^m c_j t^j`.
  have hTailSum : ∀ (k : Nat) (hk : k ≤ m),
      t ^ (k + 1) * syntheticQuot c t k hk =
        t ^ (m + 1) + sumFin (fun j : Fin (m + 1) => if k < j.val then c j * t ^ j.val else 0) := by
    -- Downward induction on `d = m - k`!
    have hDown : ∀ (d : Nat) (hd : d ≤ m),
        t ^ (m - d + 1) * syntheticQuot c t (m - d) (by omega0) =
          t ^ (m + 1) + sumFin (fun j : Fin (m + 1) => if m - d < j.val then c j * t ^ j.val else 0) := by
      intro d
      induction d with
      | zero =>
          intro _
          have hSub : m - 0 = m := Nat.sub_zero m
          have hQ : syntheticQuot c t (m - 0) (by omega0) = 1 := by
            have hE : ∀ (a : Nat) (ha : a ≤ m), a = m → syntheticQuot c t a ha = 1 := by
              intro a ha heq; subst heq; exact syntheticQuot_top c t
            exact hE (m - 0) (by omega0) hSub
          rw [hQ, mul_one, hSub]
          have hZ : sumFin (fun j : Fin (m + 1) => if m < j.val then c j * t ^ j.val else 0) = 0 := by
            apply sumFin_zero'; intro j; rw [ite_eq_right (by omega0 : ¬m < j.val)]
          rw [hZ, add_zero]
      | succ d ih =>
          intro hd
          have hStep := syntheticQuot_rec c t (m - (d + 1)) (by omega0)
          have hPlus : m - (d + 1) + 1 = m - d := by omega0
          have hRec := ih (Nat.le_of_succ_le hd)
          have hQNext : syntheticQuot c t (m - (d + 1) + 1) (by omega0) = syntheticQuot c t (m - d) (by omega0) := by
            have hE : ∀ (a b : Nat) (ha : a ≤ m) (hb : b ≤ m), a = b →
                syntheticQuot c t a ha = syntheticQuot c t b hb := by
              intro a b _ _ heq; subst heq; rfl
            exact hE _ _ _ _ hPlus
          rw [hStep, hQNext]
          have hPow : t ^ (m - (d + 1) + 1) *
                (c ⟨m - (d + 1) + 1, by omega0⟩ + t * syntheticQuot c t (m - d) (by omega0)) =
              c ⟨m - d, by omega0⟩ * t ^ (m - d) + t ^ (m - d + 1) * syntheticQuot c t (m - d) (by omega0) := by
            have hIdx : (⟨m - (d + 1) + 1, by omega0⟩ : Fin (m + 1)) = ⟨m - d, by omega0⟩ := Fin.ext hPlus
            rw [hIdx, hPlus, pow_succ]; ring1
          rw [hPow, hRec]
          have hAddTerm : c ⟨m - d, by omega0⟩ * t ^ (m - d) +
              sumFin (fun j : Fin (m + 1) => if m - d < j.val then c j * t ^ j.val else 0) =
              sumFin (fun j : Fin (m + 1) => if m - (d + 1) < j.val then c j * t ^ j.val else 0) := by
            have hSubLt : m - d < m + 1 := by omega0
            rw [← sumFin_ite_eq ⟨m - d, hSubLt⟩ (fun _ => c ⟨m - d, hSubLt⟩ * t ^ (m - d)), ← sumFin_add]
            apply sumFin_congr; intro j
            by_cases hjEq : j = ⟨m - d, hSubLt⟩
            · subst hjEq
              have hNot : ¬(m - d < (⟨m - d, hSubLt⟩ : Fin (m + 1)).val) := by
                change ¬(m - d < m - d); omega0
              have hLt : m - (d + 1) < (⟨m - d, hSubLt⟩ : Fin (m + 1)).val := by
                change m - (d + 1) < m - d; omega0
              rw [ite_eq_left rfl, ite_eq_right hNot, ite_eq_left hLt, add_zero]
            · rw [ite_eq_right hjEq, zero_add]
              have hNe : j.val ≠ m - d := fun hv => hjEq (Fin.ext hv)
              by_cases hgt : m - d < j.val
              · rw [ite_eq_left hgt, ite_eq_left (by omega0 : m - (d + 1) < j.val)]
              · rw [ite_eq_right hgt, ite_eq_right (by omega0 : ¬m - (d + 1) < j.val)]
          calc c ⟨m - d, by omega0⟩ * t ^ (m - d) +
                (t ^ (m + 1) + sumFin (fun j : Fin (m + 1) => if m - d < j.val then c j * t ^ j.val else 0))
              = t ^ (m + 1) + (c ⟨m - d, by omega0⟩ * t ^ (m - d) +
                sumFin (fun j : Fin (m + 1) => if m - d < j.val then c j * t ^ j.val else 0)) := by ring1
            _ = _ := by rw [hAddTerm]
    intro k hk
    have hD := hDown (m - k) (by omega0)
    have hSub : m - (m - k) = k := by omega0
    have hQ : syntheticQuot c t (m - (m - k)) (by omega0) = syntheticQuot c t k hk := by
      have hE : ∀ (a : Nat) (ha : a ≤ m), a = k → syntheticQuot c t a ha = syntheticQuot c t k hk := by
        intro a _ heq; subst heq; rfl
      exact hE _ _ hSub
    rw [hQ, hSub] at hD; exact hD
  have h0 := hTailSum 0 (Nat.zero_le m)
  rw [pow_one] at h0
  have hSplit0 : sumFin (fun j : Fin (m + 1) => c j * t ^ j.val) =
      c 0 + sumFin (fun j : Fin (m + 1) => if 0 < j.val then c j * t ^ j.val else 0) := by
    rw [sumFin_succ, sumFin_succ]
    change c 0 * t ^ 0 + sumFin (fun j : Fin m => c j.succ * t ^ j.succ.val) =
      c 0 + ((if 0 < (0 : Nat) then c 0 * t ^ 0 else 0) +
        sumFin (fun j : Fin m => if 0 < j.succ.val then c j.succ * t ^ j.succ.val else 0))
    rw [pow_zero, mul_one, ite_eq_right (Nat.not_lt_zero 0), zero_add]
    congr 1
  rw [hSplit0] at hRoot
  calc -(t * syntheticQuot c t 0 (Nat.zero_le m))
      = -(t ^ (m + 1) + sumFin (fun j : Fin (m + 1) => if 0 < j.val then c j * t ^ j.val else 0)) := by rw [h0]
    _ = c 0 - (t ^ (m + 1) +
          (c 0 + sumFin (fun j : Fin (m + 1) => if 0 < j.val then c j * t ^ j.val else 0))) := by ring1
    _ = c 0 - 0 := by rw [hRoot]
    _ = c 0 := by ring1

private theorem buildUniversalSplit_step_splits.{u} {m : Nat} {R : Type u} [CommRing R]
    (c : Fin (m + 1) → R)
    (recW : SplitWitness (MonicQuot R m c) m
      (fun i => syntheticQuot (fun j => MonicQuot.ofBase (c := c) (c j))
        (MonicQuot.gen (c := c)) i.val (Nat.le_of_lt i.isLt))) :
    let := recW.commRing
    ∀ i : Fin (m + 1),
      recW.hom (MonicQuot.ofBase (c := c) (c i)) =
        newtonCoeff (fun j : Fin (m + 1) =>
          if hj : j.val < m then recW.roots ⟨j.val, hj⟩ else recW.hom (MonicQuot.gen (c := c)))
          (m + 1) (Nat.le_refl (m + 1)) i.val := by
  dsimp only
  let := recW.commRing
  let S := MonicQuot R m c
  let t : S := MonicQuot.gen (c := c)
  let cS : Fin (m + 1) → S := fun i => MonicQuot.ofBase (c := c) (c i)
  let q : Fin m → S := fun i => syntheticQuot cS t i.val (Nat.le_of_lt i.isLt)
  let allRoots : Fin (m + 1) → recW.Carrier := fun i =>
    if hi : i.val < m then recW.roots ⟨i.val, hi⟩ else recW.hom t
  intro i
  change recW.hom (cS i) = newtonCoeff allRoots (m + 1) (Nat.le_refl (m + 1)) i.val
  have hPrefix : ∀ (s : Nat) (hs : s ≤ m) (k : Nat),
      newtonCoeff allRoots s (Nat.le_succ_of_le hs) k = newtonCoeff recW.roots s hs k := by
    intro s
    induction s with
    | zero => intro _ _; rfl
    | succ s ihs =>
        intro hs k
        have hRootEq : allRoots ⟨s, Nat.lt_succ_of_lt hs⟩ = recW.roots ⟨s, hs⟩ := by
          dsimp only [allRoots]; rw [dite_eq_left (Nat.lt_of_succ_le hs)]
        cases k with
        | zero =>
            unfold newtonCoeff
            rw [hRootEq, ihs (Nat.le_of_succ_le hs) 0]
        | succ k' =>
            unfold newtonCoeff
            rw [hRootEq, ihs (Nat.le_of_succ_le hs) k', ihs (Nat.le_of_succ_le hs) (k' + 1)]
  have hTopRoot : allRoots ⟨m, Nat.lt_succ_self m⟩ = recW.hom t := by
    dsimp only [allRoots]; rw [dite_eq_right (Nat.lt_irrefl m)]
  rcases i with ⟨iv, hiv⟩
  cases iv with
  | zero =>
      unfold newtonCoeff
      rw [hTopRoot, hPrefix m (Nat.le_refl m) 0]
      have hRoot0 := syntheticQuot_zero_mul cS t (MonicQuot.gen_is_root c)
      change recW.hom (cS 0) = _
      rw [← hRoot0, recW.hom_neg, recW.hom_mul]
      cases m with
      | zero =>
          have hQ0 : syntheticQuot cS t 0 (Nat.zero_le 0) = 1 := syntheticQuot_top cS t
          rw [hQ0, recW.hom_one]; change -(recW.hom t * 1) = -(recW.hom t) * 1; ring1
      | succ m' =>
          have hRec0 := recW.splits ⟨0, Nat.zero_lt_succ m'⟩
          change -(recW.hom t * recW.hom (q ⟨0, Nat.zero_lt_succ m'⟩)) = _
          rw [hRec0]; ring1
  | succ iv' =>
      unfold newtonCoeff
      rw [hTopRoot, hPrefix m (Nat.le_refl m) iv', hPrefix m (Nat.le_refl m) (iv' + 1)]
      have hivLt : iv' < m := Nat.lt_of_succ_lt_succ hiv
      have hStep := syntheticQuot_rec cS t iv' hivLt
      have hRecI := recW.splits ⟨iv', hivLt⟩
      change recW.hom (cS ⟨iv' + 1, hiv⟩) = _
      have hSolve : cS ⟨iv' + 1, hiv⟩ = q ⟨iv', hivLt⟩ - t * syntheticQuot cS t (iv' + 1) hivLt := by
        dsimp only [q]
        calc cS ⟨iv' + 1, hiv⟩ = (cS ⟨iv' + 1, hiv⟩ + t * syntheticQuot cS t (iv' + 1) hivLt) -
              t * syntheticQuot cS t (iv' + 1) hivLt := by ring1
          _ = syntheticQuot cS t iv' (Nat.le_of_lt hivLt) - t * syntheticQuot cS t (iv' + 1) hivLt := by
              rw [← hStep]
      rw [hSolve]
      have hSub : ∀ x y : S, recW.hom (x - y) = recW.hom x - recW.hom y := fun x y => by
        have h1 : x - y = x + -y := by ring1
        have h2 : recW.hom x + -recW.hom y = recW.hom x - recW.hom y := by ring1
        rw [h1, recW.hom_add, recW.hom_neg, h2]
      rw [hSub, recW.hom_mul, hRecI]
      by_cases hNext : iv' + 1 < m
      · have hRecN := recW.splits ⟨iv' + 1, hNext⟩
        change newtonCoeff recW.roots m (Nat.le_refl m) iv' -
            recW.hom t * recW.hom (q ⟨iv' + 1, hNext⟩) = _
        rw [hRecN]
      · have hEqM : iv' + 1 = m := by omega0
        have hQT : syntheticQuot cS t (iv' + 1) hivLt = 1 := by
          have hE : ∀ (a : Nat) (ha : a ≤ m), a = m → syntheticQuot cS t a ha = 1 := by
            intro a _ heq; subst heq; exact syntheticQuot_top cS t
          exact hE _ _ hEqM
        rw [hQT, recW.hom_one, hEqM, newtonCoeff_diag]

/-- Construct a universal splitting ring `SplitWitness R n c` for any monic degree-`n`
polynomial over `[CommRing R]` with `1 ≠ 0`. -/
def buildUniversalSplit.{u} :
    (n : Nat) → {R : Type u} → [CommRing R] → ((1 : R) ≠ 0) → (c : Fin n → R) → SplitWitness R n c
  | 0, R, instR, h1, _ =>
      { Carrier := R
        commRing := instR
        hom := id
        roots := fun i => Fin.elim0 i
        laws :=
          { one_ne_zero := h1
            hom_zero := rfl
            hom_one := rfl
            hom_add := fun _ _ => rfl
            hom_neg := fun _ => rfl
            hom_mul := fun _ _ => rfl
            splits := fun i => Fin.elim0 i } }
  | m + 1, R, _, h1, c =>
      let S := MonicQuot R m c
      let t : S := MonicQuot.gen (c := c)
      let cS : Fin (m + 1) → S := fun i => MonicQuot.ofBase (c := c) (c i)
      let q : Fin m → S := fun i => syntheticQuot cS t i.val (Nat.le_of_lt i.isLt)
      let recW := buildUniversalSplit m (R := S) (MonicQuot.one_ne_zero (c := c) h1) q
      let := recW.commRing
      let fullHom : R → recW.Carrier := fun r => recW.hom (MonicQuot.ofBase (c := c) r)
      let allRoots : Fin (m + 1) → recW.Carrier := fun i =>
        if hi : i.val < m then recW.roots ⟨i.val, hi⟩ else recW.hom t
      { Carrier := recW.Carrier
        commRing := recW.commRing
        hom := fullHom
        roots := allRoots
        laws :=
          { one_ne_zero := recW.one_ne_zero
            hom_zero := by change recW.hom (MonicQuot.ofBase (0 : R)) = 0; rw [MonicQuot.ofBase_zero, recW.hom_zero]
            hom_one := by change recW.hom (MonicQuot.ofBase (1 : R)) = 1; rw [MonicQuot.ofBase_one, recW.hom_one]
            hom_add := fun a b => by
              change recW.hom (MonicQuot.ofBase (a + b)) = _
              rw [MonicQuot.ofBase_add, recW.hom_add]
            hom_neg := fun a => by
              change recW.hom (MonicQuot.ofBase (-a)) = _
              rw [MonicQuot.ofBase_neg, recW.hom_neg]
            hom_mul := fun a b => by
              change recW.hom (MonicQuot.ofBase (a * b)) = _
              rw [MonicQuot.ofBase_mul, recW.hom_mul]
            splits := buildUniversalSplit_step_splits c recW } }

/-- **Bézout unit theorem**: if a monic polynomial `P(X) = ∏ (X - r_i)` over `[CommRing W]`
satisfies `U(r_a) * P(r_a) + V(r_a) * P'(r_a) = 1` at `r_a` (with `P'(r_a) = ∏_{b ≠ a} (r_a - r_b)`),
then every difference `r_a - r_b` (`a ≠ b`) is a unit in `W`. -/
theorem root_diff_unit_of_deriv_unit {W : Type*} [CommRing W] {n : Nat}
    (r : Fin n → W) {a b : Fin n} (hab : a ≠ b)
    (v : W) (hv : v * ringProdFin (fun k : Fin n => if k = a then 1 else r a - r k) = 1) :
    ∃ inv : W, inv * (r a - r b) = 1 := by
  have hFactor : ringProdFin (fun k : Fin n => if k = a then 1 else r a - r k) =
      (r a - r b) * ringProdFin (fun k : Fin n => if k = a ∨ k = b then 1 else r a - r k) := by
    have hGen : ∀ {m : Nat} (f g : Fin m → W) (idx : Fin m) (val : W),
        f idx = val → g idx = 1 → (∀ k, k ≠ idx → f k = g k) → ringProdFin f = val * ringProdFin g := by
      intro m
      induction m with
      | zero => intro _ _ idx; exact Fin.elim0 idx
      | succ m ih =>
          intro f g idx val hfI hgI hOther
          rcases idx with ⟨iv, hiv⟩
          cases iv with
          | zero =>
              have h0 : (⟨0, hiv⟩ : Fin (m + 1)) = 0 := rfl
              change f 0 * ringProdFin (fun k => f k.succ) = val * (g 0 * ringProdFin (fun k => g k.succ))
              rw [h0] at hfI hgI
              rw [hfI, hgI, one_mul]
              congr 1
              apply ringProdFin_congr; intro k
              exact hOther k.succ (fun h => Nat.noConfusion (congrArg Fin.val h))
          | succ iv' =>
              change f 0 * ringProdFin (fun k => f k.succ) = val * (g 0 * ringProdFin (fun k => g k.succ))
              have h0 := hOther 0 (fun h => Nat.noConfusion (congrArg Fin.val h))
              have hRec := ih (fun k => f k.succ) (fun k => g k.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ val
                hfI hgI (fun k hk => hOther k.succ (fun h => hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))
              rw [h0, hRec]; ring1
    apply hGen _ _ b (r a - r b)
    · rw [ite_eq_right (fun h => hab h.symm)]
    · rw [ite_eq_left (Or.inr rfl)]
    · intro k hkb
      by_cases hka : k = a
      · rw [ite_eq_left hka, ite_eq_left (Or.inl hka)]
      · rw [ite_eq_right hka, ite_eq_right (fun h => h.elim hka hkb)]
  refine ⟨v * ringProdFin (fun k : Fin n => if k = a ∨ k = b then 1 else r a - r k), ?_⟩
  rw [hFactor] at hv
  calc (v * ringProdFin (fun k : Fin n => if k = a ∨ k = b then 1 else r a - r k)) * (r a - r b)
      = v * ((r a - r b) * ringProdFin (fun k : Fin n => if k = a ∨ k = b then 1 else r a - r k)) := by ring1
    _ = 1 := hv

/-- Formal derivative of `∏_{k : Fin n} (X - r k)` evaluated at `r a` equals `∏_{k ≠ a} (r a - r k)`. -/
theorem eval_deriv_newtonCoeff_at_root {W : Type*} [CommRing W] {n : Nat}
    (r : Fin n → W) (a : Fin n) :
    (n : W) * (r a) ^ (n - 1) +
      sumFin (fun i : Fin n =>
        (i.val : W) * newtonCoeff r n (Nat.le_refl n) i.val * (r a) ^ (i.val - 1)) =
      ringProdFin (fun k : Fin n => if k = a then 1 else r a - r k) := by
  -- Prove for general `m ≤ n` by induction on `m`!
  have hGen : ∀ (m : Nat) (hm : m ≤ n) (x : W),
      sumFin (fun i : Fin (m + 1) =>
          (i.val : W) * newtonCoeff r m hm i.val * x ^ (i.val - 1)) =
        sumFin (fun j : Fin m =>
          ringProdFin fun k : Fin m => if k = j then 1 else x - r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩) := by
    intro m
    induction m with
    | zero =>
        intro _ x
        rw [sumFin_succ]
        change ((0 : Nat) : W) * _ * _ + 0 = 0
        rw [Nat.cast_zero, zero_mul, zero_mul, add_zero]
    | succ m ih =>
        intro hm x
        let hm' := Nat.le_of_succ_le hm
        let rm : W := r ⟨m, hm⟩
        -- Split LHS at `i = 0` (`0 * ... = 0`) and apply `newtonCoeff (m+1)` recurrence!
        rw [sumFin_succ]
        have h0 : ((0 : Fin (m + 2)).val : W) * newtonCoeff r (m + 1) hm (0 : Fin (m + 2)).val *
            x ^ ((0 : Fin (m + 2)).val - 1) = 0 := by
          change ((0 : Nat) : W) * _ * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
        rw [h0, zero_add]
        -- Rewrite `(i.val + 1) * (c_i - rm * c_{i+1}) * x^i`
        -- as `c_i * x^i + i * c_i * x^i - rm * (i + 1) * c_{i+1} * x^i`.
        have hSplit : sumFin (fun i : Fin (m + 1) =>
              ((i.val + 1 : Nat) : W) * newtonCoeff r (m + 1) hm (i.val + 1) * x ^ i.val) =
            sumFin (fun i : Fin (m + 1) => newtonCoeff r m hm' i.val * x ^ i.val) +
            (x - rm) * sumFin (fun i : Fin (m + 1) =>
              (i.val : W) * newtonCoeff r m hm' i.val * x ^ (i.val - 1)) := by
          have hShift : sumFin (fun i : Fin (m + 1) =>
                ((i.val + 1 : Nat) : W) * newtonCoeff r m hm' (i.val + 1) * x ^ i.val) =
              sumFin (fun i : Fin (m + 1) =>
                (i.val : W) * newtonCoeff r m hm' i.val * x ^ (i.val - 1)) := by
            have hSplitLast : ∀ {t : Nat} (f : Fin (t + 1) → W),
                sumFin f = sumFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
                  f ⟨t, Nat.lt_succ_self t⟩ := by
              intro t
              induction t with
              | zero => intro f; rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
              | succ t iht =>
                  intro f
                  rw [sumFin_succ, iht (fun i => f i.succ),
                    sumFin_succ (fun i : Fin (t + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
                  change f 0 + (sumFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
                      f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩) =
                    (f 0 + sumFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩)) +
                      f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
                  ring1
            rw [hSplitLast (fun i : Fin (m + 1) =>
                ((i.val + 1 : Nat) : W) * newtonCoeff r m hm' (i.val + 1) * x ^ i.val),
              newtonCoeff_gt r m hm' (m + 1) (Nat.lt_succ_self m), mul_zero, zero_mul, add_zero,
              sumFin_succ (fun i : Fin (m + 1) => (i.val : W) * newtonCoeff r m hm' i.val * x ^ (i.val - 1))]
            have hZ0 : ((0 : Fin (m + 1)).val : W) * newtonCoeff r m hm' (0 : Fin (m + 1)).val *
                x ^ ((0 : Fin (m + 1)).val - 1) = 0 := by
              change ((0 : Nat) : W) * _ * _ = 0; rw [Nat.cast_zero, zero_mul, zero_mul]
            rw [hZ0, zero_add]; rfl
          have hMulX : x * sumFin (fun i : Fin (m + 1) => (i.val : W) * newtonCoeff r m hm' i.val * x ^ (i.val - 1)) =
              sumFin (fun i : Fin (m + 1) => (i.val : W) * newtonCoeff r m hm' i.val * x ^ i.val) := by
            rw [← sumFin_mul_left]
            apply sumFin_congr; intro i
            rcases i with ⟨iv, hiv⟩
            cases iv with
            | zero =>
                change x * (((0 : Nat) : W) * _ * _) = ((0 : Nat) : W) * _ * _
                rw [Nat.cast_zero, zero_mul, zero_mul, mul_zero, zero_mul]
            | succ iv' =>
                change x * (((iv' + 1 : Nat) : W) * newtonCoeff r m hm' (iv' + 1) * x ^ iv') =
                  ((iv' + 1 : Nat) : W) * newtonCoeff r m hm' (iv' + 1) * x ^ (iv' + 1)
                rw [pow_succ]; ring1
          calc sumFin (fun i : Fin (m + 1) =>
                ((i.val + 1 : Nat) : W) * newtonCoeff r (m + 1) hm (i.val + 1) * x ^ i.val)
              = sumFin (fun i : Fin (m + 1) =>
                  (newtonCoeff r m hm' i.val * x ^ i.val + (i.val : W) * newtonCoeff r m hm' i.val * x ^ i.val) +
                  (-(rm) * (((i.val + 1 : Nat) : W) * newtonCoeff r m hm' (i.val + 1) * x ^ i.val))) := by
                apply sumFin_congr; intro i
                change ((i.val + 1 : Nat) : W) *
                  (newtonCoeff r m hm' i.val - rm * newtonCoeff r m hm' (i.val + 1)) * x ^ i.val = _
                rw [Nat.cast_succ]; ring1
            _ = sumFin (fun i : Fin (m + 1) => newtonCoeff r m hm' i.val * x ^ i.val) +
                sumFin (fun i : Fin (m + 1) => (i.val : W) * newtonCoeff r m hm' i.val * x ^ i.val) +
                (-(rm) * sumFin (fun i : Fin (m + 1) =>
                  ((i.val + 1 : Nat) : W) * newtonCoeff r m hm' (i.val + 1) * x ^ i.val)) := by
                rw [sumFin_add, sumFin_add, sumFin_mul_left]
            _ = _ := by rw [← hMulX, hShift]; ring1
        have hGoal : sumFin (fun i : Fin (m + 1) =>
              ((i.succ.val : Nat) : W) * newtonCoeff r (m + 1) hm i.succ.val * x ^ (i.succ.val - 1)) =
            sumFin (fun i : Fin (m + 1) =>
              ((i.val + 1 : Nat) : W) * newtonCoeff r (m + 1) hm (i.val + 1) * x ^ i.val) := rfl
        rw [hGoal, hSplit, eval_newtonCoeff r m hm' x, ih hm' x]
        -- Compare with RHS split at `j = m`!
        have hSplitLast : ∀ {t : Nat} (f : Fin (t + 1) → W),
            sumFin f = sumFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨t, Nat.lt_succ_self t⟩ := by
          intro t
          induction t with
          | zero => intro f; rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
          | succ t iht =>
              intro f
              rw [sumFin_succ, iht (fun i => f i.succ),
                sumFin_succ (fun i : Fin (t + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
              change f 0 + (sumFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
                  f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩) =
                (f 0 + sumFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩)) +
                  f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
              ring1
        have hProdLast : ∀ {t : Nat} (f : Fin (t + 1) → W),
            ringProdFin f =
              ringProdFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) *
                f ⟨t, Nat.lt_succ_self t⟩ := by
          intro t
          induction t with
          | zero => intro f; change f 0 * 1 = 1 * f 0; ring1
          | succ t iht =>
              intro f
              change f 0 * ringProdFin (fun i : Fin (t + 1) => f i.succ) =
                (f 0 * ringProdFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩)) *
                  f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
              rw [iht (fun i => f i.succ), mul_assoc]; rfl
        rw [hSplitLast, hProdLast]
        have hLastTerm : ringProdFin (fun k : Fin m =>
              if (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ then (1 : W)
              else x - r ⟨k.val, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt k.isLt) hm⟩) *
            (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ then (1 : W) else x - r ⟨m, hm⟩) =
            ringProdFin (fun k : Fin m => x - r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm'⟩) := by
          rw [ite_eq_left rfl, mul_one]
          apply ringProdFin_congr; intro k
          rw [ite_eq_right (fun h => Nat.ne_of_lt k.isLt (@congrArg (Fin (m + 1)) Nat _ _ Fin.val h))]
        rw [hLastTerm, add_comm]
        congr 1
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j
        rw [hProdLast]
        have hLastNe : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h =>
          Nat.ne_of_gt j.isLt (@congrArg (Fin (m + 1)) Nat _ _ Fin.val h)
        rw [ite_eq_right hLastNe, mul_comm]
        congr 1
        apply ringProdFin_congr; intro k
        by_cases hkj : k = j
        · subst hkj; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hNe : (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) ≠ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := fun h =>
            hkj (Fin.ext (@congrArg (Fin (m + 1)) Nat _ _ Fin.val h))
          rw [ite_eq_right hkj, ite_eq_right hNe]
  -- Evaluate `hGen n (Nat.le_refl n) (r a)`:
  have hAt := hGen n (Nat.le_refl n) (r a)
  -- Split LHS at `i = n` (using `newtonCoeff_diag`!)
  have hSplitLast : ∀ {t : Nat} (f : Fin (t + 1) → W),
      sumFin f = sumFin (fun i : Fin t => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨t, Nat.lt_succ_self t⟩ := by
    intro t
    induction t with
    | zero => intro f; rw [sumFin_succ]; change f 0 + 0 = 0 + f 0; ring1
    | succ t iht =>
        intro f
        rw [sumFin_succ, iht (fun i => f i.succ),
          sumFin_succ (fun i : Fin (t + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
        change f 0 + (sumFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩) +
            f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩) =
          (f 0 + sumFin (fun i : Fin t => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩)) +
            f ⟨t + 1, Nat.lt_succ_self (t + 1)⟩
        ring1
  rw [hSplitLast, newtonCoeff_diag r n (Nat.le_refl n), mul_one, add_comm] at hAt
  rw [hAt]
  -- On RHS, every `j ≠ a` has factor `r a - r a = 0`!
  calc sumFin (fun j : Fin n => ringProdFin fun k : Fin n => if k = j then 1 else r a - r k)
      = sumFin (fun j : Fin n =>
          if j = a then ringProdFin (fun k : Fin n => if k = a then 1 else r a - r k) else 0) := by
        apply sumFin_congr; intro j
        by_cases hja : j = a
        · subst hja; rw [ite_eq_left rfl]
        · rw [ite_eq_right hja]
          -- Show `prodFin` containing a `0` entry (at `k = a`) equals `0`!
          have hProdZero : ∀ {m : Nat} (f : Fin m → W) (idx : Fin m), f idx = 0 → ringProdFin f = 0 := by
            intro m
            induction m with
            | zero => intro _ idx; exact Fin.elim0 idx
            | succ m ihm =>
                intro f idx h0
                rcases idx with ⟨iv, hiv⟩
                cases iv with
                | zero =>
                    have hZ : f 0 = 0 := h0
                    change f 0 * ringProdFin (fun k => f k.succ) = 0; rw [hZ, zero_mul]
                | succ iv' =>
                    change f 0 * ringProdFin (fun k => f k.succ) = 0
                    rw [ihm (fun k => f k.succ) ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩ h0, mul_zero]
          apply hProdZero _ a
          rw [ite_eq_right (fun h => hja h.symm)]; ring1
    _ = ringProdFin (fun k : Fin n => if k = a then 1 else r a - r k) := sumFin_ite_eq a (fun _ => _)

end Purelib.Algebra.Galois

end
