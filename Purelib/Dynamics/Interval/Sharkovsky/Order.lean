module

import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# The Sharkovsky order on positive natural numbers

Defines the executable 2-adic decomposition `n = 2^r * q` (`q` odd) and the
strict Sharkovsky order `SharkovskyGt m n` (`m ▷ n`):

```text
3 ▷ 5 ▷ 7 ▷ 9 ▷ ... ▷ 2·3 ▷ 2·5 ▷ ... ▷ 2^r·(2k+1) ▷ ... ▷ 8 ▷ 4 ▷ 2 ▷ 1.
```

Proves decidability, irreflexivity, transitivity, total trichotomy on positive
naturals, doubling invariance `m ▷ n ↔ 2*m ▷ 2*n`, and dominance of `3` over
every positive `n ≠ 3`, entirely constructively without `propext`.
-/

public section
namespace Purelib.Dynamics.Interval.Sharkovsky

open Purelib.Data

/-- Fuel-bounded 2-adic factorization returning `(r, q)` with `2^r * q = n`. -/
@[expose] def factorTwoAux : Nat → Nat → Nat × Nat
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n = 0 then (0, 0)
    else if n % 2 = 0 then
      let p := factorTwoAux fuel (n / 2)
      (p.1 + 1, p.2)
    else
      (0, n)

/-- Canonical 2-adic factorization `factorTwo n = (r, q)` with `2^r * q = n` and `q` odd for `n > 0`. -/
@[expose] def factorTwo (n : Nat) : Nat × Nat := factorTwoAux n n

/-- The 2-adic valuation `v_2(n)`. -/
@[expose] def twoValuation (n : Nat) : Nat := (factorTwo n).1

/-- The odd part of `n`. -/
@[expose] def oddPart (n : Nat) : Nat := (factorTwo n).2

private theorem two_mul_div_of_mod_zero {n : Nat} (hMod : n % 2 = 0) : 2 * (n / 2) = n := by
  have h := Nat.Division.mod_add_div n 2
  rw [hMod, Nat.zero_add] at h
  exact h

private theorem factorTwoAux_spec : (fuel n : Nat) → 0 < n → n ≤ fuel →
    2 ^ (factorTwoAux fuel n).1 * (factorTwoAux fuel n).2 = n ∧
    (factorTwoAux fuel n).2 % 2 = 1 ∧
    0 < (factorTwoAux fuel n).2
  | 0, n, hPos, hLe => by omega0
  | fuel + 1, n, hPos, hLe => by
    have hNe : n ≠ 0 := by omega0
    dsimp only [factorTwoAux]
    rw [ite_eq_right hNe]
    split
    · rename_i hEven
      have hHalf : 2 * (n / 2) = n := two_mul_div_of_mod_zero hEven
      have hHalfPos : 0 < n / 2 := by
        cases hQ : n / 2 with
        | zero => rw [hQ] at hHalf; omega0
        | succ _ => exact Nat.zero_lt_succ _
      have hHalfLe : n / 2 ≤ fuel := by
        generalize n / 2 = q at hHalf
        omega0
      have ⟨hEq, hOdd, hQPos⟩ := factorTwoAux_spec fuel (n / 2) hHalfPos hHalfLe
      refine ⟨?_, hOdd, hQPos⟩
      change 2 ^ ((factorTwoAux fuel (n / 2)).1 + 1) * (factorTwoAux fuel (n / 2)).2 = n
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ (factorTwoAux fuel (n / 2)).1) 2, Nat.mul_assoc, hEq, hHalf]
    · rename_i hNotEven
      refine ⟨?_, ?_, hPos⟩
      · change 2 ^ 0 * n = n
        rw [Nat.pow_zero, Nat.one_mul]
      · have hLt : n % 2 < 2 := Nat.mod_lt n (by decide)
        change n % 2 = 1
        omega0

/-- `2 ^ (factorTwo n).1 * (factorTwo n).2 = n` for every `n > 0`. -/
theorem factorTwo_spec {n : Nat} (pos : 0 < n) :
    2 ^ (factorTwo n).1 * (factorTwo n).2 = n :=
  (factorTwoAux_spec n n pos (Nat.le_refl n)).1

/-- `(factorTwo n).2` is odd for every `n > 0`. -/
theorem factorTwo_odd {n : Nat} (pos : 0 < n) :
    (factorTwo n).2 % 2 = 1 :=
  (factorTwoAux_spec n n pos (Nat.le_refl n)).2.1

/-- `(factorTwo n).2 > 0` for every `n > 0`. -/
theorem factorTwo_oddPart_pos {n : Nat} (pos : 0 < n) :
    0 < (factorTwo n).2 :=
  (factorTwoAux_spec n n pos (Nat.le_refl n)).2.2

/-- Uniqueness of the 2-adic factorization `2^r * q = 2^r' * q'` when `q, q'` are odd. -/
theorem factorTwo_eq_of_decomp : {r1 r2 q1 q2 : Nat} →
    2 ^ r1 * q1 = 2 ^ r2 * q2 → q1 % 2 = 1 → q2 % 2 = 1 → r1 = r2 ∧ q1 = q2
  | 0, 0, q1, q2, hEq, _, _ => by
    rw [Nat.pow_zero, Nat.one_mul, Nat.one_mul] at hEq
    exact ⟨rfl, hEq⟩
  | 0, r2 + 1, q1, q2, hEq, hOdd1, _ => by
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ r2) 2, Nat.mul_assoc] at hEq
    have hMod : (2 * (2 ^ r2 * q2)) % 2 = 0 := Nat.mul_mod_right 2 (2 ^ r2 * q2)
    rw [← hEq] at hMod
    omega0
  | r1 + 1, 0, q1, q2, hEq, _, hOdd2 => by
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ r1) 2, Nat.mul_assoc] at hEq
    have hMod : (2 * (2 ^ r1 * q1)) % 2 = 0 := Nat.mul_mod_right 2 (2 ^ r1 * q1)
    rw [hEq] at hMod
    omega0
  | r1 + 1, r2 + 1, q1, q2, hEq, hOdd1, hOdd2 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (2 ^ r1) 2, Nat.mul_comm (2 ^ r2) 2,
      Nat.mul_assoc, Nat.mul_assoc] at hEq
    have hCancel : 2 ^ r1 * q1 = 2 ^ r2 * q2 := by omega0
    have ⟨hr, hq⟩ := factorTwo_eq_of_decomp hCancel hOdd1 hOdd2
    exact ⟨congrArg Nat.succ hr, hq⟩

/-- `factorTwo n = (r, q)` whenever `2^r * q = n` and `q` is odd. -/
theorem factorTwo_unique {n r q : Nat} (pos : 0 < n) (hEq : 2 ^ r * q = n) (hOdd : q % 2 = 1) :
    factorTwo n = (r, q) := by
  have hS := factorTwo_spec pos
  have hO := factorTwo_odd pos
  have ⟨hr, hq⟩ := factorTwo_eq_of_decomp (hS.trans hEq.symm) hO hOdd
  cases hF : factorTwo n with
  | mk a b =>
    rw [hF] at hr hq
    exact Prod.ext hr hq

/-- Doubling increments the 2-adic valuation and preserves the odd part. -/
theorem factorTwo_double {n : Nat} (pos : 0 < n) :
    factorTwo (2 * n) = ((factorTwo n).1 + 1, (factorTwo n).2) := by
  have hPos2 : 0 < 2 * n := by omega0
  apply factorTwo_unique hPos2 _ (factorTwo_odd pos)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ (factorTwo n).1) 2, Nat.mul_assoc, factorTwo_spec pos]

/-- Odd numbers have valuation `0` and odd part equal to themselves. -/
theorem factorTwo_of_odd {n : Nat} (hOdd : n % 2 = 1) :
    factorTwo n = (0, n) := by
  have hPos : 0 < n := by omega0
  apply factorTwo_unique hPos _ hOdd
  rw [Nat.pow_zero, Nat.one_mul]

/-- Exact equality of positive naturals from equal 2-adic factorizations. -/
theorem eq_of_factorTwo_eq {m n : Nat} (hm : 0 < m) (hn : 0 < n) (hEq : factorTwo m = factorTwo n) :
    m = n := by
  calc m = 2 ^ (factorTwo m).1 * (factorTwo m).2 := (factorTwo_spec hm).symm
    _ = 2 ^ (factorTwo n).1 * (factorTwo n).2 := by rw [hEq]
    _ = n := factorTwo_spec hn

/-- Executable boolean decision for the strict Sharkovsky order `m ▷ n`. -/
@[expose] def sharkovskyGtBool (m n : Nat) : Bool :=
  if m == 0 || n == 0 then false
  else
    let p1 := factorTwo m
    let p2 := factorTwo n
    if p1.2 > 1 then
      if p2.2 > 1 then
        (p1.1 < p2.1) || (p1.1 == p2.1 && p1.2 < p2.2)
      else
        true
    else
      if p2.2 > 1 then
        false
      else
        p2.1 < p1.1

/-- The strict Sharkovsky order `m ▷ n` on positive natural numbers. -/
@[expose] def SharkovskyGt (m n : Nat) : Prop :=
  0 < m ∧ 0 < n ∧
    let p1 := factorTwo m
    let p2 := factorTwo n
    (p1.2 > 1 ∧ p2.2 > 1 ∧ (p1.1 < p2.1 ∨ (p1.1 = p2.1 ∧ p1.2 < p2.2))) ∨
    (p1.2 > 1 ∧ p2.2 = 1) ∨
    (p1.2 = 1 ∧ p2.2 = 1 ∧ p2.1 < p1.1)

instance decidableSharkovskyGt (m n : Nat) : Decidable (SharkovskyGt m n) := by
  unfold SharkovskyGt
  infer_instance

/-- Irreflexivity of `SharkovskyGt`. -/
theorem SharkovskyGt.irrefl (n : Nat) : ¬ SharkovskyGt n n := by
  intro ⟨_, _, h⟩
  rcases h with ⟨_, _, hOrd⟩ | ⟨hGt, hEq⟩ | ⟨_, _, hLt⟩
  · rcases hOrd with hLt | ⟨_, hLt⟩ <;> omega0
  · omega0
  · omega0

/-- Transitivity of `SharkovskyGt`. -/
theorem SharkovskyGt.trans {a b c : Nat} (hab : SharkovskyGt a b) (hbc : SharkovskyGt b c) :
    SharkovskyGt a c := by
  rcases hab with ⟨ha, hb, h1⟩
  rcases hbc with ⟨_, hc, h2⟩
  refine ⟨ha, hc, ?_⟩
  rcases h1 with ⟨hqA, hqB, hAB⟩ | ⟨hqA, hqB1⟩ | ⟨hqA1, hqB1, hAB⟩
  · rcases h2 with ⟨_, hqC, hBC⟩ | ⟨_, hqC1⟩ | ⟨hqB1, _, _⟩
    · left
      refine ⟨hqA, hqC, ?_⟩
      rcases hAB with hLt1 | ⟨hEq1, hQLt1⟩ <;> rcases hBC with hLt2 | ⟨hEq2, hQLt2⟩
      · left; omega0
      · left; omega0
      · left; omega0
      · right; exact ⟨by omega0, by omega0⟩
    · right; left; exact ⟨hqA, hqC1⟩
    · omega0
  · rcases h2 with ⟨hqB, _, _⟩ | ⟨hqB, _⟩ | ⟨_, hqC1, _⟩
    · omega0
    · omega0
    · right; left; exact ⟨hqA, hqC1⟩
  · rcases h2 with ⟨hqB, _, _⟩ | ⟨hqB, _⟩ | ⟨_, hqC1, hBC⟩
    · omega0
    · omega0
    · right; right; exact ⟨hqA1, hqC1, by omega0⟩

/-- Total trichotomy of `SharkovskyGt` on positive natural numbers. -/
theorem SharkovskyGt.trichotomy {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    m = n ∨ SharkovskyGt m n ∨ SharkovskyGt n m := by
  have hQ1Pos := factorTwo_oddPart_pos hm
  have hQ2Pos := factorTwo_oddPart_pos hn
  by_cases hQ1 : (factorTwo m).2 > 1
  · by_cases hQ2 : (factorTwo n).2 > 1
    · by_cases hR : (factorTwo m).1 < (factorTwo n).1
      · right; left; exact ⟨hm, hn, Or.inl ⟨hQ1, hQ2, Or.inl hR⟩⟩
      · by_cases hR2 : (factorTwo n).1 < (factorTwo m).1
        · right; right; exact ⟨hn, hm, Or.inl ⟨hQ2, hQ1, Or.inl hR2⟩⟩
        · have hREq : (factorTwo m).1 = (factorTwo n).1 := by omega0
          by_cases hQ : (factorTwo m).2 < (factorTwo n).2
          · right; left; exact ⟨hm, hn, Or.inl ⟨hQ1, hQ2, Or.inr ⟨hREq, hQ⟩⟩⟩
          · by_cases hQ' : (factorTwo n).2 < (factorTwo m).2
            · right; right; exact ⟨hn, hm, Or.inl ⟨hQ2, hQ1, Or.inr ⟨hREq.symm, hQ'⟩⟩⟩
            · left
              have hQEq : (factorTwo m).2 = (factorTwo n).2 := by omega0
              exact eq_of_factorTwo_eq hm hn (Prod.ext hREq hQEq)
    · have hQ2Eq : (factorTwo n).2 = 1 := by omega0
      right; left; exact ⟨hm, hn, Or.inr (Or.inl ⟨hQ1, hQ2Eq⟩)⟩
  · have hQ1Eq : (factorTwo m).2 = 1 := by omega0
    by_cases hQ2 : (factorTwo n).2 > 1
    · right; right; exact ⟨hn, hm, Or.inr (Or.inl ⟨hQ2, hQ1Eq⟩)⟩
    · have hQ2Eq : (factorTwo n).2 = 1 := by omega0
      by_cases hR : (factorTwo n).1 < (factorTwo m).1
      · right; left; exact ⟨hm, hn, Or.inr (Or.inr ⟨hQ1Eq, hQ2Eq, hR⟩)⟩
      · by_cases hR2 : (factorTwo m).1 < (factorTwo n).1
        · right; right; exact ⟨hn, hm, Or.inr (Or.inr ⟨hQ2Eq, hQ1Eq, hR2⟩)⟩
        · left
          have hREq : (factorTwo m).1 = (factorTwo n).1 := by omega0
          exact eq_of_factorTwo_eq hm hn (Prod.ext hREq (hQ1Eq.trans hQ2Eq.symm))

/-- Doubling invariance: `m ▷ n` iff `2 * m ▷ 2 * n`. -/
theorem sharkovskyGt_double {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    SharkovskyGt m n ↔ SharkovskyGt (2 * m) (2 * n) := by
  have hm2 : 0 < 2 * m := by omega0
  have hn2 : 0 < 2 * n := by omega0
  have hfm := factorTwo_double hm
  have hfn := factorTwo_double hn
  constructor
  · intro ⟨_, _, h⟩
    refine ⟨hm2, hn2, ?_⟩
    rw [hfm, hfn]
    rcases h with ⟨h1, h2, hOrd⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hLt⟩
    · left
      refine ⟨h1, h2, ?_⟩
      rcases hOrd with hLt | ⟨hEq, hQLt⟩
      · left; omega0
      · right; exact ⟨by omega0, hQLt⟩
    · right; left; exact ⟨h1, h2⟩
    · right; right; exact ⟨h1, h2, by omega0⟩
  · intro ⟨_, _, h⟩
    refine ⟨hm, hn, ?_⟩
    rw [hfm, hfn] at h
    rcases h with ⟨h1, h2, hOrd⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hLt⟩
    · left
      refine ⟨h1, h2, ?_⟩
      rcases hOrd with hLt | ⟨hEq, hQLt⟩
      · left; omega0
      · right; exact ⟨by omega0, hQLt⟩
    · right; left; exact ⟨h1, h2⟩
    · right; right; exact ⟨h1, h2, by omega0⟩

/-- Period `3` dominates every positive natural `n ≠ 3`. -/
theorem sharkovskyGt_of_three {n : Nat} (hn : 0 < n) (hne : n ≠ 3) :
    SharkovskyGt 3 n := by
  have hf3 : factorTwo 3 = (0, 3) := factorTwo_of_odd (by decide)
  have hQPos := factorTwo_oddPart_pos hn
  have hQOdd := factorTwo_odd hn
  refine ⟨by decide, hn, ?_⟩
  rw [hf3]
  by_cases hQ1 : (factorTwo n).2 = 1
  · right; left; exact ⟨by decide, hQ1⟩
  · left
    have hQGt1 : (factorTwo n).2 > 1 := by omega0
    refine ⟨by decide, hQGt1, ?_⟩
    by_cases hR0 : (factorTwo n).1 = 0
    · right
      refine ⟨hR0.symm, ?_⟩
      have hSpec := factorTwo_spec hn
      rw [hR0, Nat.pow_zero, Nat.one_mul] at hSpec
      omega0
    · left; omega0

/-- Every odd `m ≥ 3` dominates `1`, every even `n ≥ 2`, and every odd `n > m`. -/
theorem sharkovskyGt_of_odd {m n : Nat} (hOddM : m % 2 = 1) (hm3 : 3 ≤ m)
    (hn : 0 < n) (hCase : n = 1 ∨ n % 2 = 0 ∨ (n % 2 = 1 ∧ m < n)) :
    SharkovskyGt m n := by
  have hm : 0 < m := by omega0
  have hfm : factorTwo m = (0, m) := factorTwo_of_odd hOddM
  refine ⟨hm, hn, ?_⟩
  rw [hfm]
  rcases hCase with rfl | hEven | ⟨hOddN, hLt⟩
  · right; left
    rw [factorTwo_of_odd (by decide)]
    exact ⟨by omega0, rfl⟩
  · by_cases hQ1 : (factorTwo n).2 = 1
    · right; left; exact ⟨by omega0, hQ1⟩
    · left
      have hQPos := factorTwo_oddPart_pos hn
      have hRPos : 0 < (factorTwo n).1 := by
        cases hR : (factorTwo n).1 with
        | zero =>
          have hSpec := factorTwo_spec hn
          rw [hR, Nat.pow_zero, Nat.one_mul] at hSpec
          have hOddN := factorTwo_odd hn
          rw [hSpec] at hOddN
          omega0
        | succ _ => exact Nat.zero_lt_succ _
      exact ⟨by omega0, by omega0, Or.inl hRPos⟩
  · left
    rw [factorTwo_of_odd hOddN]
    exact ⟨by omega0, by omega0, Or.inr ⟨rfl, hLt⟩⟩

/-- Converse characterization for odd `m ≥ 3`: if `m ▷ n`, then `n = 1`, `n` is even, or `n` is odd with `m < n`. -/
theorem odd_sharkovskyGt_cases {m n : Nat} (hOddM : m % 2 = 1) (hGt : SharkovskyGt m n) :
    3 ≤ m ∧ (n = 1 ∨ n % 2 = 0 ∨ (n % 2 = 1 ∧ m < n)) := by
  rcases hGt with ⟨hm, hn, h⟩
  have hfm : factorTwo m = (0, m) := factorTwo_of_odd hOddM
  rw [hfm] at h
  rcases h with ⟨hm1, hQ2, hOrd⟩ | ⟨hm1, hQ2⟩ | ⟨hm1, _, _⟩
  · refine ⟨by omega0, ?_⟩
    by_cases hEven : n % 2 = 0
    · exact Or.inr (Or.inl hEven)
    · have hOddN : n % 2 = 1 := by
        have hLt := Nat.mod_lt n (by decide : 0 < 2)
        omega0
      rw [factorTwo_of_odd hOddN] at hOrd
      rcases hOrd with hLt0 | ⟨_, hMLt⟩
      · omega0
      · exact Or.inr (Or.inr ⟨hOddN, hMLt⟩)
  · refine ⟨by omega0, ?_⟩
    have hSpec := factorTwo_spec hn
    rw [hQ2, Nat.mul_one] at hSpec
    cases hR : (factorTwo n).1 with
    | zero =>
      rw [hR, Nat.pow_zero] at hSpec
      exact Or.inl hSpec.symm
    | succ r =>
      rw [hR, Nat.pow_succ, Nat.mul_comm (2 ^ r) 2] at hSpec
      right; left
      rw [← hSpec]
      exact Nat.mul_mod_right 2 (2 ^ r)
  · omega0

/-- An even number `m` never Sharkovsky-dominates an odd `n ≥ 3`. -/
theorem not_sharkovskyGt_even_odd {m n : Nat} (hEven : m % 2 = 0) (hOdd : n % 2 = 1) (hn3 : 3 ≤ n) :
    ¬ SharkovskyGt m n := by
  intro ⟨hm, hn, h⟩
  have hfn : factorTwo n = (0, n) := factorTwo_of_odd hOdd
  have hRPos : 0 < (factorTwo m).1 := by
    cases hR : (factorTwo m).1 with
    | zero =>
      have hSpec := factorTwo_spec hm
      rw [hR, Nat.pow_zero, Nat.one_mul] at hSpec
      have hO := factorTwo_odd hm
      rw [hSpec] at hO
      omega0
    | succ _ => exact Nat.zero_lt_succ _
  rw [hfn] at h
  rcases h with ⟨_, _, hOrd⟩ | ⟨_, hEq⟩ | ⟨_, hEq, _⟩
  · rcases hOrd with hLt | ⟨hEq, _⟩ <;> omega0
  · omega0
  · omega0

/-- `1` dominates no natural number. -/
theorem not_sharkovskyGt_one (n : Nat) : ¬ SharkovskyGt 1 n := by
  intro ⟨_, _, h⟩
  rw [factorTwo_of_odd (by decide)] at h
  rcases h with ⟨hGt, _, _⟩ | ⟨hGt, _⟩ | ⟨_, _, hLt⟩ <;> omega0

/-- If `2 ▷ n`, then `n = 1`. -/
theorem eq_one_of_two_sharkovskyGt {n : Nat} (hGt : SharkovskyGt 2 n) : n = 1 := by
  rcases hGt with ⟨_, hn, h⟩
  have hf2 : factorTwo 2 = (1, 1) :=
    factorTwo_unique (n := 2) (r := 1) (q := 1) (by decide) (by decide) (by decide)
  rw [hf2] at h
  rcases h with ⟨hGt, _, _⟩ | ⟨hGt, _⟩ | ⟨_, hQ1, hLt⟩
  · omega0
  · omega0
  · have hR0 : (factorTwo n).1 = 0 := by omega0
    have hSpec := factorTwo_spec hn
    rw [hR0, hQ1, Nat.pow_zero, Nat.one_mul] at hSpec
    exact hSpec.symm

/-! ### Reflexive Sharkovsky linear order `m ▷= n` -/

/-- Reflexive Sharkovsky order `m ▷= n` on positive natural numbers: either `0 < m ∧ m = n`
or `SharkovskyGt m n`. -/
@[expose] def SharkovskyGe (m n : Nat) : Prop :=
  (0 < m ∧ m = n) ∨ SharkovskyGt m n

/-- Decidable instance for the reflexive Sharkovsky order `SharkovskyGe`. -/
instance decidableSharkovskyGe (m n : Nat) : Decidable (SharkovskyGe m n) := by
  unfold SharkovskyGe
  infer_instance

/-- Reflexivity of `SharkovskyGe` on positive natural numbers. -/
theorem SharkovskyGe.refl {m : Nat} (hm : 0 < m) : SharkovskyGe m m :=
  Or.inl ⟨hm, rfl⟩

/-- Embedding of strict `SharkovskyGt` into reflexive `SharkovskyGe`. -/
theorem SharkovskyGe.ofGt {m n : Nat} (h : SharkovskyGt m n) : SharkovskyGe m n :=
  Or.inr h

/-- Transitivity of the reflexive Sharkovsky order. -/
theorem SharkovskyGe.trans {a b c : Nat} (h1 : SharkovskyGe a b) (h2 : SharkovskyGe b c) :
    SharkovskyGe a c := by
  rcases h1 with ⟨_, rfl⟩ | hGt1
  · exact h2
  · rcases h2 with ⟨_, rfl⟩ | hGt2
    · exact Or.inr hGt1
    · exact Or.inr (SharkovskyGt.trans hGt1 hGt2)

/-- Antisymmetry of the reflexive Sharkovsky order. -/
theorem SharkovskyGe.antisymm {a b : Nat} (h1 : SharkovskyGe a b) (h2 : SharkovskyGe b a) :
    a = b := by
  rcases h1 with ⟨_, hEq⟩ | hGt1
  · exact hEq
  · rcases h2 with ⟨_, hEq⟩ | hGt2
    · exact hEq.symm
    · exact False.elim (SharkovskyGt.irrefl a (SharkovskyGt.trans hGt1 hGt2))

/-- Totality of the reflexive Sharkovsky order on positive natural numbers. -/
theorem SharkovskyGe.total {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    SharkovskyGe a b ∨ SharkovskyGe b a := by
  rcases SharkovskyGt.trichotomy ha hb with hEq | hGt | hLt
  · exact Or.inl (Or.inl ⟨ha, hEq⟩)
  · exact Or.inl (Or.inr hGt)
  · exact Or.inr (Or.inr hLt)

end Purelib.Dynamics.Interval.Sharkovsky
end
