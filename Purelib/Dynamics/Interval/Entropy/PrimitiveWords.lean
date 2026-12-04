module

import Purelib.Data.Nat.Division
import Purelib.Tactic.QuotientFreeOmega

/-!
# Fibonacci admissible words and primitive periodic codes

Provides constructive combinatorial engines for topological entropy lower bounds
and exponential periodic-orbit counting:

1. `fib`: Fibonacci sequence with `3 ^ k ≤ 2 ^ k * fib (k + 2)` (`(3/2)^k ≤ F_{k+2}`)
   and `2 ^ k ≤ fib (2 * k + 1)`.
2. `fibWords n`: executable list of all `fib (n + 2)` distinct `{A, B}`-words
   of length `n` with no consecutive `A A`.
3. `framedWord k bits`: exact `2 ^ k` distinct, cyclically inequivalent, primitive
   cyclic `{A, B}`-words of length `4 + 5 * k` with no cyclic `A A`, certified via
   a unique `B B B` synchronization marker at indices `1, 2, 3`.
4. Executable `isPrimitiveCyclic` / `cyclicShift` helpers for arbitrary lengths `n`.
-/

public section
namespace Purelib.Dynamics.Interval.Entropy

open Purelib.Data

/-! ### Fibonacci sequence and constructive exponential lower bounds -/

/-- Fibonacci numbers `F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n`. -/
@[expose] def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- `fib (n + 1) > 0` for all `n`. -/
theorem fib_succ_pos : (n : Nat) → 0 < fib (n + 1)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    change 0 < fib (n + 2) + fib (n + 1)
    have h := fib_succ_pos n
    omega0

/-- Monotonicity `fib n ≤ fib (n + 1)` for all `n`. -/
theorem fib_le_succ : (n : Nat) → fib n ≤ fib (n + 1)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    dsimp only [fib]
    have h1 := fib_le_succ (n + 1)
    have h2 := fib_le_succ n
    omega0

/-- Doubling every two steps: `2 * fib n ≤ fib (n + 2)`. -/
theorem two_mul_fib_le (n : Nat) : 2 * fib n ≤ fib (n + 2) := by
  dsimp only [fib]
  have h := fib_le_succ n
  omega0

/-- Constructive exponential lower bound `2 ^ k ≤ fib (2 * k + 1)`. -/
theorem two_pow_le_fib : (k : Nat) → 2 ^ k ≤ fib (2 * k + 1)
  | 0 => by decide
  | k + 1 => by
    have ih := two_pow_le_fib k
    have hStep := two_mul_fib_le (2 * k + 1)
    have hEq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega0
    rw [hEq, Nat.pow_succ]
    omega0

/-- Propext-free uniqueness of Euclidean quotient: if `r < b` and `r + b * q = a`, then `a / b = q`. -/
theorem nat_div_eq_of_eq (a b q r : Nat) (hr : r < b) (h : r + b * q = a) : a / b = q := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hModLt : a % b < b := Nat.mod_lt a hb
  have hDiv := Data.Nat.Division.mod_add_div a b
  by_cases hLt : a / b < q
  · have hMul : b * (a / b + 1) ≤ b * q := Nat.mul_le_mul_left b hLt
    rw [Nat.mul_succ] at hMul
    generalize a % b = r' at hModLt hDiv
    generalize b * (a / b) = x at hDiv hMul
    generalize b * q = y at h hMul
    omega0
  · by_cases hGt : q < a / b
    · have hMul : b * (q + 1) ≤ b * (a / b) := Nat.mul_le_mul_left b hGt
      rw [Nat.mul_succ] at hMul
      generalize a % b = r' at hModLt hDiv
      generalize b * (a / b) = x at hDiv hMul
      generalize b * q = y at h hMul
      omega0
    · omega0

/-- Propext-free `(r + q * b) / b = q` when `r < b`. -/
theorem nat_add_mul_div_right (r q b : Nat) (hr : r < b) : (r + q * b) / b = q :=
  nat_div_eq_of_eq (r + q * b) b q r hr (by rw [Nat.mul_comm])

/-- Propext-free iterated division `(a / b) / c = a / (b * c)` for `b, c > 0`. -/
theorem nat_div_div_eq_div_mul (a b c : Nat) (hb : 0 < b) (hc : 0 < c) : (a / b) / c = a / (b * c) := by
  have h1 := Data.Nat.Division.mod_add_div a b
  have h2 := Data.Nat.Division.mod_add_div (a / b) c
  have hr1 : a % b < b := Nat.mod_lt a hb
  have hr2 : (a / b) % c < c := Nat.mod_lt (a / b) hc
  have hRemLt : a % b + b * ((a / b) % c) < b * c := by
    have hMul : b * ((a / b) % c + 1) ≤ b * c := Nat.mul_le_mul_left b hr2
    rw [Nat.mul_succ] at hMul
    generalize b * ((a / b) % c) = x at hMul ⊢
    generalize b * c = y at hMul ⊢
    omega0
  have hEq : (a % b + b * ((a / b) % c)) + (b * c) * ((a / b) / c) = a := by
    calc (a % b + b * ((a / b) % c)) + (b * c) * ((a / b) / c)
        = a % b + (b * ((a / b) % c) + b * (c * ((a / b) / c))) := by
          rw [Nat.add_assoc, Nat.mul_assoc]
      _ = a % b + b * ((a / b) % c + c * ((a / b) / c)) := by rw [Nat.mul_add]
      _ = a % b + b * (a / b) := by rw [h2]
      _ = a := h1
  exact (nat_div_eq_of_eq a (b * c) ((a / b) / c) (a % b + b * ((a / b) % c)) hRemLt hEq).symm

/-- Propext-free indexing into the left half of `l1 ++ l2`. -/
theorem list_getElem_append_left {α : Type} : (l1 l2 : List α) → (i : Nat) →
    (h1 : i < l1.length) → (h2 : i < (l1 ++ l2).length) →
    (l1 ++ l2)[i]'h2 = l1[i]'h1
  | [], _, _, h1, _ => False.elim (Nat.not_lt_zero _ h1)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, l2, i + 1, h1, h2 =>
    list_getElem_append_left xs l2 i (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Propext-free indexing into the right half of `l1 ++ l2`. -/
theorem list_getElem_append_right {α : Type} : (l1 l2 : List α) → (i : Nat) →
    (hGe : l1.length ≤ i) → (h2 : i < (l1 ++ l2).length) → (hR : i - l1.length < l2.length) →
    (l1 ++ l2)[i]'h2 = l2[i - l1.length]'hR
  | [], _, _, _, _, _ => rfl
  | _ :: xs, l2, 0, hGe, _, _ => False.elim (Nat.not_succ_le_zero _ hGe)
  | _ :: xs, l2, i + 1, hGe, h2, hR => by
    have hGe' : xs.length ≤ i := Nat.le_of_succ_le_succ hGe
    have hR' : i - xs.length < l2.length := by
      change (i + 1) - (xs.length + 1) < l2.length at hR
      rw [Nat.succ_sub_succ] at hR; exact hR
    exact (list_getElem_append_right xs l2 i hGe' (Nat.lt_of_succ_lt_succ h2) hR').trans
      (by congr 1; exact (Nat.succ_sub_succ i xs.length).symm)

/-- Positivity of `2 ^ r` (propext-free). -/
private theorem two_pow_pos : (r : Nat) → 0 < 2 ^ r
  | 0 => by decide
  | r + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (two_pow_pos r) (by decide)

/-- Two-step constructive exponential bound `3 ^ k ≤ 2 ^ k * fib (k + 2)` (`(3/2)^k ≤ F_{k+2}`). -/
private theorem three_pow_le_two_pow_fib_aux : (k : Nat) →
    3 ^ k ≤ 2 ^ k * fib (k + 2) ∧ 3 ^ (k + 1) ≤ 2 ^ (k + 1) * fib (k + 3)
  | 0 => ⟨by decide, by decide⟩
  | k + 1 => by
    have ⟨h0, h1⟩ := three_pow_le_two_pow_fib_aux k
    refine ⟨h1, ?_⟩
    have hFib : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
    have hPow2' : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hPow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
      calc 2 ^ (k + 2) = 2 ^ k * 2 * 2 := by rw [Nat.pow_succ, Nat.pow_succ]
        _ = 2 ^ k * 4 := by rw [Nat.mul_assoc]
        _ = 4 * 2 ^ k := Nat.mul_comm _ _
    have hPow3' : 3 ^ (k + 1) = 3 * 3 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hPow3 : 3 ^ (k + 2) = 9 * 3 ^ k := by
      calc 3 ^ (k + 2) = 3 ^ k * 3 * 3 := by rw [Nat.pow_succ, Nat.pow_succ]
        _ = 3 ^ k * 9 := by rw [Nat.mul_assoc]
        _ = 9 * 3 ^ k := Nat.mul_comm _ _
    have hStep : 2 ^ (k + 2) * fib (k + 4) =
        2 * (2 ^ (k + 1) * fib (k + 3)) + 4 * (2 ^ k * fib (k + 2)) := by
      rw [hFib, Nat.mul_add]
      have a : 2 ^ (k + 2) * fib (k + 3) = 2 * (2 ^ (k + 1) * fib (k + 3)) := by
        rw [hPow2', Nat.mul_assoc]
      have b : 2 ^ (k + 2) * fib (k + 2) = 4 * (2 ^ k * fib (k + 2)) := by
        rw [hPow2, Nat.mul_assoc]
      rw [a, b]
    change 3 ^ (k + 2) ≤ 2 ^ (k + 2) * fib (k + 4)
    rw [hStep, hPow3]
    rw [hPow3'] at h1
    generalize 3 ^ k = p3 at h0 h1 ⊢
    generalize 2 ^ k * fib (k + 2) = f0 at h0 ⊢
    generalize 2 ^ (k + 1) * fib (k + 3) = f1 at h1 ⊢
    omega0

/-- Constructive rational growth bound `3 ^ k ≤ 2 ^ k * fib (k + 2)`, encoding `h_top ≥ log(3/2)`. -/
theorem three_pow_le_two_pow_fib (k : Nat) : 3 ^ k ≤ 2 ^ k * fib (k + 2) :=
  (three_pow_le_two_pow_fib_aux k).1

/-! ### Exact enumeration of all `fib (n + 2)` admissible `{A, B}`-words of length `n` -/

/-- Decidable check that a `Bool` word (`false = A`, `true = B`) has no consecutive `A A`. -/
@[expose] def noAdjA : List Bool → Bool
  | [] => true
  | [_] => true
  | false :: false :: _ => false
  | false :: true :: rest => noAdjA (true :: rest)
  | true :: rest => noAdjA rest

/-- Prepend a constant prefix to every word in a list (structural, propext-free). -/
@[expose] def prependAll (pfx : List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | w :: ws => (pfx ++ w) :: prependAll pfx ws

theorem prependAll_length (pfx : List Bool) : (xs : List (List Bool)) →
    (prependAll pfx xs).length = xs.length
  | [] => rfl
  | _ :: ws => congrArg Nat.succ (prependAll_length pfx ws)

theorem prependAll_get (pfx : List Bool) : (xs : List (List Bool)) →
    (i : Nat) → (hi : i < xs.length) →
    (prependAll pfx xs)[i]'(by rw [prependAll_length]; exact hi) = pfx ++ xs[i]'hi
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => rfl
  | _ :: ws, i + 1, hi => prependAll_get pfx ws i (Nat.lt_of_succ_lt_succ hi)

/-- Executable enumeration of all `fib (n + 2)` admissible `{A, B}`-words of length `n`
(`false = A`, `true = B`, no consecutive `A A`). -/
def fibWords : Nat → List (List Bool)
  | 0 => [[]]
  | 1 => [[true], [false]]
  | n + 2 => prependAll [true] (fibWords (n + 1)) ++ prependAll [false, true] (fibWords n)

/-- Exact Fibonacci cardinality `(fibWords n).length = fib (n + 2)`. -/
theorem fibWords_length : (n : Nat) → (fibWords n).length = fib (n + 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    dsimp only [fibWords]
    change (prependAll [true] (fibWords (n + 1)) ++ prependAll [false, true] (fibWords n)).length =
      fib (n + 3) + fib (n + 2)
    rw [List.length_append, prependAll_length, prependAll_length,
      fibWords_length (n + 1), fibWords_length n]

/-- Every word in `fibWords n` has exact length `n`. -/
theorem fibWords_word_length : (n : Nat) → (i : Nat) → (hi : i < (fibWords n).length) →
    ((fibWords n)[i]'hi).length = n
  | 0, i, hi => by
    have h0 : i = 0 := by dsimp only [fibWords, List.length] at hi; omega0
    subst h0; rfl
  | 1, i, hi => by
    dsimp only [fibWords, List.length] at hi
    cases i with
    | zero => rfl
    | succ i' =>
      have h0 : i' = 0 := by omega0
      subst h0; rfl
  | n + 2, i, hi => by
    dsimp only [fibWords] at hi ⊢
    by_cases hLeft : i < (prependAll [true] (fibWords (n + 1))).length
    · rw [list_getElem_append_left _ _ i hLeft hi]
      have hL : i < (fibWords (n + 1)).length := by rw [prependAll_length] at hLeft; exact hLeft
      rw [prependAll_get [true] (fibWords (n + 1)) i hL]
      rw [List.length_append]; dsimp only [List.length]
      have ih := fibWords_word_length (n + 1) i hL
      omega0
    · have hLenL : (prependAll [true] (fibWords (n + 1))).length = (fibWords (n + 1)).length :=
        prependAll_length _ _
      have hR : i - (prependAll [true] (fibWords (n + 1))).length < (fibWords n).length := by
        rw [List.length_append, prependAll_length, prependAll_length] at hi
        omega0
      have hR' : i - (prependAll [true] (fibWords (n + 1))).length <
          (prependAll [false, true] (fibWords n)).length := by
        rw [prependAll_length [false, true]]; exact hR
      rw [list_getElem_append_right _ _ i (Nat.le_of_not_lt hLeft) hi hR']
      rw [prependAll_get [false, true] (fibWords n) _ hR]
      rw [List.length_append]; dsimp only [List.length]
      have ih := fibWords_word_length n (i - (prependAll [true] (fibWords (n + 1))).length) hR
      omega0

/-- Prepending `true` (`B`) preserves `noAdjA`. -/
private theorem noAdjA_cons_true (w : List Bool) (h : noAdjA w = true) :
    noAdjA (true :: w) = true := by
  cases w with
  | nil => rfl
  | cons b rest => cases b <;> exact h

/-- Prepending `false :: true` (`A B`) preserves `noAdjA`. -/
private theorem noAdjA_cons_false_true (w : List Bool) (h : noAdjA w = true) :
    noAdjA (false :: true :: w) = true := by
  dsimp only [noAdjA]
  exact noAdjA_cons_true w h

/-- Every word in `fibWords n` satisfies `noAdjA = true` (no consecutive `A A`). -/
theorem fibWords_noAdjA : (n : Nat) → (i : Nat) → (hi : i < (fibWords n).length) →
    noAdjA ((fibWords n)[i]'hi) = true
  | 0, i, hi => by
    have h0 : i = 0 := by dsimp only [fibWords, List.length] at hi; omega0
    subst h0; rfl
  | 1, i, hi => by
    dsimp only [fibWords, List.length] at hi
    cases i with
    | zero => rfl
    | succ i' =>
      have h0 : i' = 0 := by omega0
      subst h0; rfl
  | n + 2, i, hi => by
    dsimp only [fibWords] at hi ⊢
    by_cases hLeft : i < (prependAll [true] (fibWords (n + 1))).length
    · rw [list_getElem_append_left _ _ i hLeft hi]
      have hL : i < (fibWords (n + 1)).length := by rw [prependAll_length] at hLeft; exact hLeft
      rw [prependAll_get [true] (fibWords (n + 1)) i hL]
      exact noAdjA_cons_true _ (fibWords_noAdjA (n + 1) i hL)
    · have hLenL : (prependAll [true] (fibWords (n + 1))).length = (fibWords (n + 1)).length :=
        prependAll_length _ _
      have hR : i - (prependAll [true] (fibWords (n + 1))).length < (fibWords n).length := by
        rw [List.length_append, prependAll_length, prependAll_length] at hi
        omega0
      have hR' : i - (prependAll [true] (fibWords (n + 1))).length <
          (prependAll [false, true] (fibWords n)).length := by
        rw [prependAll_length [false, true]]; exact hR
      rw [list_getElem_append_right _ _ i (Nat.le_of_not_lt hLeft) hi hR']
      rw [prependAll_get [false, true] (fibWords n) _ hR]
      exact noAdjA_cons_false_true _ (fibWords_noAdjA n _ hR)

/-- Pairwise distinctness of all `fib (n + 2)` words in `fibWords n`. -/
theorem fibWords_distinct : (n : Nat) → (i j : Nat) →
    (hi : i < (fibWords n).length) → (hj : j < (fibWords n).length) → i < j →
    (fibWords n)[i]'hi ≠ (fibWords n)[j]'hj
  | 0, i, j, hi, hj, hLt => by
    dsimp only [fibWords, List.length] at hi hj; omega0
  | 1, i, j, hi, hj, hLt => by
    dsimp only [fibWords, List.length] at hi hj
    have hI : i = 0 := by omega0
    have hJ : j = 1 := by omega0
    subst hI; subst hJ
    intro hEq; nomatch hEq
  | n + 2, i, j, hi, hj, hLt => by
    dsimp only [fibWords] at hi hj ⊢
    let L := (prependAll [true] (fibWords (n + 1))).length
    have hLLen : L = (fibWords (n + 1)).length := prependAll_length _ _
    by_cases hiL : i < L
    · by_cases hjL : j < L
      · rw [list_getElem_append_left _ _ i hiL hi, list_getElem_append_left _ _ j hjL hj]
        have hi' : i < (fibWords (n + 1)).length := hLLen ▸ hiL
        have hj' : j < (fibWords (n + 1)).length := hLLen ▸ hjL
        rw [prependAll_get [true] (fibWords (n + 1)) i hi',
            prependAll_get [true] (fibWords (n + 1)) j hj']
        intro hEq
        have hTail : (fibWords (n + 1))[i]'hi' = (fibWords (n + 1))[j]'hj' := List.cons.inj hEq |>.2
        exact fibWords_distinct (n + 1) i j hi' hj' hLt hTail
      · have hi' : i < (fibWords (n + 1)).length := hLLen ▸ hiL
        have hj' : j - L < (fibWords n).length := by
          rw [List.length_append, prependAll_length, prependAll_length] at hj; omega0
        have hjR : j - L < (prependAll [false, true] (fibWords n)).length := by
          rw [prependAll_length]; exact hj'
        rw [list_getElem_append_left _ _ i hiL hi,
            list_getElem_append_right _ _ j (Nat.le_of_not_lt hjL) hj hjR]
        rw [prependAll_get [true] (fibWords (n + 1)) i hi',
            prependAll_get [false, true] (fibWords n) (j - L) hj']
        intro hEq
        have hHead : true = false := (List.cons.inj hEq).1
        nomatch hHead
    · have hjNotL : ¬ j < L := by omega0
      have hi' : i - L < (fibWords n).length := by
        rw [List.length_append, prependAll_length, prependAll_length] at hi; omega0
      have hj' : j - L < (fibWords n).length := by
        rw [List.length_append, prependAll_length, prependAll_length] at hj; omega0
      have hiR : i - L < (prependAll [false, true] (fibWords n)).length := by
        rw [prependAll_length]; exact hi'
      have hjR : j - L < (prependAll [false, true] (fibWords n)).length := by
        rw [prependAll_length]; exact hj'
      rw [list_getElem_append_right _ _ i (Nat.le_of_not_lt hiL) hi hiR,
          list_getElem_append_right _ _ j (Nat.le_of_not_lt hjNotL) hj hjR]
      rw [prependAll_get [false, true] (fibWords n) (i - L) hi',
          prependAll_get [false, true] (fibWords n) (j - L) hj']
      intro hEq
      have hTail1 := (List.cons.inj hEq).2
      have hTail2 := (List.cons.inj hTail1).2
      exact fibWords_distinct n (i - L) (j - L) hi' hj' (by omega0) hTail2

/-! ### Framed 5-bit primitive periodic codes (`2 ^ k` pairwise cyclically inequivalent words) -/

/-- Read the `r`-th binary digit of a natural number `code` (`0` = `false`, `1` = `true`). -/
@[expose] def bitAt (code r : Nat) : Bool :=
  (code / 2 ^ r) % 2 == 1

/-- Two distinct codes `a ≠ b < 2 ^ k` have a least differing bit position `r < k`. -/
def firstDiffBit : (k a b : Nat) → a < 2 ^ k → b < 2 ^ k → a ≠ b →
    { r : Nat // r < k ∧ bitAt a r ≠ bitAt b r ∧ ∀ s < r, bitAt a s = bitAt b s }
  | 0, a, b, ha, hb, hNe => by
    have h1 : (2 : Nat) ^ 0 = 1 := rfl
    rw [h1] at ha hb
    exact False.elim (hNe (by omega0))
  | k + 1, a, b, ha, hb, hNe =>
    if h0 : a % 2 = b % 2 then
      have hDivA := Data.Nat.Division.mod_add_div a 2
      have hDivB := Data.Nat.Division.mod_add_div b 2
      have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have ha' : a / 2 < 2 ^ k := by
        rw [hPow] at ha; generalize a / 2 = qa at hDivA; omega0
      have hb' : b / 2 < 2 ^ k := by
        rw [hPow] at hb; generalize b / 2 = qb at hDivB; omega0
      have hNeDiv : a / 2 ≠ b / 2 := fun hEq => by
        rw [h0, hEq] at hDivA
        exact hNe (hDivA.symm.trans hDivB)
      let ⟨r, hrLt, hrDiff, hrMin⟩ := firstDiffBit k (a / 2) (b / 2) ha' hb' hNeDiv
      ⟨r + 1, Nat.succ_lt_succ hrLt, by
        unfold bitAt at hrDiff ⊢
        have hPowPos : 0 < 2 ^ r := two_pow_pos r
        have hEqA : a / 2 ^ (r + 1) = (a / 2) / 2 ^ r := by
          rw [Nat.pow_succ, Nat.mul_comm, ← nat_div_div_eq_div_mul a 2 (2 ^ r) (by decide) hPowPos]
        have hEqB : b / 2 ^ (r + 1) = (b / 2) / 2 ^ r := by
          rw [Nat.pow_succ, Nat.mul_comm, ← nat_div_div_eq_div_mul b 2 (2 ^ r) (by decide) hPowPos]
        rw [hEqA, hEqB]
        exact hrDiff,
        fun s hs => by
          cases s with
          | zero =>
            unfold bitAt
            have h1 : (2 : Nat) ^ 0 = 1 := rfl
            rw [h1, Nat.div_one, Nat.div_one, h0]
          | succ s' =>
            unfold bitAt
            have hPowPos : 0 < 2 ^ s' := two_pow_pos s'
            have hEqA : a / 2 ^ (s' + 1) = (a / 2) / 2 ^ s' := by
              rw [Nat.pow_succ, Nat.mul_comm, ← nat_div_div_eq_div_mul a 2 (2 ^ s') (by decide) hPowPos]
            have hEqB : b / 2 ^ (s' + 1) = (b / 2) / 2 ^ s' := by
              rw [Nat.pow_succ, Nat.mul_comm, ← nat_div_div_eq_div_mul b 2 (2 ^ s') (by decide) hPowPos]
            rw [hEqA, hEqB]
            exact hrMin s' (Nat.lt_of_succ_lt_succ hs)⟩
    else
      ⟨0, Nat.zero_lt_succ k, by
        unfold bitAt
        have h1 : (2 : Nat) ^ 0 = 1 := rfl
        rw [h1, Nat.div_one, Nat.div_one]
        have hA := Nat.mod_lt a (by decide : 0 < 2)
        have hB := Nat.mod_lt b (by decide : 0 < 2)
        intro hEq
        cases haM : a % 2 with
        | zero =>
          cases hbM : b % 2 with
          | zero => exact h0 (haM.trans hbM.symm)
          | succ b' =>
            have hb1 : b' = 0 := by omega0
            subst hb1; rw [haM, hbM] at hEq; nomatch hEq
        | succ a' =>
          have ha1 : a' = 0 := by omega0
          subst ha1
          cases hbM : b % 2 with
          | zero => rw [haM, hbM] at hEq; nomatch hEq
          | succ b' =>
            have hb1 : b' = 0 := by omega0
            subst hb1; exact h0 (haM.trans hbM.symm),
        fun _ hs => False.elim (Nat.not_lt_zero _ hs)⟩

/-- Total length `4 + 5 * k` of a `k`-bit framed primitive code word. -/
@[expose] def framedLen (k : Nat) : Nat := 4 + 5 * k

/-- Positivity of `framedLen k`. -/
theorem framedLen_pos (k : Nat) : 0 < framedLen k := by
  unfold framedLen; omega0

/-- `framedLen k ≠ 3` for all `k`. -/
theorem framedLen_ne_three (k : Nat) : framedLen k ≠ 3 := by
  unfold framedLen; omega0

/-- Underlying `Nat`-indexed symbol formula for framed primitive words. -/
@[expose] def framedSymbolAt (code n : Nat) : Bool :=
  if n < 4 then
    if n = 0 then false else true
  else
    let off := (n - 4) % 5
    let r := (n - 4) / 5
    if off = 0 then false
    else if off = 1 then true
    else if off = 2 then bitAt code r
    else if off = 3 then !(bitAt code r)
    else true

/-- Symbol of the `k`-bit framed code word for `code : Nat` at index `i : Fin (framedLen k)`. -/
@[expose] def framedSymbol (k code : Nat) (i : Fin (framedLen k)) : Bool :=
  framedSymbolAt code i.val

/-- Cyclic successor in `Fin (framedLen k)`. -/
@[expose] def framedNext (k : Nat) (i : Fin (framedLen k)) : Fin (framedLen k) :=
  if h : i.val + 1 < framedLen k then ⟨i.val + 1, h⟩ else ⟨0, framedLen_pos k⟩

/-- Cyclic shift `(i + s) % framedLen k`. -/
@[expose] def framedShift (k : Nat) (i : Fin (framedLen k)) (s : Nat) : Fin (framedLen k) :=
  ⟨(i.val + s) % framedLen k, Nat.mod_lt _ (framedLen_pos k)⟩

/-- Helper: `framedSymbol` at index `0` is `false` (`A`), and at `1, 2, 3` is `true` (`B`). -/
theorem framedSymbol_header (k code : Nat) :
    framedSymbol k code ⟨0, framedLen_pos k⟩ = false ∧
    framedSymbol k code ⟨1, by unfold framedLen; omega0⟩ = true ∧
    framedSymbol k code ⟨2, by unfold framedLen; omega0⟩ = true ∧
    framedSymbol k code ⟨3, by unfold framedLen; omega0⟩ = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Helper: evaluate `framedSymbolAt code (4 + 5 * r + off)` for `off < 5`. -/
private theorem framedSymbolAt_block (code r off : Nat) (hoff : off < 5) :
    framedSymbolAt code (4 + 5 * r + off) =
      if off = 0 then false
      else if off = 1 then true
      else if off = 2 then bitAt code r
      else if off = 3 then !(bitAt code r)
      else true := by
  unfold framedSymbolAt
  rw [ite_eq_right (by omega0 : ¬ 4 + 5 * r + off < 4)]
  have hSub : 4 + 5 * r + off - 4 = off + r * 5 := by omega0
  have hMod : (4 + 5 * r + off - 4) % 5 = off := by
    rw [hSub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff]
  have hDiv : (4 + 5 * r + off - 4) / 5 = r := by
    rw [hSub, nat_add_mul_div_right off r 5 hoff]
  dsimp only
  rw [hMod, hDiv]

/-- Helper: for any `r < k`, offset `2` of block `r` reads `bitAt code r`. -/
theorem framedSymbol_block_bit (k code r : Nat) (hr : r < k) :
    framedSymbol k code ⟨4 + 5 * r + 2, by unfold framedLen; omega0⟩ = bitAt code r := by
  unfold framedSymbol
  rw [framedSymbolAt_block code r 2 (by decide)]
  rfl

/-- Every framed word has NO cyclic consecutive `A A` (`false, false`). -/
theorem framedSymbol_noCyclicAdjA (k code : Nat) (i : Fin (framedLen k)) :
    framedSymbol k code i = false → framedSymbol k code (framedNext k i) = true := by
  intro hFalse
  by_cases h0 : i.val = 0
  · have hNext : framedNext k i = ⟨1, by unfold framedLen; omega0⟩ := by
      apply Fin.ext; unfold framedNext
      rw [dite_eq_left (by unfold framedLen; omega0)]; change i.val + 1 = 1; omega0
    rw [hNext]; exact (framedSymbol_header k code).2.1
  · by_cases hLt4 : i.val < 4
    · exfalso
      unfold framedSymbol framedSymbolAt at hFalse
      rw [ite_eq_left hLt4, ite_eq_right h0] at hFalse
      nomatch hFalse
    · have hOffLt : (i.val - 4) % 5 < 5 := Nat.mod_lt _ (by decide : 0 < 5)
      have hDivEq := Data.Nat.Division.mod_add_div (i.val - 4) 5
      generalize hOff : (i.val - 4) % 5 = off at hOffLt hDivEq
      generalize hR : (i.val - 4) / 5 = r at hDivEq
      have hIVal : i.val = 4 + 5 * r + off := by omega0
      have hSymI : framedSymbol k code i = framedSymbolAt code (4 + 5 * r + off) := by
        unfold framedSymbol; rw [hIVal]
      rw [hSymI, framedSymbolAt_block code r off hOffLt] at hFalse
      have hNextLt : i.val + 1 < framedLen k := by
        have hEnd : i.val + 1 = framedLen k → False := fun hE => by
          unfold framedLen at hE
          have hOff4 : off = 4 := by omega0
          subst hOff4; nomatch hFalse
        by_cases hEq : i.val + 1 = framedLen k
        · exact False.elim (hEnd hEq)
        · have := i.isLt; omega0
      have hNextVal : (framedNext k i).val = 4 + 5 * r + (off + 1) := by
        unfold framedNext; rw [dite_eq_left hNextLt]; change i.val + 1 = _; omega0
      unfold framedSymbol
      rw [hNextVal]
      cases off with
      | zero => rw [framedSymbolAt_block code r 1 (by decide)]; rfl
      | succ o1 =>
        cases o1 with
        | zero => nomatch hFalse
        | succ o2 =>
          cases o2 with
          | zero =>
            rw [framedSymbolAt_block code r 3 (by decide)]
            change bitAt code r = false at hFalse
            change !(bitAt code r) = true
            rw [hFalse]; rfl
          | succ o3 =>
            cases o3 with
            | zero => rw [framedSymbolAt_block code r 4 (by decide)]; rfl
            | succ o4 =>
              have h4 : o4 = 0 := by omega0
              subst h4; nomatch hFalse

/-- Helper: every cyclic index `j` with `j.val ≠ 1` has a `false` (`A`) within `{j, j+1, j+2}`. -/
theorem framedSymbol_unique_BBB (k code : Nat) (j : Fin (framedLen k))
    (h0 : framedSymbol k code j = true)
    (h1 : framedSymbol k code (framedShift k j 1) = true)
    (h2 : framedSymbol k code (framedShift k j 2) = true) : j.val = 1 := by
  by_cases hJ1 : j.val = 1
  · exact hJ1
  · exfalso
    by_cases hJ0 : j.val = 0
    · have hE : j = ⟨0, framedLen_pos k⟩ := Fin.ext hJ0
      rw [hE, (framedSymbol_header k code).1] at h0; nomatch h0
    · by_cases hJ2 : j.val = 2
      · by_cases hk0 : k = 0
        · subst hk0
          have hE : (framedShift 0 j 2).val = 0 := by unfold framedShift framedLen; rw [hJ2]
          unfold framedSymbol at h2; rw [hE] at h2; nomatch h2
        · have hLt4 : 4 < framedLen k := by unfold framedLen; omega0
          have hE : (framedShift k j 2).val = 4 := by
            unfold framedShift; change (j.val + 2) % framedLen k = 4; rw [hJ2]; exact Nat.mod_eq_of_lt hLt4
          unfold framedSymbol at h2; rw [hE] at h2; nomatch h2
      · by_cases hJ3 : j.val = 3
        · by_cases hk0 : k = 0
          · subst hk0
            have hE : (framedShift 0 j 1).val = 0 := by unfold framedShift framedLen; rw [hJ3]
            unfold framedSymbol at h1; rw [hE] at h1; nomatch h1
          · have hLt4 : 4 < framedLen k := by unfold framedLen; omega0
            have hE : (framedShift k j 1).val = 4 := by
              unfold framedShift; change (j.val + 1) % framedLen k = 4; rw [hJ3]; exact Nat.mod_eq_of_lt hLt4
            unfold framedSymbol at h1; rw [hE] at h1; nomatch h1
        · have hOffLt : (j.val - 4) % 5 < 5 := Nat.mod_lt _ (by decide : 0 < 5)
          have hDivEq := Data.Nat.Division.mod_add_div (j.val - 4) 5
          generalize hOff : (j.val - 4) % 5 = off at hOffLt hDivEq
          generalize hR : (j.val - 4) / 5 = r at hDivEq
          have hRLt : r < k := by have := j.isLt; unfold framedLen at this; omega0
          have hJVal : j.val = 4 + 5 * r + off := by omega0
          unfold framedSymbol at h0 h1 h2
          cases off with
          | zero =>
            rw [hJVal, framedSymbolAt_block code r 0 (by decide)] at h0; nomatch h0
          | succ o1 =>
            cases o1 with
            | zero =>
              have hS1 : (framedShift k j 1).val = 4 + 5 * r + 2 := by
                unfold framedShift; change (j.val + 1) % framedLen k = _
                rw [Nat.mod_eq_of_lt (by unfold framedLen; omega0)]; omega0
              have hS2 : (framedShift k j 2).val = 4 + 5 * r + 3 := by
                unfold framedShift; change (j.val + 2) % framedLen k = _
                rw [Nat.mod_eq_of_lt (by unfold framedLen; omega0)]; omega0
              rw [hS1, framedSymbolAt_block code r 2 (by decide)] at h1
              rw [hS2, framedSymbolAt_block code r 3 (by decide)] at h2
              change bitAt code r = true at h1
              change !(bitAt code r) = true at h2
              rw [h1] at h2; nomatch h2
            | succ o2 =>
              cases o2 with
              | zero =>
                have hS1 : (framedShift k j 1).val = 4 + 5 * r + 3 := by
                  unfold framedShift; change (j.val + 1) % framedLen k = _
                  rw [Nat.mod_eq_of_lt (by unfold framedLen; omega0)]; omega0
                rw [hJVal, framedSymbolAt_block code r 2 (by decide)] at h0
                rw [hS1, framedSymbolAt_block code r 3 (by decide)] at h1
                change bitAt code r = true at h0
                change !(bitAt code r) = true at h1
                rw [h0] at h1; nomatch h1
              | succ o3 =>
                cases o3 with
                | zero =>
                  by_cases hLast : r + 1 = k
                  · have hS2 : (framedShift k j 2).val = 0 := by
                      unfold framedShift framedLen; change (j.val + 2) % (4 + 5 * k) = 0
                      have hEq : j.val + 2 = 4 + 5 * k := by omega0
                      rw [hEq, Nat.mod_self]
                    rw [hS2] at h2; nomatch h2
                  · have hS2 : (framedShift k j 2).val = 4 + 5 * (r + 1) + 0 := by
                      unfold framedShift; change (j.val + 2) % framedLen k = _
                      rw [Nat.mod_eq_of_lt (by unfold framedLen; omega0)]; omega0
                    rw [hS2, framedSymbolAt_block code (r + 1) 0 (by decide)] at h2; nomatch h2
                | succ o4 =>
                  have h4 : o4 = 0 := by omega0
                  subst h4
                  by_cases hLast : r + 1 = k
                  · have hS1 : (framedShift k j 1).val = 0 := by
                      unfold framedShift framedLen; change (j.val + 1) % (4 + 5 * k) = 0
                      have hEq : j.val + 1 = 4 + 5 * k := by omega0
                      rw [hEq, Nat.mod_self]
                    rw [hS1] at h1; nomatch h1
                  · have hS1 : (framedShift k j 1).val = 4 + 5 * (r + 1) + 0 := by
                      unfold framedShift; change (j.val + 1) % framedLen k = _
                      rw [Nat.mod_eq_of_lt (by unfold framedLen; omega0)]; omega0
                    rw [hS1, framedSymbolAt_block code (r + 1) 0 (by decide)] at h1; nomatch h1

/-- Helper: nested shift addition in `Fin (framedLen k)`. -/
private theorem framedShift_add (k : Nat) (i : Fin (framedLen k)) (a b : Nat) :
    framedShift k (framedShift k i a) b = framedShift k i (a + b) := by
  apply Fin.ext
  unfold framedShift
  change ((i.val + a) % framedLen k + b) % framedLen k = (i.val + (a + b)) % framedLen k
  have hDiv := Data.Nat.Division.mod_add_div (i.val + a) (framedLen k)
  have hEq : i.val + (a + b) = ((i.val + a) % framedLen k + b) + ((i.val + a) / framedLen k) * framedLen k := by
    have hMul : framedLen k * ((i.val + a) / framedLen k) = ((i.val + a) / framedLen k) * framedLen k :=
      Nat.mul_comm _ _
    omega0
  rw [hEq, Nat.add_mul_mod_self_right]

/-- Every framed code word is **primitive**: for any proper shift `1 ≤ s < framedLen k`,
there is an explicit index `j` where `framedSymbol k code j ≠ framedSymbol k code (framedShift k j s)`. -/
theorem framedSymbol_primitive (k code s : Nat) (hs1 : 1 ≤ s) (hsLt : s < framedLen k) :
    ∃ j : Fin (framedLen k), framedSymbol k code j ≠ framedSymbol k code (framedShift k j s) := by
  let i1 : Fin (framedLen k) := ⟨1, by unfold framedLen; omega0⟩
  let i2 : Fin (framedLen k) := ⟨2, by unfold framedLen; omega0⟩
  let i3 : Fin (framedLen k) := ⟨3, by unfold framedLen; omega0⟩
  by_cases h1 : framedSymbol k code (framedShift k i1 s) = true
  · by_cases h2 : framedSymbol k code (framedShift k i2 s) = true
    · by_cases h3 : framedSymbol k code (framedShift k i3 s) = true
      · exfalso
        have hSh2 : framedShift k (framedShift k i1 s) 1 = framedShift k i2 s := by
          rw [framedShift_add]; apply Fin.ext; unfold framedShift
          change (1 + (s + 1)) % framedLen k = (2 + s) % framedLen k
          rw [show 1 + (s + 1) = 2 + s by omega0]
        have hSh3 : framedShift k (framedShift k i1 s) 2 = framedShift k i3 s := by
          rw [framedShift_add]; apply Fin.ext; unfold framedShift
          change (1 + (s + 2)) % framedLen k = (3 + s) % framedLen k
          rw [show 1 + (s + 2) = 3 + s by omega0]
        have hPos1 := framedSymbol_unique_BBB k code (framedShift k i1 s) h1 (hSh2.symm ▸ h2) (hSh3.symm ▸ h3)
        unfold framedShift at hPos1
        change (1 + s) % framedLen k = 1 at hPos1
        by_cases hSmall : 1 + s < framedLen k
        · rw [Nat.mod_eq_of_lt hSmall] at hPos1; omega0
        · have hSub : 1 + s = framedLen k + (1 + s - framedLen k) := by omega0
          rw [hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega0)] at hPos1
          omega0
      · exact ⟨i3, fun hEq => h3 (hEq.symm.trans (framedSymbol_header k code).2.2.2)⟩
    · exact ⟨i2, fun hEq => h2 (hEq.symm.trans (framedSymbol_header k code).2.2.1)⟩
  · exact ⟨i1, fun hEq => h1 (hEq.symm.trans (framedSymbol_header k code).2.1)⟩

/-- Any two distinct codes `c1 ≠ c2 < 2 ^ k` produce **cyclically inequivalent** framed words:
for EVERY cyclic shift `s`, there is an explicit index `j` where `w_{c1}[j] ≠ w_{c2}[(j + s) % n]`. -/
theorem framedSymbol_cyclically_inequiv (k c1 c2 : Nat)
    (h1Lt : c1 < 2 ^ k) (h2Lt : c2 < 2 ^ k) (hNe : c1 ≠ c2) (s : Nat) :
    ∃ j : Fin (framedLen k), framedSymbol k c1 j ≠ framedSymbol k c2 (framedShift k j s) := by
  let s' := s % framedLen k
  have hShiftEq : ∀ j : Fin (framedLen k), framedShift k j s = framedShift k j s' := fun j => by
    apply Fin.ext; unfold framedShift
    change (j.val + s) % framedLen k = (j.val + s % framedLen k) % framedLen k
    have hDiv := Data.Nat.Division.mod_add_div s (framedLen k)
    have hEq : j.val + s = (j.val + s % framedLen k) + (s / framedLen k) * framedLen k := by
      have hMul : framedLen k * (s / framedLen k) = (s / framedLen k) * framedLen k := Nat.mul_comm _ _
      omega0
    rw [hEq, Nat.add_mul_mod_self_right]
  by_cases hs0 : s' = 0
  · let ⟨r, hrLt, hrDiff, _⟩ := firstDiffBit k c1 c2 h1Lt h2Lt hNe
    let j : Fin (framedLen k) := ⟨4 + 5 * r + 2, by unfold framedLen; omega0⟩
    refine ⟨j, ?_⟩
    rw [hShiftEq j, hs0]
    have hId : framedShift k j 0 = j := Fin.ext (by
      unfold framedShift; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt j.isLt)
    rw [hId, framedSymbol_block_bit k c1 r hrLt, framedSymbol_block_bit k c2 r hrLt]
    exact hrDiff
  · let i1 : Fin (framedLen k) := ⟨1, by unfold framedLen; omega0⟩
    let i2 : Fin (framedLen k) := ⟨2, by unfold framedLen; omega0⟩
    let i3 : Fin (framedLen k) := ⟨3, by unfold framedLen; omega0⟩
    by_cases ha : framedSymbol k c2 (framedShift k i1 s) = true
    · by_cases hb : framedSymbol k c2 (framedShift k i2 s) = true
      · by_cases hc : framedSymbol k c2 (framedShift k i3 s) = true
        · exfalso
          have hSh2 : framedShift k (framedShift k i1 s) 1 = framedShift k i2 s := by
            rw [framedShift_add]; apply Fin.ext; unfold framedShift
            change (1 + (s + 1)) % framedLen k = (2 + s) % framedLen k
            rw [show 1 + (s + 1) = 2 + s by omega0]
          have hSh3 : framedShift k (framedShift k i1 s) 2 = framedShift k i3 s := by
            rw [framedShift_add]; apply Fin.ext; unfold framedShift
            change (1 + (s + 2)) % framedLen k = (3 + s) % framedLen k
            rw [show 1 + (s + 2) = 3 + s by omega0]
          have hPos1 := framedSymbol_unique_BBB k c2 (framedShift k i1 s) ha (hSh2.symm ▸ hb) (hSh3.symm ▸ hc)
          rw [hShiftEq i1] at hPos1
          unfold framedShift at hPos1
          change (1 + s') % framedLen k = 1 at hPos1
          have hsLt : s' < framedLen k := Nat.mod_lt s (framedLen_pos k)
          by_cases hSmall : 1 + s' < framedLen k
          · rw [Nat.mod_eq_of_lt hSmall] at hPos1; omega0
          · have hSub : 1 + s' = framedLen k + (1 + s' - framedLen k) := by omega0
            rw [hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega0)] at hPos1
            omega0
        · exact ⟨i3, fun hEq => hc (hEq.symm.trans (framedSymbol_header k c1).2.2.2)⟩
      · exact ⟨i2, fun hEq => hb (hEq.symm.trans (framedSymbol_header k c1).2.2.1)⟩
    · exact ⟨i1, fun hEq => ha (hEq.symm.trans (framedSymbol_header k c1).2.1)⟩

end Purelib.Dynamics.Interval.Entropy
end
