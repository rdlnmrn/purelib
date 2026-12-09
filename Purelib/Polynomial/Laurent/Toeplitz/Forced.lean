module

public import Purelib.Polynomial.Laurent.WienerHopf
public import Purelib.Polynomial.Recurrence.Boundary
public import Purelib.Polynomial.Recurrence.Mode.Roots
import Purelib.Polynomial.Recurrence.Mode.Algebra
import Purelib.Polynomial.Dense.Roots.Bank.Evaluation
import Purelib.Data.List.GetD
import Purelib.Data.Vector.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Forced half-line scalar Laurent–Toeplitz boundary solver

Solves finitely supported forced half-line Toeplitz equations `T_f u = g` under the
original left-boundary (`u_{<0} = 0`) and decaying inside-mode tail conventions.
Uses the finite Wiener–Hopf factorization `P(z) = P_-(z) P_+(z)` to construct a
particular tail-decaying solution (`P_+(S) v = g_{p+·}` backward, `P_-(S) u_part = v`
forward), reduces the startup residual directly to the retained normal form in
`RootIsolation.Multiplicity.Circle.Recurrence`, and returns either:
- a certified particular solution plus the full homogeneous inside-mode kernel basis, or
- a certified compatibility obstruction with nonzero complementary coordinates when the
  forcing fails the cokernel orthogonality conditions.
-/

public section

namespace Purelib.Polynomial.Laurent.Toeplitz.Forced

open Purelib.Data
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector.Basic
open Purelib.Data.List (getD)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.Monogenic
open Purelib.Algebra.Monogenic.Cyclic
open Purelib.LinearAlgebra.Matrix
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Multiplicity.Roots.Stages
open Purelib.Polynomial.Dense.Roots
open Purelib.Polynomial.Recurrence
open Purelib.Polynomial.Laurent.Basic (LaurentPolynomial)
open Purelib.Polynomial.Laurent.Normalization (Normalized)
open Purelib.Polynomial.Laurent.WienerHopf
open Purelib.RationalFunctions.Curve.Canonical.Circle
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.RootIsolation.Multiplicity.Circle (Inventory SideLocations SideArgument)
open Purelib.RootIsolation.Multiplicity.Circle renaming Recurrence → RootRecurrence

/-! ## Half-line scalar Toeplitz action on infinite sequences -/

section SequenceSolvers

variable {K : Type*} [CommRing K]

/-- Half-line scalar Toeplitz row `(T_f u)_n = ∑_j a_j u_{n + j - p}` with zero-left convention
(`u_k = 0` for `k < 0`), matching `Purelib.Polynomial.Recurrence.row` on finite prefixes. -/
@[expose] def toeplitzRow (poly : DensePolynomial K) (shift : Nat) (u : Nat → K) (n : Nat) : K :=
  let cs := poly.coeffs.reverse
  sumFin fun j : Fin cs.length =>
    getD cs j.val 0 * if shift ≤ n + j.val then u (n + j.val - shift) else 0

/-- For every tail site `n = shift + t`, `toeplitzRow` equals the forward-shift operator `applyPoly`. -/
theorem toeplitzRow_tail (poly : DensePolynomial K) (shift : Nat) (u : Nat → K) (t : Nat) :
    toeplitzRow poly shift u (shift + t) = applyPoly poly u t := by
  unfold toeplitzRow applyPoly
  rw [applyCoeffs_eq_sumFin_reverse]
  apply sumFin_congr; intro j
  have hGe : shift ≤ shift + t + j.val := by omega0
  have hSub : shift + t + j.val - shift = t + j.val := by omega0
  rw [ite_eq_left hGe, hSub]

/-- `toeplitzRow` is additive in the sequence `u`. -/
theorem toeplitzRow_add (poly : DensePolynomial K) (shift : Nat) (u v : Nat → K) (n : Nat) :
    toeplitzRow poly shift (fun k => u k + v k) n =
      toeplitzRow poly shift u n + toeplitzRow poly shift v n := by
  unfold toeplitzRow
  rw [← sumFin_add]
  apply sumFin_congr; intro j
  by_cases h : shift ≤ n + j.val
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, mul_add]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, mul_zero, add_zero]

/-- `toeplitzRow` is homogeneous in the sequence `u`. -/
theorem toeplitzRow_scale (poly : DensePolynomial K) (shift : Nat) (c : K) (u : Nat → K) (n : Nat) :
    toeplitzRow poly shift (fun k => c * u k) n = c * toeplitzRow poly shift u n := by
  unfold toeplitzRow
  rw [← sumFin_mul_left]
  apply sumFin_congr; intro j
  by_cases h : shift ≤ n + j.val
  · rw [ite_eq_left h, ite_eq_left h]; ring0
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

/-- `toeplitzRow` on the zero sequence vanishes at every site. -/
theorem toeplitzRow_zero (poly : DensePolynomial K) (shift : Nat) (n : Nat) :
    toeplitzRow poly shift (fun _ => 0) n = 0 := by
  unfold toeplitzRow
  refine (sumFin_congr fun j => ?_).trans sumFin_zero
  by_cases h : shift ≤ n + j.val
  · rw [ite_eq_left h, mul_zero]
  · rw [ite_eq_right h, mul_zero]

/-- On startup rows `n < shift`, `toeplitzRow` agrees identically with `Recurrence.row`
whenever the finite horizon `v : Vec K horizon` matches `u` on `0 .. horizon - 1`. -/
theorem toeplitzRow_eq_recurrence_row (poly : DensePolynomial K) (shift horizon : Nat)
    (hRoom : poly.coeffs.reverse.length ≤ horizon)
    (u : Nat → K) (v : Vec K horizon) (hAgree : ∀ k : Fin horizon, v k = u k.val)
    (n : Fin shift) :
    toeplitzRow poly shift u n.val = Recurrence.row poly shift v n.val := by
  unfold toeplitzRow Recurrence.row
  apply sumFin_congr; intro j
  by_cases h : shift ≤ n.val + j.val
  · rw [ite_eq_left h, ite_eq_left h]
    have hLt : n.val + j.val - shift < horizon := by
      have hn := n.isLt; have hj := j.isLt; omega0
    rw [Recurrence.sample, dite_eq_left hLt, hAgree ⟨n.val + j.val - shift, hLt⟩]
  · rw [ite_eq_right h, ite_eq_right h]

/-- `toeplitzRow` is subtractive in the input sequence. -/
theorem toeplitzRow_sub (poly : DensePolynomial K) (shift : Nat) (u v : Nat → K) (n : Nat) :
    toeplitzRow poly shift (fun k => u k - v k) n =
      toeplitzRow poly shift u n - toeplitzRow poly shift v n := by
  have hCongr : toeplitzRow poly shift (fun k => u k - v k) n =
      toeplitzRow poly shift (fun k => u k + (-1 : K) * v k) n := by
    unfold toeplitzRow
    apply sumFin_congr; intro j
    by_cases h : shift ≤ n + j.val
    · rw [ite_eq_left h, ite_eq_left h]; ring0
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hCongr, toeplitzRow_add, toeplitzRow_scale]; ring0

/-- `applyPoly` is subtractive in the input sequence. -/
theorem applyPoly_seq_sub (p : DensePolynomial K) (u v : Nat → K) (start : Nat) :
    applyPoly p (fun k => u k - v k) start = applyPoly p u start - applyPoly p v start := by
  have hCongr : applyPoly p (fun k => u k - v k) start =
      applyPoly p (fun k => u k + (-1 : K) * v k) start := by
    unfold applyPoly
    exact applyCoeffs_congr p.coeffs _ _ start fun j _ => by ring0
  rw [hCongr, applyPoly_seq_add, applyPoly_seq_scale]; ring0

/-! ## Exact O(L · deg) backward solver for `P_+(S) v = h` -/

/-- Split a coefficient list into `(init, last)` so `cs = init ++ [last]` when nonempty. -/
@[expose] def splitLast : List K → List K × K
  | [] => ([], 0)
  | [c] => ([], c)
  | a :: b :: rest =>
      let p := splitLast (b :: rest)
      (a :: p.1, p.2)

/-- The last entry returned by `splitLast` equals `DensePolynomial.eval 0`. -/
theorem splitLast_snd_eq_eval_zero (p : DensePolynomial K) :
    (splitLast p.coeffs).2 = p.eval 0 := by
  have foldConst : ∀ (cs : List K) (acc : K),
      cs.foldl (fun v c => v * 0 + c) acc = (splitLast (acc :: cs)).2 := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons b rest ih =>
        intro acc
        change rest.foldl (fun v c => v * 0 + c) (acc * 0 + b) = (splitLast (b :: rest)).2
        rw [mul_zero, zero_add]
        exact ih b
  cases p with
  | mk coeffs =>
      cases coeffs with
      | nil => rfl
      | cons a rest =>
          change (splitLast (a :: rest)).2 =
            rest.foldl (fun v c => v * 0 + c) ((0 : K) * 0 + a)
          rw [mul_zero, zero_add]
          exact (foldConst rest a).symm

/-- `applyCoeffs cs v t` splits into the strictly forward part `applyCoeffs init v (t + 1)`
plus the diagonal constant term `c0 * v t`. -/
theorem applyCoeffs_splitLast (cs : List K) (v : Nat → K) (t : Nat) :
    applyCoeffs cs v t = applyCoeffs (splitLast cs).1 v (t + 1) + (splitLast cs).2 * v t := by
  induction cs with
  | nil =>
      change (0 : K) = 0 + 0 * v t
      rw [zero_mul, zero_add]
  | cons a rest ih =>
      cases rest with
      | nil =>
          change a * v (t + 0) + 0 = 0 + a * v t
          rw [Nat.add_zero, add_zero, zero_add]
      | cons b tail =>
          have hLen : (splitLast (b :: tail)).1.length = tail.length := by
            have aux : ∀ (x : K) (xs : List K), (splitLast (x :: xs)).1.length = xs.length := by
              intro x xs
              induction xs generalizing x with
              | nil => rfl
              | cons y ys ihy =>
                  change ((splitLast (y :: ys)).1.length) + 1 = ys.length + 1
                  rw [ihy y]
            exact aux b tail
          change a * v (t + (tail.length + 1)) + applyCoeffs (b :: tail) v t =
            (a * v (t + 1 + (splitLast (b :: tail)).1.length) +
              applyCoeffs (splitLast (b :: tail)).1 v (t + 1)) +
              (splitLast (b :: tail)).2 * v t
          rw [ih, hLen]
          have hIdx : t + (tail.length + 1) = t + 1 + tail.length := by omega0
          rw [hIdx]
          ring0

/-- Build the finite backward-solution table `[v(start), v(start + 1), ..., v(start + rem - 1)]`
by structural recursion on `rem`. -/
@[expose] def backwardTable (init : List K) (c0Inv : K) (h : Nat → K) : Nat → Nat → List K
  | 0, _ => []
  | rem + 1, start =>
      let tail := backwardTable init c0Inv h rem (start + 1)
      let vNext (n : Nat) : K := if start + 1 ≤ n then getD tail (n - (start + 1)) 0 else 0
      let vt := c0Inv * (h start - applyCoeffs init vNext (start + 1))
      vt :: tail

/-- Length of `backwardTable` equals its requested support length `rem`. -/
theorem backwardTable_length (init : List K) (c0Inv : K) (h : Nat → K) (rem start : Nat) :
    (backwardTable init c0Inv h rem start).length = rem := by
  induction rem generalizing start with
  | zero => rfl
  | succ rem ih =>
      change (backwardTable init c0Inv h rem (start + 1)).length + 1 = rem + 1
      rw [ih (start + 1)]

/-- Helper: `getD` past list length returns the default value `0`. -/
theorem getD_of_le_length {α : Type*} (d : α) : ∀ (xs : List α) (n : Nat), xs.length ≤ n → getD xs n d = d
  | [], _, _ => rfl
  | _ :: rest, 0, h => by cases h
  | _ :: rest, n + 1, h => getD_of_le_length d rest n (Nat.le_of_succ_le_succ h)

/-- Helper: `getD (a :: rest) (n + 1) d = getD rest n d`. -/
theorem getD_cons_succ {α : Type*} (a d : α) (rest : List α) (n : Nat) :
    getD (a :: rest) (n + 1) d = getD rest n d := rfl

/-- Helper: shifting index into `backwardTable` matches the recursive tail table. -/
private theorem backwardTable_getD_succ (init : List K) (c0Inv : K) (h : Nat → K)
    (rem start k : Nat) :
    getD (backwardTable init c0Inv h (rem + 1) start) (k + 1) 0 =
      getD (backwardTable init c0Inv h rem (start + 1)) k 0 := rfl

/-- Sequence defined by `backwardTable` on `0 .. support - 1` and `0` for `n ≥ support`. -/
@[expose] def backwardSeq (outPoly : DensePolynomial K) (c0Inv : K) (h : Nat → K) (support : Nat)
    (n : Nat) : K :=
  getD (backwardTable (splitLast outPoly.coeffs).1 c0Inv h support 0) n 0

/-- `backwardSeq` vanishes for every index `n ≥ support`. -/
theorem backwardSeq_zero_of_ge (outPoly : DensePolynomial K) (c0Inv : K) (h : Nat → K)
    (support n : Nat) (hGe : support ≤ n) :
    backwardSeq outPoly c0Inv h support n = 0 := by
  unfold backwardSeq
  apply getD_of_le_length
  rw [backwardTable_length]
  exact hGe

/-- Every entry `t < support` of `backwardTable` satisfies the exact backward recurrence relation. -/
private theorem backwardTable_eq (init : List K) (c0Inv : K) (h : Nat → K) :
    ∀ (rem start k : Nat), k < rem →
      getD (backwardTable init c0Inv h rem start) k 0 =
        c0Inv * (h (start + k) -
          applyCoeffs init (fun n => if start ≤ n then getD (backwardTable init c0Inv h rem start) (n - start) 0 else 0)
            (start + k + 1))
  | 0, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | rem + 1, start, 0, _ => by
      rw [Nat.add_zero]
      change c0Inv * (h start - applyCoeffs init
          (fun n => if start + 1 ≤ n then getD (backwardTable init c0Inv h rem (start + 1)) (n - (start + 1)) 0 else 0)
          (start + 1)) =
        c0Inv * (h start - applyCoeffs init
          (fun n => if start ≤ n then getD (backwardTable init c0Inv h (rem + 1) start) (n - start) 0 else 0)
          (start + 1))
      exact congrArg (fun x => c0Inv * (h start - x)) (applyCoeffs_congr init _ _ (start + 1) fun j _ => by
        have h1 : start + 1 ≤ start + 1 + j := by omega0
        have h2 : start ≤ start + 1 + j := by omega0
        rw [ite_eq_left h1, ite_eq_left h2]
        have hSub1 : start + 1 + j - (start + 1) = j := by omega0
        have hSub2 : start + 1 + j - start = j + 1 := by omega0
        rw [hSub1, hSub2, backwardTable_getD_succ])
  | rem + 1, start, k + 1, hk => by
      rw [backwardTable_getD_succ]
      have hRec := backwardTable_eq init c0Inv h rem (start + 1) k (Nat.lt_of_succ_lt_succ hk)
      have hIdx : start + 1 + k = start + (k + 1) := by omega0
      rw [hIdx] at hRec
      rw [hRec]
      exact congrArg (fun x => c0Inv * (h (start + (k + 1)) - x))
        (applyCoeffs_congr init _ _ (start + (k + 1) + 1) fun j _ => by
          have h1 : start + 1 ≤ start + (k + 1) + 1 + j := by omega0
          have h2 : start ≤ start + (k + 1) + 1 + j := by omega0
          rw [ite_eq_left h1, ite_eq_left h2]
          have hSub1 : start + (k + 1) + 1 + j - (start + 1) = k + 1 + j := by omega0
          have hSub2 : start + (k + 1) + 1 + j - start = (k + 1 + j) + 1 := by omega0
          rw [hSub1, hSub2, backwardTable_getD_succ])

/-- **Exact backward-solve theorem:** for every `t : Nat`, `applyPoly outPoly (backwardSeq ...) t = h t`
provided `h` is supported on `t < support` and `outPoly.eval 0 * c0Inv = 1`. -/
theorem applyPoly_backwardSeq (outPoly : DensePolynomial K) (c0Inv : K)
    (hUnit : outPoly.eval 0 * c0Inv = 1) (h : Nat → K) (support : Nat)
    (hSupp : ∀ t, support ≤ t → h t = 0) (t : Nat) :
    applyPoly outPoly (backwardSeq outPoly c0Inv h support) t = h t := by
  unfold applyPoly
  rw [applyCoeffs_splitLast]
  by_cases hLt : t < support
  · have hEq := backwardTable_eq (splitLast outPoly.coeffs).1 c0Inv h support 0 t hLt
    rw [Nat.zero_add] at hEq
    have hV : backwardSeq outPoly c0Inv h support t =
        c0Inv * (h t - applyCoeffs (splitLast outPoly.coeffs).1 (backwardSeq outPoly c0Inv h support) (t + 1)) := by
      unfold backwardSeq
      rw [hEq]
      exact congrArg (fun x => c0Inv * (h t - x))
        (applyCoeffs_congr (splitLast outPoly.coeffs).1 _ _ (t + 1) fun j _ => by
          rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero])
    rw [hV, splitLast_snd_eq_eval_zero]
    calc
      applyCoeffs (splitLast outPoly.coeffs).1 (backwardSeq outPoly c0Inv h support) (t + 1) +
          outPoly.eval 0 * (c0Inv * (h t -
            applyCoeffs (splitLast outPoly.coeffs).1 (backwardSeq outPoly c0Inv h support) (t + 1))) =
        applyCoeffs (splitLast outPoly.coeffs).1 (backwardSeq outPoly c0Inv h support) (t + 1) +
          (outPoly.eval 0 * c0Inv) * (h t -
            applyCoeffs (splitLast outPoly.coeffs).1 (backwardSeq outPoly c0Inv h support) (t + 1)) := by ring0
      _ = applyCoeffs (splitLast outPoly.coeffs).1 (backwardSeq outPoly c0Inv h support) (t + 1) +
          1 * (h t - applyCoeffs (splitLast outPoly.coeffs).1 (backwardSeq outPoly c0Inv h support) (t + 1)) := by
            rw [hUnit]
      _ = h t := by ring0
  · have hGe : support ≤ t := Nat.le_of_not_lt hLt
    have hShift0 : applyCoeffs (splitLast outPoly.coeffs).1 (backwardSeq outPoly c0Inv h support) (t + 1) = 0 := by
      rw [applyCoeffs_congr _ _ (fun _ => 0) (t + 1) (fun j _ =>
        backwardSeq_zero_of_ge outPoly c0Inv h support (t + 1 + j) (by omega0))]
      exact applyPoly_seq_zero ⟨(splitLast outPoly.coeffs).1⟩ (t + 1)
    rw [hShift0, backwardSeq_zero_of_ge outPoly c0Inv h support t hGe, hSupp t hGe, mul_zero, add_zero]

/-! ## Exact O(n · m) forward solver for monic `P_-(S) u = v` -/

/-- Build the reversed prefix `[u(len - 1), ..., u(0)]` of the unique forward solution of
`u(t + m) + applyCoeffs tail u t = v t` with initial values `initVals 0, ..., initVals (m - 1)`. -/
@[expose] def forwardRev (tail : List K) (initVals : Nat → K) (v : Nat → K) : Nat → List K
  | 0 => []
  | n + 1 =>
      let prev := forwardRev tail initVals v n
      let nextVal : K :=
        if n < tail.length then
          initVals n
        else
          let t := n - tail.length
          let uPrev (k : Nat) : K := if k < n then getD prev (n - 1 - k) 0 else 0
          v t - applyCoeffs tail uPrev t
      nextVal :: prev

/-- Length of `forwardRev` equals its requested prefix length. -/
theorem forwardRev_length (tail : List K) (initVals : Nat → K) (v : Nat → K) (n : Nat) :
    (forwardRev tail initVals v n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (forwardRev tail initVals v n).length + 1 = n + 1
      rw [ih]

/-- Prefix consistency: reading index `k < n` from `forwardRev ... (n + 1)` matches `forwardRev ... n`. -/
private theorem forwardRev_getD_step (tail : List K) (initVals : Nat → K) (v : Nat → K)
    (n k : Nat) (hk : k < n) :
    getD (forwardRev tail initVals v (n + 1)) (n - k) 0 =
      getD (forwardRev tail initVals v n) (n - 1 - k) 0 := by
  have hSub : n - k = (n - 1 - k) + 1 := by omega0
  rw [hSub]
  rfl

/-- Prefix consistency for any `m ≥ k + 1`: reading index `k` from `forwardRev ... m` equals
reading the head of `forwardRev ... (k + 1)`. -/
private theorem forwardRev_getD_eq (tail : List K) (initVals : Nat → K) (v : Nat → K)
    (m k : Nat) (hk : k < m) :
    getD (forwardRev tail initVals v m) (m - 1 - k) 0 =
      getD (forwardRev tail initVals v (k + 1)) 0 0 := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ hk)
  | succ m ih =>
      by_cases hEq : k = m
      · subst hEq
        have hZ : k + 1 - 1 - k = 0 := by omega0
        rw [hZ]
      · have hLt : k < m := by omega0
        have hSub : m + 1 - 1 - k = m - k := by omega0
        rw [hSub, forwardRev_getD_step tail initVals v m k hLt, ih hLt]

/-- The infinite sequence produced by `forwardRev`. -/
@[expose] def forwardSeq (tail : List K) (initVals : Nat → K) (v : Nat → K) (n : Nat) : K :=
  getD (forwardRev tail initVals v (n + 1)) 0 0

/-- For `n < tail.length`, `forwardSeq` reproduces `initVals n`. -/
theorem forwardSeq_init (tail : List K) (initVals : Nat → K) (v : Nat → K)
    (n : Nat) (hn : n < tail.length) :
    forwardSeq tail initVals v n = initVals n := by
  unfold forwardSeq forwardRev
  change (if n < tail.length then initVals n else _) = initVals n
  rw [ite_eq_left hn]

/-- **Exact forward-solve theorem:** for every `t : Nat`,
`applyCoeffs (1 :: tail) (forwardSeq tail initVals v) t = v t`. -/
theorem applyCoeffs_forwardSeq (tail : List K) (initVals : Nat → K) (v : Nat → K) (t : Nat) :
    applyCoeffs (1 :: tail) (forwardSeq tail initVals v) t = v t := by
  rw [applyCoeffs, one_mul]
  have hAt : forwardSeq tail initVals v (t + tail.length) =
      v t - applyCoeffs tail (forwardSeq tail initVals v) t := by
    have hNotLt : ¬(t + tail.length < tail.length) := by omega0
    have hSub : t + tail.length - tail.length = t := by omega0
    change (if t + tail.length < tail.length then initVals (t + tail.length)
      else v (t + tail.length - tail.length) -
        applyCoeffs tail
          (fun k => if k < t + tail.length then
            getD (forwardRev tail initVals v (t + tail.length)) (t + tail.length - 1 - k) 0 else 0)
          (t + tail.length - tail.length)) =
      v t - applyCoeffs tail (forwardSeq tail initVals v) t
    rw [ite_eq_right hNotLt, hSub]
    exact congrArg (fun x => v t - x) (applyCoeffs_congr tail _ _ t fun j hj => by
      have hLt : t + j < t + tail.length := by omega0
      rw [ite_eq_left hLt]
      exact forwardRev_getD_eq tail initVals v (t + tail.length) (t + j) hLt)
  rw [hAt]
  ring0

/-- Convenience wrapper for solving a monic inside polynomial `inPoly` (`IsMonic inPoly m`) forward
with zero initial conditions `u_0 = ... = u_{m-1} = 0`. -/
@[expose] def monicForwardSeq (inPoly : DensePolynomial K) (v : Nat → K) (n : Nat) : K :=
  forwardSeq inPoly.coeffs.tail (fun _ => 0) v n

/-- `applyPoly inPoly (monicForwardSeq inPoly v) t = v t` for every monic `inPoly`. -/
theorem applyPoly_monicForwardSeq {inPoly : DensePolynomial K} {m : Nat}
    (hm : IsMonic inPoly m) (v : Nat → K) (t : Nat) :
    applyPoly inPoly (monicForwardSeq inPoly v) t = v t := by
  rcases hm with ⟨tail, hCoeffs, _⟩
  unfold applyPoly monicForwardSeq
  rw [hCoeffs]
  exact applyCoeffs_forwardSeq tail (fun _ => 0) v t

/-- Homogeneous forward sequence of a monic inside polynomial from arbitrary initial coordinates `Vec K m`. -/
@[expose] def monicHomSeq (inPoly : DensePolynomial K) {m : Nat} (coords : Vec K m) (n : Nat) : K :=
  forwardSeq inPoly.coeffs.tail (fun k => if hk : k < m then coords ⟨k, hk⟩ else 0) (fun _ => 0) n

/-- `monicHomSeq` is annihilated by `inPoly` at every site `t`. -/
theorem applyPoly_monicHomSeq {inPoly : DensePolynomial K} {m : Nat}
    (hm : IsMonic inPoly m) (coords : Vec K m) (t : Nat) :
    applyPoly inPoly (monicHomSeq inPoly coords) t = 0 := by
  rcases hm with ⟨tail, hCoeffs, _⟩
  unfold applyPoly monicHomSeq
  rw [hCoeffs]
  exact applyCoeffs_forwardSeq tail _ (fun _ => 0) t

/-- `monicHomSeq` reads back its exact initial coordinates `coords k` for every `k : Fin m`. -/
theorem monicHomSeq_init {inPoly : DensePolynomial K} {m : Nat}
    (hm : IsMonic inPoly m) (coords : Vec K m) (k : Fin m) :
    monicHomSeq inPoly coords k.val = coords k := by
  rcases hm with ⟨tail, hCoeffs, hLen⟩
  unfold monicHomSeq
  rw [hCoeffs]
  change forwardSeq tail (fun n => if hk : n < m then coords ⟨n, hk⟩ else 0) (fun _ => 0) k.val = coords k
  have hLt : k.val < tail.length := hLen.symm ▸ k.isLt
  rw [forwardSeq_init tail _ _ k.val hLt, dite_eq_left k.isLt]

/-- Different initial coordinate vectors yield different homogeneous inside-mode sequences. -/
theorem monicHomSeq_injective {inPoly : DensePolynomial K} {m : Nat}
    (hm : IsMonic inPoly m) (first second : Vec K m)
    (hEq : ∀ n, monicHomSeq inPoly first n = monicHomSeq inPoly second n) : first = second := by
  apply vector_ext; intro k
  rw [← monicHomSeq_init hm first k, ← monicHomSeq_init hm second k]
  exact hEq k.val

/-- **Backward uniqueness for `P_+(S) w = 0`:** if `outPoly.eval 0` is a unit, `w` is annihilated
by `outPoly` everywhere, and `w t = 0` for all `t ≥ support`, then `w` vanishes identically. -/
theorem applyPoly_backward_unique (outPoly : DensePolynomial K) (c0Inv : K)
    (hUnit : outPoly.eval 0 * c0Inv = 1) (w : Nat → K) (support : Nat)
    (hZero : ∀ t, applyPoly outPoly w t = 0)
    (hSupp : ∀ t, support ≤ t → w t = 0) (t : Nat) : w t = 0 := by
  suffices hInd : ∀ d n, support ≤ n + d → w n = 0 from
    hInd support t (Nat.le_add_left _ _)
  intro d
  induction d with
  | zero =>
      intro n hn
      exact hSupp n (by omega0)
  | succ k ih =>
      intro n hn
      have hEq := hZero n
      unfold applyPoly at hEq
      rw [applyCoeffs_splitLast, splitLast_snd_eq_eval_zero] at hEq
      have hTail0 : applyCoeffs (splitLast outPoly.coeffs).1 w (n + 1) = 0 := by
        rw [applyCoeffs_congr (splitLast outPoly.coeffs).1 w (fun _ => 0) (n + 1)
          (fun j _ => ih (n + 1 + j) (by omega0))]
        exact applyPoly_seq_zero ⟨(splitLast outPoly.coeffs).1⟩ (n + 1)
      rw [hTail0, zero_add] at hEq
      calc
        w n = 1 * w n := by ring0
        _ = (outPoly.eval 0 * c0Inv) * w n := by rw [hUnit]
        _ = c0Inv * (outPoly.eval 0 * w n) := by ring0
        _ = c0Inv * 0 := by rw [hEq]
        _ = 0 := by ring0

/-- **Initial-value uniqueness for monic `P_-(S) u = 0`:** two homogeneous solutions of a monic
order-`m` recurrence that agree on the first `m` sites `0 .. m - 1` are equal everywhere. -/
theorem applyPoly_monic_eq_of_init {inPoly : DensePolynomial K} {m : Nat}
    (hm : IsMonic inPoly m) (u v : Nat → K)
    (hu : ∀ t, applyPoly inPoly u t = 0) (hv : ∀ t, applyPoly inPoly v t = 0)
    (hInit : ∀ k, k < m → u k = v k) (n : Nat) : u n = v n := by
  rcases hm with ⟨tail, hCoeffs, hLen⟩
  suffices hBound : ∀ bound k, k < bound → u k = v k from
    hBound (n + 1) n (Nat.lt_succ_self n)
  intro bound
  induction bound with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero _ hk)
  | succ b ih =>
      intro k hk
      by_cases hLt : k < m
      · exact hInit k hLt
      · have hGe : m ≤ k := Nat.le_of_not_lt hLt
        let t := k - m
        have hEqK : t + tail.length = k := by omega0
        have huT := hu t
        have hvT := hv t
        unfold applyPoly at huT hvT
        rw [hCoeffs, applyCoeffs, one_mul, hEqK] at huT hvT
        have hTailEq : applyCoeffs tail u t = applyCoeffs tail v t :=
          applyCoeffs_congr tail u v t fun j hj => ih (t + j) (by omega0)
        rw [hTailEq] at huT
        calc
          u k = (u k + applyCoeffs tail v t) - applyCoeffs tail v t := by ring0
          _ = 0 - applyCoeffs tail v t := by rw [huT]
          _ = (v k + applyCoeffs tail v t) - applyCoeffs tail v t := by rw [hvT]
          _ = v k := by ring0

/-! ## Annihilation of selected inside generalized modes by `insidePoly` -/

/-- Helper: transport an indexed element witness across a list equality. -/
private theorem fin_mem_of_eq {α : Type*} {l1 l2 : List α} {x : α} (hEq : l1 = l2)
    (h : ∃ j : Fin l1.length, l1[j.val]'j.isLt = x) :
    ∃ j : Fin l2.length, l2[j.val]'j.isLt = x := by
  subst hEq
  exact h

omit [CommRing K] in
/-- Every block whose label is `true` appears at some bounded index in `selectBlocks bs labels true`. -/
theorem mem_selectBlocks_of_true : ∀ (bs : List (Block K)) (labels : Fin bs.length → Bool)
    (idx : Fin bs.length), labels idx = true →
    ∃ j : Fin (selectBlocks bs labels true).length,
      (selectBlocks bs labels true)[j.val]'j.isLt = bs[idx.val]'idx.isLt
  | [], _, idx, _ => Fin.elim0 idx
  | b :: rest, labels, ⟨0, _⟩, hTrue => by
      have h0 : labels 0 = true := hTrue
      have hSel : b :: selectBlocks rest (fun x => labels x.succ) true =
          selectBlocks (b :: rest) labels true := by
        change b :: selectBlocks rest (fun x => labels x.succ) true =
          if labels 0 = true then b :: selectBlocks rest (fun x => labels x.succ) true
          else selectBlocks rest (fun x => labels x.succ) true
        rw [h0, ite_eq_left rfl]
      exact fin_mem_of_eq hSel ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
  | b :: rest, labels, ⟨i + 1, hLt⟩, hTrue => by
      have hi : labels (Fin.succ ⟨i, Nat.lt_of_succ_lt_succ hLt⟩) = true := hTrue
      rcases mem_selectBlocks_of_true rest (fun x => labels x.succ)
        ⟨i, Nat.lt_of_succ_lt_succ hLt⟩ hi with ⟨j, hj⟩
      cases h0 : labels 0 with
      | true =>
          have hSel : b :: selectBlocks rest (fun x => labels x.succ) true =
              selectBlocks (b :: rest) labels true := by
            change b :: selectBlocks rest (fun x => labels x.succ) true =
              if labels 0 = true then b :: selectBlocks rest (fun x => labels x.succ) true
              else selectBlocks rest (fun x => labels x.succ) true
            rw [h0, ite_eq_left rfl]
          exact fin_mem_of_eq hSel ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hj⟩
      | false =>
          have hSel : selectBlocks rest (fun x => labels x.succ) true =
              selectBlocks (b :: rest) labels true := by
            change selectBlocks rest (fun x => labels x.succ) true =
              if labels 0 = true then b :: selectBlocks rest (fun x => labels x.succ) true
              else selectBlocks rest (fun x => labels x.succ) true
            rw [h0, ite_eq_right (by decide)]
          exact fin_mem_of_eq hSel ⟨j, hj⟩

/-- Helper: check decidably whether every entry of a finite vector is zero. -/
@[expose] def isZeroVec [DecidableEq K] : {n : Nat} → Vec K n → Bool
  | 0, .nil => true
  | _ + 1, .cons a rest => decide (a = 0) && isZeroVec rest

/-- `isZeroVec v = true` iff `v` equals the all-zero vector. -/
theorem isZeroVec_iff [DecidableEq K] : ∀ {n : Nat} (v : Vec K n),
    isZeroVec v = true ↔ v = vectorOfFn (fun _ => 0)
  | 0, .nil => ⟨fun _ => vector_ext fun k => Fin.elim0 k, fun _ => rfl⟩
  | n + 1, .cons a rest => by
      constructor
      · intro h
        change (decide (a = 0) && isZeroVec rest) = true at h
        cases ha : decide (a = 0) with
        | false => rw [ha] at h; cases h
        | true =>
            rw [ha] at h
            have ha0 : a = 0 := of_decide_eq_true ha
            have hRest : rest = vectorOfFn (fun _ => 0) := (isZeroVec_iff rest).mp h
            apply vector_ext; intro k
            cases kVal : k.val with
            | zero =>
                have hk0 : k = (0 : Fin (n + 1)) := Fin.ext kVal
                rw [hk0, vectorOfFn_apply]; exact ha0
            | succ j =>
                have hjLt : j < n := by have hk := k.isLt; omega0
                have hkS : k = Fin.succ ⟨j, hjLt⟩ := Fin.ext kVal
                rw [hkS, vectorOfFn_apply]
                have hAt := congrArg (fun vec : Vec K n => vec ⟨j, hjLt⟩) hRest
                rw [vectorOfFn_apply] at hAt
                exact hAt
      · intro h
        have ha0 : a = 0 := by
          have h0 := congrArg (fun vec : Vec K (n + 1) => vec 0) h
          rw [vectorOfFn_apply] at h0; exact h0
        have hRest : rest = vectorOfFn (fun _ => 0) := by
          apply vector_ext; intro j
          have hs := congrArg (fun vec : Vec K (n + 1) => vec j.succ) h
          rw [vectorOfFn_apply] at hs
          rw [vectorOfFn_apply]
          exact hs
        change (decide (a = 0) && isZeroVec rest) = true
        rw [decide_eq_true ha0, (isZeroVec_iff rest).mpr hRest]
        rfl

/-- Reading an entry of `readings.basis.horizon` at a column inside `word`. -/
theorem rectangle_horizon_entry {blocks : List (Block K)}
    {differences : Purelib.LinearAlgebra.Matrix K blocks.length}
    {word : List (Fin blocks.length)} {rows count : Nat}
    (r : Mode.Hermite.Rectangle blocks differences word rows count)
    (row : Fin r.completed.length) (col : Fin word.length) :
    r.basis.horizon r.completed.length row ⟨col.val, Nat.lt_of_lt_of_le col.isLt r.word_le⟩ =
      Mode.entry (blocks[(word[col.val]'col.isLt).val]'(word[col.val]'col.isLt).isLt).point
        (r.occurrences.orders col) row.val := by
  cases r with
  | mk completed basis occurrences _ _ _ _ laws =>
      cases laws with
      | mk completedEq wordLe occurrencesEq _ _ _ _ _ =>
          cases completedEq
          cases occurrencesEq
          rw [Mode.Hermite.horizon_prefix word (Mode.Hermite.Rectangle.padding word rows)
            basis _ row col _, Mode.Hermite.row_at]

/-- `applyCoeffs cs (Mode.entry root order) start` equals `Mode.coefficientRow cs root order start`. -/
theorem applyCoeffs_mode_eq_coefficientRow (cs : List K) (root : K) (order start : Nat) :
    applyCoeffs cs (Mode.entry root order) start = Mode.coefficientRow cs root order start := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
      rw [applyCoeffs, Mode.coefficientRow, ih]

/-- Every generalized mode of an original selected inside block is annihilated by `Roots.product insideBlocks`
at every site `start : Nat`. -/
theorem applyPoly_selectBlocks_mode [DecidableEq K] (bs : List (Block K))
    (labels : Fin bs.length → Bool) (idx : Fin bs.length) (hTrue : labels idx = true)
    (order : Nat) (hOrd : order < (bs[idx.val]'idx.isLt).multiplicity) (start : Nat) :
    applyPoly (Roots.product (selectBlocks bs labels true))
      (Mode.entry (bs[idx.val]'idx.isLt).point order) start = 0 := by
  rcases mem_selectBlocks_of_true bs labels idx hTrue with ⟨j, hj⟩
  let sel := selectBlocks bs labels true
  let block := sel[j.val]'j.isLt
  have hOrd' : order < block.multiplicity := by
    rw [congrArg Block.multiplicity hj]
    exact hOrd
  have hPt : block.point = (bs[idx.val]'idx.isLt).point := congrArg Block.point hj
  rw [← hPt]
  unfold applyPoly
  rw [applyCoeffs_mode_eq_coefficientRow]
  let cyc := Cyclic.shift K block.multiplicity block.positive
  let fn := Element.scalar cyc
  let pt := Mode.shiftedRoot cyc block.point
  have hInj : Function.Injective fn := fun _ _ same => Element.scalar_injective cyc same
  have hBlock0 : (Dense.Map.map fn block.polynomial).eval pt = 0 := by
    rw [Block.eval_map block fn (Element.scalar_zero cyc) hInj (Element.scalar_one cyc)
      (Element.scalar_add cyc) (Element.scalar_mul cyc) (Element.scalar_neg cyc)]
    have hDiff : pt - fn block.point = Element.root cyc := by
      change (fn block.point + Element.root cyc) - fn block.point = Element.root cyc
      ring0
    rw [hDiff]
    exact Mode.shift_nilpotent cyc
  have hProd0 : (Dense.Map.map fn (Roots.product sel)).eval pt = 0 :=
    product_eval_zero sel j fn (Element.scalar_zero cyc) hInj
      (Element.scalar_add cyc) (Element.scalar_mul cyc) pt hBlock0
  have hRead := Mode.coefficientRow_shiftedRoot cyc rfl (Roots.product sel).coeffs block.point
    ⟨order, hOrd'⟩ start
  change (pt ^ start * (Dense.Map.map fn (Roots.product sel)).eval pt).matrix
    ⟨order, hOrd'⟩ cyc.origin = _ at hRead
  rw [hProd0, mul_zero] at hRead
  exact hRead.symm.trans (Arithmetic.zero_apply _ _)

end SequenceSolvers

/-! ## Forced boundary-problem outcome types and certified solver -/

set_option genInjectivity false in
/-- Normal-form kernel and cokernel dimensions agreed with the retained `Toeplitz.Comparison`. -/
structure NormalFormDimensions {source : LaurentPolynomial} {normalized : Normalized source}
    {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
    (comparison : Toeplitz.Comparison normalized paths clearance) where
  /-- Dimension of the homogeneous inside-mode kernel. -/
  kernelDim : Nat
  /-- Dimension of the startup cokernel complement. -/
  cokerDim : Nat
  /-- Kernel dimension agrees with `insideCount - min(poleOrder, insideCount)`. -/
  kernelDim_eq : kernelDim =
    comparison.circle.polynomial.inventory.insideCount -
      Nat.min normalized.poleOrder comparison.circle.polynomial.inventory.insideCount
  /-- Cokernel dimension agrees with `poleOrder - min(poleOrder, insideCount)`. -/
  cokerDim_eq : cokerDim =
    normalized.poleOrder -
      Nat.min normalized.poleOrder comparison.circle.polynomial.inventory.insideCount
  /-- Defect `cokerDim - kernelDim` equals the Toeplitz index. -/
  defect_eq : (cokerDim : Int) - (kernelDim : Int) = comparison.index

set_option genInjectivity false in
/-- Certified particular decaying solution and full homogeneous inside-mode kernel basis for
a compatible forced half-line Toeplitz equation `T_f u = g`. -/
structure AffineSolutionSpace {Scalar : Type} [CommRing Scalar]
    (poly : CoefficientPolynomial) (poleOrder : Nat) (forcing : List Canonical)
    (embed : Canonical → Scalar) (insidePoly : DensePolynomial Scalar) (kernelDim : Nat) where
  /-- Explicit particular tail-decaying solution of `T_f u = g`. -/
  particular : Nat → Scalar
  /-- `particular` satisfies `T_f u = g` at every site. -/
  solves : ∀ n : Nat,
    toeplitzRow (Dense.Map.map embed poly) poleOrder particular n = embed (getD forcing n 0)
  /-- `particular` is annihilated by `insidePoly` past the forcing tail. -/
  tail_inside_mode : ∀ t : Nat, forcing.length - poleOrder ≤ t → applyPoly insidePoly particular t = 0
  /-- Homogeneous inside-mode kernel basis map `Vec Scalar kernelDim → Nat → Scalar`. -/
  kernelSeq : Vec Scalar kernelDim → Nat → Scalar
  /-- Every kernel sequence satisfies the homogeneous equation `T_f u = 0`. -/
  kernel_solves : ∀ (coords : Vec Scalar kernelDim) (n : Nat),
    toeplitzRow (Dense.Map.map embed poly) poleOrder (kernelSeq coords) n = 0
  /-- Every kernel sequence is annihilated by `insidePoly` everywhere. -/
  kernel_inside_mode : ∀ (coords : Vec Scalar kernelDim) (t : Nat),
    applyPoly insidePoly (kernelSeq coords) t = 0
  /-- Distinct kernel coordinate vectors give distinct sequences. -/
  kernel_injective : ∀ first second : Vec Scalar kernelDim,
    (∀ n, kernelSeq first n = kernelSeq second n) → first = second
  /-- Every affine combination `particular + kernelSeq coords` solves `T_f u = g`. -/
  affine_solves : ∀ (coords : Vec Scalar kernelDim) (n : Nat),
    toeplitzRow (Dense.Map.map embed poly) poleOrder
      (fun m => particular m + kernelSeq coords m) n = embed (getD forcing n 0)
  /-- Every tail-decaying solution of `T_f u = g` lies in this affine space. -/
  complete : ∀ (u : Nat → Scalar),
    (∀ n : Nat, toeplitzRow (Dense.Map.map embed poly) poleOrder u n = embed (getD forcing n 0)) →
    (∀ t : Nat, forcing.length - poleOrder ≤ t → applyPoly insidePoly u t = 0) →
    ∃ coords : Vec Scalar kernelDim, ∀ n : Nat, u n = particular n + kernelSeq coords n

set_option genInjectivity false in
/-- Typed outcome of solving the finitely supported forced half-line scalar Laurent–Toeplitz
problem `T_f u = g` with original zero-left boundary and decaying inside-mode tail conventions,
directly retaining its comparison with the original `RootRecurrence` normal form. -/
inductive ForcedOutcome {source : LaurentPolynomial} {normalized : Normalized source}
    {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
    (comparison : Toeplitz.Comparison normalized paths clearance) (forcing : List Canonical) : Type 1 where
  /-- The forcing is compatible with all boundary conditions.
  Retains the splitting algebra, Wiener–Hopf inside/outside factors, radial bounds,
  normal-form dimensions, and the certified affine solution space. -/
  | compatible
      (Scalar : Type) [CommRing Scalar] [DecidableEq Scalar]
      (embed : Canonical → Scalar)
      (insidePoly : DensePolynomial Scalar)
      (outsidePoly : DensePolynomial Scalar)
      (radial : RadialBounds)
      (dims : NormalFormDimensions comparison)
      (solution : AffineSolutionSpace normalized.polynomial normalized.poleOrder forcing
        embed insidePoly dims.kernelDim)
  /-- The forcing fails the cokernel compatibility conditions (`cokerDim > 0`, `index > 0`).
  Retains the Wiener–Hopf inside factor, startup residual vector, exact nonzero complementary
  coordinates in the original `RootRecurrence` normal form, and a proof that no decaying
  inside-mode sequence solves `T_f u = g`. -/
  | obstructed
      (Scalar : Type) [CommRing Scalar] [DecidableEq Scalar]
      (embed : Canonical → Scalar)
      (insidePoly : DensePolynomial Scalar)
      (kernelDim : Nat) (cokerDim : Nat)
      (kernelDim_eq : kernelDim =
        comparison.circle.polynomial.inventory.insideCount -
          Nat.min normalized.poleOrder comparison.circle.polynomial.inventory.insideCount)
      (cokerDim_eq : cokerDim =
        normalized.poleOrder -
          Nat.min normalized.poleOrder comparison.circle.polynomial.inventory.insideCount)
      (cokerDim_pos : 0 < cokerDim)
      (index_pos : 0 < comparison.index)
      (residual : Vec Scalar normalized.poleOrder)
      (cokerCoords : Vec Scalar cokerDim)
      (cokerCoords_nonzero : cokerCoords ≠ vectorOfFn fun _ => 0)
      (no_decaying_solution : ∀ (u : Nat → Scalar),
        (∀ n : Nat, toeplitzRow (Dense.Map.map embed normalized.polynomial) normalized.poleOrder u n =
          embed (getD forcing n 0)) →
        (∀ t : Nat, forcing.length - normalized.poleOrder ≤ t → applyPoly insidePoly u t = 0) →
        False)

/-! ## Positive-pole solver directly on the retained `RootRecurrence.Side` normal form -/

/-- Solve a positive-pole (`0 < poleOrder`) forced problem directly on the retained
`RootRecurrence.Side` normal form without rebuilding the inventory or splitting algebra. -/
@[expose] def solvePositivePole {source : LaurentPolynomial} {normalized : Normalized source}
    {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
    (comparison : Toeplitz.Comparison normalized paths clearance) (forcing : List Canonical)
    (hPosPole : 0 < normalized.poleOrder) : ForcedOutcome comparison forcing :=
  have hConstNe : normalized.polynomial.eval 0 ≠ 0 :=
    normalized.polynomial_eval_zero_nonzero hPosPole
  let recSide := comparison.recurrence
  let recHelper :
      ∀ {opposite : CoefficientPolynomial}
        (side : Purelib.RootIsolation.Multiplicity.Side.Basic.SideResult normalized.polynomial opposite)
        (locations : SideLocations comparison.circle.polynomial.margin.toCertificate side)
        (argument : SideArgument side locations)
        (rec : RootRecurrence.Side normalized.poleOrder side locations argument)
        (hInEq : SideLocations.insideCount side locations =
          comparison.circle.polynomial.inventory.insideCount),
        ForcedOutcome comparison forcing := fun side locations argument rec hInEq =>
    match side, locations, argument, rec, hInEq with
    | .constant nonzero degreeZero _, _, _, recConst, hInEq =>
        let cf := CoreFactorization.ofSide comparison.circle.polynomial.inventory.normalized hConstNe
          (.constant nonzero degreeZero _) _ _ recConst
        let inPoly : DensePolynomial Canonical := cf.insidePoly
        let outPoly : DensePolynomial Canonical := cf.outsidePoly
        let outInv : Canonical := cf.outsideConstInv
        have hInMonic : IsMonic inPoly 0 := cf.insidePoly_monic
        have hOutUnit : outPoly.eval 0 * outInv = 1 := cf.outsideConst_unit
        have hMapId : Dense.Map.map (fun x : Canonical => x) normalized.polynomial = normalized.polynomial := by
          apply DensePolynomial.ext
          change normalized.polynomial.coeffs.map (fun x : Canonical => x) = normalized.polynomial.coeffs
          induction normalized.polynomial.coeffs with
          | nil => rfl
          | cons a rest ih => exact congrArg (List.cons a) ih
        let p := normalized.poleOrder
        let L := forcing.length - p
        let hTail (t : Nat) : Canonical := getD forcing (p + t) 0
        have hTailSupp : ∀ t, L ≤ t → hTail t = 0 := fun t ht =>
          getD_of_le_length 0 forcing (p + t) (by omega0)
        let v : Nat → Canonical := backwardSeq outPoly outInv hTail L
        let uPart : Nat → Canonical := monicForwardSeq inPoly v
        have hPartTail : ∀ t : Nat, toeplitzRow normalized.polynomial p uPart (p + t) = hTail t := by
          intro t
          rw [toeplitzRow_tail]
          have hFac : applyPoly normalized.polynomial uPart t =
              applyPoly outPoly (applyPoly inPoly uPart) t := by
            have hEq : normalized.polynomial.normalize = inPoly * outPoly := by
              have hRaw := cf.poly_factor_eq
              change (Dense.Map.map (fun x : Canonical => x) normalized.polynomial).normalize =
                inPoly * outPoly at hRaw
              rw [hMapId] at hRaw
              exact hRaw
            rw [← applyPoly_normalize, hEq, densePoly_mul_comm, applyPoly_mul]
          rw [hFac]
          change applyCoeffs outPoly.coeffs (applyPoly inPoly uPart) t = hTail t
          rw [applyCoeffs_congr outPoly.coeffs (applyPoly inPoly uPart) v t
            (fun j _ => applyPoly_monicForwardSeq hInMonic v (t + j))]
          exact applyPoly_backwardSeq outPoly outInv hOutUnit hTail L hTailSupp t
        let residual : Vec Canonical p := vectorOfFn fun n =>
          getD forcing n.val 0 - toeplitzRow normalized.polynomial p uPart n.val
        let normal := recConst.down.normal
        have hRank0 : normal.rank = 0 := recConst.down.rank_eq
        let cokerCoords : Vec Canonical (p - normal.rank) := normal.cokernelCoordinates residual
        have hZeroIn : comparison.circle.polynomial.inventory.insideCount = 0 := hInEq.symm
        have hMinP0 : Nat.min p 0 = 0 := by
          change (if p ≤ 0 then p else 0) = 0
          by_cases h : p ≤ 0
          · rw [ite_eq_left h]; omega0
          · rw [ite_eq_right h]
        have hTailDecay : ∀ (u : Nat → Canonical),
            (∀ t : Nat, toeplitzRow normalized.polynomial p u (p + t) = hTail t) →
            (∀ t : Nat, L ≤ t → applyPoly inPoly u t = 0) →
            ∀ n : Nat, u n = uPart n := by
          intro u hUTail hUIn n
          let d (m : Nat) : Canonical := u m - uPart m
          have hFacEq : normalized.polynomial.normalize = inPoly * outPoly := by
            have hRaw := cf.poly_factor_eq
            change (Dense.Map.map (fun x : Canonical => x) normalized.polynomial).normalize =
              inPoly * outPoly at hRaw
            rw [hMapId] at hRaw
            exact hRaw
          have hDOut : ∀ t : Nat, applyPoly outPoly (applyPoly inPoly d) t = 0 := by
            intro t
            rw [← applyPoly_mul, ← densePoly_mul_comm, ← hFacEq, applyPoly_normalize,
              ← toeplitzRow_tail normalized.polynomial p d t, toeplitzRow_sub, hUTail t, hPartTail t]
            ring1
          have hDSupp : ∀ t : Nat, L ≤ t → applyPoly inPoly d t = 0 := by
            intro t ht
            unfold d
            rw [applyPoly_seq_sub, hUIn t ht]
            have hP0 : applyPoly inPoly uPart t = 0 := by
              change applyPoly inPoly (monicForwardSeq inPoly v) t = 0
              rw [applyPoly_monicForwardSeq hInMonic v t]
              exact backwardSeq_zero_of_ge outPoly outInv hTail L t ht
            rw [hP0]; ring1
          have hDIn : ∀ t : Nat, applyPoly inPoly d t = 0 :=
            applyPoly_backward_unique outPoly outInv hOutUnit (applyPoly inPoly d) L hDOut hDSupp
          have hDZero : d n = 0 :=
            applyPoly_monic_eq_of_init hInMonic d (fun _ => 0) hDIn (applyPoly_seq_zero inPoly)
              (fun k hk => False.elim (Nat.not_lt_zero k hk)) n
          unfold d at hDZero
          calc u n = (u n - uPart n) + uPart n := by ring1
            _ = 0 + uPart n := by rw [hDZero]
            _ = uPart n := by ring1
        if hCompatBool : isZeroVec cokerCoords = true then
          have hCompat : cokerCoords = vectorOfFn (fun _ => 0) := (isZeroVec_iff cokerCoords).mp hCompatBool
          have hResZero : residual = vectorOfFn (fun _ => 0) := by
            have hImg := normal.imageVector_coordinates residual hCompat
            have hImgZero : normal.imageVector (normal.imageCoordinates residual) = vectorOfFn (fun _ => 0) := by
              have hEqMat := normal.matrix_imagePreimage (normal.imageCoordinates residual)
              rw [← hEqMat]
              apply vector_ext; intro row
              rw [Rectangular.apply_at, vectorOfFn_apply]
              rfl
            exact hImg.symm.trans hImgZero
          have hSolves : ∀ n : Nat,
              toeplitzRow (Dense.Map.map (fun x : Canonical => x) normalized.polynomial) p uPart n =
                getD forcing n 0 := by
            intro n
            rw [hMapId]
            by_cases hLt : n < p
            · have hAt := congrArg (fun vec : Vec Canonical p => vec ⟨n, hLt⟩) hResZero
              unfold residual at hAt
              rw [vectorOfFn_apply, vectorOfFn_apply] at hAt
              calc
                toeplitzRow normalized.polynomial p uPart n =
                    getD forcing n 0 - (getD forcing n 0 - toeplitzRow normalized.polynomial p uPart n) := by ring1
                _ = getD forcing n 0 - 0 := by rw [hAt]
                _ = getD forcing n 0 := by ring1
            · have hGe : p ≤ n := Nat.le_of_not_lt hLt
              have hEqN : n = p + (n - p) := by omega0
              rw [hEqN]
              exact hPartTail (n - p)
          .compatible Canonical (fun x => x) inPoly outPoly cf.radial
            ⟨0, p,
              by rw [hZeroIn, hMinP0],
              by rw [hZeroIn, hMinP0, Nat.sub_zero],
              by rw [comparison.index_eq, hZeroIn]⟩
            ⟨uPart, hSolves,
              fun t ht => by
                change applyPoly inPoly (monicForwardSeq inPoly v) t = 0
                rw [applyPoly_monicForwardSeq hInMonic v t]
                exact backwardSeq_zero_of_ge outPoly outInv hTail L t ht,
              fun _ _ => 0,
              fun _ n => by rw [hMapId]; exact toeplitzRow_zero normalized.polynomial p n,
              fun _ t => applyPoly_seq_zero inPoly t,
              fun first second _ => vector_ext fun k => Fin.elim0 k,
              fun _ n => by
                have hAdd := toeplitzRow_add (Dense.Map.map (fun x : Canonical => x) normalized.polynomial)
                  p uPart (fun _ => 0) n
                rw [hAdd, hSolves n, toeplitzRow_zero, add_zero],
              fun u hUSolves hUIn =>
                ⟨vectorOfFn fun k => Fin.elim0 k, fun n => by
                  have hEq := hTailDecay u (fun t => by have h := hUSolves (p + t); rwa [hMapId] at h) hUIn n
                  rw [hEq, add_zero]⟩⟩
        else
          have hCompat : cokerCoords ≠ vectorOfFn (fun _ => 0) := fun hEq =>
            hCompatBool ((isZeroVec_iff cokerCoords).mpr hEq)
          let cokerCast : Vec Canonical p := vectorOfFn fun i =>
            cokerCoords ⟨i.val, by have := i.isLt; omega0⟩
          have hCastNe : cokerCast ≠ vectorOfFn (fun _ => 0) := by
            intro hZ
            apply hCompat
            apply vector_ext; intro i
            have hi : i.val < p := by have := i.isLt; omega0
            have hAt := congrArg (fun vec : Vec Canonical p => vec ⟨i.val, hi⟩) hZ
            unfold cokerCast at hAt
            rw [vectorOfFn_apply, vectorOfFn_apply] at hAt
            have hFin : (⟨i.val, by omega0⟩ : Fin (p - normal.rank)) = i := Fin.ext rfl
            rw [hFin] at hAt
            rw [vectorOfFn_apply]
            exact hAt
          .obstructed Canonical (fun x => x) inPoly 0 p
            (by rw [hZeroIn, hMinP0])
            (by rw [hZeroIn, hMinP0, Nat.sub_zero])
            hPosPole
            (by rw [comparison.index_eq, hZeroIn]; omega0)
            residual cokerCast hCastNe
            (fun u hUSolves hUIn => by
              have hEq := hTailDecay u (fun t => by have h := hUSolves (p + t); rwa [hMapId] at h) hUIn
              have hResZero : residual = vectorOfFn (fun _ => 0) := by
                apply vector_ext; intro row
                unfold residual
                rw [vectorOfFn_apply, vectorOfFn_apply]
                have hURow := hUSolves row.val
                rw [hMapId] at hURow
                have hCongr : toeplitzRow normalized.polynomial p uPart row.val =
                    toeplitzRow normalized.polynomial p u row.val := by
                  unfold toeplitzRow
                  apply sumFin_congr; intro j
                  by_cases h : p ≤ row.val + j.val
                  · rw [ite_eq_left h, ite_eq_left h, hEq (row.val + j.val - p)]
                  · rw [ite_eq_right h, ite_eq_right h]
                rw [hCongr, hURow]; ring1
              have hCokZero := normal.cokernelCoordinates_matrix (vectorOfFn fun k => Fin.elim0 k)
              have hAppZero : ∀ {M : Rectangular Canonical p 0},
                  Rectangular.apply M (vectorOfFn fun k => Fin.elim0 k) =
                  vectorOfFn (fun _ : Fin p => (0 : Canonical)) := fun {M} => by
                apply vector_ext; intro row
                rw [Rectangular.apply_at, vectorOfFn_apply]; rfl
              rw [hAppZero] at hCokZero
              apply hCompat
              unfold cokerCoords
              rw [hResZero]
              exact hCokZero)
    | .positive input family, locations, argument, recPos, hInEq =>
        let cf := CoreFactorization.ofSide comparison.circle.polynomial.inventory.normalized hConstNe
          (.positive input family) locations argument recPos
        let stages := recPos.prepared.separation.prepared.stages
        let K := recPos.prepared.separation.Scalar
        let emb : Canonical → K := Images.coefficientMap stages
        let mapped := recPos.prepared.mapped
        have hMappedEq : mapped = Dense.Map.map emb normalized.polynomial := recPos.prepared.mapped_eq
        let inPoly : DensePolynomial K := cf.insidePoly
        let outPoly : DensePolynomial K := cf.outsidePoly
        let outInv : K := cf.outsideConstInv
        have hInMonic : IsMonic inPoly locations.insideCount := cf.insidePoly_monic
        have hOutUnit : outPoly.eval 0 * outInv = 1 := cf.outsideConst_unit
        have hPolyFac : (Dense.Map.map emb normalized.polynomial).normalize = inPoly * outPoly :=
          cf.poly_factor_eq
        let p := normalized.poleOrder
        let L := forcing.length - p
        let hTail (t : Nat) : K := emb (getD forcing (p + t) 0)
        have hTailSupp : ∀ t, L ≤ t → hTail t = 0 := fun t ht => by
          unfold hTail
          rw [getD_of_le_length 0 forcing (p + t) (by omega0)]
          exact Images.coefficientMap_zero stages rfl
        let v : Nat → K := backwardSeq outPoly outInv hTail L
        let uPart : Nat → K := monicForwardSeq inPoly v
        have hPartTail : ∀ t : Nat, toeplitzRow mapped p uPart (p + t) = hTail t := by
          intro t
          rw [toeplitzRow_tail]
          have hFac : applyPoly mapped uPart t =
              applyPoly outPoly (applyPoly inPoly uPart) t := by
            rw [← applyPoly_normalize, hMappedEq, hPolyFac, densePoly_mul_comm, applyPoly_mul]
          rw [hFac]
          change applyCoeffs outPoly.coeffs (applyPoly inPoly uPart) t = hTail t
          rw [applyCoeffs_congr outPoly.coeffs (applyPoly inPoly uPart) v t
            (fun j _ => applyPoly_monicForwardSeq hInMonic v (t + j))]
          exact applyPoly_backwardSeq outPoly outInv hOutUnit hTail L hTailSupp t
        let sel := recPos.boundary.selected
        let word := sel.selection.word
        let readings := sel.result.readings
        let normal := sel.result.normal
        let bank := recPos.prepared.bank
        let modeSeq (col : Fin word.length) (n : Nat) : K :=
          Mode.entry (bank.block (word[col.val]'col.isLt)).point (readings.occurrences.orders col) n
        have hModeAgree : ∀ (col : Fin word.length) (k : Fin (RootIsolation.Multiplicity.Circle.Roots.Boundary.horizon
            recPos.prepared p)),
            readings.values col k = modeSeq col k.val := fun col k => by
          rw [readings.values_at col k]
          rfl
        have hModeInside : ∀ (col : Fin word.length) (t : Nat),
            applyPoly inPoly (modeSeq col) t = 0 := fun col t => by
          have hAcc : recPos.owners.selection.labels (word[col.val]'col.isLt) = true := by
            have hSelEq : sel.selection = recPos.owners.selection := recPos.boundary.selection_eq
            have hA := sel.selection.accepted col
            have hLabEq := congrArg (fun s : Word.Selection bank => s.labels) hSelEq
            rw [← hLabEq]
            exact hA
          have hOrd : readings.occurrences.orders col <
              (bank.block (word[col.val]'col.isLt)).multiplicity :=
            sel.selection.order_lt readings.occurrences col
          exact applyPoly_selectBlocks_mode bank.blocks recPos.owners.selection.labels
            (word[col.val]'col.isLt) hAcc (readings.occurrences.orders col) hOrd t
        have hModeTail : ∀ (col : Fin word.length) (t : Nat),
            toeplitzRow mapped p (modeSeq col) (p + t) = 0 := fun col t => by
          rw [toeplitzRow_tail]
          rw [← applyPoly_normalize, hMappedEq, hPolyFac, densePoly_mul_comm, applyPoly_mul]
          change applyCoeffs outPoly.coeffs (applyPoly inPoly (modeSeq col)) t = 0
          rw [applyCoeffs_congr outPoly.coeffs (applyPoly inPoly (modeSeq col)) (fun _ => 0) t
            (fun j _ => hModeInside col (t + j))]
          exact applyPoly_seq_zero outPoly t
        let combSeq (coeffs : Vec K word.length) (n : Nat) : K :=
          sumFin fun col : Fin word.length => coeffs col * modeSeq col n
        have hCombLinear : ∀ (coeffs : Vec K word.length) (n : Nat),
            toeplitzRow mapped p (combSeq coeffs) n =
              sumFin fun col : Fin word.length => coeffs col * toeplitzRow mapped p (modeSeq col) n := by
          intro coeffs n
          unfold toeplitzRow combSeq
          calc
            sumFin (fun j : Fin mapped.coeffs.reverse.length =>
                getD mapped.coeffs.reverse j.val 0 *
                  if p ≤ n + j.val then
                    sumFin fun col : Fin word.length => coeffs col * modeSeq col (n + j.val - p)
                  else 0) =
              sumFin (fun j : Fin mapped.coeffs.reverse.length =>
                sumFin fun col : Fin word.length =>
                  coeffs col * (getD mapped.coeffs.reverse j.val 0 *
                    if p ≤ n + j.val then modeSeq col (n + j.val - p) else 0)) := by
              apply sumFin_congr; intro j
              by_cases h : p ≤ n + j.val
              · rw [ite_eq_left h, ← sumFin_mul_left]
                apply sumFin_congr; intro col
                rw [ite_eq_left h]; ring0
              · rw [ite_eq_right h, mul_zero]
                symm
                refine (sumFin_congr fun col => ?_).trans sumFin_zero
                rw [ite_eq_right h, mul_zero, mul_zero]
            _ = sumFin (fun col : Fin word.length =>
                sumFin fun j : Fin mapped.coeffs.reverse.length =>
                  coeffs col * (getD mapped.coeffs.reverse j.val 0 *
                    if p ≤ n + j.val then modeSeq col (n + j.val - p) else 0)) := sumFin_swap _
            _ = sumFin fun col : Fin word.length => coeffs col * toeplitzRow mapped p (modeSeq col) n := by
              apply sumFin_congr; intro col
              exact sumFin_mul_left _ _
        have hCombTail : ∀ (coeffs : Vec K word.length) (t : Nat),
            toeplitzRow mapped p (combSeq coeffs) (p + t) = 0 := fun coeffs t => by
          rw [hCombLinear]
          refine (sumFin_congr fun col => ?_).trans sumFin_zero
          rw [hModeTail col t, mul_zero]
        have hCombInside : ∀ (coeffs : Vec K word.length) (t : Nat),
            applyPoly inPoly (combSeq coeffs) t = 0 := fun coeffs t => by
          unfold applyPoly
          rw [applyCoeffs_eq_sumFin_reverse]
          calc
            sumFin (fun j : Fin inPoly.coeffs.reverse.length =>
                getD inPoly.coeffs.reverse j.val 0 *
                  sumFin fun col : Fin word.length => coeffs col * modeSeq col (t + j.val)) =
              sumFin (fun j : Fin inPoly.coeffs.reverse.length =>
                sumFin fun col : Fin word.length =>
                  coeffs col * (getD inPoly.coeffs.reverse j.val 0 * modeSeq col (t + j.val))) := by
              apply sumFin_congr; intro j
              rw [← sumFin_mul_left]
              apply sumFin_congr; intro col; ring0
            _ = sumFin (fun col : Fin word.length =>
                sumFin fun j : Fin inPoly.coeffs.reverse.length =>
                  coeffs col * (getD inPoly.coeffs.reverse j.val 0 * modeSeq col (t + j.val))) :=
              sumFin_swap _
            _ = 0 := by
              refine (sumFin_congr fun col => ?_).trans sumFin_zero
              rw [sumFin_mul_left, ← applyCoeffs_eq_sumFin_reverse]
              have h0 := hModeInside col t
              unfold applyPoly at h0
              rw [h0, mul_zero]
        have hCombStartup : ∀ (coeffs : Vec K word.length) (n : Fin p),
            toeplitzRow mapped p (combSeq coeffs) n.val = Rectangular.apply sel.result.boundary coeffs n := by
          intro coeffs n
          rw [hCombLinear, Rectangular.apply_at]
          apply sumFin_congr; intro col
          rw [mul_comm, sel.result.boundary_eq, Recurrence.Boundary.matrix_at]
          have hRow := toeplitzRow_eq_recurrence_row mapped p
            (RootIsolation.Multiplicity.Circle.Roots.Boundary.horizon recPos.prepared p)
            (Nat.le_add_left _ _) (modeSeq col) (readings.values col) (hModeAgree col) n
          rw [hRow]
        have hWordLen : word.length = locations.insideCount := by
          have hSelEq : sel.selection = recPos.owners.selection := recPos.boundary.selection_eq
          have hW : word = recPos.owners.selection.word := congrArg (fun s : Word.Selection bank => s.word) hSelEq
          rw [hW]
          exact recPos.owners.length_eq
        have hSpanInside : ∀ (d : Nat → K),
            (∀ t : Nat, applyPoly inPoly d t = 0) →
            ∃ coeffs : Vec K word.length, ∀ n : Nat, d n = combSeq coeffs n := by
          intro d hDIn
          let wordBasis := Mode.Hermite.prepare bank.blocks bank.differenceInverses bank.difference_unit word
          let initVec : Vec K word.length := vectorOfFn fun r => d r.val
          let coeffs : Vec K word.length := wordBasis.coordinates initVec
          have hOrdersEq : ∀ col : Fin word.length,
              wordBasis.occurrences.orders col = readings.occurrences.orders col := fun col => by
            rw [wordBasis.occurrences.order_spec, readings.occurrences.order_spec]
          have hInitEq : ∀ r : Fin word.length, d r.val = combSeq coeffs r.val := by
            intro r
            have hRec := congrArg (fun vec : Vec K word.length => vec r) (wordBasis.reconstruct initVec)
            unfold initVec at hRec
            rw [vectorOfFn_apply, Rectangular.apply_at] at hRec
            rw [← hRec]
            unfold combSeq
            apply sumFin_congr; intro col
            rw [mul_comm, wordBasis.matrix_spec, hOrdersEq col]
            rfl
          refine ⟨coeffs, fun n => applyPoly_monic_eq_of_init hInMonic d (combSeq coeffs) hDIn
            (hCombInside coeffs) (fun k hk => hInitEq ⟨k, hWordLen.symm ▸ hk⟩) n⟩
        have hDiffInside : ∀ (u : Nat → K),
            (∀ t : Nat, toeplitzRow mapped p u (p + t) = hTail t) →
            (∀ t : Nat, L ≤ t → applyPoly inPoly u t = 0) →
            ∃ coeffs : Vec K word.length, ∀ n : Nat, u n - uPart n = combSeq coeffs n := by
          intro u hUTail hUIn
          let d (m : Nat) : K := u m - uPart m
          have hDOut : ∀ t : Nat, applyPoly outPoly (applyPoly inPoly d) t = 0 := by
            intro t
            rw [← applyPoly_mul, ← densePoly_mul_comm, ← hPolyFac, ← hMappedEq, applyPoly_normalize,
              ← toeplitzRow_tail mapped p d t, toeplitzRow_sub, hUTail t, hPartTail t]
            ring0
          have hDSupp : ∀ t : Nat, L ≤ t → applyPoly inPoly d t = 0 := by
            intro t ht
            unfold d
            rw [applyPoly_seq_sub, hUIn t ht]
            have hP0 : applyPoly inPoly uPart t = 0 := by
              change applyPoly inPoly (monicForwardSeq inPoly v) t = 0
              rw [applyPoly_monicForwardSeq hInMonic v t]
              exact backwardSeq_zero_of_ge outPoly outInv hTail L t ht
            rw [hP0]; ring0
          have hDIn : ∀ t : Nat, applyPoly inPoly d t = 0 :=
            applyPoly_backward_unique outPoly outInv hOutUnit (applyPoly inPoly d) L hDOut hDSupp
          exact hSpanInside d hDIn
        let residual : Vec K p := vectorOfFn fun n =>
          emb (getD forcing n.val 0) - toeplitzRow mapped p uPart n.val
        let cokerCoords : Vec K (p - normal.rank) := normal.cokernelCoordinates residual
        have hKerDim : normal.kernelDimension =
            comparison.circle.polynomial.inventory.insideCount -
              Nat.min p comparison.circle.polynomial.inventory.insideCount := by
          rw [← hInEq]
          exact recPos.kernel_dimension
        have hCokerDim : normal.cokernelDimension =
            p - Nat.min p comparison.circle.polynomial.inventory.insideCount := by
          rw [← hInEq]
          exact recPos.complement_dimension
        have hDefect : (normal.cokernelDimension : Int) - (normal.kernelDimension : Int) = comparison.index := by
          rw [comparison.index_eq, ← hInEq]
          exact recPos.defect_eq
        if hCompatBool : isZeroVec cokerCoords = true then
          have hCompat : cokerCoords = vectorOfFn (fun _ => 0) := (isZeroVec_iff cokerCoords).mp hCompatBool
          let homCoords := normal.imagePreimage (normal.imageCoordinates residual)
          have hHomBdy : Rectangular.apply sel.result.boundary homCoords = residual :=
            (normal.matrix_imagePreimage _).trans (normal.imageVector_coordinates residual hCompat)
          let uSol (n : Nat) : K := uPart n + combSeq homCoords n
          have hSolves : ∀ n : Nat,
              toeplitzRow (Dense.Map.map emb normalized.polynomial) p uSol n = emb (getD forcing n 0) := by
            intro n
            rw [← hMappedEq]
            unfold uSol
            rw [toeplitzRow_add]
            by_cases hLt : n < p
            · let nf : Fin p := ⟨n, hLt⟩
              have hSt := hCombStartup homCoords nf
              have hAt := congrArg (fun vec : Vec K p => vec nf) hHomBdy
              unfold residual at hAt
              rw [vectorOfFn_apply] at hAt
              change toeplitzRow mapped p uPart nf.val + toeplitzRow mapped p (combSeq homCoords) nf.val = _
              rw [hSt, hAt]
              ring0
            · have hGe : p ≤ n := Nat.le_of_not_lt hLt
              have hEqN : n = p + (n - p) := by omega0
              rw [hEqN, hPartTail (n - p), hCombTail homCoords (n - p), add_zero]
          have hCombInj : ∀ c1 c2 : Vec K word.length,
              (∀ n, combSeq c1 n = combSeq c2 n) → c1 = c2 := by
            intro c1 c2 hEq
            let ext (c : Vec K word.length) : Vec K readings.completed.length :=
              Purelib.Data.Vector.Split.join readings.word_le c (vectorOfFn fun _ => 0)
            have hMatApply : ∀ (c : Vec K word.length) (row : Fin readings.completed.length),
                Rectangular.apply readings.basis.matrix (ext c) row = combSeq c row.val := by
              intro c row
              rw [← readings.basis.horizon_initial]
              have hJoin := Rectangular.apply_join readings.word_le
                (readings.basis.horizon readings.completed.length) c (vectorOfFn fun _ => 0)
              have hAt := congrArg (fun vec : Vec K readings.completed.length => vec row) hJoin
              rw [vectorOfFn_apply, Rectangular.apply_zero, vectorOfFn_apply, add_zero] at hAt
              rw [hAt, Rectangular.apply_at]
              apply sumFin_congr; intro col
              rw [Rectangular.takeColumns_at, mul_comm]
              exact congrArg (fun x => c col * x) (rectangle_horizon_entry readings row col)
            have hExtEq : ext c1 = ext c2 :=
              readings.basis.independent (ext c1) (ext c2) (vector_ext fun row => by
                rw [hMatApply c1 row, hMatApply c2 row, hEq row.val])
            have hTake := congrArg (Purelib.Data.Vector.Split.take readings.word_le) hExtEq
            rw [Purelib.Data.Vector.Split.take_join, Purelib.Data.Vector.Split.take_join] at hTake
            exact hTake
          .compatible K emb inPoly outPoly cf.radial
            ⟨normal.kernelDimension, normal.cokernelDimension, hKerDim, hCokerDim, hDefect⟩
            ⟨uSol, hSolves,
              fun t ht => by
                unfold uSol
                rw [applyPoly_seq_add]
                change applyPoly inPoly (monicForwardSeq inPoly v) t + applyPoly inPoly (combSeq homCoords) t = 0
                rw [applyPoly_monicForwardSeq hInMonic v t, hCombInside homCoords t, add_zero]
                exact backwardSeq_zero_of_ge outPoly outInv hTail L t ht,
              fun kCoords => combSeq (normal.kernelVector kCoords),
              fun kCoords n => by
                rw [← hMappedEq]
                by_cases hLt : n < p
                · let nf : Fin p := ⟨n, hLt⟩
                  have hSt := hCombStartup (normal.kernelVector kCoords) nf
                  have hKer := congrArg (fun vec : Vec K p => vec nf) (normal.matrix_kernelVector kCoords)
                  rw [vectorOfFn_apply] at hKer
                  exact hSt.trans hKer
                · have hGe : p ≤ n := Nat.le_of_not_lt hLt
                  have hEqN : n = p + (n - p) := by omega0
                  rw [hEqN]
                  exact hCombTail (normal.kernelVector kCoords) (n - p),
              fun kCoords t => hCombInside (normal.kernelVector kCoords) t,
              fun first second hEq => normal.kernelVector_injective first second (hCombInj _ _ hEq),
              fun kCoords n => by
                rw [toeplitzRow_add, hSolves n]
                have hK : toeplitzRow (Dense.Map.map emb normalized.polynomial) p
                    (combSeq (normal.kernelVector kCoords)) n = 0 := by
                  rw [← hMappedEq]
                  by_cases hLt : n < p
                  · let nf : Fin p := ⟨n, hLt⟩
                    have hSt := hCombStartup (normal.kernelVector kCoords) nf
                    have hKer := congrArg (fun vec : Vec K p => vec nf) (normal.matrix_kernelVector kCoords)
                    rw [vectorOfFn_apply] at hKer
                    exact hSt.trans hKer
                  · have hGe : p ≤ n := Nat.le_of_not_lt hLt
                    have hEqN : n = p + (n - p) := by omega0
                    rw [hEqN]
                    exact hCombTail (normal.kernelVector kCoords) (n - p)
                rw [hK, add_zero],
              fun u hUSolves hUIn => by
                obtain ⟨coeffs, hDiff⟩ := hDiffInside u
                  (fun t => by have h := hUSolves (p + t); rwa [← hMappedEq] at h) hUIn
                let diffCoeffs : Vec K word.length := vectorOfFn fun col => coeffs col - homCoords col
                have hSeqEq : ∀ m : Nat, u m - uSol m = combSeq diffCoeffs m := fun m => by
                  unfold uSol combSeq diffCoeffs
                  have hHm := hDiff m
                  have hSubSum : sumFin (fun col : Fin word.length => (coeffs col - homCoords col) * modeSeq col m) =
                      sumFin (fun col : Fin word.length => coeffs col * modeSeq col m) -
                        sumFin (fun col : Fin word.length => homCoords col * modeSeq col m) := by
                    have hSplit : sumFin (fun col : Fin word.length => (coeffs col - homCoords col) * modeSeq col m) =
                        sumFin (fun col : Fin word.length =>
                          coeffs col * modeSeq col m + (-1 : K) * (homCoords col * modeSeq col m)) :=
                      sumFin_congr fun col => by ring0
                    rw [hSplit, sumFin_add, sumFin_mul_left]; ring0
                  have hApply : sumFin (fun col : Fin word.length =>
                      (vectorOfFn fun c => coeffs c - homCoords c) col * modeSeq col m) =
                      sumFin (fun col : Fin word.length => (coeffs col - homCoords col) * modeSeq col m) := by
                    apply sumFin_congr; intro col; rw [vectorOfFn_apply]
                  unfold combSeq at hHm
                  rw [hApply, hSubSum, ← hHm]; ring0
                have hBdyZero : Rectangular.apply sel.result.boundary diffCoeffs = vectorOfFn (fun _ => 0) := by
                  apply vector_ext; intro row
                  rw [vectorOfFn_apply, ← hCombStartup diffCoeffs row]
                  have hCongr : toeplitzRow mapped p (combSeq diffCoeffs) row.val =
                      toeplitzRow mapped p (fun m => u m - uSol m) row.val := by
                    unfold toeplitzRow
                    apply sumFin_congr; intro j
                    by_cases h : p ≤ row.val + j.val
                    · rw [ite_eq_left h, ite_eq_left h, ← hSeqEq (row.val + j.val - p)]
                    · rw [ite_eq_right h, ite_eq_right h]
                  have hU1 : toeplitzRow mapped p u row.val = emb (getD forcing row.val 0) := by
                    have h := hUSolves row.val; rwa [← hMappedEq] at h
                  have hS1 : toeplitzRow mapped p uSol row.val = emb (getD forcing row.val 0) := by
                    have h := hSolves row.val; rwa [← hMappedEq] at h
                  rw [hCongr, toeplitzRow_sub, hU1, hS1]; ring0
                refine ⟨normal.kernelCoordinates diffCoeffs, fun m => ?_⟩
                have hRec := normal.kernelVector_coordinates diffCoeffs hBdyZero
                rw [hRec]
                have hM := hSeqEq m
                calc u m = uSol m + (u m - uSol m) := by ring0
                  _ = uSol m + combSeq diffCoeffs m := by rw [hM]⟩
        else
          have hCompat : cokerCoords ≠ vectorOfFn (fun _ => 0) := fun hEq =>
            hCompatBool ((isZeroVec_iff cokerCoords).mpr hEq)
          have hCokerPos : 0 < normal.cokernelDimension := by
            cases hC : normal.cokernelDimension with
            | zero =>
                exfalso
                apply hCompat
                apply vector_ext; intro i
                have hi : i.val < 0 := hC ▸ i.isLt
                exact False.elim (Nat.not_lt_zero _ hi)
            | succ k => exact Nat.zero_lt_succ k
          have hIdxPos : 0 < comparison.index := by
            rw [comparison.index_eq]
            rw [hCokerDim] at hCokerPos
            change 0 < p - (if p ≤ comparison.circle.polynomial.inventory.insideCount then p
              else comparison.circle.polynomial.inventory.insideCount) at hCokerPos
            by_cases hLe : p ≤ comparison.circle.polynomial.inventory.insideCount
            · rw [ite_eq_left hLe] at hCokerPos
              omega0
            · rw [ite_eq_right hLe] at hCokerPos
              omega0
          .obstructed K emb inPoly normal.kernelDimension normal.cokernelDimension
            hKerDim hCokerDim hCokerPos hIdxPos residual cokerCoords hCompat
            (fun u hUSolves hUIn => by
              obtain ⟨coeffs, hDiff⟩ := hDiffInside u
                (fun t => by have h := hUSolves (p + t); rwa [← hMappedEq] at h) hUIn
              have hResImg : residual = Rectangular.apply sel.result.boundary coeffs := by
                apply vector_ext; intro row
                unfold residual
                rw [vectorOfFn_apply, ← hCombStartup coeffs row]
                have hCongr : toeplitzRow mapped p (combSeq coeffs) row.val =
                    toeplitzRow mapped p (fun m => u m - uPart m) row.val := by
                  unfold toeplitzRow
                  apply sumFin_congr; intro j
                  by_cases h : p ≤ row.val + j.val
                  · rw [ite_eq_left h, ite_eq_left h, ← hDiff (row.val + j.val - p)]
                  · rw [ite_eq_right h, ite_eq_right h]
                have hU1 : toeplitzRow mapped p u row.val = emb (getD forcing row.val 0) := by
                  have h := hUSolves row.val; rwa [← hMappedEq] at h
                rw [hCongr, toeplitzRow_sub, hU1]
              apply hCompat
              unfold cokerCoords
              rw [hResImg]
              exact normal.cokernelCoordinates_matrix coeffs)
  recHelper comparison.circle.polynomial.inventory.side
    comparison.circle.polynomial.inventory.locations
    comparison.circle.polynomial.argument
    recSide
    rfl

/-! ## Zero-pole solver (`poleOrder = 0`) and unified top-level entry point -/

/-- Solve a zero-pole (`poleOrder = 0`) forced problem using the finite Wiener–Hopf factorization
(handling arbitrary zero-root multiplicity and repeated roots with zero startup constraints). -/
@[expose] def solveZeroPole {source : LaurentPolynomial} {normalized : Normalized source}
    {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
    (comparison : Toeplitz.Comparison normalized paths clearance) (forcing : List Canonical)
    (hZeroPole : normalized.poleOrder = 0) : ForcedOutcome comparison forcing :=
  let wh := WienerHopf.factor comparison
  let L := forcing.length
  let hTail (t : Nat) : wh.extension.Scalar := wh.extension.embed (getD forcing t 0)
  have hTailSupp : ∀ t, L ≤ t → hTail t = 0 := fun t ht => by
    unfold hTail
    rw [getD_of_le_length 0 forcing t ht, wh.extension.embed_zero]
  let v := backwardSeq wh.outside.poly wh.outside.constInv hTail L
  let uPart := monicForwardSeq wh.inside.poly v
  have hSolves : ∀ n : Nat,
      toeplitzRow (Dense.Map.map wh.extension.embed normalized.polynomial) normalized.poleOrder uPart n =
        wh.extension.embed (getD forcing n 0) := by
    intro n
    rw [hZeroPole]
    have hTailEq := toeplitzRow_tail (Dense.Map.map wh.extension.embed normalized.polynomial) 0 uPart n
    rw [Nat.zero_add] at hTailEq
    rw [hTailEq, wh.applyPoly_factor]
    change applyCoeffs wh.outside.poly.coeffs (applyPoly wh.inside.poly uPart) n = hTail n
    rw [applyCoeffs_congr wh.outside.poly.coeffs (applyPoly wh.inside.poly uPart) v n
      (fun j _ => applyPoly_monicForwardSeq wh.inside.poly_monic v (n + j))]
    exact applyPoly_backwardSeq wh.outside.poly wh.outside.constInv wh.outside.const_unit hTail L hTailSupp n
  have hKerSolves : ∀ (coords : Vec wh.extension.Scalar wh.inside.degree) (n : Nat),
      toeplitzRow (Dense.Map.map wh.extension.embed normalized.polynomial) normalized.poleOrder
        (monicHomSeq wh.inside.poly coords) n = 0 := by
    intro coords n
    rw [hZeroPole]
    have hTailEq := toeplitzRow_tail (Dense.Map.map wh.extension.embed normalized.polynomial) 0
      (monicHomSeq wh.inside.poly coords) n
    rw [Nat.zero_add] at hTailEq
    rw [hTailEq, wh.applyPoly_factor]
    change applyCoeffs wh.outside.poly.coeffs (applyPoly wh.inside.poly (monicHomSeq wh.inside.poly coords)) n = 0
    rw [applyCoeffs_congr wh.outside.poly.coeffs (applyPoly wh.inside.poly (monicHomSeq wh.inside.poly coords))
      (fun _ => 0) n (fun j _ => applyPoly_monicHomSeq wh.inside.poly_monic coords (n + j))]
    exact applyPoly_seq_zero wh.outside.poly n
  have hMin0 : Nat.min 0 comparison.circle.polynomial.inventory.insideCount = 0 := by
    change (if 0 ≤ comparison.circle.polynomial.inventory.insideCount then 0
      else comparison.circle.polynomial.inventory.insideCount) = 0
    rw [ite_eq_left (Nat.zero_le _)]
  .compatible wh.extension.Scalar wh.extension.embed wh.inside.poly wh.outside.poly wh.radial
    ⟨wh.inside.degree, 0,
      by rw [wh.insideDegree_eq, hZeroPole, hMin0, Nat.sub_zero],
      by rw [hZeroPole, hMin0],
      by rw [comparison.index_eq, wh.insideDegree_eq, hZeroPole]⟩
    ⟨uPart, hSolves,
      fun t ht => by
        rw [hZeroPole, Nat.sub_zero] at ht
        rw [applyPoly_monicForwardSeq wh.inside.poly_monic v t]
        exact backwardSeq_zero_of_ge wh.outside.poly wh.outside.constInv hTail L t ht,
      fun coords => monicHomSeq wh.inside.poly coords,
      hKerSolves,
      fun coords t => applyPoly_monicHomSeq wh.inside.poly_monic coords t,
      fun first second hEq => monicHomSeq_injective wh.inside.poly_monic first second hEq,
      fun coords n => by
        rw [toeplitzRow_add, hSolves n, hKerSolves coords n, add_zero],
      fun u hUSolves hUIn => by
        let d (m : Nat) : wh.extension.Scalar := u m - uPart m
        have hDOut : ∀ t : Nat, applyPoly wh.outside.poly (applyPoly wh.inside.poly d) t = 0 := by
          intro t
          have hTailEq := toeplitzRow_tail (Dense.Map.map wh.extension.embed normalized.polynomial) 0 d t
          rw [Nat.zero_add] at hTailEq
          rw [← wh.applyPoly_factor, ← hTailEq, toeplitzRow_sub]
          have hU := hUSolves t
          have hP := hSolves t
          rw [hZeroPole] at hU hP
          rw [hU, hP]; ring0
        have hDSupp : ∀ t : Nat, L ≤ t → applyPoly wh.inside.poly d t = 0 := by
          intro t ht
          unfold d
          rw [applyPoly_seq_sub, hUIn t (by rw [hZeroPole, Nat.sub_zero]; exact ht)]
          have hP0 : applyPoly wh.inside.poly uPart t = 0 := by
            change applyPoly wh.inside.poly (monicForwardSeq wh.inside.poly v) t = 0
            rw [applyPoly_monicForwardSeq wh.inside.poly_monic v t]
            exact backwardSeq_zero_of_ge wh.outside.poly wh.outside.constInv hTail L t ht
          rw [hP0]; ring0
        have hDIn : ∀ t : Nat, applyPoly wh.inside.poly d t = 0 :=
          applyPoly_backward_unique wh.outside.poly wh.outside.constInv wh.outside.const_unit
            (applyPoly wh.inside.poly d) L hDOut hDSupp
        let coords : Vec wh.extension.Scalar wh.inside.degree := vectorOfFn fun k => d k.val
        refine ⟨coords, fun n => ?_⟩
        have hDEq : d n = monicHomSeq wh.inside.poly coords n :=
          applyPoly_monic_eq_of_init wh.inside.poly_monic d (monicHomSeq wh.inside.poly coords)
            hDIn (applyPoly_monicHomSeq wh.inside.poly_monic coords)
            (fun k hk => by
              rw [monicHomSeq_init wh.inside.poly_monic coords ⟨k, hk⟩]
              unfold coords; rw [vectorOfFn_apply]) n
        unfold d at hDEq
        calc u n = uPart n + (u n - uPart n) := by ring0
          _ = uPart n + monicHomSeq wh.inside.poly coords n := by rw [hDEq]⟩

/-- **Solve the finitely supported forced half-line scalar Laurent–Toeplitz problem** `T_f u = g`
for any boundary-clear scalar `Toeplitz.Comparison` and forcing list `forcing : List Canonical`.

Returns either `.compatible` (with an explicit decaying particular solution, the full homogeneous
inside-mode kernel basis, and exact normal-form dimension equations) or `.obstructed` (with
explicit nonzero complementary target coordinates in the original `RootRecurrence` normal form). -/
@[expose] def solve {source : LaurentPolynomial} {normalized : Normalized source}
    {paths : Boundary.Substitutions normalized.polynomial} {clearance : Boundary.Clearance paths}
    (comparison : Toeplitz.Comparison normalized paths clearance) (forcing : List Canonical) :
    ForcedOutcome comparison forcing :=
  if hPos : 0 < normalized.poleOrder then
    solvePositivePole comparison forcing hPos
  else
    have hZero : normalized.poleOrder = 0 := Nat.eq_zero_of_not_pos hPos
    solveZeroPole comparison forcing hZero

end Purelib.Polynomial.Laurent.Toeplitz.Forced

end
