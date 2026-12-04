module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.CyclotomicRadical
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Rat.Fraction.Field
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Galois.NormalBasis
import Purelib.Algebra.NatCast
import Purelib.Data.Int.Arithmetic
import Purelib.Data.Int.Divisors
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Divisibility
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.GCD.Extended
import Purelib.Data.Rat.Fraction.Cast
import Purelib.NumberTheory.Prime.Basic
import Purelib.NumberTheory.Prime.Factor
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Extensionality
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive polynomial factorization over characteristic-zero fields

Defines the constructive `PolyFactorizer K` interface certifying complete
irreducible factorization of nonzero polynomials over a `CharZeroField K`,
and implements an executable `PolyFactorizer Rational` via Gauss's Lemma,
Lagrange interpolation, and Kronecker's bounded divisor search.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr)
open Purelib.Data.Int
open Purelib.Data.Int.Divisors (signedDivisors mem_signedDivisors)
open Purelib.Data.List.Map (length_map)
open Purelib.Data.List.OfFn.Basic (mem_ofFn ofFn_succ length_ofFn)
open Purelib.Data.Nat
open Purelib.Data.Nat.GCD
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Cast
  (natCast_eq_fromInt intCast_eq_fromInt intCast_add_direct intCast_mul_direct
   representative_mul_den)
open Purelib.Data.Rat.Fraction.Cast.Compatibility (intCast_injective_direct)
open Purelib.NumberTheory.Prime.Factor (prime_dvd_right_of_dvd_mul_of_not_dvd)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.RootBound.Extensionality (nodup_zeros_length_lt_degreeCount)

private theorem charZero_nat_inj {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) {m n : Nat} (h : (m : K) = (n : K)) : m = n := by
  by_cases hLt : m < n
  · exfalso
    have hPos : 0 < n - m := by omega0
    have hSum : m + (n - m) = n := by omega0
    have hCast : (m : K) + ((n - m : Nat) : K) = (n : K) := by
      rw [← Purelib.Algebra.NatCast.add, hSum]
    have h0 : ((n - m : Nat) : K) = 0 := by
      calc ((n - m : Nat) : K) = ((m : K) + ((n - m : Nat) : K)) - (m : K) := by ring1
        _ = (n : K) - (m : K) := by rw [hCast]
        _ = 0 := by rw [h]; ring1
    exact hK (n - m) hPos h0
  · by_cases hGt : n < m
    · exfalso
      have hPos : 0 < m - n := by omega0
      have hSum : n + (m - n) = m := by omega0
      have hCast : (n : K) + ((m - n : Nat) : K) = (m : K) := by
        rw [← Purelib.Algebra.NatCast.add, hSum]
      have h0 : ((m - n : Nat) : K) = 0 := by
        calc ((m - n : Nat) : K) = ((n : K) + ((m - n : Nat) : K)) - (n : K) := by ring1
          _ = (m : K) - (n : K) := by rw [hCast]
          _ = 0 := by rw [h]; ring1
      exact hK (m - n) hPos h0
    · omega0

private theorem list_append_nil {α : Type*} : (l : List α) → l ++ [] = l
  | [] => rfl
  | a :: as => congrArg (a :: ·) (list_append_nil as)

private theorem list_append_assoc {α : Type*} : (a b c : List α) → (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: xs, b, c => congrArg (x :: ·) (list_append_assoc xs b c)

private theorem list_map_append {α β : Type*} (f : α → β) :
    (a b : List α) → (a ++ b).map f = a.map f ++ b.map f
  | [], _ => rfl
  | x :: xs, b => congrArg (f x :: ·) (list_map_append f xs b)

private theorem list_foldl_append {α β : Type*} (f : β → α → β) :
    (a b : List α) → (acc : β) → (a ++ b).foldl f acc = b.foldl f (a.foldl f acc)
  | [], _, _ => rfl
  | x :: xs, b, acc => list_foldl_append f xs b (f acc x)

private theorem list_reverseAux_eq {α : Type*} : (l acc : List α) → l.reverseAux acc = l.reverse ++ acc
  | [], _ => rfl
  | a :: as, acc => by
      change as.reverseAux (a :: acc) = as.reverseAux [a] ++ acc
      rw [list_reverseAux_eq as (a :: acc), list_reverseAux_eq as [a], list_append_assoc]; rfl

private theorem list_reverse_cons {α : Type*} (a : α) (as : List α) : (a :: as).reverse = as.reverse ++ [a] :=
  list_reverseAux_eq as [a]

private theorem list_reverse_append {α : Type*} : (a b : List α) → (a ++ b).reverse = b.reverse ++ a.reverse
  | [], b => (list_append_nil b.reverse).symm
  | x :: xs, b => by
      change (x :: (xs ++ b)).reverse = b.reverse ++ (x :: xs).reverse
      rw [list_reverse_cons, list_reverse_cons, list_reverse_append xs b, list_append_assoc]

private theorem list_reverse_reverse {α : Type*} : (l : List α) → l.reverse.reverse = l
  | [] => rfl
  | a :: as => by
      rw [list_reverse_cons, list_reverse_append, list_reverse_reverse as]; rfl

private theorem poly_isZero_scale_eq_false {K : Type*} [ExplicitField K] [DecidableEq K]
    {c : K} {p : DensePolynomial K} (hc : c ≠ 0) (hp : p.isZero = false) :
    (DensePolynomial.scale c p).isZero = false := by
  have hCoeffs := DensePolynomial.scale_coeffs_of_ne_zero hc p
  have hLen : (DensePolynomial.scale c p).degreeCount = p.degreeCount := by
    unfold DensePolynomial.degreeCount
    rw [DensePolynomial.normalize_scale, hCoeffs, length_map]
  cases hZ : (DensePolynomial.scale c p).isZero with
  | false => rfl
  | true =>
      exfalso
      have h0 := DensePolynomial.degreeCount_eq_zero_of_isZero hZ
      have hPos := DensePolynomial.degreeCount_pos_of_isZero_false hp
      omega0

private theorem poly_degreeCount_scale_le {K : Type*} [ExplicitField K] [DecidableEq K]
    (c : K) (p : DensePolynomial K) :
    (DensePolynomial.scale c p).degreeCount ≤ p.degreeCount := by
  have h1 := DensePolynomial.degreeCount_le_coeffs_length (DensePolynomial.scale c p)
  have h2 := DensePolynomial.coeffs_length_scale_le c p
  exact Nat.le_trans h1 h2

private theorem poly_natDegree_eq_of_eval_eq {K : Type*} [ExplicitField K] [DecidableEq K]
    (hK : CharZeroField K) (p q : DensePolynomial K)
    (hEv : ∀ x : K, p.eval x = q.eval x) : p.natDegree = q.natDegree := by
  have hDiffZ : (p.normalize - q.normalize).isZero = true := by
    by_cases hZ : (p.normalize - q.normalize).isZero = true
    · exact hZ
    · exfalso
      have hF : (p.normalize - q.normalize).isZero = false := by
        cases h : (p.normalize - q.normalize).isZero with | false => rfl | true => exact False.elim (hZ h)
      let m := (p.normalize - q.normalize).degreeCount
      let pts : List K := List.ofFn fun i : Fin m => (i.val : K)
      have hNodup : pts.Nodup := by
        have hGen : ∀ (k off : Nat), (List.ofFn fun i : Fin k => ((i.val + off : Nat) : K)).Nodup := by
          intro k
          induction k with
          | zero => intro _; exact List.Pairwise.nil
          | succ k ih =>
              intro off
              rw [ofFn_succ]
              apply List.Pairwise.cons
              · intro a ha hEq
                obtain ⟨j, rfl⟩ := mem_ofFn.mp ha
                have hN := charZero_nat_inj hK hEq
                change 0 + off = j.val + 1 + off at hN
                omega0
              · have hShift : (List.ofFn fun i : Fin k => ((i.succ.val + off : Nat) : K)) =
                    List.ofFn fun i : Fin k => ((i.val + (off + 1) : Nat) : K) := by
                  have hCon : ∀ {n : Nat} (f g : Fin n → K), (∀ i, f i = g i) →
                      List.ofFn f = List.ofFn g := by
                    intro n f g hfg
                    induction n with
                    | zero => rfl
                    | succ n ihn =>
                        rw [ofFn_succ, ofFn_succ, hfg 0, ihn _ _ fun i => hfg i.succ]
                  apply hCon; intro i
                  have hA : i.succ.val + off = i.val + (off + 1) := by
                    change i.val + 1 + off = i.val + (off + 1); omega0
                  rw [hA]
                rw [hShift]
                exact ih (off + 1)
        have h0 := hGen m 0
        have hZ0 : (List.ofFn fun i : Fin m => ((i.val + 0 : Nat) : K)) = pts := by
          have hCon : ∀ {n : Nat} (f g : Fin n → K), (∀ i, f i = g i) →
              List.ofFn f = List.ofFn g := by
            intro n f g hfg
            induction n with
            | zero => rfl
            | succ n ihn =>
                rw [ofFn_succ, ofFn_succ, hfg 0, ihn _ _ fun i => hfg i.succ]
          apply hCon; intro i; rw [Nat.add_zero]
        rw [hZ0] at h0; exact h0
      have hAllZero : ∀ r ∈ pts, (p.normalize - q.normalize).eval r = 0 := fun r _ => by
        rw [DensePolynomial.eval_sub, DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, hEv r]; ring1
      have hLt := nodup_zeros_length_lt_degreeCount (p.normalize - q.normalize) hF pts hNodup hAllZero
      have hLen : pts.length = m := length_ofFn
      omega0
  have hEq : p.normalize = q.normalize :=
    Purelib.Polynomial.Dense.Extensionality.normalized_eq_of_sub_isZero
      (DensePolynomial.normalize_normalize p) (DensePolynomial.normalize_normalize q) hDiffZ
  unfold DensePolynomial.natDegree DensePolynomial.degreeCount
  rw [hEq]

/-! ## Section 1: Constructive `PolyFactorizer` interface -/

/-- Product of a list of dense polynomials over `[ExplicitField K] [DecidableEq K]`. -/
@[expose] def factorListProd {K : Type*} [ExplicitField K] [DecidableEq K] :
    List (DensePolynomial K) → DensePolynomial K
  | [] => DensePolynomial.constant 1
  | g :: gs => g * factorListProd gs

/-- Evaluation of the empty factor-list product is `1`. -/
theorem eval_factorListProd_nil {K : Type*} [ExplicitField K] [DecidableEq K] (x : K) :
    (factorListProd ([] : List (DensePolynomial K))).eval x = 1 :=
  DensePolynomial.eval_constant 1 x

/-- Evaluation of a `cons` factor-list product splits multiplicatively. -/
theorem eval_factorListProd_cons {K : Type*} [ExplicitField K] [DecidableEq K]
    (g : DensePolynomial K) (gs : List (DensePolynomial K)) (x : K) :
    (factorListProd (g :: gs)).eval x = g.eval x * (factorListProd gs).eval x :=
  DensePolynomial.eval_mul g (factorListProd gs) x

/-- Evaluation of an appended factor-list product splits multiplicatively. -/
theorem eval_factorListProd_append {K : Type*} [ExplicitField K] [DecidableEq K]
    (fs gs : List (DensePolynomial K)) (x : K) :
    (factorListProd (fs ++ gs)).eval x = (factorListProd fs).eval x * (factorListProd gs).eval x := by
  induction fs with
  | nil => rw [List.nil_append, eval_factorListProd_nil, one_mul]
  | cons f fs ih =>
      rw [List.cons_append, eval_factorListProd_cons, eval_factorListProd_cons, ih, mul_assoc]

set_option genInjectivity false in
/-- Complete certified irreducible factorization of a nonzero polynomial `f ∈ K[X]`. -/
structure IrredFactorization {K : Type*} [ExplicitField K] [DecidableEq K]
    (f : DensePolynomial K) where
  /-- Nonzero leading scalar factor. -/
  scalar : K
  /-- Certificate that `scalar ≠ 0`. -/
  scalar_ne_zero : scalar ≠ 0
  /-- List of irreducible positive-degree factors. -/
  factors : List (DensePolynomial K)
  /-- Every factor in `factors` is nonzero. -/
  factors_nonzero : ∀ g ∈ factors, g.isZero = false
  /-- Every factor in `factors` has positive degree. -/
  factors_pos_deg : ∀ g ∈ factors, 1 ≤ g.natDegree
  /-- Every factor in `factors` is irreducible over `K`. -/
  factors_irred : ∀ g ∈ factors, PolyIrreducible g
  /-- Exact pointwise product identity `f(x) = scalar * ∏ g(x)`. -/
  eval_eq : ∀ x : K, f.eval x = scalar * (factorListProd factors).eval x
  /-- Sum of factor degrees equals `f.natDegree`. -/
  deg_sum : (factors.map DensePolynomial.natDegree).sum = f.natDegree

set_option genInjectivity false in
/-- Constructive complete polynomial factorizer over an explicit field `K`. -/
structure PolyFactorizer (K : Type*) [ExplicitField K] [DecidableEq K] where
  /-- Factor any nonzero polynomial `f ∈ K[X]` into certified irreducible factors. -/
  factor : (f : DensePolynomial K) → f.isZero = false → IrredFactorization f

/-- Extract an irreducible factor dividing any positive-degree polynomial `f ∈ K[X]`. -/
def PolyFactorizer.firstIrredFactor {K : Type*} [ExplicitField K] [DecidableEq K]
    (fac : PolyFactorizer K) (f : DensePolynomial K)
    (hfNz : f.isZero = false) (hfDeg : 1 ≤ f.natDegree) :
    { g : DensePolynomial K //
        g.isZero = false ∧ 1 ≤ g.natDegree ∧ PolyIrreducible g ∧
        ∃ q : DensePolynomial K, q.isZero = false ∧ ∀ x : K, f.eval x = g.eval x * q.eval x } :=
  let res := fac.factor f hfNz
  match hList : res.factors with
  | [] =>
      False.elim (by
        have hSum := res.deg_sum
        rw [hList] at hSum
        change 0 = f.natDegree at hSum
        omega0)
  | g :: gs =>
      have hgMem : g ∈ res.factors := hList ▸ List.mem_cons_self
      ⟨g, res.factors_nonzero g hgMem, res.factors_pos_deg g hgMem, res.factors_irred g hgMem,
        ⟨DensePolynomial.scale res.scalar (factorListProd gs),
          by
            have hProdNz : (factorListProd gs).isZero = false := by
              have hAll : ∀ l : List (DensePolynomial K), (∀ p ∈ l, p.isZero = false) →
                  (factorListProd l).isZero = false := by
                intro l
                induction l with
                | nil =>
                    intro _
                    change (DensePolynomial.constant (1 : K)).isZero = false
                    have h1Nz : (1 : K) ≠ 0 := by
                      intro h10
                      apply res.scalar_ne_zero
                      calc res.scalar = res.scalar * 1 := (mul_one _).symm
                        _ = res.scalar * 0 := by rw [h10]
                        _ = 0 := mul_zero _
                    unfold DensePolynomial.constant DensePolynomial.isZero DensePolynomial.normalize
                    have hDrop : ([1] : List K).dropWhile (fun x => decide (x = 0)) = [1] := by
                      unfold List.dropWhile; rw [decide_eq_false h1Nz]
                    rw [hDrop]; rfl
                | cons p ps ih =>
                    intro hPs
                    exact DensePolynomial.isZero_mul_eq_false
                      (hPs p List.mem_cons_self) (ih fun q hq => hPs q (List.mem_cons_of_mem p hq))
              exact hAll gs fun q hq => res.factors_nonzero q (hList ▸ List.mem_cons_of_mem g hq)
            exact poly_isZero_scale_eq_false res.scalar_ne_zero hProdNz,
          fun x => by
            have hEv := res.eval_eq x
            rw [hList, eval_factorListProd_cons] at hEv
            rw [hEv, DensePolynomial.eval_scale]; ring1⟩⟩

/-! ## Section 2: General recursive factorization builder from a proper-divisor oracle -/

private theorem list_mem_append_elim {α : Type*} {x : α} :
    (a b : List α) → x ∈ a ++ b → x ∈ a ∨ x ∈ b
  | [], _, hx => Or.inr hx
  | _ :: a, b, hx => by
      cases hx with
      | head => exact Or.inl List.mem_cons_self
      | tail _ hx' =>
          rcases list_mem_append_elim a b hx' with ha | hb
          · exact Or.inl (List.mem_cons_of_mem _ ha)
          · exact Or.inr hb

private theorem list_map_sum_append {α : Type*} (f : α → Nat) :
    (a b : List α) → ((a ++ b).map f).sum = (a.map f).sum + (b.map f).sum
  | [], b => by change (b.map f).sum = 0 + (b.map f).sum; rw [Nat.zero_add]
  | x :: xs, b => by
      change f x + ((xs ++ b).map f).sum = (f x + (xs.map f).sum) + (b.map f).sum
      rw [list_map_sum_append f xs b, Nat.add_assoc]

private def factorConst {K : Type*} [ExplicitField K] [DecidableEq K]
    (f : DensePolynomial K) (hfNz : f.isZero = false) (deg0 : f.natDegree = 0) :
    IrredFactorization f :=
  match hNorm : f.normalize.coeffs with
  | [] =>
      False.elim (by
        have hZ : f.isZero = true := by unfold DensePolynomial.isZero; rw [hNorm]; rfl
        rw [hfNz] at hZ; exact Bool.noConfusion hZ)
  | [c] =>
      { scalar := c
        scalar_ne_zero := by
          intro hc0
          have hEq := congrArg DensePolynomial.coeffs (DensePolynomial.normalize_normalize f)
          change (f.normalize.coeffs.dropWhile fun x => decide (x = 0)) = f.normalize.coeffs at hEq
          rw [hNorm, hc0] at hEq
          have hNil : ([0] : List K).dropWhile (fun x => decide (x = 0)) = [] := by
            unfold List.dropWhile; rw [decide_eq_true rfl]; rfl
          rw [hNil] at hEq; cases hEq
        factors := []
        factors_nonzero := fun _ h => nomatch h
        factors_pos_deg := fun _ h => nomatch h
        factors_irred := fun _ h => nomatch h
        eval_eq := fun x => by
          rw [eval_factorListProd_nil, mul_one, ← DensePolynomial.eval_normalize f x]
          change DensePolynomial.evalCoeffs x f.normalize.coeffs = c
          rw [hNorm]; change (0 : K) * x + c = c; rw [zero_mul, zero_add]
        deg_sum := deg0.symm }
  | _ :: _ :: rest =>
      False.elim (by
        have hCount : f.normalize.coeffs.length = 1 := by
          have h := DensePolynomial.natDegree_add_one_eq_degreeCount hfNz
          change f.natDegree + 1 = f.normalize.coeffs.length at h; omega0
        rw [hNorm] at hCount
        change rest.length + 2 = 1 at hCount; omega0)

/-- Build a complete `IrredFactorization f` recursively from any constructive splitter that either
produces a proper factorization `f = u * v` (`1 ≤ deg u, deg v`) or certifies `PolyIrreducible f`. -/
def factorFromSplitter {K : Type*} [ExplicitField K] [DecidableEq K] (hK : CharZeroField K)
    (split : (f : DensePolynomial K) → f.isZero = false → 1 ≤ f.natDegree →
      PSum { p : DensePolynomial K × DensePolynomial K //
              p.1.isZero = false ∧ p.2.isZero = false ∧
              1 ≤ p.1.natDegree ∧ 1 ≤ p.2.natDegree ∧
              p.1.natDegree + p.2.natDegree = f.natDegree ∧
              ∀ x : K, f.eval x = p.1.eval x * p.2.eval x }
           (PolyIrreducible f)) :
    (bound : Nat) → (f : DensePolynomial K) → f.isZero = false → f.natDegree ≤ bound →
      IrredFactorization f
  | 0, f, hfNz, hLe => factorConst f hfNz (Nat.eq_zero_of_le_zero hLe)
  | bound + 1, f, hfNz, hLe =>
      if hDeg0 : f.natDegree = 0 then
        factorConst f hfNz hDeg0
      else
        have hPos : 1 ≤ f.natDegree := by omega0
        match split f hfNz hPos with
        | PSum.inr hIrred =>
            { scalar := 1
              scalar_ne_zero := one_ne_zero_of_charZero hK
              factors := [f]
              factors_nonzero := fun g hg => by
                cases hg with
                | head => exact hfNz
                | tail _ h => nomatch h
              factors_pos_deg := fun g hg => by
                cases hg with
                | head => exact hPos
                | tail _ h => nomatch h
              factors_irred := fun g hg => by
                cases hg with
                | head => exact hIrred
                | tail _ h => nomatch h
              eval_eq := fun x => by
                rw [eval_factorListProd_cons, eval_factorListProd_nil, mul_one, one_mul]
              deg_sum := by change f.natDegree + 0 = f.natDegree; exact Nat.add_zero _ }
        | PSum.inl ⟨⟨u, v⟩, huNz, hvNz, huPos, hvPos, hDegAdd, hEv⟩ =>
            have huLe : u.natDegree ≤ bound := by
              change 1 ≤ u.natDegree at huPos
              change 1 ≤ v.natDegree at hvPos
              change u.natDegree + v.natDegree = f.natDegree at hDegAdd
              omega0
            have hvLe : v.natDegree ≤ bound := by
              change 1 ≤ u.natDegree at huPos
              change 1 ≤ v.natDegree at hvPos
              change u.natDegree + v.natDegree = f.natDegree at hDegAdd
              omega0
            let fu := factorFromSplitter hK split bound u huNz huLe
            let fv := factorFromSplitter hK split bound v hvNz hvLe
            { scalar := fu.scalar * fv.scalar
              scalar_ne_zero := ExplicitField.mul_ne_zero fu.scalar_ne_zero fv.scalar_ne_zero
              factors := fu.factors ++ fv.factors
              factors_nonzero := fun g hg => by
                rcases list_mem_append_elim fu.factors fv.factors hg with h1 | h2
                · exact fu.factors_nonzero g h1
                · exact fv.factors_nonzero g h2
              factors_pos_deg := fun g hg => by
                rcases list_mem_append_elim fu.factors fv.factors hg with h1 | h2
                · exact fu.factors_pos_deg g h1
                · exact fv.factors_pos_deg g h2
              factors_irred := fun g hg => by
                rcases list_mem_append_elim fu.factors fv.factors hg with h1 | h2
                · exact fu.factors_irred g h1
                · exact fv.factors_irred g h2
              eval_eq := fun x => by
                rw [hEv x, fu.eval_eq x, fv.eval_eq x, eval_factorListProd_append]; ring1
              deg_sum := by
                rw [list_map_sum_append, fu.deg_sum, fv.deg_sum, hDegAdd] }

/-! ## Section 3: Integer arithmetic, Gauss's Lemma, Lagrange interpolation, and `rationalFactorizer` -/

private theorem int_natAbs_mul (a b : Int) : (a * b).natAbs = a.natAbs * b.natAbs := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n => rfl
      | negSucc n =>
          change (Int.negOfNat (m * (n + 1))).natAbs = m * (n + 1)
          cases hm : m * (n + 1) with | zero => rfl | succ k => rfl
  | negSucc m =>
      cases b with
      | ofNat n =>
          change (Int.negOfNat ((m + 1) * n)).natAbs = (m + 1) * n
          cases hm : (m + 1) * n with | zero => rfl | succ k => rfl
      | negSucc n => rfl

private theorem int_natAbs_neg (a : Int) : (-a).natAbs = a.natAbs := by
  cases a with
  | ofNat m => cases m <;> rfl
  | negSucc _ => rfl

private theorem int_natAbs_eq_zero {a : Int} (h : a.natAbs = 0) : a = 0 := by
  cases a with
  | ofNat m => cases m with | zero => rfl | succ _ => exact Nat.noConfusion h
  | negSucc _ => exact Nat.noConfusion h

private theorem nat_dvd_of_int_mul_eq {d g : Nat} {w : Int}
    (h : (g : Int) = (d : Int) * w) : d ∣ g := by
  have hAbs := congrArg Int.natAbs h
  rw [int_natAbs_mul] at hAbs
  exact ⟨w.natAbs, hAbs⟩

private theorem int_add_zero (a : Int) : a + 0 = a :=
  (Arithmetic.add_comm a 0).trans (Arithmetic.zero_add a)

private theorem int_mul_zero (a : Int) : a * 0 = 0 :=
  (Arithmetic.mul_comm a 0).trans (Arithmetic.zero_mul a)

private theorem int_mul_neg (a b : Int) : a * -b = -(a * b) := by
  rw [Arithmetic.mul_comm a (-b), Arithmetic.neg_mul, Arithmetic.mul_comm]

private theorem dvd_gcd_of_dvd {a b d : Nat} (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ (Extended.compute a b).gcd := by
  obtain ⟨k1, hk1⟩ := ha
  obtain ⟨k2, hk2⟩ := hb
  have ⟨hBez, _, _⟩ := Extended.compute_spec a b
  apply nat_dvd_of_int_mul_eq (w := (Extended.compute a b).left * (k1 : Int) +
    (Extended.compute a b).right * (k2 : Int))
  have h1 : (a : Int) = (d : Int) * (k1 : Int) := by rw [hk1]; rfl
  have h2 : (b : Int) = (d : Int) * (k2 : Int) := by rw [hk2]; rfl
  rw [hBez, h1, h2]
  have hSwap : ∀ x y : Int, x * ((d : Int) * y) = (d : Int) * (x * y) := fun x y => by
    rw [← Arithmetic.mul_assoc, Arithmetic.mul_comm x (d : Int), Arithmetic.mul_assoc]
  rw [hSwap, hSwap, ← Arithmetic.mul_add]

/-- Natural GCD of a list of natural numbers. -/
@[expose] def natListGcd : List Nat → Nat
  | [] => 0
  | n :: ns => (Extended.compute n (natListGcd ns)).gcd

private theorem natListGcd_dvd_mem : (l : List Nat) → ∀ n ∈ l, natListGcd l ∣ n
  | [], _, h => nomatch h
  | a :: as, n, h => by
      have ⟨_, hDvdA, hDvdRest⟩ := Extended.compute_spec a (natListGcd as)
      cases h with
      | head => exact hDvdA
      | tail _ h' =>
          obtain ⟨k1, hk1⟩ := hDvdRest
          obtain ⟨k2, hk2⟩ := natListGcd_dvd_mem as n h'
          exact ⟨k1 * k2, by rw [hk2, hk1, Nat.mul_assoc]; rfl⟩

private theorem dvd_natListGcd_of_forall :
    (l : List Nat) → {d : Nat} → (∀ n ∈ l, d ∣ n) → d ∣ natListGcd l
  | [], _, _ => ⟨0, (Nat.mul_zero _).symm⟩
  | a :: as, _, hAll =>
      dvd_gcd_of_dvd (hAll a List.mem_cons_self)
        (dvd_natListGcd_of_forall as fun n hn => hAll n (List.mem_cons_of_mem a hn))

private theorem natListGcd_pos_of_pos_mem :
    (l : List Nat) → (∃ n ∈ l, 0 < n) → 0 < natListGcd l
  | [], ⟨_, h, _⟩ => nomatch h
  | a :: as, ⟨n, hn, hnPos⟩ => by
      have hDvd := natListGcd_dvd_mem (a :: as) n hn
      cases hG : natListGcd (a :: as) with
      | zero =>
          rw [hG] at hDvd
          obtain ⟨k, hk⟩ := hDvd
          rw [Nat.zero_mul] at hk; omega0
      | succ _ => exact Nat.zero_lt_succ _

private theorem natListGcd_map_mul (c : Nat) :
    (l : List Nat) → natListGcd (l.map (c * ·)) = c * natListGcd l
  | [] => (Nat.mul_zero c).symm
  | a :: as => by
      change (Extended.compute (c * a) (natListGcd (as.map (c * ·)))).gcd =
        c * (Extended.compute a (natListGcd as)).gcd
      rw [natListGcd_map_mul c as]
      have h1 : c * (Extended.compute a (natListGcd as)).gcd ∣
          (Extended.compute (c * a) (c * natListGcd as)).gcd := by
        have ⟨_, hA, hB⟩ := Extended.compute_spec a (natListGcd as)
        apply dvd_gcd_of_dvd
        · obtain ⟨k, hk⟩ := hA
          exact ⟨k, by rw [Nat.mul_assoc, ← hk]⟩
        · obtain ⟨k, hk⟩ := hB
          exact ⟨k, by rw [Nat.mul_assoc, ← hk]⟩
      have h2 : (Extended.compute (c * a) (c * natListGcd as)).gcd ∣
          c * (Extended.compute a (natListGcd as)).gcd := by
        have ⟨_, hA, hB⟩ := Extended.compute_spec (c * a) (c * natListGcd as)
        have ⟨hBez, _, _⟩ := Extended.compute_spec a (natListGcd as)
        obtain ⟨k1, hk1⟩ := hA
        obtain ⟨k2, hk2⟩ := hB
        let g := (Extended.compute (c * a) (c * natListGcd as)).gcd
        apply nat_dvd_of_int_mul_eq (d := g)
          (w := (Extended.compute a (natListGcd as)).left * (k1 : Int) +
            (Extended.compute a (natListGcd as)).right * (k2 : Int))
        have hC : ((c * (Extended.compute a (natListGcd as)).gcd : Nat) : Int) =
            (c : Int) * ((Extended.compute a (natListGcd as)).gcd : Int) := rfl
        have h1' : ((c * a : Nat) : Int) = (g : Int) * (k1 : Int) := by rw [hk1]; rfl
        have h2' : ((c * natListGcd as : Nat) : Int) = (g : Int) * (k2 : Int) := by rw [hk2]; rfl
        rw [hC, hBez, Arithmetic.mul_add]
        have hL : (c : Int) * ((Extended.compute a (natListGcd as)).left * (a : Int)) =
            (g : Int) * ((Extended.compute a (natListGcd as)).left * (k1 : Int)) := by
          calc (c : Int) * ((Extended.compute a (natListGcd as)).left * (a : Int))
              = (Extended.compute a (natListGcd as)).left * ((c : Int) * (a : Int)) := by
                rw [← Arithmetic.mul_assoc, Arithmetic.mul_comm (c : Int), Arithmetic.mul_assoc]
            _ = (Extended.compute a (natListGcd as)).left * ((g : Int) * (k1 : Int)) := by
                change (Extended.compute a (natListGcd as)).left * ((c * a : Nat) : Int) = _
                rw [h1']
            _ = (g : Int) * ((Extended.compute a (natListGcd as)).left * (k1 : Int)) := by
                rw [← Arithmetic.mul_assoc, Arithmetic.mul_comm _ (g : Int), Arithmetic.mul_assoc]
        have hR : (c : Int) * ((Extended.compute a (natListGcd as)).right * (natListGcd as : Int)) =
            (g : Int) * ((Extended.compute a (natListGcd as)).right * (k2 : Int)) := by
          calc (c : Int) * ((Extended.compute a (natListGcd as)).right * (natListGcd as : Int))
              = (Extended.compute a (natListGcd as)).right * ((c : Int) * (natListGcd as : Int)) := by
                rw [← Arithmetic.mul_assoc, Arithmetic.mul_comm (c : Int), Arithmetic.mul_assoc]
            _ = (Extended.compute a (natListGcd as)).right * ((g : Int) * (k2 : Int)) := by
                change (Extended.compute a (natListGcd as)).right * ((c * natListGcd as : Nat) : Int) = _
                rw [h2']
            _ = (g : Int) * ((Extended.compute a (natListGcd as)).right * (k2 : Int)) := by
                rw [← Arithmetic.mul_assoc, Arithmetic.mul_comm _ (g : Int), Arithmetic.mul_assoc]
        rw [hL, hR, ← Arithmetic.mul_add]
      -- Antisymmetry of divisibility on `Nat`
      cases hX : (Extended.compute (c * a) (c * natListGcd as)).gcd with
      | zero =>
          cases hY : c * (Extended.compute a (natListGcd as)).gcd with
          | zero => rfl
          | succ _ =>
              rw [hX, hY] at h2
              obtain ⟨k', hk'⟩ := h2
              rw [Nat.zero_mul] at hk'; omega0
      | succ x' =>
          have hLe1 := Divisibility.le_of_dvd (by rw [hX]; exact Nat.zero_lt_succ _) h1
          cases hY : c * (Extended.compute a (natListGcd as)).gcd with
          | zero =>
              rw [hY] at h1
              obtain ⟨k, hk⟩ := h1
              rw [Nat.zero_mul] at hk; rw [hX] at hk; omega0
          | succ y' =>
              have hLe2 := Divisibility.le_of_dvd (by rw [hY]; exact Nat.zero_lt_succ _) h2
              rw [hX] at hLe1 hLe2
              rw [hY] at hLe1 hLe2
              omega0

/-- Smallest prime factor of any natural number `n ≥ 2`. -/
private theorem exists_prime_dvd_of_two_le (n : Nat) (h2 : 2 ≤ n) :
    ∃ p : Nat, Purelib.NumberTheory.Prime p ∧ p ∣ n :=
  let out := Purelib.NumberTheory.Prime.Factor.compute n h2
  ⟨out.factor, out.factorPrime, out.factorDivides⟩

/-- Content of an integer coefficient list (`gcd` of absolute values). -/
@[expose] def intPolyContent (cs : List Int) : Nat :=
  natListGcd (cs.map Int.natAbs)

/-- Exact integer quotient of `a : Int` by a natural divisor `d` (`a / d`). -/
@[expose] def intDivNat (a : Int) (d : Nat) : Int :=
  match a with
  | Int.ofNat m => Int.ofNat (m / d)
  | Int.negSucc m => -(Int.ofNat ((m + 1) / d))

private theorem intDivNat_mul_cancel {a : Int} {d : Nat} (hDvd : d ∣ a.natAbs) :
    (d : Int) * intDivNat a d = a := by
  have hNat : d * (a.natAbs / d) = a.natAbs := by
    rw [Nat.mul_comm]; exact Division.div_mul_cancel hDvd
  cases a with
  | ofNat m => exact congrArg Int.ofNat hNat
  | negSucc m =>
      change (d : Int) * -(Int.ofNat ((m + 1) / d)) = Int.negSucc m
      have h1 : (d : Int) * -(Int.ofNat ((m + 1) / d)) = -((d : Int) * Int.ofNat ((m + 1) / d)) :=
        int_mul_neg _ _
      rw [h1]
      change -(Int.ofNat (d * ((m + 1) / d))) = Int.negSucc m
      change d * ((m + 1) / d) = m + 1 at hNat
      rw [hNat]; rfl

private theorem intDivNat_natAbs {a : Int} {d : Nat} (hDvd : d ∣ a.natAbs) :
    (intDivNat a d).natAbs * d = a.natAbs := by
  have h := congrArg Int.natAbs (intDivNat_mul_cancel hDvd)
  rw [int_natAbs_mul, Nat.mul_comm] at h
  exact h

/-- Clear denominators of a rational polynomial to a descending integer list. -/
@[expose] def clearDenoms (f : DensePolynomial Rational) : Nat × List Int :=
  let cs := f.normalize.coeffs
  let D := cs.foldl (fun acc q => acc * q.den) 1
  (D, cs.map fun q => q.num * Int.ofNat (D / q.den))

/-- Primitive integer polynomial (descending) associated to a nonzero rational polynomial `f`. -/
@[expose] def toPrimitiveIntPoly (f : DensePolynomial Rational) : Nat × Nat × List Int :=
  let (D, fZ) := clearDenoms f
  let c := intPolyContent fZ
  (D, c, fZ.map fun z => intDivNat z c)

/-- Evaluate a descending integer coefficient list at a rational `x`. -/
@[expose] def evalIntDescRat (cs : List Int) (x : Rational) : Rational :=
  (⟨cs.map fun z : Int => (z : Rational)⟩ : DensePolynomial Rational).eval x

/-- Evaluate a descending integer coefficient list at an integer `x`. -/
@[expose] def evalIntDesc (cs : List Int) (x : Int) : Int :=
  cs.foldl (fun acc c => acc * x + c) 0

private theorem evalIntDescRat_intCast (cs : List Int) (x : Int) :
    evalIntDescRat cs (x : Rational) = (evalIntDesc cs x : Rational) := by
  have hFold : ∀ (l : List Int) (acc : Int),
      (l.map fun z : Int => (z : Rational)).foldl (fun a c => a * (x : Rational) + c) (acc : Rational) =
        ((l.foldl (fun a c => a * x + c) acc : Int) : Rational) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons c cs ih =>
        intro acc
        change (cs.map fun z : Int => (z : Rational)).foldl (fun a c' => a * (x : Rational) + c')
            ((acc : Rational) * (x : Rational) + (c : Rational)) =
          ((cs.foldl (fun a c' => a * x + c') (acc * x + c) : Int) : Rational)
        rw [← intCast_mul_direct, ← intCast_add_direct]
        exact ih (acc * x + c)
  change (cs.map fun z : Int => (z : Rational)).foldl (fun a c => a * (x : Rational) + c) ((0 : Int) : Rational) = _
  exact hFold cs 0

/-- Formal ascending-order multiplication of integer polynomials (for Gauss's Lemma). -/
private def mulIntAsc : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs =>
      let rec addI : List Int → List Int → List Int
        | [], ys => ys
        | xs, [] => xs
        | x :: xs, y :: ys => (x + y) :: addI xs ys
      addI (bs.map (a * ·)) (0 :: mulIntAsc as bs)

private def intAscCoeff : List Int → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => intAscCoeff cs k

private theorem intAscCoeff_mem {l : List Int} {k : Nat} (hk : k < l.length) :
    intAscCoeff l k ∈ l := by
  induction l generalizing k with
  | nil => cases hk
  | cons a as ih =>
      cases k with
      | zero => exact List.mem_cons_self
      | succ k => exact List.mem_cons_of_mem a (ih (Nat.lt_of_succ_lt_succ hk))

private theorem intAscCoeff_eq_zero_of_ge {l : List Int} {k : Nat} (hk : l.length ≤ k) :
    intAscCoeff l k = 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons _ as ih =>
      cases k with
      | zero => cases hk
      | succ k => exact ih (Nat.le_of_succ_le_succ hk)

private theorem intAscCoeff_addI :
    (u v : List Int) → (k : Nat) → intAscCoeff (mulIntAsc.addI u v) k = intAscCoeff u k + intAscCoeff v k
  | [], v, k => by
      change intAscCoeff v k = 0 + intAscCoeff v k
      exact (Arithmetic.zero_add _).symm
  | a :: as, [], k => by
      change intAscCoeff (a :: as) k = intAscCoeff (a :: as) k + 0
      exact (int_add_zero _).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: as, _ :: bs, k + 1 => intAscCoeff_addI as bs k

private theorem intAscCoeff_map_mul (a : Int) :
    (v : List Int) → (k : Nat) → intAscCoeff (v.map (a * ·)) k = a * intAscCoeff v k
  | [], _ => (int_mul_zero a).symm
  | _ :: _, 0 => rfl
  | _ :: bs, k + 1 => intAscCoeff_map_mul a bs k

private def sumIntFin : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumIntFin (fun i => f i.succ)

private theorem intAscCoeff_mul :
    (u v : List Int) → (k : Nat) →
      intAscCoeff (mulIntAsc u v) k =
        sumIntFin (fun i : Fin (k + 1) => intAscCoeff u i.val * intAscCoeff v (k - i.val))
  | [], v, k => by
      change (0 : Int) = sumIntFin (fun i : Fin (k + 1) => (0 : Int) * intAscCoeff v (k - i.val))
      have hZ : ∀ {m : Nat} (f : Fin m → Int), (∀ i, f i = 0) → sumIntFin f = 0 := by
        intro m f hf
        induction m with
        | zero => rfl
        | succ m ih =>
            change f 0 + sumIntFin (fun i => f i.succ) = 0
            rw [hf 0, ih (fun i => f i.succ) (fun i => hf i.succ)]; rfl
      exact (hZ _ fun i => Arithmetic.zero_mul _).symm
  | a :: as, v, 0 => by
      change intAscCoeff (mulIntAsc.addI (v.map (a * ·)) (0 :: mulIntAsc as v)) 0 =
        a * intAscCoeff v 0 + 0
      rw [intAscCoeff_addI, intAscCoeff_map_mul]; rfl
  | a :: as, v, k + 1 => by
      change intAscCoeff (mulIntAsc.addI (v.map (a * ·)) (0 :: mulIntAsc as v)) (k + 1) =
        a * intAscCoeff v (k + 1) +
          sumIntFin (fun i : Fin (k + 1) => intAscCoeff (a :: as) i.succ.val * intAscCoeff v (k + 1 - i.succ.val))
      rw [intAscCoeff_addI, intAscCoeff_map_mul]
      change a * intAscCoeff v (k + 1) + intAscCoeff (mulIntAsc as v) k = _
      rw [intAscCoeff_mul as v k]
      congr 1
      have hC : ∀ {m : Nat} (f g : Fin m → Int), (∀ i, f i = g i) → sumIntFin f = sumIntFin g := by
        intro m f g hfg
        induction m with
        | zero => rfl
        | succ m ih =>
            change f 0 + sumIntFin (fun i => f i.succ) = g 0 + sumIntFin (fun i => g i.succ)
            rw [hfg 0, ih _ _ fun i => hfg i.succ]
      apply hC; intro i
      have hSub : k + 1 - i.succ.val = k - i.val := by
        have : i.succ.val = i.val + 1 := rfl; omega0
      rw [hSub]; rfl

private theorem prime_dvd_int_add_of_dvd {p : Nat} {a b : Int}
    (ha : p ∣ a.natAbs) (hb : p ∣ b.natAbs) : p ∣ (a + b).natAbs := by
  have hDvdInt : ∀ x : Int, p ∣ x.natAbs → ∃ q : Int, x = (p : Int) * q := by
    intro x hx
    exact ⟨intDivNat x p, (intDivNat_mul_cancel hx).symm⟩
  obtain ⟨qa, hqa⟩ := hDvdInt a ha
  obtain ⟨qb, hqb⟩ := hDvdInt b hb
  have hSum : a + b = (p : Int) * (qa + qb) := by
    rw [hqa, hqb, Arithmetic.mul_add]
  have hAbs := congrArg Int.natAbs hSum
  rw [int_natAbs_mul] at hAbs
  exact ⟨(qa + qb).natAbs, hAbs⟩

/-- **Gauss's Lemma**: if `u, v : List Int` both have content `1`, then `mulIntAsc u v` has content `1`. -/
private theorem gauss_lemma_asc {u v : List Int}
    (hu : intPolyContent u = 1) (hv : intPolyContent v = 1) :
    intPolyContent (mulIntAsc u v) = 1 := by
  -- Show no prime `p` divides every coefficient of `mulIntAsc u v`, and `mulIntAsc u v` has content ≥ 1!
  have hNoPrime : ∀ p : Nat, Purelib.NumberTheory.Prime p → ¬p ∣ intPolyContent (mulIntAsc u v) := by
    intro p hp hP
    -- Find first index `i` where `¬ p ∣ (u[i]).natAbs`, and first index `j` where `¬ p ∣ (v[j]).natAbs`
    have hFindFirst : ∀ (l : List Int), intPolyContent l = 1 →
        ∃ idx : Nat, ¬p ∣ (intAscCoeff l idx).natAbs ∧ ∀ m < idx, p ∣ (intAscCoeff l m).natAbs := by
      intro l hl
      have hNotAll : ¬(∀ c ∈ l, p ∣ c.natAbs) := by
        intro hAll
        have hDvd : p ∣ intPolyContent l := by
          apply dvd_natListGcd_of_forall
          intro n hn
          have hMap : ∀ (xs : List Int), n ∈ xs.map Int.natAbs → ∃ c ∈ xs, c.natAbs = n := by
            intro xs
            induction xs with
            | nil => intro h; nomatch h
            | cons x xs ih =>
                intro h
                cases h with
                | head => exact ⟨x, List.mem_cons_self, rfl⟩
                | tail _ h' =>
                    obtain ⟨c, hc, hcn⟩ := ih h'
                    exact ⟨c, List.mem_cons_of_mem x hc, hcn⟩
          obtain ⟨c, hc, hcn⟩ := hMap l hn
          rw [← hcn]; exact hAll c hc
        rw [hl] at hDvd
        exact hp.not_dvd_one hDvd
      -- Structural scan on `l`!
      have hScan : ∀ (xs : List Int), (¬∀ c ∈ xs, p ∣ c.natAbs) →
          ∃ idx : Nat, ¬p ∣ (intAscCoeff xs idx).natAbs ∧ ∀ m < idx, p ∣ (intAscCoeff xs m).natAbs := by
        intro xs
        induction xs with
        | nil => intro h; exfalso; exact h (fun _ hc => nomatch hc)
        | cons x xs ih =>
            intro hNot
            by_cases hx : p ∣ x.natAbs
            · have hTail : ¬∀ c ∈ xs, p ∣ c.natAbs := by
                intro hAll; apply hNot; intro c hc
                cases hc with | head => exact hx | tail _ hc' => exact hAll c hc'
              obtain ⟨idx, hIdx, hPrev⟩ := ih hTail
              refine ⟨idx + 1, hIdx, fun m hm => ?_⟩
              cases m with
              | zero => exact hx
              | succ m => exact hPrev m (Nat.lt_of_succ_lt_succ hm)
            · exact ⟨0, hx, fun m hm => False.elim (Nat.not_lt_zero m hm)⟩
      exact hScan l hNotAll
    obtain ⟨i, hiNot, hiPrev⟩ := hFindFirst u hu
    obtain ⟨j, hjNot, hjPrev⟩ := hFindFirst v hv
    -- Coefficient `i + j` of `mulIntAsc u v` is divisible by `p`!
    have hDvdIJ : p ∣ (intAscCoeff (mulIntAsc u v) (i + j)).natAbs := by
      by_cases hLt : i + j < (mulIntAsc u v).length
      · have hMem := intAscCoeff_mem hLt
        have hInMap : (intAscCoeff (mulIntAsc u v) (i + j)).natAbs ∈ (mulIntAsc u v).map Int.natAbs := by
          have hM : ∀ (xs : List Int) (x : Int), x ∈ xs → x.natAbs ∈ xs.map Int.natAbs := by
            intro xs x hx
            induction xs with
            | nil => nomatch hx
            | cons a as ih =>
                cases hx with
                | head => exact List.mem_cons_self
                | tail _ hx' => exact List.mem_cons_of_mem a.natAbs (ih hx')
          exact hM _ _ hMem
        have hG := natListGcd_dvd_mem _ _ hInMap
        obtain ⟨k1, hk1⟩ := hP
        obtain ⟨k2, hk2⟩ := hG
        exact ⟨k1 * k2, by
          change (intAscCoeff (mulIntAsc u v) (i + j)).natAbs = intPolyContent (mulIntAsc u v) * k2 at hk2
          rw [hk2, hk1, Nat.mul_assoc]⟩
      · rw [intAscCoeff_eq_zero_of_ge (Nat.le_of_not_lt hLt)]
        exact ⟨0, (Nat.mul_zero p).symm⟩
    rw [intAscCoeff_mul u v (i + j)] at hDvdIJ
    -- Split `sumIntFin` at `k = i`: all `k ≠ i` have `p ∣ term k`, so `p ∣ u[i] * v[j]`!
    have hTermDvd : ∀ t : Fin (i + j + 1), t.val ≠ i →
        p ∣ (intAscCoeff u t.val * intAscCoeff v (i + j - t.val)).natAbs := by
      intro t ht
      rw [int_natAbs_mul]
      by_cases hLt : t.val < i
      · obtain ⟨k, hk⟩ := hiPrev t.val hLt
        exact ⟨k * (intAscCoeff v (i + j - t.val)).natAbs, by rw [hk, Nat.mul_assoc]⟩
      · have hSub : i + j - t.val < j := by omega0
        obtain ⟨k, hk⟩ := hjPrev (i + j - t.val) hSub
        exact ⟨(intAscCoeff u t.val).natAbs * k, by rw [hk, ← Nat.mul_assoc, Nat.mul_comm _ p, Nat.mul_assoc]⟩
    have hAllRest : ∀ {m : Nat} (g : Fin m → Int), (∀ t, p ∣ (g t).natAbs) → p ∣ (sumIntFin g).natAbs := by
      intro m
      induction m with
      | zero => intro _ _; exact ⟨0, (Nat.mul_zero p).symm⟩
      | succ m' ihm =>
          intro g hg
          exact prime_dvd_int_add_of_dvd (hg 0) (ihm (fun t => g t.succ) (fun t => hg t.succ))
    have hSplitSum : ∀ {m : Nat} (f : Fin m → Int) (idx : Fin m),
        (∀ t : Fin m, t ≠ idx → p ∣ (f t).natAbs) →
        p ∣ (sumIntFin f).natAbs → p ∣ (f idx).natAbs := by
      intro m
      induction m with
      | zero => intro _ idx; exact Fin.elim0 idx
      | succ m ih =>
          intro f idx hOther hSum
          rcases idx with ⟨v, hv⟩
          cases v with
          | zero =>
              have hRest : p ∣ (sumIntFin fun t : Fin m => f t.succ).natAbs :=
                hAllRest (fun t => f t.succ) (fun t => hOther t.succ (fun h => Nat.noConfusion (congrArg Fin.val h)))
              have hSubEq : f ⟨0, hv⟩ =
                  (f 0 + sumIntFin fun t : Fin m => f t.succ) + -(sumIntFin fun t : Fin m => f t.succ) := by
                change f 0 = _
                rw [Arithmetic.add_assoc, Arithmetic.add_comm (sumIntFin _),
                  Arithmetic.neg_add_cancel, int_add_zero]
              rw [hSubEq]
              apply prime_dvd_int_add_of_dvd hSum
              rw [int_natAbs_neg]; exact hRest
          | succ v' =>
              have h0 : p ∣ (f 0).natAbs := hOther 0 (fun h => Nat.noConfusion (congrArg Fin.val h))
              have hTail : p ∣ (sumIntFin fun t : Fin m => f t.succ).natAbs := by
                have hSubEq : (sumIntFin fun t : Fin m => f t.succ) =
                    (f 0 + sumIntFin fun t : Fin m => f t.succ) + -(f 0) := by
                  rw [Arithmetic.add_comm (f 0), Arithmetic.add_assoc,
                    Arithmetic.add_comm (f 0), Arithmetic.neg_add_cancel, int_add_zero]
                rw [hSubEq]
                apply prime_dvd_int_add_of_dvd hSum
                rw [int_natAbs_neg]; exact h0
              exact ih (fun t => f t.succ) ⟨v', Nat.lt_of_succ_lt_succ hv⟩
                (fun t ht => hOther t.succ (fun h => ht (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))) hTail
    have hProdDvd := hSplitSum (fun t : Fin (i + j + 1) => intAscCoeff u t.val * intAscCoeff v (i + j - t.val))
      ⟨i, by omega0⟩ (fun t ht => hTermDvd t (fun h => ht (Fin.ext h))) hDvdIJ
    have hSubIJ : i + j - i = j := by omega0
    change p ∣ (intAscCoeff u i * intAscCoeff v (i + j - i)).natAbs at hProdDvd
    rw [hSubIJ, int_natAbs_mul] at hProdDvd
    exact hjNot (prime_dvd_right_of_dvd_mul_of_not_dvd hp hiNot hProdDvd)
  -- Content of `mulIntAsc u v` cannot be `0` (else prime `2` divides `0`) and cannot be `≥ 2`!
  cases hC : intPolyContent (mulIntAsc u v) with
  | zero =>
      exfalso
      have h2 : Purelib.NumberTheory.Prime 2 :=
        Purelib.NumberTheory.Prime.of_divisors (by decide) fun d hD => by
          obtain ⟨k, hk⟩ := hD
          have hLe := Divisibility.le_of_dvd (by decide) ⟨k, hk⟩
          have hPos : 0 < d := by cases d with | zero => omega0 | succ _ => exact Nat.zero_lt_succ _
          omega0
      exact hNoPrime 2 h2 (by rw [hC]; exact ⟨0, rfl⟩)
  | succ c' =>
      cases c' with
      | zero => rfl
      | succ c'' =>
          exfalso
          obtain ⟨p, hp, hDvd⟩ := exists_prime_dvd_of_two_le (c'' + 2) (by omega0)
          exact hNoPrime p hp (by rw [hC]; exact hDvd)

/-- Evaluation of `evalIntAsc l x` matches `DensePolynomial` evaluation of `l.reverse` at `x : Rational`. -/
private theorem eval_mulIntAsc_rat (u v : List Int) (x : Rational) :
    evalIntDescRat (mulIntAsc u v).reverse x = evalIntDescRat u.reverse x * evalIntDescRat v.reverse x := by
  have hRevEval : ∀ (l : List Int),
      evalIntDescRat l.reverse x =
        sumFin (fun i : Fin l.length => (intAscCoeff l i.val : Rational) * x ^ i.val) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        have hRevCons : (a :: as).reverse = as.reverse ++ [a] := list_reverse_cons a as
        have hEvalAppend : ∀ (cs : List Int) (c : Int),
            evalIntDescRat (cs ++ [c]) x = evalIntDescRat cs x * x + (c : Rational) := by
          intro cs c
          unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
          rw [list_map_append, list_foldl_append]; rfl
        rw [hRevCons, hEvalAppend, ih]
        change (sumFin (fun i : Fin as.length => (intAscCoeff as i.val : Rational) * x ^ i.val)) * x +
            (a : Rational) =
          sumFin (fun i : Fin (as.length + 1) => (intAscCoeff (a :: as) i.val : Rational) * x ^ i.val)
        rw [sumFin_succ]
        have hMulS : ∀ {m : Nat} (f : Fin m → Rational),
            sumFin f * x = sumFin fun i => f i * x := by
          intro m f
          induction m with
          | zero => exact zero_mul x
          | succ m ihm => rw [sumFin_succ, sumFin_succ, add_mul, ihm]
        rw [hMulS]
        have hTail : (sumFin fun i : Fin as.length => (intAscCoeff as i.val : Rational) * x ^ i.val * x) =
            sumFin fun i : Fin as.length => (intAscCoeff (a :: as) i.succ.val : Rational) * x ^ i.succ.val := by
          apply sumFin_congr; intro i
          change (intAscCoeff as i.val : Rational) * x ^ i.val * x =
            (intAscCoeff as i.val : Rational) * x ^ (i.val + 1)
          rw [pow_succ]; ring1
        rw [hTail]
        change _ + (a : Rational) = (a : Rational) * x ^ 0 + _
        rw [pow_zero, mul_one, add_comm]
  have hEvalAsc : ∀ (l : List Int),
      evalIntDescRat l.reverse x =
        sumFin (fun i : Fin l.length => (intAscCoeff l i.val : Rational) * x ^ i.val) := hRevEval
  -- Direct induction on `u`!
  induction u with
  | nil =>
      change evalIntDescRat [].reverse x = evalIntDescRat [].reverse x * _
      change (0 : Rational) = 0 * _; rw [zero_mul]
  | cons a as ih =>
      have hAddR : ∀ (p q : List Int),
          evalIntDescRat (mulIntAsc.addI p q).reverse x =
            evalIntDescRat p.reverse x + evalIntDescRat q.reverse x := by
        intro p
        induction p with
        | nil => intro q; change evalIntDescRat q.reverse x = 0 + evalIntDescRat q.reverse x; rw [zero_add]
        | cons c cs ihc =>
            intro q
            cases q with
            | nil =>
                change evalIntDescRat (c :: cs).reverse x = evalIntDescRat (c :: cs).reverse x + 0
                rw [add_zero]
            | cons d ds =>
                have hStep : ∀ (r : List Int) (z : Int),
                    evalIntDescRat (z :: r).reverse x = evalIntDescRat r.reverse x * x + (z : Rational) := by
                  intro r z
                  rw [list_reverse_cons]
                  unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
                  rw [list_map_append, list_foldl_append]; rfl
                change evalIntDescRat ((c + d) :: mulIntAsc.addI cs ds).reverse x =
                  evalIntDescRat (c :: cs).reverse x + evalIntDescRat (d :: ds).reverse x
                rw [hStep, hStep, hStep, ihc ds, intCast_add_direct]; ring1
      have hScaleR : ∀ (c : Int) (q : List Int),
          evalIntDescRat (q.map (c * ·)).reverse x = (c : Rational) * evalIntDescRat q.reverse x := by
        intro c q
        induction q with
        | nil => change (0 : Rational) = (c : Rational) * 0; rw [mul_zero]
        | cons d ds ihd =>
            have hStep : ∀ (r : List Int) (z : Int),
                evalIntDescRat (z :: r).reverse x = evalIntDescRat r.reverse x * x + (z : Rational) := by
              intro r z
              rw [list_reverse_cons]
              unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
              rw [list_map_append, list_foldl_append]; rfl
            change evalIntDescRat ((c * d) :: ds.map (c * ·)).reverse x =
              (c : Rational) * evalIntDescRat (d :: ds).reverse x
            rw [hStep, hStep, ihd, intCast_mul_direct]; ring1
      have hStep : ∀ (r : List Int) (z : Int),
          evalIntDescRat (z :: r).reverse x = evalIntDescRat r.reverse x * x + (z : Rational) := by
        intro r z
        rw [list_reverse_cons]
        unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
        rw [list_map_append, list_foldl_append]; rfl
      change evalIntDescRat (mulIntAsc.addI (v.map (a * ·)) (0 :: mulIntAsc as v)).reverse x =
        evalIntDescRat (a :: as).reverse x * evalIntDescRat v.reverse x
      rw [hAddR, hScaleR, hStep, hStep, ih]
      have h0 : ((0 : Int) : Rational) = 0 := rfl
      rw [h0]; ring1

private theorem intPolyContent_reverse (l : List Int) : intPolyContent l.reverse = intPolyContent l := by
  have hDvd : ∀ (a b : List Int), (∀ x ∈ a, x ∈ b) → intPolyContent b ∣ intPolyContent a := by
    intro a b hSub
    apply dvd_natListGcd_of_forall
    intro n hn
    have hMapElim : ∀ (xs : List Int), n ∈ xs.map Int.natAbs → ∃ c ∈ xs, c.natAbs = n := by
      intro xs
      induction xs with
      | nil => intro h; nomatch h
      | cons x xs ih =>
          intro h
          cases h with
          | head => exact ⟨x, List.mem_cons_self, rfl⟩
          | tail _ h' =>
              obtain ⟨c, hc, hcn⟩ := ih h'
              exact ⟨c, List.mem_cons_of_mem x hc, hcn⟩
    have hMapIntro : ∀ (xs : List Int) (c : Int), c ∈ xs → c.natAbs ∈ xs.map Int.natAbs := by
      intro xs c hc
      induction xs with
      | nil => nomatch hc
      | cons x xs ih =>
          cases hc with
          | head => exact List.mem_cons_self
          | tail _ hc' => exact List.mem_cons_of_mem x.natAbs (ih hc')
    obtain ⟨c, hc, hcn⟩ := hMapElim a hn
    rw [← hcn]
    exact natListGcd_dvd_mem _ _ (hMapIntro b c (hSub c hc))
  have hRevMem : ∀ (xs : List Int) (x : Int), x ∈ xs ↔ x ∈ xs.reverse := by
    intro xs x
    induction xs with
    | nil => exact ⟨fun h => h, fun h => h⟩
    | cons a as ih =>
        rw [list_reverse_cons]
        constructor
        · intro hx
          cases hx with
          | head =>
              have hEnd : ∀ (u : List Int) (z : Int), z ∈ u ++ [z] := fun u z => by
                induction u with | nil => exact List.mem_cons_self | cons _ _ ihu => exact List.mem_cons_of_mem _ ihu
              exact hEnd as.reverse x
          | tail _ hx' =>
              have hLeft : ∀ (u v : List Int), x ∈ u → x ∈ u ++ v := fun u v hu => by
                induction u with
                | nil => nomatch hu
                | cons _ _ ihu =>
                    cases hu with
                    | head => exact List.mem_cons_self
                    | tail _ hu' => exact List.mem_cons_of_mem _ (ihu hu')
              exact hLeft as.reverse [a] (ih.mp hx')
        · intro hx
          rcases list_mem_append_elim as.reverse [a] hx with h1 | h2
          · exact List.mem_cons_of_mem a (ih.mpr h1)
          · cases h2 with
            | head => exact List.mem_cons_self
            | tail _ h => nomatch h
  have h1 := hDvd l.reverse l (fun x hx => (hRevMem l x).mpr hx)
  have h2 := hDvd l l.reverse (fun x hx => (hRevMem l x).mp hx)
  cases hA : intPolyContent l.reverse with
  | zero =>
      rw [hA] at h2; obtain ⟨k, hk⟩ := h2; rw [Nat.zero_mul] at hk; exact hk.symm
  | succ a' =>
      have hLe1 := Divisibility.le_of_dvd (by rw [hA]; exact Nat.zero_lt_succ _) h1
      cases hB : intPolyContent l with
      | zero =>
          rw [hB] at h1; obtain ⟨k, hk⟩ := h1; rw [Nat.zero_mul] at hk; rw [hA] at hk; omega0
      | succ b' =>
          have hLe2 := Divisibility.le_of_dvd (by rw [hB]; exact Nat.zero_lt_succ _) h2
          rw [hA] at hLe1 hLe2
          rw [hB] at hLe1 hLe2
          omega0

/-- Finite Cartesian product of a list of lists. -/
@[expose] def cartesianProd {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | ls :: rest =>
      let tail := cartesianProd rest
      ls.flatMap fun x => tail.map (x :: ·)

private theorem list_mem_append_left {α : Type*} (xs ys : List α) {x : α} (hx : x ∈ xs) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => nomatch hx
  | cons a as ih =>
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ hx' => exact List.mem_cons_of_mem a (ih hx')

private theorem list_mem_append_right {α : Type*} (xs ys : List α) {x : α} (hy : x ∈ ys) :
    x ∈ xs ++ ys := by
  induction xs with
  | nil => exact hy
  | cons a as ih => exact List.mem_cons_of_mem a ih

private theorem list_mem_map_intro {α β : Type*} (f : α → β) (xs : List α) {x : α} (hx : x ∈ xs) :
    f x ∈ xs.map f := by
  induction xs with
  | nil => nomatch hx
  | cons b bs ih =>
      cases hx with
      | head => exact List.mem_cons_self
      | tail _ hx' => exact List.mem_cons_of_mem (f b) (ih hx')

private theorem list_mem_flatMap_intro {α β : Type*} (xs : List α) (f : α → List β)
    {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ f x) : y ∈ xs.flatMap f := by
  induction xs with
  | nil => nomatch hx
  | cons a as ih =>
      change y ∈ f a ++ as.flatMap f
      cases hx with
      | head => exact list_mem_append_left (f x) (as.flatMap f) hy
      | tail _ hx' => exact list_mem_append_right (f a) (as.flatMap f) (ih hx')

private theorem mem_cartesianProd_ofFn {α : Type*} :
    {m : Nat} → (f : Fin m → List α) → (v : Fin m → α) →
      (∀ i : Fin m, v i ∈ f i) → List.ofFn v ∈ cartesianProd (List.ofFn f)
  | 0, _, _, _ => List.mem_cons_self
  | _ + 1, f, v, hv => by
      rw [ofFn_succ, ofFn_succ]
      change v 0 :: List.ofFn (fun i => v i.succ) ∈
        (f 0).flatMap fun x => (cartesianProd (List.ofFn fun i => f i.succ)).map (x :: ·)
      exact list_mem_flatMap_intro _ _ (hv 0)
        (list_mem_map_intro _ _
          (mem_cartesianProd_ofFn (fun i => f i.succ) (fun i => v i.succ) (fun i => hv i.succ)))

/-- Lagrange basis polynomial `L_i(X) = ∏_{j ≠ i} (X - j) / (i - j)` for nodes `0, 1, ..., k`. -/
@[expose] def lagrangeBasisPoly (k : Nat) (i : Fin (k + 1)) : DensePolynomial Rational :=
  let rec loop : Nat → DensePolynomial Rational
    | 0 => DensePolynomial.constant 1
    | m + 1 =>
        let prev := loop m
        if m == i.val then prev
        else
          let denom : Rational := (i.val : Rational) - (m : Rational)
          let lin : DensePolynomial Rational := ⟨[denom⁻¹, -((m : Rational) * denom⁻¹)]⟩
          prev * lin
  loop (k + 1)

/-- Lagrange interpolation polynomial of degree `≤ k` taking integer values `ys[i]` at `x = i` (`0 ≤ i ≤ k`). -/
@[expose] def lagrangeInterpInt (k : Nat) (ys : List Int) : DensePolynomial Rational :=
  let rec loop : (m : Nat) → m ≤ k + 1 → DensePolynomial Rational
    | 0, _ => 0
    | m + 1, hm =>
        let prev := loop m (Nat.le_of_succ_le hm)
        let y : Rational := (ys.getD m 0 : Rational)
        prev + DensePolynomial.scale y (lagrangeBasisPoly k ⟨m, hm⟩)
  loop (k + 1) (Nat.le_refl (k + 1))

private theorem lagrangeBasisPoly_eval (k : Nat) (i j : Fin (k + 1)) :
    (lagrangeBasisPoly k i).eval (j.val : Rational) = if j = i then 1 else 0 := by
  have hLoop : ∀ (m : Nat),
      (lagrangeBasisPoly.loop k i m).eval (j.val : Rational) =
        if j.val < m ∧ j ≠ i then 0
        else if j = i then 1
        else (lagrangeBasisPoly.loop k i m).eval (j.val : Rational) := by
    intro m
    induction m with
    | zero =>
        by_cases hji : j = i
        · have hNot : ¬(j.val < 0 ∧ j ≠ i) := fun h => Nat.not_lt_zero _ h.1
          rw [ite_eq_right hNot, ite_eq_left hji]
          exact DensePolynomial.eval_constant 1 (j.val : Rational)
        · have hNot : ¬(j.val < 0 ∧ j ≠ i) := fun h => Nat.not_lt_zero _ h.1
          rw [ite_eq_right hNot, ite_eq_right hji]
    | succ m ih =>
        unfold lagrangeBasisPoly.loop
        by_cases hmi : (m == i.val) = true
        · rw [ite_eq_left hmi]
          have hmEq : m = i.val := of_decide_eq_true hmi
          by_cases hji : j = i
          · have hNot : ¬(j.val < m + 1 ∧ j ≠ i) := fun h => h.2 hji
            have hNotOld : ¬(j.val < m ∧ j ≠ i) := fun h => h.2 hji
            rw [ite_eq_right hNot, ite_eq_left hji]
            rw [ite_eq_right hNotOld, ite_eq_left hji] at ih
            exact ih
          · by_cases hjm : j.val < m
            · have hC : j.val < m + 1 ∧ j ≠ i := ⟨Nat.lt_succ_of_lt hjm, hji⟩
              have hCOld : j.val < m ∧ j ≠ i := ⟨hjm, hji⟩
              rw [ite_eq_left hC]
              rw [ite_eq_left hCOld] at ih; exact ih
            · have hNot : ¬(j.val < m + 1 ∧ j ≠ i) := fun h => by
                have hEq : j.val = m := Nat.le_antisymm (Nat.le_of_lt_succ h.1) (Nat.le_of_not_lt hjm)
                exact hji (Fin.ext (hEq.trans hmEq))
              rw [ite_eq_right hNot, ite_eq_right hji]
        · rw [ite_eq_right hmi]
          have hmNe : m ≠ i.val := fun h => hmi (decide_eq_true h)
          rw [DensePolynomial.eval_mul]
          have hLin : (⟨[((i.val : Rational) - (m : Rational))⁻¹,
              -((m : Rational) * ((i.val : Rational) - (m : Rational))⁻¹)]⟩ : DensePolynomial Rational).eval
              (j.val : Rational) =
              ((j.val : Rational) - (m : Rational)) * ((i.val : Rational) - (m : Rational))⁻¹ := by
            change ((0 * (j.val : Rational) + ((i.val : Rational) - (m : Rational))⁻¹) * (j.val : Rational) +
              -((m : Rational) * ((i.val : Rational) - (m : Rational))⁻¹)) = _
            ring1
          rw [hLin]
          by_cases hji : j = i
          · subst hji
            have hNot : ¬(j.val < m + 1 ∧ j ≠ j) := fun h => h.2 rfl
            have hNotOld : ¬(j.val < m ∧ j ≠ j) := fun h => h.2 rfl
            rw [ite_eq_right hNot, ite_eq_left rfl]
            rw [ite_eq_right hNotOld, ite_eq_left rfl] at ih
            have hDenNz : (j.val : Rational) - (m : Rational) ≠ 0 := by
              intro h0
              have hEq : (j.val : Rational) = (m : Rational) := by
                calc (j.val : Rational) = ((j.val : Rational) - (m : Rational)) + (m : Rational) := by ring1
                  _ = (m : Rational) := by rw [h0, zero_add]
              exact hmNe (charZero_nat_inj charZero_rational hEq).symm
            rw [ih, one_mul, ExplicitField.mul_inv_cancel _ hDenNz]
          · by_cases hjm : j.val < m
            · have hC : j.val < m + 1 ∧ j ≠ i := ⟨Nat.lt_succ_of_lt hjm, hji⟩
              have hCOld : j.val < m ∧ j ≠ i := ⟨hjm, hji⟩
              rw [ite_eq_left hC]
              rw [ite_eq_left hCOld] at ih
              rw [ih, zero_mul]
            · by_cases hjmEq : j.val = m
              · have hC : j.val < m + 1 ∧ j ≠ i := ⟨hjmEq ▸ Nat.lt_succ_self m, hji⟩
                rw [ite_eq_left hC, hjmEq]
                have h0 : ((m : Rational) - (m : Rational)) = 0 := by ring1
                rw [h0, zero_mul, mul_zero]
              · have hNot : ¬(j.val < m + 1 ∧ j ≠ i) := fun h =>
                  hjmEq (Nat.le_antisymm (Nat.le_of_lt_succ h.1) (Nat.le_of_not_lt hjm))
                rw [ite_eq_right hNot, ite_eq_right hji]
  have hFull := hLoop (k + 1)
  by_cases hji : j = i
  · have hNot : ¬(j.val < k + 1 ∧ j ≠ i) := fun h => h.2 hji
    rw [ite_eq_right hNot, ite_eq_left hji] at hFull
    rw [ite_eq_left hji]; exact hFull
  · have hC : j.val < k + 1 ∧ j ≠ i := ⟨j.isLt, hji⟩
    rw [ite_eq_left hC] at hFull
    rw [ite_eq_right hji]; exact hFull

private theorem lagrangeBasisPoly_degreeCount_le (k : Nat) (i : Fin (k + 1)) :
    (lagrangeBasisPoly k i).degreeCount ≤ k + 1 := by
  have hLoop : ∀ (m : Nat),
      (lagrangeBasisPoly.loop k i m).degreeCount ≤ (if i.val < m then m else m + 1) := by
    intro m
    induction m with
    | zero =>
        rw [ite_eq_right (Nat.not_lt_zero _)]
        exact DensePolynomial.degreeCount_constant_le_one 1
    | succ m ih =>
        unfold lagrangeBasisPoly.loop
        by_cases hmi : (m == i.val) = true
        · rw [ite_eq_left hmi]
          have hmEq : m = i.val := of_decide_eq_true hmi
          rw [ite_eq_right (by omega0)] at ih
          rw [ite_eq_left (by omega0)]
          exact ih
        · rw [ite_eq_right hmi]
          have hmNe : m ≠ i.val := fun h => hmi (decide_eq_true h)
          let lin : DensePolynomial Rational :=
            ⟨[((i.val : Rational) - (m : Rational))⁻¹,
              -((m : Rational) * ((i.val : Rational) - (m : Rational))⁻¹)]⟩
          have hLinLe : lin.degreeCount ≤ 2 := DensePolynomial.degreeCount_le_coeffs_length lin
          have hMulLe : (lagrangeBasisPoly.loop k i m * lin).degreeCount ≤
              (lagrangeBasisPoly.loop k i m).degreeCount + 1 := by
            by_cases hZ1 : (lagrangeBasisPoly.loop k i m).isZero = true
            · rw [DensePolynomial.mul_eq_zero_of_isZero_left hZ1]
              change 0 ≤ _; exact Nat.zero_le _
            · by_cases hZ2 : lin.isZero = true
              · rw [DensePolynomial.mul_eq_zero_of_isZero_right hZ2]
                change 0 ≤ _; exact Nat.zero_le _
              · have hF1 : (lagrangeBasisPoly.loop k i m).isZero = false := by
                  cases h : (lagrangeBasisPoly.loop k i m).isZero with | false => rfl | true => exact False.elim (hZ1 h)
                have hF2 : lin.isZero = false := by
                  cases h : lin.isZero with | false => rfl | true => exact False.elim (hZ2 h)
                have hP := DensePolynomial.isZero_mul_eq_false hF1 hF2
                have hC1 := DensePolynomial.natDegree_add_one_eq_degreeCount hF1
                have hC2 := DensePolynomial.natDegree_add_one_eq_degreeCount hF2
                have hCP := DensePolynomial.natDegree_add_one_eq_degreeCount hP
                have hDeg := DensePolynomial.natDegree_mul hF1 hF2
                omega0
          by_cases hLt : i.val < m
          · rw [ite_eq_left hLt] at ih
            rw [ite_eq_left (Nat.lt_succ_of_lt hLt)]
            exact Nat.le_trans hMulLe (Nat.add_le_add_right ih 1)
          · rw [ite_eq_right hLt] at ih
            have hNot : ¬(i.val < m + 1) := by omega0
            rw [ite_eq_right hNot]
            exact Nat.le_trans hMulLe (Nat.add_le_add_right ih 1)
  have h := hLoop (k + 1)
  rw [ite_eq_left i.isLt] at h
  exact h

private theorem lagrangeInterpInt_eval (k : Nat) (ys : List Int) (j : Fin (k + 1)) :
    (lagrangeInterpInt k ys).eval (j.val : Rational) = (ys.getD j.val 0 : Rational) := by
  have hLoop : ∀ (m : Nat) (hm : m ≤ k + 1),
      (lagrangeInterpInt.loop k ys m hm).eval (j.val : Rational) =
        if j.val < m then (ys.getD j.val 0 : Rational) else 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        rw [ite_eq_right (Nat.not_lt_zero _)]; rfl
    | succ m ih =>
        intro hm
        unfold lagrangeInterpInt.loop
        rw [DensePolynomial.eval_add, DensePolynomial.eval_scale, lagrangeBasisPoly_eval,
          ih (Nat.le_of_succ_le hm)]
        by_cases hjm : j.val < m
        · have hNe : j ≠ ⟨m, hm⟩ := fun h => by
            have hv := congrArg Fin.val h; change j.val = m at hv; omega0
          rw [ite_eq_left hjm, ite_eq_left (Nat.lt_succ_of_lt hjm), ite_eq_right hNe, mul_zero, add_zero]
        · by_cases hjEq : j.val = m
          · have hEq : j = ⟨m, hm⟩ := Fin.ext hjEq
            have hLtM : j.val < m + 1 := by clear hEq; omega0
            rw [ite_eq_right hjm, ite_eq_left hEq, ite_eq_left hLtM, hjEq, mul_one, zero_add]
          · have hNe : j ≠ ⟨m, hm⟩ := fun h => hjEq (congrArg Fin.val h)
            have hNotLtM : ¬j.val < m + 1 := by clear hNe; omega0
            rw [ite_eq_right hjm, ite_eq_right hNe, ite_eq_right hNotLtM, mul_zero, add_zero]
  have h := hLoop (k + 1) (Nat.le_refl (k + 1))
  rw [ite_eq_left j.isLt] at h
  exact h

private theorem lagrangeInterpInt_normalize (k : Nat) (ys : List Int) :
    (lagrangeInterpInt k ys).normalize = lagrangeInterpInt k ys := by
  have hLoop : ∀ (m : Nat) (hm : m ≤ k + 1),
      (lagrangeInterpInt.loop k ys m hm).normalize = lagrangeInterpInt.loop k ys m hm := by
    intro m
    induction m with
    | zero => intro _; exact DensePolynomial.normalize_zero
    | succ m _ => intro _; exact DensePolynomial.normalize_add _ _
  exact hLoop (k + 1) (Nat.le_refl (k + 1))

private theorem lagrangeInterpInt_degreeCount_le (k : Nat) (ys : List Int) :
    (lagrangeInterpInt k ys).degreeCount ≤ k + 1 := by
  have hLoopNorm : ∀ (m : Nat) (hm : m ≤ k + 1),
      (lagrangeInterpInt.loop k ys m hm).normalize = lagrangeInterpInt.loop k ys m hm := by
    intro m
    induction m with
    | zero => intro _; exact DensePolynomial.normalize_zero
    | succ m _ => intro _; exact DensePolynomial.normalize_add _ _
  have hLoop : ∀ (m : Nat) (hm : m ≤ k + 1),
      (lagrangeInterpInt.loop k ys m hm).degreeCount ≤ k + 1 := by
    intro m
    induction m with
    | zero => intro _; change 0 ≤ k + 1; exact Nat.zero_le _
    | succ m ih =>
        intro hm
        unfold lagrangeInterpInt.loop
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 : (DensePolynomial.scale (ys.getD m 0 : Rational) (lagrangeBasisPoly k ⟨m, hm⟩)).degreeCount ≤
            k + 1 :=
          Nat.le_trans (poly_degreeCount_scale_le _ _) (lagrangeBasisPoly_degreeCount_le k ⟨m, hm⟩)
        have hAdd := DensePolynomial.degreeCount_add_le_of_normalized
          (hLoopNorm m (Nat.le_of_succ_le hm))
          (DensePolynomial.normalize_scale (ys.getD m 0 : Rational) (lagrangeBasisPoly k ⟨m, hm⟩))
        have hMax : max (lagrangeInterpInt.loop k ys m (Nat.le_of_succ_le hm)).degreeCount
            (DensePolynomial.scale (ys.getD m 0 : Rational) (lagrangeBasisPoly k ⟨m, hm⟩)).degreeCount ≤ k + 1 := by
          change (if _ ≤ _ then _ else _) ≤ k + 1
          by_cases h : (lagrangeInterpInt.loop k ys m (Nat.le_of_succ_le hm)).degreeCount ≤
              (DensePolynomial.scale (ys.getD m 0 : Rational) (lagrangeBasisPoly k ⟨m, hm⟩)).degreeCount
          · rw [ite_eq_left h]; exact h2
          · rw [ite_eq_right h]; exact h1
        exact Nat.le_trans hAdd hMax
  exact hLoop (k + 1) (Nat.le_refl (k + 1))

private theorem list_getD_ofFn {α : Type*} (d : α) :
    {m : Nat} → (v : Fin m → α) → (j : Fin m) → (List.ofFn v).getD j.val d = v j
  | 0, _, j => Fin.elim0 j
  | _ + 1, v, ⟨0, _⟩ => by rw [ofFn_succ]; rfl
  | _ + 1, v, ⟨j + 1, hj⟩ => by
      rw [ofFn_succ]
      exact list_getD_ofFn d (fun i => v i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

private theorem poly_isZero_of_eval_nat_range (p : DensePolynomial Rational) (m offset : Nat)
    (hDeg : p.degreeCount ≤ m)
    (hZero : ∀ i : Fin m, p.eval ((i.val + offset : Nat) : Rational) = 0) :
    p.isZero = true := by
  by_cases hZ : p.isZero = true
  · exact hZ
  · exfalso
    have hF : p.isZero = false := by
      cases h : p.isZero with | false => rfl | true => exact False.elim (hZ h)
    let pts : List Rational := List.ofFn fun i : Fin m => ((i.val + offset : Nat) : Rational)
    have hNodup : pts.Nodup := by
      have hGen : ∀ (k off : Nat), (List.ofFn fun i : Fin k => ((i.val + off : Nat) : Rational)).Nodup := by
        intro k
        induction k with
        | zero => intro _; exact List.Pairwise.nil
        | succ k ih =>
            intro off
            rw [ofFn_succ]
            apply List.Pairwise.cons
            · intro a ha hEq
              obtain ⟨j, rfl⟩ := mem_ofFn.mp ha
              have hN := charZero_nat_inj charZero_rational hEq
              change 0 + off = j.val + 1 + off at hN
              omega0
            · have hShift : (List.ofFn fun i : Fin k => ((i.succ.val + off : Nat) : Rational)) =
                  List.ofFn fun i : Fin k => ((i.val + (off + 1) : Nat) : Rational) := by
                have hCon : ∀ {n : Nat} (f g : Fin n → Rational), (∀ i, f i = g i) →
                    List.ofFn f = List.ofFn g := by
                  intro n f g hfg
                  induction n with
                  | zero => rfl
                  | succ n ihn =>
                      rw [ofFn_succ, ofFn_succ, hfg 0, ihn _ _ fun i => hfg i.succ]
                apply hCon; intro i
                have hA : i.succ.val + off = i.val + (off + 1) := by
                  change i.val + 1 + off = i.val + (off + 1); omega0
                rw [hA]
              rw [hShift]
              exact ih (off + 1)
      exact hGen m offset
    have hAllZero : ∀ r ∈ pts, p.eval r = 0 := by
      intro r hr
      obtain ⟨i, rfl⟩ := mem_ofFn.mp hr
      exact hZero i
    have hLt := nodup_zeros_length_lt_degreeCount p hF pts hNodup hAllZero
    have hLen : pts.length = m := length_ofFn
    omega0

private theorem poly_eval_eq_of_eval_nat_succ (p q : DensePolynomial Rational)
    (hEq : ∀ k : Nat, p.eval ((k + 1 : Nat) : Rational) = q.eval ((k + 1 : Nat) : Rational)) :
    ∀ x : Rational, p.eval x = q.eval x := by
  let diff := p - q
  have hZ : diff.isZero = true :=
    poly_isZero_of_eval_nat_range diff diff.degreeCount 1 (Nat.le_refl _) fun i => by
      change (p - q).eval ((i.val + 1 : Nat) : Rational) = 0
      rw [DensePolynomial.eval_sub, hEq i.val]; ring1
  intro x
  have hD0 : diff.eval x = 0 := DensePolynomial.eval_eq_zero_of_isZero hZ x
  change (p - q).eval x = 0 at hD0
  rw [DensePolynomial.eval_sub] at hD0
  calc p.eval x = (p.eval x - q.eval x) + q.eval x := by ring1
    _ = q.eval x := by rw [hD0, zero_add]

private theorem intAscCoeff_eq_of_eval_eq :
    (l1 l2 : List Int) →
      (∀ x : Rational, evalIntDescRat l1.reverse x = evalIntDescRat l2.reverse x) →
      ∀ j : Nat, intAscCoeff l1 j = intAscCoeff l2 j := by
  have hStep : ∀ (r : List Int) (z : Int) (x : Rational),
      evalIntDescRat (z :: r).reverse x = evalIntDescRat r.reverse x * x + (z : Rational) := by
    intro r z x
    rw [list_reverse_cons]
    unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
    rw [list_map_append, list_foldl_append]; rfl
  have hNil : ∀ (l : List Int), (∀ x : Rational, evalIntDescRat l.reverse x = 0) →
      ∀ j : Nat, intAscCoeff l j = 0 := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons b bs ih =>
        intro hZero j
        have h0 := hZero 0
        rw [hStep bs b 0, mul_zero, zero_add] at h0
        have hb0 : b = 0 := intCast_injective_direct h0
        have hBsSucc : ∀ k : Nat,
            evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational) =
              (0 : DensePolynomial Rational).eval ((k + 1 : Nat) : Rational) := by
          intro k
          have hk := hZero ((k + 1 : Nat) : Rational)
          rw [hStep bs b _, hb0] at hk
          have h0c : ((0 : Int) : Rational) = 0 := rfl
          rw [h0c, add_zero] at hk
          have hNe : ((k + 1 : Nat) : Rational) ≠ 0 := charZero_rational (k + 1) (Nat.zero_lt_succ k)
          change evalIntDescRat bs.reverse _ = 0
          calc evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational)
              = (evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational) * ((k + 1 : Nat) : Rational)) *
                  (((k + 1 : Nat) : Rational))⁻¹ := by
                rw [mul_assoc, ExplicitField.mul_inv_cancel _ hNe, mul_one]
            _ = 0 := by rw [hk, zero_mul]
        have hBsAll := poly_eval_eq_of_eval_nat_succ ⟨bs.reverse.map fun z : Int => (z : Rational)⟩ 0 hBsSucc
        cases j with
        | zero => exact hb0
        | succ j' => exact ih hBsAll j'
  intro l1
  induction l1 with
  | nil =>
      intro l2 hEq j
      exact (hNil l2 (fun x => (hEq x).symm) j).symm
  | cons a as ih =>
      intro l2 hEq j
      cases l2 with
      | nil => exact hNil (a :: as) hEq j
      | cons b bs =>
          have h0 := hEq 0
          rw [hStep as a 0, hStep bs b 0, mul_zero, mul_zero, zero_add, zero_add] at h0
          have hab : a = b := intCast_injective_direct h0
          have hTailSucc : ∀ k : Nat,
              evalIntDescRat as.reverse ((k + 1 : Nat) : Rational) =
                evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational) := by
            intro k
            have hk := hEq ((k + 1 : Nat) : Rational)
            rw [hStep as a _, hStep bs b _, hab] at hk
            have hSub : (evalIntDescRat as.reverse ((k + 1 : Nat) : Rational) -
                evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational)) * ((k + 1 : Nat) : Rational) = 0 := by
              calc (evalIntDescRat as.reverse ((k + 1 : Nat) : Rational) -
                    evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational)) * ((k + 1 : Nat) : Rational)
                  = (evalIntDescRat as.reverse ((k + 1 : Nat) : Rational) *
                      ((k + 1 : Nat) : Rational) + (b : Rational)) -
                    (evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational) *
                      ((k + 1 : Nat) : Rational) + (b : Rational)) := by ring1
                _ = 0 := by rw [hk]; ring1
            have hNe : ((k + 1 : Nat) : Rational) ≠ 0 := charZero_rational (k + 1) (Nat.zero_lt_succ k)
            have hDiff0 : evalIntDescRat as.reverse ((k + 1 : Nat) : Rational) -
                evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational) = 0 := by
              calc _ = ((evalIntDescRat as.reverse ((k + 1 : Nat) : Rational) -
                    evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational)) * ((k + 1 : Nat) : Rational)) *
                    (((k + 1 : Nat) : Rational))⁻¹ := by
                    rw [mul_assoc, ExplicitField.mul_inv_cancel _ hNe, mul_one]
                _ = 0 := by rw [hSub, zero_mul]
            calc evalIntDescRat as.reverse ((k + 1 : Nat) : Rational)
                = (evalIntDescRat as.reverse ((k + 1 : Nat) : Rational) -
                    evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational)) +
                  evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational) := by ring1
              _ = evalIntDescRat bs.reverse ((k + 1 : Nat) : Rational) := by rw [hDiff0, zero_add]
          have hTailAll := poly_eval_eq_of_eval_nat_succ
            ⟨as.reverse.map fun z : Int => (z : Rational)⟩
            ⟨bs.reverse.map fun z : Int => (z : Rational)⟩ hTailSucc
          cases j with
          | zero => exact hab
          | succ j' => exact ih bs hTailAll j'

private theorem clearDenoms_spec (f : DensePolynomial Rational) (hfNz : f.isZero = false) :
    let res := clearDenoms f
    0 < res.1 ∧
    res.2.length = f.degreeCount ∧
    (∃ c ∈ res.2, c ≠ 0) ∧
    ∀ x : Rational, evalIntDescRat res.2 x = (res.1 : Rational) * f.eval x := by
  dsimp only [clearDenoms]
  let cs := f.normalize.coeffs
  have hFoldPos : ∀ (l : List Rational) (acc : Nat), 0 < acc → 0 < l.foldl (fun a q => a * q.den) acc := by
    intro l
    induction l with
    | nil => intro _ h; exact h
    | cons q qs ih =>
        intro acc hAcc
        exact ih (acc * q.den) (Nat.mul_pos hAcc q.den_pos)
  have hDPos : 0 < cs.foldl (fun acc q => acc * q.den) 1 := hFoldPos cs 1 (by decide)
  have hFoldDvdAcc : ∀ (l : List Rational) (acc : Nat), acc ∣ l.foldl (fun a q => a * q.den) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨1, (Nat.mul_one acc).symm⟩
    | cons q qs ih =>
        intro acc
        obtain ⟨k, hk⟩ := ih (acc * q.den)
        exact ⟨q.den * k, by
          change qs.foldl (fun a q => a * q.den) (acc * q.den) = acc * (q.den * k)
          rw [hk, Nat.mul_assoc]⟩
  have hFoldDvd : ∀ (l : List Rational) (acc : Nat) (q : Rational), q ∈ l →
      q.den ∣ l.foldl (fun a r => a * r.den) acc := by
    intro l
    induction l with
    | nil => intro _ _ h; nomatch h
    | cons r rs ih =>
        intro acc q hq
        cases hq with
        | head =>
            obtain ⟨k, hk⟩ := hFoldDvdAcc rs (acc * r.den)
            exact ⟨acc * k, by
              change rs.foldl (fun a r => a * r.den) (acc * r.den) = r.den * (acc * k)
              rw [hk, ← Nat.mul_assoc, Nat.mul_comm acc r.den, Nat.mul_assoc]⟩
        | tail _ hq' => exact ih (acc * r.den) q hq'
  let D := cs.foldl (fun acc q => acc * q.den) 1
  have hCoeffEq : ∀ q ∈ cs, ((q.num * Int.ofNat (D / q.den) : Int) : Rational) = (D : Rational) * q := by
    intro q hq
    have hDvd : q.den ∣ D := hFoldDvd cs 1 q hq
    have hNatMul : (D / q.den) * q.den = D := Division.div_mul_cancel hDvd
    have hRep : q * (q.den : Rational) = (q.num : Rational) := representative_mul_den q
    have hDenNz : (q.den : Rational) ≠ 0 := charZero_rational q.den q.den_pos
    rw [intCast_mul_direct]
    have hCast : (Int.ofNat (D / q.den) : Rational) = ((D / q.den : Nat) : Rational) := by
      rw [intCast_eq_fromInt, natCast_eq_fromInt]; rfl
    rw [hCast]
    have hProd : ((q.num : Rational) * ((D / q.den : Nat) : Rational)) * (q.den : Rational) =
        ((D : Rational) * q) * (q.den : Rational) := by
      calc ((q.num : Rational) * ((D / q.den : Nat) : Rational)) * (q.den : Rational)
          = (q.num : Rational) * (((D / q.den : Nat) : Rational) * (q.den : Rational)) := mul_assoc _ _ _
        _ = (q.num : Rational) * (D : Rational) := by
            rw [← Purelib.Algebra.NatCast.mul, hNatMul]
        _ = (D : Rational) * (q * (q.den : Rational)) := by rw [hRep]; ring1
        _ = ((D : Rational) * q) * (q.den : Rational) := by ring1
    calc (q.num : Rational) * ((D / q.den : Nat) : Rational)
        = (((q.num : Rational) * ((D / q.den : Nat) : Rational)) * (q.den : Rational)) * (q.den : Rational)⁻¹ := by
          rw [mul_assoc, ExplicitField.mul_inv_cancel _ hDenNz, mul_one]
      _ = (((D : Rational) * q) * (q.den : Rational)) * (q.den : Rational)⁻¹ := by rw [hProd]
      _ = (D : Rational) * q := by rw [mul_assoc, ExplicitField.mul_inv_cancel _ hDenNz, mul_one]
  refine ⟨hDPos, length_map _ _, ?_, ?_⟩
  · -- Nonzero head of `f.normalize.coeffs` yields a nonzero integer coefficient!
    have hCsNonempty : cs ≠ [] := by
      intro hEmpty
      have hZ : f.isZero = true := by
        unfold DensePolynomial.isZero
        exact congrArg List.isEmpty hEmpty
      rw [hfNz] at hZ; exact Bool.noConfusion hZ
    cases hCs : cs with
    | nil => exact False.elim (hCsNonempty hCs)
    | cons q qs =>
        have hqMem : q ∈ cs := by rw [hCs]; exact List.mem_cons_self
        have hqNe : q ≠ 0 := by
          intro hq0
          have hNorm := congrArg DensePolynomial.coeffs (DensePolynomial.normalize_normalize f)
          change (cs.dropWhile fun x => decide (x = 0)) = cs at hNorm
          rw [hCs, hq0] at hNorm
          unfold List.dropWhile at hNorm
          rw [decide_eq_true rfl] at hNorm
          have hLen := congrArg List.length hNorm
          have hDropLe : ∀ (l : List Rational), (l.dropWhile fun x => decide (x = 0)).length ≤ l.length := by
            intro l
            induction l with
            | nil => exact Nat.le_refl 0
            | cons b bs ih =>
                unfold List.dropWhile
                by_cases hb : decide (b = 0) = true
                · rw [hb]; exact Nat.le_trans ih (Nat.le_succ _)
                · have hbF : decide (b = 0) = false := by
                    cases h : decide (b = 0) with | false => rfl | true => exact False.elim (hb h)
                  rw [hbF]
          have hLe := hDropLe qs
          change (qs.dropWhile fun x => decide (x = 0)).length = qs.length + 1 at hLen
          omega0
        refine ⟨q.num * Int.ofNat (D / q.den),
          list_mem_map_intro (fun r : Rational => r.num * Int.ofNat (D / r.den)) cs hqMem, ?_⟩
        intro hZ
        have hEq := hCoeffEq q hqMem
        rw [hZ] at hEq
        have h0c : ((0 : Int) : Rational) = 0 := rfl
        rw [h0c] at hEq
        have hDNz : (D : Rational) ≠ 0 := charZero_rational D hDPos
        exact hqNe (by
          calc q = (D : Rational)⁻¹ * ((D : Rational) * q) := by
                rw [← mul_assoc, mul_comm (D : Rational)⁻¹, ExplicitField.mul_inv_cancel _ hDNz, one_mul]
            _ = (D : Rational)⁻¹ * 0 := by rw [← hEq]
            _ = 0 := mul_zero _)
  · intro x
    have hEvalMap : ∀ (l : List Rational), (∀ q ∈ l, q ∈ cs) →
        ∀ (acc : Rational),
          (l.map fun q => ((q.num * Int.ofNat (D / q.den) : Int) : Rational)).foldl (fun a c => a * x + c)
              ((D : Rational) * acc) =
            (D : Rational) * l.foldl (fun a c => a * x + c) acc := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons q qs ih =>
          intro hSub acc
          change (qs.map fun r => ((r.num * Int.ofNat (D / r.den) : Int) : Rational)).foldl
              (fun a c => a * x + c)
              ((D : Rational) * acc * x + ((q.num * Int.ofNat (D / q.den) : Int) : Rational)) =
            (D : Rational) * qs.foldl (fun a c => a * x + c) (acc * x + q)
          rw [hCoeffEq q (hSub q List.mem_cons_self)]
          have hAcc : (D : Rational) * acc * x + (D : Rational) * q = (D : Rational) * (acc * x + q) := by ring1
          rw [hAcc]
          exact ih (fun r hr => hSub r (List.mem_cons_of_mem q hr)) (acc * x + q)
    unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
    have hMapComp : ((cs.map fun q => q.num * Int.ofNat (D / q.den)).map fun z : Int => (z : Rational)) =
        cs.map fun q => ((q.num * Int.ofNat (D / q.den) : Int) : Rational) := by
      induction cs with
      | nil => rfl
      | cons _ _ ih => exact congrArg (_ :: ·) ih
    rw [hMapComp]
    have h0 : (0 : Rational) = (D : Rational) * 0 := (mul_zero _).symm
    have hRes := hEvalMap cs (fun _ h => h) 0
    rw [mul_zero] at hRes
    rw [hRes]
    have hNormEv : f.normalize.eval x = f.eval x := DensePolynomial.eval_normalize f x
    exact congrArg ((D : Rational) * ·) hNormEv

private theorem toPrimitiveIntPoly_spec (f : DensePolynomial Rational) (hfNz : f.isZero = false) :
    let res := toPrimitiveIntPoly f
    0 < res.1 ∧ 0 < res.2.1 ∧
    res.2.2.length = f.degreeCount ∧
    intPolyContent res.2.2 = 1 ∧
    ∀ x : Rational, (res.2.1 : Rational) * evalIntDescRat res.2.2 x = (res.1 : Rational) * f.eval x := by
  dsimp only [toPrimitiveIntPoly]
  have ⟨hDPos, hLen, ⟨c0, hc0Mem, hc0Ne⟩, hEvalClear⟩ := clearDenoms_spec f hfNz
  let fZ := (clearDenoms f).2
  let D := (clearDenoms f).1
  let c := intPolyContent fZ
  have hcPos : 0 < c := by
    apply natListGcd_pos_of_pos_mem
    refine ⟨c0.natAbs, list_mem_map_intro Int.natAbs fZ hc0Mem, ?_⟩
    cases hA : c0.natAbs with
    | zero => exact False.elim (hc0Ne (int_natAbs_eq_zero hA))
    | succ _ => exact Nat.zero_lt_succ _
  have hDvdAll : ∀ z ∈ fZ, c ∣ z.natAbs := fun z hz =>
    natListGcd_dvd_mem _ _ (list_mem_map_intro Int.natAbs fZ hz)
  have hPrim : intPolyContent (fZ.map fun z => intDivNat z c) = 1 := by
    have hScale : ((fZ.map fun z => intDivNat z c).map Int.natAbs).map (c * ·) = fZ.map Int.natAbs := by
      have hGen : ∀ (l : List Int), (∀ z ∈ l, c ∣ z.natAbs) →
          ((l.map fun z => intDivNat z c).map Int.natAbs).map (c * ·) = l.map Int.natAbs := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons z zs ih =>
            intro hAll
            change (c * (intDivNat z c).natAbs) :: (((zs.map fun w => intDivNat w c).map Int.natAbs).map (c * ·)) =
              z.natAbs :: zs.map Int.natAbs
            have h1 : c * (intDivNat z c).natAbs = z.natAbs := by
              rw [Nat.mul_comm]; exact intDivNat_natAbs (hAll z List.mem_cons_self)
            rw [h1, ih (fun w hw => hAll w (List.mem_cons_of_mem z hw))]
      exact hGen fZ hDvdAll
    have hGcdEq : c * intPolyContent (fZ.map fun z => intDivNat z c) = c * 1 := by
      rw [Nat.mul_one]
      calc c * natListGcd ((fZ.map fun z => intDivNat z c).map Int.natAbs)
          = natListGcd (((fZ.map fun z => intDivNat z c).map Int.natAbs).map (c * ·)) :=
            (natListGcd_map_mul c _).symm
        _ = natListGcd (fZ.map Int.natAbs) := by rw [hScale]
        _ = c := rfl
    exact Nat.eq_of_mul_eq_mul_left hcPos hGcdEq
  refine ⟨hDPos, hcPos, by rw [length_map, hLen], hPrim, fun x => ?_⟩
  have hEvalDiv : ∀ (l : List Int), (∀ z ∈ l, c ∣ z.natAbs) →
      ∀ (acc : Rational),
        (c : Rational) * (l.map fun z => (intDivNat z c : Rational)).foldl (fun a b => a * x + b) acc =
          (l.map fun z : Int => (z : Rational)).foldl (fun a b => a * x + b) ((c : Rational) * acc) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons z zs ih =>
        intro hAll acc
        have hzDvd := hAll z List.mem_cons_self
        have hzCast : (c : Rational) * (intDivNat z c : Rational) = (z : Rational) := by
          have hcInt : (c : Rational) = ((c : Int) : Rational) := by
            rw [natCast_eq_fromInt, intCast_eq_fromInt]
          rw [hcInt, ← intCast_mul_direct, intDivNat_mul_cancel hzDvd]
        change (c : Rational) * (zs.map fun w => (intDivNat w c : Rational)).foldl (fun a b => a * x + b)
            (acc * x + (intDivNat z c : Rational)) =
          (zs.map fun w : Int => (w : Rational)).foldl (fun a b => a * x + b)
            ((c : Rational) * acc * x + (z : Rational))
        rw [ih (fun w hw => hAll w (List.mem_cons_of_mem z hw))]
        have hAcc : (c : Rational) * (acc * x + (intDivNat z c : Rational)) =
            (c : Rational) * acc * x + (z : Rational) := by
          rw [← hzCast]; ring1
        rw [hAcc]
  have hMapC : ((fZ.map fun z => intDivNat z c).map fun z : Int => (z : Rational)) =
      fZ.map fun z => (intDivNat z c : Rational) := by
    induction fZ with | nil => rfl | cons _ _ ih => exact congrArg (_ :: ·) ih
  unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
  rw [hMapC]
  have hStep := hEvalDiv fZ hDvdAll 0
  rw [mul_zero] at hStep
  rw [hStep]
  exact hEvalClear x

/-- If `f = u * v` in `ℚ[X]`, then the primitive integer polynomial `uP` divides `fP` at every integer point. -/
private theorem int_eval_dvd_of_rat_factor (f u v : DensePolynomial Rational)
    (hfNz : f.isZero = false) (huNz : u.isZero = false) (hvNz : v.isZero = false)
    (hMul : ∀ x : Rational, f.eval x = u.eval x * v.eval x) :
    ∀ x : Int,
      (evalIntDesc (toPrimitiveIntPoly u).2.2 x).natAbs ∣
        (evalIntDesc (toPrimitiveIntPoly f).2.2 x).natAbs := by
  have ⟨hDfPos, hcfPos, _, hPrimF, hEvF⟩ := toPrimitiveIntPoly_spec f hfNz
  have ⟨hDuPos, hcuPos, _, hPrimU, hEvU⟩ := toPrimitiveIntPoly_spec u huNz
  have ⟨hDvPos, hcvPos, _, hPrimV, hEvV⟩ := toPrimitiveIntPoly_spec v hvNz
  let Df := (toPrimitiveIntPoly f).1
  let cf := (toPrimitiveIntPoly f).2.1
  let fP := (toPrimitiveIntPoly f).2.2
  let Du := (toPrimitiveIntPoly u).1
  let cu := (toPrimitiveIntPoly u).2.1
  let uP := (toPrimitiveIntPoly u).2.2
  let Dv := (toPrimitiveIntPoly v).1
  let cv := (toPrimitiveIntPoly v).2.1
  let vP := (toPrimitiveIntPoly v).2.2
  let wAsc := mulIntAsc uP.reverse vP.reverse
  let wP := wAsc.reverse
  have hPrimW : intPolyContent wAsc = 1 :=
    gauss_lemma_asc (by rw [intPolyContent_reverse]; exact hPrimU)
      (by rw [intPolyContent_reverse]; exact hPrimV)
  have hEvW : ∀ x : Rational, evalIntDescRat wP x = evalIntDescRat uP x * evalIntDescRat vP x := by
    intro x
    have h := eval_mulIntAsc_rat uP.reverse vP.reverse x
    rw [list_reverse_reverse, list_reverse_reverse] at h
    exact h
  let A : Nat := Du * Dv * cf
  let B : Nat := Df * cu * cv
  have hAPos : 0 < A := Nat.mul_pos (Nat.mul_pos hDuPos hDvPos) hcfPos
  have hBPos : 0 < B := Nat.mul_pos (Nat.mul_pos hDfPos hcuPos) hcvPos
  have hScaledEq : ∀ x : Rational,
      evalIntDescRat (fP.reverse.map ((A : Int) * ·)).reverse x =
        evalIntDescRat (wAsc.map ((B : Int) * ·)).reverse x := by
    have hScaleRat : ∀ (m : Nat) (l : List Int) (x : Rational),
        evalIntDescRat (l.map ((m : Int) * ·)).reverse x = (m : Rational) * evalIntDescRat l.reverse x := by
      intro m l x
      induction l with
      | nil => change (0 : Rational) = (m : Rational) * 0; rw [mul_zero]
      | cons a as ih =>
          have hStep : ∀ (r : List Int) (z : Int),
              evalIntDescRat (z :: r).reverse x = evalIntDescRat r.reverse x * x + (z : Rational) := by
            intro r z
            rw [list_reverse_cons]
            unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
            rw [list_map_append, list_foldl_append]; rfl
          change evalIntDescRat (((m : Int) * a) :: as.map ((m : Int) * ·)).reverse x = _
          rw [hStep, hStep, ih, intCast_mul_direct]
          have hm : ((m : Int) : Rational) = (m : Rational) := by rw [intCast_eq_fromInt, natCast_eq_fromInt]
          rw [hm]; ring1
    intro x
    rw [hScaleRat A fP.reverse x, hScaleRat B wAsc x, list_reverse_reverse]
    change (A : Rational) * evalIntDescRat fP x = (B : Rational) * evalIntDescRat wP x
    rw [hEvW x]
    have hACast : (A : Rational) = (Du : Rational) * (Dv : Rational) * (cf : Rational) := by
      change ((Du * Dv * cf : Nat) : Rational) = _
      rw [Purelib.Algebra.NatCast.mul, Purelib.Algebra.NatCast.mul]
    have hBCast : (B : Rational) = (Df : Rational) * (cu : Rational) * (cv : Rational) := by
      change ((Df * cu * cv : Nat) : Rational) = _
      rw [Purelib.Algebra.NatCast.mul, Purelib.Algebra.NatCast.mul]
    rw [hACast, hBCast]
    calc (Du : Rational) * (Dv : Rational) * (cf : Rational) * evalIntDescRat fP x
        = (Du : Rational) * (Dv : Rational) * ((cf : Rational) * evalIntDescRat fP x) := by ring1
      _ = (Du : Rational) * (Dv : Rational) * ((Df : Rational) * f.eval x) := by rw [hEvF x]
      _ = (Df : Rational) * (((Du : Rational) * u.eval x) * ((Dv : Rational) * v.eval x)) := by
            rw [hMul x]; ring1
      _ = (Df : Rational) * (((cu : Rational) * evalIntDescRat uP x) * ((cv : Rational) * evalIntDescRat vP x)) := by
            rw [hEvU x, hEvV x]
      _ = (Df : Rational) * (cu : Rational) * (cv : Rational) * (evalIntDescRat uP x * evalIntDescRat vP x) := by
            ring1
  have hCoeffAll := intAscCoeff_eq_of_eval_eq _ _ hScaledEq
  -- Prove `A = B` from divisibility of contents!
  have hDvdAB : A ∣ B := by
    have hAllW : ∀ n ∈ (wAsc.map ((B : Int) * ·)).map Int.natAbs, A ∣ n := by
      intro n hn
      have hIdx : ∀ (l : List Int), n ∈ l.map Int.natAbs → ∃ j : Nat, (intAscCoeff l j).natAbs = n := by
        intro l
        induction l with
        | nil => intro h; nomatch h
        | cons z zs ih =>
            intro h
            cases h with
            | head => exact ⟨0, rfl⟩
            | tail _ h' =>
                obtain ⟨j, hj⟩ := ih h'
                exact ⟨j + 1, hj⟩
      obtain ⟨j, hj⟩ := hIdx _ hn
      rw [← hj, ← hCoeffAll j, intAscCoeff_map_mul, int_natAbs_mul]
      exact ⟨(intAscCoeff fP.reverse j).natAbs, rfl⟩
    have hDvdGcd := dvd_natListGcd_of_forall _ hAllW
    have hMapW : (wAsc.map ((B : Int) * ·)).map Int.natAbs = (wAsc.map Int.natAbs).map (B * ·) := by
      clear hAllW hDvdGcd hCoeffAll hScaledEq hEvW hPrimW
      induction wAsc with
      | nil => rfl
      | cons z zs ih =>
          change ((B : Int) * z).natAbs :: ((zs.map ((B : Int) * ·)).map Int.natAbs) =
            (B * z.natAbs) :: (zs.map Int.natAbs).map (B * ·)
          rw [int_natAbs_mul, ih]; rfl
    rw [hMapW, natListGcd_map_mul] at hDvdGcd
    change A ∣ B * intPolyContent wAsc at hDvdGcd
    rw [hPrimW, Nat.mul_one] at hDvdGcd
    exact hDvdGcd
  have hDvdBA : B ∣ A := by
    have hAllF : ∀ n ∈ (fP.reverse.map ((A : Int) * ·)).map Int.natAbs, B ∣ n := by
      intro n hn
      have hIdx : ∀ (l : List Int), n ∈ l.map Int.natAbs → ∃ j : Nat, (intAscCoeff l j).natAbs = n := by
        intro l
        induction l with
        | nil => intro h; nomatch h
        | cons z zs ih =>
            intro h
            cases h with
            | head => exact ⟨0, rfl⟩
            | tail _ h' =>
                obtain ⟨j, hj⟩ := ih h'
                exact ⟨j + 1, hj⟩
      obtain ⟨j, hj⟩ := hIdx _ hn
      rw [← hj, hCoeffAll j, intAscCoeff_map_mul, int_natAbs_mul]
      exact ⟨(intAscCoeff wAsc j).natAbs, rfl⟩
    have hDvdGcd := dvd_natListGcd_of_forall _ hAllF
    have hMapF : (fP.reverse.map ((A : Int) * ·)).map Int.natAbs = (fP.reverse.map Int.natAbs).map (A * ·) := by
      clear hAllF hDvdGcd hCoeffAll hScaledEq hEvW hPrimW
      induction fP.reverse with
      | nil => rfl
      | cons z zs ih =>
          change ((A : Int) * z).natAbs :: ((zs.map ((A : Int) * ·)).map Int.natAbs) =
            (A * z.natAbs) :: (zs.map Int.natAbs).map (A * ·)
          rw [int_natAbs_mul, ih]; rfl
    rw [hMapF, natListGcd_map_mul] at hDvdGcd
    change B ∣ A * intPolyContent fP.reverse at hDvdGcd
    rw [intPolyContent_reverse, hPrimF, Nat.mul_one] at hDvdGcd
    exact hDvdGcd
  have hAB : A = B := by
    have h1 := Divisibility.le_of_dvd hBPos hDvdAB
    have h2 := Divisibility.le_of_dvd hAPos hDvdBA
    omega0
  -- Cancel `A = B > 0` to get exact integer evaluation identity `fP(x) = uP(x) * vP(x)`!
  intro x
  have hANz : (A : Rational) ≠ 0 := charZero_rational A hAPos
  have hRatEq : evalIntDescRat fP (x : Rational) =
      evalIntDescRat uP (x : Rational) * evalIntDescRat vP (x : Rational) := by
    have hS := hScaledEq (x : Rational)
    have hScaleRat : ∀ (m : Nat) (l : List Int) (y : Rational),
        evalIntDescRat (l.map ((m : Int) * ·)).reverse y = (m : Rational) * evalIntDescRat l.reverse y := by
      intro m l y
      induction l with
      | nil => change (0 : Rational) = (m : Rational) * 0; rw [mul_zero]
      | cons a as ih =>
          have hStep : ∀ (r : List Int) (z : Int),
              evalIntDescRat (z :: r).reverse y = evalIntDescRat r.reverse y * y + (z : Rational) := by
            intro r z
            rw [list_reverse_cons]
            unfold evalIntDescRat DensePolynomial.eval DensePolynomial.evalCoeffs
            rw [list_map_append, list_foldl_append]; rfl
          change evalIntDescRat (((m : Int) * a) :: as.map ((m : Int) * ·)).reverse y = _
          rw [hStep, hStep, ih, intCast_mul_direct]
          have hm : ((m : Int) : Rational) = (m : Rational) := by rw [intCast_eq_fromInt, natCast_eq_fromInt]
          rw [hm]; ring1
    rw [hScaleRat A fP.reverse _, hScaleRat B wAsc _, list_reverse_reverse, hAB] at hS
    change (B : Rational) * evalIntDescRat fP (x : Rational) = (B : Rational) * evalIntDescRat wP (x : Rational) at hS
    rw [← hAB, hEvW (x : Rational)] at hS
    calc evalIntDescRat fP (x : Rational)
        = (A : Rational)⁻¹ * ((A : Rational) * evalIntDescRat fP (x : Rational)) := by
          rw [← mul_assoc, mul_comm (A : Rational)⁻¹, ExplicitField.mul_inv_cancel _ hANz, one_mul]
      _ = (A : Rational)⁻¹ *
            ((A : Rational) * (evalIntDescRat uP (x : Rational) * evalIntDescRat vP (x : Rational))) := by
          rw [hS]
      _ = evalIntDescRat uP (x : Rational) * evalIntDescRat vP (x : Rational) := by
          rw [← mul_assoc, mul_comm (A : Rational)⁻¹, ExplicitField.mul_inv_cancel _ hANz, one_mul]
  rw [evalIntDescRat_intCast, evalIntDescRat_intCast, evalIntDescRat_intCast, ← intCast_mul_direct] at hRatEq
  have hIntEq := intCast_injective_direct hRatEq
  have hAbs := congrArg Int.natAbs hIntEq
  rw [int_natAbs_mul] at hAbs
  exact ⟨(evalIntDesc vP x).natAbs, hAbs⟩

/-- Check whether `g` is a proper divisor of `f` (nonzero, `1 ≤ deg g < deg f`, remainder zero). -/
private def checkProperDivisor (f g : DensePolynomial Rational) : Bool :=
  !g.isZero && decide (1 ≤ g.natDegree) && decide (g.natDegree < f.natDegree) &&
    (DensePolynomial.divMod f g).remainder.isZero

/-- Search a list of candidate polynomials for a proper divisor of `f`. -/
private def findProperDivisor (f : DensePolynomial Rational) :
    List (DensePolynomial Rational) → Option (DensePolynomial Rational)
  | [] => none
  | g :: gs => if checkProperDivisor f g then some g else findProperDivisor f gs

private theorem findProperDivisor_some {f g : DensePolynomial Rational} {gs : List (DensePolynomial Rational)}
    (h : findProperDivisor f gs = some g) : checkProperDivisor f g = true := by
  induction gs with
  | nil => cases h
  | cons a as ih =>
      unfold findProperDivisor at h
      by_cases ha : checkProperDivisor f a = true
      · rw [ite_eq_left ha] at h
        cases h; exact ha
      · rw [ite_eq_right ha] at h
        exact ih h

private theorem findProperDivisor_none {f : DensePolynomial Rational} {gs : List (DensePolynomial Rational)}
    (h : findProperDivisor f gs = none) : ∀ g ∈ gs, checkProperDivisor f g = false := by
  induction gs with
  | nil => intro _ hg; nomatch hg
  | cons a as ih =>
      unfold findProperDivisor at h
      by_cases ha : checkProperDivisor f a = true
      · rw [ite_eq_left ha] at h; cases h
      · rw [ite_eq_right ha] at h
        intro g hg
        cases hg with
        | head => cases hA : checkProperDivisor f a with | false => rfl | true => exact False.elim (ha hA)
        | tail _ hg' => exact ih h g hg'

/-- Kronecker's 1882 splitter over `ℚ`: finds a proper factor of `f` or certifies irreducibility. -/
private def kroneckerSplit (f : DensePolynomial Rational)
    (hfNz : f.isZero = false) (hfDeg : 1 ≤ f.natDegree) :
    PSum
      { uv : DensePolynomial Rational × DensePolynomial Rational //
          uv.1.isZero = false ∧ uv.2.isZero = false ∧
          1 ≤ uv.1.natDegree ∧ 1 ≤ uv.2.natDegree ∧
          uv.1.natDegree + uv.2.natDegree = f.natDegree ∧
          ∀ x : Rational, f.eval x = uv.1.eval x * uv.2.eval x }
      (PolyIrreducible f) :=
  -- Step 1: linear polynomial is immediately irreducible.
  if hDeg1 : f.natDegree = 1 then
    PSum.inr (fun p q hpNz hqNz hMul => by
      have hAdd : p.natDegree + q.natDegree = f.natDegree := by
        have hDegEq := poly_natDegree_eq_of_eval_eq charZero_rational f (p * q)
          (fun x => by rw [hMul x, DensePolynomial.eval_mul])
        rw [hDegEq, DensePolynomial.natDegree_mul hpNz hqNz]
      omega0)
  else
    -- Step 2: check integer roots `0, 1, ..., f.natDegree` via linear divisors `X - i`.
    let n := f.natDegree
    let linCands : List (DensePolynomial Rational) :=
      List.ofFn fun i : Fin (n + 1) => ⟨[1, -(i.val : Rational)]⟩
    let fP := (toPrimitiveIntPoly f).2.2
    let kronCands : List (DensePolynomial Rational) :=
      (List.ofFn fun k : Fin (n / 2) =>
        let deg := k.val + 1
        let divLists := List.ofFn fun i : Fin (deg + 1) =>
          signedDivisors (evalIntDesc fP (i.val : Int)).natAbs
        (cartesianProd divLists).map (lagrangeInterpInt deg)).flatMap id
    let allCands := linCands ++ kronCands
    match hFind : findProperDivisor f allCands with
    | some g =>
        let qr := DensePolynomial.divMod f g
        have hChk : checkProperDivisor f g = true := findProperDivisor_some hFind
        have hParts : g.isZero = false ∧ 1 ≤ g.natDegree ∧ g.natDegree < f.natDegree ∧
            qr.remainder.isZero = true := by
          unfold checkProperDivisor at hChk
          cases hgZ : g.isZero with
          | true => rw [hgZ] at hChk; exact Bool.noConfusion hChk
          | false =>
              rw [hgZ] at hChk
              by_cases h1 : 1 ≤ g.natDegree
              · rw [decide_eq_true h1] at hChk
                by_cases h2 : g.natDegree < f.natDegree
                · rw [decide_eq_true h2] at hChk
                  exact ⟨rfl, h1, h2, hChk⟩
                · rw [decide_eq_false h2] at hChk; exact Bool.noConfusion hChk
              · rw [decide_eq_false h1] at hChk; exact Bool.noConfusion hChk
        have hEval : ∀ x : Rational, f.eval x = g.eval x * qr.quotient.eval x := fun x => by
          have hDiv := DensePolynomial.divMod_eval_equation f g x
          have hRem0 := DensePolynomial.eval_eq_zero_of_isZero hParts.2.2.2 x
          change qr.remainder.eval x + g.eval x * qr.quotient.eval x = f.eval x at hDiv
          rw [hRem0, zero_add] at hDiv
          exact hDiv.symm
        have hqNz : qr.quotient.isZero = false := by
          cases hQ : qr.quotient.isZero with
          | false => rfl
          | true =>
              exfalso
              have hF0 : f.isZero = true :=
                poly_isZero_of_eval_nat_range f f.degreeCount 0 (Nat.le_refl _) fun i => by
                  rw [hEval _, DensePolynomial.eval_eq_zero_of_isZero hQ _, mul_zero]
              rw [hfNz] at hF0; exact Bool.noConfusion hF0
        have hDegAdd : g.natDegree + qr.quotient.natDegree = f.natDegree := by
          have hDegEq := poly_natDegree_eq_of_eval_eq charZero_rational f (g * qr.quotient)
            (fun x => by rw [hEval x, DensePolynomial.eval_mul])
          rw [hDegEq, DensePolynomial.natDegree_mul hParts.1 hqNz]
        have hqPos : 1 ≤ qr.quotient.natDegree := by
          have hLt : g.natDegree < f.natDegree := hParts.2.2.1; omega0
        PSum.inl ⟨⟨g, qr.quotient⟩, hParts.1, hqNz, hParts.2.1, hqPos, hDegAdd, hEval⟩
    | none =>
        PSum.inr (fun u v huNz hvNz hMul => by
          -- If both `u, v` had degree `≥ 1`, pick the smaller-degree factor (`≤ n / 2`) and derive a contradiction!
          have hNone := findProperDivisor_none hFind
          have hDegAdd : u.natDegree + v.natDegree = n := by
            have hDegEq := poly_natDegree_eq_of_eval_eq charZero_rational f (u * v)
              (fun x => by rw [hMul x, DensePolynomial.eval_mul])
            rw [← DensePolynomial.natDegree_mul huNz hvNz, ← hDegEq]
          -- First: `f` has no integer roots in `0, ..., n`.
          have hNoIntRoot : ∀ i : Fin (n + 1), f.eval (i.val : Rational) ≠ 0 := by
            intro i hi
            let lin : DensePolynomial Rational := ⟨[1, -(i.val : Rational)]⟩
            have hLinMem : lin ∈ allCands :=
              list_mem_append_left linCands kronCands (mem_ofFn.mpr ⟨i, rfl⟩)
            have hLinF := hNone lin hLinMem
            have h1Ne0 : (1 : Rational) ≠ 0 := one_ne_zero_of_charZero charZero_rational
            have hDropLin : ([1, -(i.val : Rational)] : List Rational).dropWhile (fun x => decide (x = 0)) =
                [1, -(i.val : Rational)] := by
              unfold List.dropWhile; rw [decide_eq_false h1Ne0]
            have hLinNz : lin.isZero = false := by
              unfold DensePolynomial.isZero DensePolynomial.normalize
              change (([1, -(i.val : Rational)] : List Rational).dropWhile
                (fun x => decide (x = 0))).isEmpty = false
              rw [hDropLin]; rfl
            have hLinDeg : lin.natDegree = 1 := by
              unfold DensePolynomial.natDegree DensePolynomial.degreeCount DensePolynomial.normalize
              change (([1, -(i.val : Rational)] : List Rational).dropWhile (fun x => decide (x = 0))).length - 1 = 1
              rw [hDropLin]; rfl
            have hRemZero : (DensePolynomial.divMod f lin).remainder.isZero = true := by
              have hRemLt := DensePolynomial.divMod_remainder_degreeCount_lt f lin hLinNz
              have hLinDC : lin.degreeCount = 2 := by
                have := DensePolynomial.natDegree_add_one_eq_degreeCount hLinNz; omega0
              have hRemAtI : (DensePolynomial.divMod f lin).remainder.eval (i.val : Rational) = 0 := by
                have hDiv := DensePolynomial.divMod_eval_equation f lin (i.val : Rational)
                have hLinEv : lin.eval (i.val : Rational) = 0 := by
                  change (0 * (i.val : Rational) + 1) * (i.val : Rational) + -(i.val : Rational) = 0; ring1
                rw [hLinEv, zero_mul, add_zero] at hDiv
                rw [hDiv, hi]
              exact poly_isZero_of_eval_nat_range _ 1 i.val (by omega0) fun j => by
                have hj : j.val = 0 := by omega0
                rw [hj, Nat.zero_add]; exact hRemAtI
            have hTrue : checkProperDivisor f lin = true := by
              unfold checkProperDivisor
              rw [hLinNz, hLinDeg, hRemZero, decide_eq_true (Nat.le_refl 1),
                decide_eq_true (by omega0 : 1 < n)]; rfl
            rw [hTrue] at hLinF; exact Bool.noConfusion hLinF
          -- Now assume for contradiction that both `u.natDegree ≥ 1` and `v.natDegree ≥ 1`.
          by_cases hu0 : u.natDegree = 0
          · exact Or.inl hu0
          · by_cases hv0 : v.natDegree = 0
            · exact Or.inr hv0
            · exfalso
              -- Pick `w` with `1 ≤ w.natDegree ≤ n / 2` and `f = w * w2`
              have hPick : ∃ w w2 : DensePolynomial Rational,
                  w.isZero = false ∧ w2.isZero = false ∧
                  1 ≤ w.natDegree ∧ w.natDegree ≤ n / 2 ∧
                  ∀ x : Rational, f.eval x = w.eval x * w2.eval x := by
                by_cases hLe : u.natDegree ≤ v.natDegree
                · exact ⟨u, v, huNz, hvNz, by omega0, by omega0, hMul⟩
                · exact ⟨v, u, hvNz, huNz, by omega0, by omega0, fun x => by rw [hMul x, mul_comm]⟩
              obtain ⟨w, w2, hwNz, hw2Nz, hwPos, hwHalf, hWmul⟩ := hPick
              let deg := w.natDegree
              have hkLt : deg - 1 < n / 2 := by omega0
              have hDegEq : (deg - 1) + 1 = deg := by omega0
              have ⟨hDfPos, _, _, _, hEvF⟩ := toPrimitiveIntPoly_spec f hfNz
              have ⟨hDwPos, hcwPos, hLenW, _, hEvW⟩ := toPrimitiveIntPoly_spec w hwNz
              let wP := (toPrimitiveIntPoly w).2.2
              let ysVec : Fin (deg + 1) → Int := fun i => evalIntDesc wP (i.val : Int)
              let divLists := List.ofFn fun i : Fin (deg + 1) =>
                signedDivisors (evalIntDesc fP (i.val : Int)).natAbs
              have hYsMem : List.ofFn ysVec ∈ cartesianProd divLists := by
                apply mem_cartesianProd_ofFn
                intro i
                have hiLt : i.val < n + 1 := by omega0
                have hfNe0 : evalIntDesc fP (i.val : Int) ≠ 0 := by
                  intro h0
                  have hRat := hEvF ((i.val : Nat) : Rational)
                  have hCastI : ((i.val : Nat) : Rational) = ((i.val : Int) : Rational) := by
                    rw [natCast_eq_fromInt, intCast_eq_fromInt]
                  rw [hCastI, evalIntDescRat_intCast, h0] at hRat
                  have h0c : ((0 : Int) : Rational) = 0 := rfl
                  rw [h0c, mul_zero] at hRat
                  have hDfNz : ((toPrimitiveIntPoly f).1 : Rational) ≠ 0 :=
                    charZero_rational _ hDfPos
                  have hf0 : f.eval (i.val : Rational) = 0 := by
                    rw [hCastI]
                    calc f.eval ((i.val : Int) : Rational)
                        = ((toPrimitiveIntPoly f).1 : Rational)⁻¹ *
                            (((toPrimitiveIntPoly f).1 : Rational) * f.eval ((i.val : Int) : Rational)) := by
                          rw [← mul_assoc, mul_comm _⁻¹, ExplicitField.mul_inv_cancel _ hDfNz, one_mul]
                      _ = ((toPrimitiveIntPoly f).1 : Rational)⁻¹ * 0 := by rw [← hRat]
                      _ = 0 := mul_zero _
                  exact hNoIntRoot ⟨i.val, hiLt⟩ hf0
                have hValPos : 0 < (evalIntDesc fP (i.val : Int)).natAbs := by
                  cases hA : (evalIntDesc fP (i.val : Int)).natAbs with
                  | zero => exact False.elim (hfNe0 (int_natAbs_eq_zero hA))
                  | succ _ => exact Nat.zero_lt_succ _
                have hDvd := int_eval_dvd_of_rat_factor f w w2 hfNz hwNz hw2Nz hWmul (i.val : Int)
                have hwNe0 : ysVec i ≠ 0 := by
                  intro h0
                  change evalIntDesc wP (i.val : Int) = 0 at h0
                  rw [h0] at hDvd
                  obtain ⟨q, hq⟩ := hDvd
                  change (evalIntDesc fP (i.val : Int)).natAbs = 0 * q at hq
                  rw [Nat.zero_mul] at hq
                  rw [hq] at hValPos
                  exact Nat.not_lt_zero 0 hValPos
                exact mem_signedDivisors hValPos hwNe0 hDvd
              let g := lagrangeInterpInt deg (List.ofFn ysVec)
              have hgMem : g ∈ allCands := by
                apply list_mem_append_right linCands kronCands
                have hBlkMem : (cartesianProd divLists).map (lagrangeInterpInt deg) ∈
                    List.ofFn fun k : Fin (n / 2) =>
                      let d := k.val + 1
                      let dls := List.ofFn fun i : Fin (d + 1) =>
                        signedDivisors (evalIntDesc fP (i.val : Int)).natAbs
                      (cartesianProd dls).map (lagrangeInterpInt d) := by
                  apply mem_ofFn.mpr
                  refine ⟨⟨deg - 1, hkLt⟩, ?_⟩
                  dsimp only []
                  generalize hEq : deg - 1 + 1 = d
                  have hd : d = deg := hEq.symm.trans hDegEq
                  subst hd; rfl
                exact list_mem_flatMap_intro _ id hBlkMem
                  (list_mem_map_intro (lagrangeInterpInt deg) _ hYsMem)
              -- Show `g` equals `(Dw / cw) * w` pointwise via `k + 1` interpolation nodes!
              let wPrat : DensePolynomial Rational := ⟨wP.map fun z : Int => (z : Rational)⟩
              have hgEqWPrat : ∀ x : Rational, g.eval x = evalIntDescRat wP x := by
                let diff := g - wPrat
                have hDiffDeg : diff.degreeCount ≤ deg + 1 := by
                  have h1 := lagrangeInterpInt_degreeCount_le deg (List.ofFn ysVec)
                  have h2 : wPrat.degreeCount ≤ deg + 1 := by
                    have hLe := DensePolynomial.degreeCount_le_coeffs_length wPrat
                    have hMLen : wPrat.coeffs.length = w.degreeCount := by
                      change (wP.map fun z : Int => (z : Rational)).length = _
                      rw [length_map, hLenW]
                    have hWDC := DensePolynomial.natDegree_add_one_eq_degreeCount hwNz
                    omega0
                  have hSub := DensePolynomial.degreeCount_sub_le_of_normalized
                    (lagrangeInterpInt_normalize deg (List.ofFn ysVec)) (q := wPrat)
                  have hMax : max g.degreeCount wPrat.degreeCount ≤ deg + 1 := by
                    change (if _ ≤ _ then _ else _) ≤ deg + 1
                    by_cases h : g.degreeCount ≤ wPrat.degreeCount
                    · rw [ite_eq_left h]; exact h2
                    · rw [ite_eq_right h]; exact h1
                  exact Nat.le_trans hSub hMax
                have hDiffZ : diff.isZero = true :=
                  poly_isZero_of_eval_nat_range diff (deg + 1) 0 hDiffDeg fun i => by
                    rw [Nat.add_zero]
                    change (g - wPrat).eval (i.val : Rational) = 0
                    rw [DensePolynomial.eval_sub, lagrangeInterpInt_eval, list_getD_ofFn]
                    have hCastI : ((i.val : Nat) : Rational) = ((i.val : Int) : Rational) := by
                      rw [natCast_eq_fromInt, intCast_eq_fromInt]
                    change (evalIntDesc wP (i.val : Int) : Rational) - evalIntDescRat wP (i.val : Rational) = 0
                    rw [hCastI, evalIntDescRat_intCast]; ring1
                intro x
                have h0 := DensePolynomial.eval_eq_zero_of_isZero hDiffZ x
                change (g - wPrat).eval x = 0 at h0
                rw [DensePolynomial.eval_sub] at h0
                calc g.eval x = (g.eval x - wPrat.eval x) + wPrat.eval x := by ring1
                  _ = wPrat.eval x := by rw [h0, zero_add]
              have hcwNz : ((toPrimitiveIntPoly w).2.1 : Rational) ≠ 0 := charZero_rational _ hcwPos
              have hDwNz : ((toPrimitiveIntPoly w).1 : Rational) ≠ 0 := charZero_rational _ hDwPos
              let scaleC : Rational := ((toPrimitiveIntPoly w).1 : Rational) * ((toPrimitiveIntPoly w).2.1 : Rational)⁻¹
              have hScaleNz : scaleC ≠ 0 :=
                ExplicitField.mul_ne_zero hDwNz (ExplicitField.inv_ne_zero hcwNz)
              have hgEqScaleW : ∀ x : Rational, g.eval x = scaleC * w.eval x := fun x => by
                rw [hgEqWPrat x]
                calc evalIntDescRat wP x
                    = ((toPrimitiveIntPoly w).2.1 : Rational)⁻¹ *
                        (((toPrimitiveIntPoly w).2.1 : Rational) * evalIntDescRat wP x) := by
                      rw [← mul_assoc, mul_comm _⁻¹, ExplicitField.mul_inv_cancel _ hcwNz, one_mul]
                  _ = ((toPrimitiveIntPoly w).2.1 : Rational)⁻¹ *
                        (((toPrimitiveIntPoly w).1 : Rational) * w.eval x) := by rw [hEvW x]
                  _ = scaleC * w.eval x := by dsimp only [scaleC]; ring1
              have hgNz : g.isZero = false := by
                cases hG : g.isZero with
                | false => rfl
                | true =>
                    exfalso
                    have hwZ : w.isZero = true :=
                      poly_isZero_of_eval_nat_range w w.degreeCount 0 (Nat.le_refl _) fun i => by
                        have h0 := DensePolynomial.eval_eq_zero_of_isZero hG (i.val : Rational)
                        rw [hgEqScaleW] at h0
                        calc w.eval (i.val : Rational)
                            = scaleC⁻¹ * (scaleC * w.eval (i.val : Rational)) := by
                              rw [← mul_assoc, mul_comm _⁻¹, ExplicitField.mul_inv_cancel _ hScaleNz, one_mul]
                          _ = scaleC⁻¹ * 0 := by rw [h0]
                          _ = 0 := mul_zero _
                    rw [hwNz] at hwZ; exact Bool.noConfusion hwZ
              have hgDeg : g.natDegree = deg := by
                have hSWNz : (DensePolynomial.scale scaleC w).isZero = false :=
                  poly_isZero_scale_eq_false hScaleNz hwNz
                have hEq1 := poly_natDegree_eq_of_eval_eq charZero_rational g
                  (DensePolynomial.scale scaleC w) (fun x => by
                    rw [hgEqScaleW x, DensePolynomial.eval_scale])
                have hLe1 : (DensePolynomial.scale scaleC w).degreeCount ≤ w.degreeCount :=
                  poly_degreeCount_scale_le scaleC w
                have hInvNz : (DensePolynomial.scale scaleC⁻¹ (DensePolynomial.scale scaleC w)).isZero = false :=
                  poly_isZero_scale_eq_false (ExplicitField.inv_ne_zero hScaleNz) hSWNz
                have hEq2 := poly_natDegree_eq_of_eval_eq charZero_rational w
                  (DensePolynomial.scale scaleC⁻¹ (DensePolynomial.scale scaleC w))
                  (fun x => by
                    rw [DensePolynomial.eval_scale, DensePolynomial.eval_scale, ← mul_assoc,
                      mul_comm scaleC⁻¹, ExplicitField.mul_inv_cancel _ hScaleNz, one_mul])
                have hInvLe := poly_degreeCount_scale_le scaleC⁻¹ (DensePolynomial.scale scaleC w)
                have hDCW := DensePolynomial.natDegree_add_one_eq_degreeCount hwNz
                have hDCS := DensePolynomial.natDegree_add_one_eq_degreeCount hSWNz
                have hDCI := DensePolynomial.natDegree_add_one_eq_degreeCount hInvNz
                omega0
              -- Finally show `(divMod f g).remainder.isZero = true`!
              have hRemZ : (DensePolynomial.divMod f g).remainder.isZero = true := by
                let q := (DensePolynomial.divMod f g).quotient
                let r := (DensePolynomial.divMod f g).remainder
                let q2 := DensePolynomial.scale scaleC⁻¹ w2
                by_cases hrZ : r.isZero = true
                · exact hrZ
                · exfalso
                  have hrF : r.isZero = false := by
                    cases h : r.isZero with | false => rfl | true => exact False.elim (hrZ h)
                  have hDiffEv : ∀ x : Rational, r.eval x = g.eval x * (q2 - q).eval x := fun x => by
                    have hDiv := DensePolynomial.divMod_eval_equation f g x
                    rw [DensePolynomial.eval_sub, DensePolynomial.eval_scale]
                    calc r.eval x = f.eval x - g.eval x * q.eval x := by rw [← hDiv]; ring1
                      _ = w.eval x * w2.eval x - g.eval x * q.eval x := by rw [hWmul x]
                      _ = g.eval x * (scaleC⁻¹ * w2.eval x - q.eval x) := by
                            rw [hgEqScaleW x]
                            calc w.eval x * w2.eval x - (scaleC * w.eval x) * q.eval x
                                = (scaleC * w.eval x) * (scaleC⁻¹ * w2.eval x) -
                                    (scaleC * w.eval x) * q.eval x := by
                                  have hId : (scaleC * w.eval x) * (scaleC⁻¹ * w2.eval x) =
                                      (scaleC * scaleC⁻¹) * (w.eval x * w2.eval x) := by ring1
                                  rw [hId, ExplicitField.mul_inv_cancel _ hScaleNz, one_mul]
                              _ = (scaleC * w.eval x) * (scaleC⁻¹ * w2.eval x - q.eval x) := by ring1
                  have hQDiffNz : (q2 - q).isZero = false := by
                    cases hD : (q2 - q).isZero with
                    | false => rfl
                    | true =>
                        exfalso
                        have hr0 : r.isZero = true :=
                          poly_isZero_of_eval_nat_range r r.degreeCount 0 (Nat.le_refl _) fun i => by
                            rw [hDiffEv _, DensePolynomial.eval_eq_zero_of_isZero hD _, mul_zero]
                        rw [hrF] at hr0; exact Bool.noConfusion hr0
                  have hDegR := poly_natDegree_eq_of_eval_eq charZero_rational r (g * (q2 - q))
                    (fun x => by rw [hDiffEv x, DensePolynomial.eval_mul])
                  rw [DensePolynomial.natDegree_mul hgNz hQDiffNz] at hDegR
                  have hRemLt : r.degreeCount < g.degreeCount :=
                    DensePolynomial.divMod_remainder_degreeCount_lt f g hgNz
                  have hDCR := DensePolynomial.natDegree_add_one_eq_degreeCount hrF
                  have hDCG := DensePolynomial.natDegree_add_one_eq_degreeCount hgNz
                  omega0
              have hChkTrue : checkProperDivisor f g = true := by
                unfold checkProperDivisor
                rw [hgNz, hgDeg, hRemZ, decide_eq_true hwPos, decide_eq_true (by omega0 : deg < n)]; rfl
              have hChkFalse := hNone g hgMem
              rw [hChkTrue] at hChkFalse; exact Bool.noConfusion hChkFalse)

/-- Executable constructive complete polynomial factorizer over `ℚ` (Kronecker 1882). -/
def rationalFactorizer : PolyFactorizer Rational :=
  { factor := fun f hfNz => factorFromSplitter charZero_rational kroneckerSplit f.natDegree f hfNz (Nat.le_refl _) }

end Purelib.Algebra.Galois

end
