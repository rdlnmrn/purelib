module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Matrix.NormalForm.Basic
public import Purelib.LinearAlgebra.Matrix.NormalForm.Compute
public import Purelib.LinearAlgebra.Matrix.NormalForm.Coordinates
public import Purelib.LinearAlgebra.Matrix.Rectangular
public import Purelib.Polynomial.Dense.Arithmetic
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Division.Basic
public import Purelib.Polynomial.Dense.Evaluation
public import Purelib.Polynomial.Dense.GCD
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.List.Append
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Range.Basic
import Purelib.Data.List.Range.Nodup
import Purelib.Data.List.Replicate
import Purelib.Data.List.Zip
import Purelib.Data.Nat.Division
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Remainder
import Purelib.Data.Nat.Subtraction
import Purelib.NumberTheory.Prime.Basic
public import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Extensionality
import Purelib.Polynomial.Dense.RootBound
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Constructive Normal Basis Theorem for prime-cyclic extensions

Over any characteristic-zero explicit field `F`, given a prime-degree cyclic
extension `E / F` with generator `σ`, computes an explicit normal basis
generator `α ∈ E` via Krylov minimal annihilators and squarefree Bézout
combining on `X^p - 1`, together with its invertible change-of-basis normal
form, executable trace `Tr_{E/F}`, nonzero `Tr_{E/F}(α)`, and explicit inverse
of the `p × p` trace Gram matrix `T_{i,j} = Tr_{E/F}(σ^i(α) σ^j(α))`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_zero sumFin_succ sumFin_congr sumFin_add sumFin_sub sumFin_neg
   sumFin_mul_left sumFin_mul_right sumFin_swap sumFin_ite_eq sumFin_split)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Bool
open Purelib.Data.Fin (Bijection)
open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Matrix (Rectangular NormalForm)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Derivative
  (derivative derivative_constant eval_derivative_shift_one eval_derivative_sub eval_derivative_mul)
open Purelib.Polynomial.Dense.Extensionality
  (normalized_eq_of_sub_isZero coefficient_mem_eq_zero_of_isZero)
open Purelib.Polynomial.Dense.RootBound.Extensionality
  (nodup_zeros_length_lt_degreeCount)
open Purelib.Polynomial.Dense.GCD (extendedGCD)

/-! ### Characteristic-zero dense polynomial extensionality -/

section CharZeroPoly

variable {F : Type*} [ExplicitField F] [DecidableEq F]

omit [DecidableEq F] in
/-- In any characteristic-zero field, `1 ≠ 0`. -/
theorem one_ne_zero_of_charZero (hF : CharZeroField F) : (1 : F) ≠ 0 := by
  have h1 : ((1 : Nat) : F) ≠ 0 := hF 1 Nat.zero_lt_one
  have hEq : ((1 : Nat) : F) = 1 :=
    (AddMonoidWithOne.natCast_succ (R := F) 0).trans
      ((congrArg (· + 1) (AddMonoidWithOne.natCast_zero (R := F))).trans (zero_add 1))
  rw [hEq] at h1
  exact h1

private theorem natCast_add_direct {R : Type*} [CommRing R] : (m n : Nat) →
    ((m + n : Nat) : R) = (m : R) + (n : R)
  | m, 0 => by
      calc
        ((m + 0 : Nat) : R) = (m : R) := rfl
        _ = (m : R) + 0 := (add_zero (m : R)).symm
        _ = (m : R) + ((0 : Nat) : R) :=
            congrArg ((m : R) + ·) (AddMonoidWithOne.natCast_zero (R := R)).symm
  | m, n + 1 => by
      calc
        ((m + (n + 1) : Nat) : R) = ((m + n : Nat) : R) + 1 :=
            AddMonoidWithOne.natCast_succ (R := R) (m + n)
        _ = ((m : R) + (n : R)) + 1 := congrArg (· + 1) (natCast_add_direct m n)
        _ = (m : R) + ((n : R) + 1) := add_assoc _ _ _
        _ = (m : R) + ((n + 1 : Nat) : R) :=
            congrArg ((m : R) + ·) (AddMonoidWithOne.natCast_succ (R := R) n).symm

omit [DecidableEq F] in
/-- Natural number casts into any characteristic-zero explicit field are injective. -/
theorem natCast_injective_of_charZero (hF : CharZeroField F) {m n : Nat}
    (h : (m : F) = (n : F)) : m = n := by
  by_cases hEq : m = n
  · exact hEq
  · exfalso
    by_cases hLt : m < n
    · have hSub : m + (n - m) = n := Nat.add_sub_cancel' (Nat.le_of_lt hLt)
      have hCast : ((n - m : Nat) : F) = 0 := by
        have h1 : (m : F) + ((n - m : Nat) : F) = (n : F) := by
          rw [← natCast_add_direct, hSub]
        rw [h] at h1
        calc
          ((n - m : Nat) : F) = ((n : F) + ((n - m : Nat) : F)) - (n : F) := by ring1
          _ = (n : F) - (n : F) := by rw [h1]
          _ = 0 := by ring1
      exact hF (n - m) (Nat.sub_pos_of_lt hLt) hCast
    · have hGt : n < m := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hLt) (Ne.symm hEq)
      have hSub : n + (m - n) = m := Nat.add_sub_cancel' (Nat.le_of_lt hGt)
      have hCast : ((m - n : Nat) : F) = 0 := by
        have h1 : (n : F) + ((m - n : Nat) : F) = (m : F) := by
          rw [← natCast_add_direct, hSub]
        rw [← h] at h1
        calc
          ((m - n : Nat) : F) = ((m : F) + ((m - n : Nat) : F)) - (m : F) := by ring1
          _ = (m : F) - (m : F) := by rw [h1]
          _ = 0 := by ring1
      exact hF (m - n) (Nat.sub_pos_of_lt hGt) hCast

/-- Over a characteristic-zero field, pointwise evaluation equality identifies normalized polynomials. -/
theorem charZero_normalized_eq_of_eval_eq (hF : CharZeroField F)
    {p q : DensePolynomial F} (hp : p.normalize = p) (hq : q.normalize = q)
    (hEval : ∀ x : F, p.eval x = q.eval x) : p = q := by
  apply normalized_eq_of_sub_isZero hp hq
  cases hZ : (p - q).isZero with
  | true => rfl
  | false =>
      exfalso
      let pts : List F := (List.range (p - q).degreeCount).map (fun k : Nat => (k : F))
      have hNodup : pts.Nodup :=
        Nodup.nodup_map_of_injective (fun _ _ h => natCast_injective_of_charZero hF h)
          (Range.Nodup.range_nodup (p - q).degreeCount)
      have hZeros : ∀ x ∈ pts, (p - q).eval x = 0 := by
        intro x _
        rw [DensePolynomial.eval_sub, hEval x]; ring1
      have hLt := nodup_zeros_length_lt_degreeCount (p - q) hZ pts hNodup hZeros
      have hLen : pts.length = (p - q).degreeCount := by
        dsimp only [pts]; rw [Map.length_map, Range.Basic.length_range]
      rw [hLen] at hLt
      exact Nat.lt_irrefl _ hLt

/-- Over a characteristic-zero field, pointwise evaluation equality identifies normalizations. -/
theorem charZero_normalize_eq_of_eval_eq (hF : CharZeroField F)
    {p q : DensePolynomial F} (hEval : ∀ x : F, p.eval x = q.eval x) :
    p.normalize = q.normalize :=
  charZero_normalized_eq_of_eval_eq hF (DensePolynomial.normalize_normalize p)
    (DensePolynomial.normalize_normalize q) (fun x => by
      rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, hEval x])

/-- Over a characteristic-zero field, a polynomial vanishing everywhere is zero. -/
theorem charZero_isZero_of_eval_zero (hF : CharZeroField F)
    {p : DensePolynomial F} (hEval : ∀ x : F, p.eval x = 0) : p.isZero = true := by
  have hN : p.normalize = 0 :=
    charZero_normalize_eq_of_eval_eq hF (fun x => (hEval x).trans (DensePolynomial.eval_zero x).symm)
  unfold DensePolynomial.isZero
  rw [hN]; rfl

/-- Over a characteristic-zero field, `(divMod p q).remainder + q * (divMod p q).quotient = p.normalize`. -/
theorem charZero_divMod_eq (hF : CharZeroField F) (p q : DensePolynomial F) :
    (DensePolynomial.divMod p q).remainder + q * (DensePolynomial.divMod p q).quotient = p.normalize :=
  charZero_normalized_eq_of_eval_eq hF (DensePolynomial.normalize_add _ _)
    (DensePolynomial.normalize_normalize p) (fun x => by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_normalize]
      exact DensePolynomial.divMod_eval_equation p q x)

/-- Over a characteristic-zero field, `p * q = q * p` for dense polynomials. -/
theorem charZero_poly_mul_comm (hF : CharZeroField F) (p q : DensePolynomial F) :
    p * q = q * p :=
  charZero_normalized_eq_of_eval_eq hF (DensePolynomial.normalize_mul p q)
    (DensePolynomial.normalize_mul q p) (fun x => by
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, mul_comm])

/-- Over a characteristic-zero field, `(p * q) * r = p * (q * r)` for dense polynomials. -/
theorem charZero_poly_mul_assoc (hF : CharZeroField F) (p q r : DensePolynomial F) :
    (p * q) * r = p * (q * r) :=
  charZero_normalized_eq_of_eval_eq hF (DensePolynomial.normalize_mul _ _)
    (DensePolynomial.normalize_mul _ _) (fun x => by
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, mul_assoc])

private def listFilter {α : Type*} (pred : α → Bool) : List α → List α
  | [] => []
  | a :: as => match pred a with | true => a :: listFilter pred as | false => listFilter pred as

private theorem length_listFilter_cons_ge {α : Type*} (pred : α → Bool) (a : α) (as : List α) :
    (listFilter pred as).length ≤ (listFilter pred (a :: as)).length := by
  change (listFilter pred as).length ≤
    (match pred a with | true => a :: listFilter pred as | false => listFilter pred as).length
  cases pred a with
  | false => exact Nat.le_refl _
  | true => exact Nat.le_succ _

private theorem mem_of_mem_listFilter {α : Type*} {pred : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ listFilter pred l → x ∈ l ∧ pred x = true
  | [], _, h => by cases h
  | a :: as, x, h => by
      unfold listFilter at h
      cases hp : pred a with
      | false =>
          rw [hp] at h
          have hRec := mem_of_mem_listFilter h
          exact ⟨List.Mem.tail a hRec.1, hRec.2⟩
      | true =>
          rw [hp] at h
          cases h with
          | head => exact ⟨List.Mem.head as, hp⟩
          | tail _ hT =>
              have hRec := mem_of_mem_listFilter hT
              exact ⟨List.Mem.tail a hRec.1, hRec.2⟩

/-- Over a characteristic-zero field, the product of two nonzero polynomials is nonzero. -/
theorem charZero_poly_mul_eq_zero (hF : CharZeroField F) {p q : DensePolynomial F}
    (hp : p.isZero = false) (hq : q.isZero = false) : (p * q).isZero = false := by
  cases hZ : (p * q).isZero with
  | false => rfl
  | true =>
      exfalso
      let cnt := p.degreeCount + q.degreeCount
      let pts : List F := (List.range cnt).map (fun k : Nat => (k : F))
      let pZeros := listFilter (fun x => decide (p.eval x = 0)) pts
      let qZeros := listFilter (fun x => decide (q.eval x = 0)) pts
      have hSub : ∀ l : List F, (∀ x ∈ l, p.eval x = 0 ∨ q.eval x = 0) →
          l.length ≤ (listFilter (fun x => decide (p.eval x = 0)) l).length +
            (listFilter (fun x => decide (q.eval x = 0)) l).length := by
        intro l
        induction l with
        | nil => intro _; exact Nat.zero_le 0
        | cons a as ih =>
            intro hAll
            have hTail := ih (fun x hx => hAll x (List.Mem.tail a hx))
            rcases hAll a (List.Mem.head as) with hp0 | hq0
            · have hP : (listFilter (fun x => decide (p.eval x = 0)) (a :: as)).length =
                  (listFilter (fun x => decide (p.eval x = 0)) as).length + 1 := by
                change (match decide (p.eval a = 0) with
                  | true => a :: listFilter (fun x => decide (p.eval x = 0)) as
                  | false => listFilter (fun x => decide (p.eval x = 0)) as).length = _
                rw [decide_eq_true hp0]; rfl
              have hQ := length_listFilter_cons_ge (fun x => decide (q.eval x = 0)) a as
              rw [List.length_cons, hP]
              omega0
            · have hQ : (listFilter (fun x => decide (q.eval x = 0)) (a :: as)).length =
                  (listFilter (fun x => decide (q.eval x = 0)) as).length + 1 := by
                change (match decide (q.eval a = 0) with
                  | true => a :: listFilter (fun x => decide (q.eval x = 0)) as
                  | false => listFilter (fun x => decide (q.eval x = 0)) as).length = _
                rw [decide_eq_true hq0]; rfl
              have hP := length_listFilter_cons_ge (fun x => decide (p.eval x = 0)) a as
              rw [List.length_cons, hQ]
              omega0
      have hAllPts : ∀ x ∈ pts, p.eval x = 0 ∨ q.eval x = 0 := by
        intro x _
        have hM : p.eval x * q.eval x = 0 := by
          rw [← DensePolynomial.eval_mul]
          exact DensePolynomial.eval_eq_zero_of_isZero hZ x
        by_cases hp0 : p.eval x = 0
        · exact Or.inl hp0
        · right
          have h1 := congrArg (fun v => (p.eval x)⁻¹ * v) hM
          rw [mul_zero, ← mul_assoc, mul_comm (p.eval x)⁻¹,
            ExplicitField.mul_inv_cancel _ hp0, one_mul] at h1
          exact h1
      have hNodup : pts.Nodup :=
        Nodup.nodup_map_of_injective (fun _ _ h => natCast_injective_of_charZero hF h)
          (Range.Nodup.range_nodup cnt)
      have hNodupFilter : ∀ (l : List F) (pred : F → Bool), l.Nodup → (listFilter pred l).Nodup := by
        intro l pred
        induction l with
        | nil => intro _; exact List.Pairwise.nil
        | cons a as ih =>
            intro hN
            cases hN with
            | cons hNotIn hTail =>
                unfold listFilter
                cases pred a with
                | false => exact ih hTail
                | true =>
                    exact List.Pairwise.cons
                      (fun b hb => hNotIn b (mem_of_mem_listFilter hb).1) (ih hTail)
      have hPLt := nodup_zeros_length_lt_degreeCount p hp pZeros
        (hNodupFilter pts _ hNodup) (fun x hx => of_decide_eq_true (mem_of_mem_listFilter hx).2)
      have hQLt := nodup_zeros_length_lt_degreeCount q hq qZeros
        (hNodupFilter pts _ hNodup) (fun x hx => of_decide_eq_true (mem_of_mem_listFilter hx).2)
      have hLen : pts.length = cnt := by dsimp only [pts]; rw [Map.length_map, Range.Basic.length_range]
      have hLe : cnt ≤ pZeros.length + qZeros.length := hLen ▸ hSub pts hAllPts
      dsimp only [cnt] at hLe
      omega0

/-- Over a characteristic-zero field, if `p` and `q` are nonzero, `(p * q).natDegree = p.natDegree + q.natDegree`. -/
theorem charZero_natDegree_mul {p q : DensePolynomial F}
    (hp : p.isZero = false) (hq : q.isZero = false) :
    (p * q).natDegree = p.natDegree + q.natDegree :=
  DensePolynomial.natDegree_mul hp hq

/-- Over a characteristic-zero field, `g` divides `a * b` and `gcd(g, a) = 1` implies `g` divides `b`. -/
theorem charZero_dvd_right_of_coprime
    {g a b u v q1 : DensePolynomial F}
    (hBez : ∀ x : F, u.eval x * g.eval x + v.eval x * a.eval x = 1)
    (hDvd : ∀ x : F, a.eval x * b.eval x = g.eval x * q1.eval x) :
    ∃ q2 : DensePolynomial F, ∀ x : F, b.eval x = g.eval x * q2.eval x := by
  refine ⟨u * b + v * q1, fun x => ?_⟩
  rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_mul]
  calc
    b.eval x = (u.eval x * g.eval x + v.eval x * a.eval x) * b.eval x := by rw [hBez x, one_mul]
    _ = g.eval x * (u.eval x * b.eval x) + v.eval x * (a.eval x * b.eval x) := by ring1
    _ = g.eval x * (u.eval x * b.eval x) + v.eval x * (g.eval x * q1.eval x) := by rw [hDvd x]
    _ = g.eval x * (u.eval x * b.eval x + v.eval x * q1.eval x) := by ring1

end CharZeroPoly

/-! ### Operator evaluation `evalOp σ f v` -/

section EvalOp

variable {F : Type*} [ExplicitField F] [DecidableEq F]
variable {d : Nat} {E : FinAlgebra F d}

omit [DecidableEq F] in
private theorem iterateHom_succ_right (σ : AlgHom E E) :
    (k : Nat) → (x : AlgElem E) → iterateHom σ (k + 1) x = iterateHom σ k (σ.toFun x)
  | 0, _ => rfl
  | k + 1, x => by
      change σ.toFun (iterateHom σ (k + 1) x) = σ.toFun (iterateHom σ k (σ.toFun x))
      rw [iterateHom_succ_right σ k x]

omit [DecidableEq F] in
private theorem AlgElem.sub_smul (c1 c2 : F) (x : AlgElem E) :
    AlgElem.smul (c1 - c2) x = AlgElem.smul c1 x - AlgElem.smul c2 x := by
  apply AlgElem.ext; intro i
  rw [AlgElem.smul_val, vecSmul_apply, AlgElem.sub_val, vecSub_apply,
    AlgElem.smul_val, vecSmul_apply, AlgElem.smul_val, vecSmul_apply]; ring1

/-- Horner evaluation of a descending coefficient list at an `F`-algebra endomorphism `σ` applied to `v`. -/
@[expose] def evalOpCoeffs (σ : AlgHom E E) (cs : List F) (v : AlgElem E) : AlgElem E :=
  cs.foldl (fun acc c => σ.toFun acc + AlgElem.smul c v) 0

/-- Operator evaluation `f(σ)(v)` for a dense polynomial `f ∈ F[X]` and `σ : AlgHom E E`. -/
@[expose] def evalOp (σ : AlgHom E E) (f : DensePolynomial F) (v : AlgElem E) : AlgElem E :=
  evalOpCoeffs σ f.coeffs v

omit [DecidableEq F] in
private theorem foldl_evalOp_expansion (σ : AlgHom E E) (v : AlgElem E) :
    ∀ (cs : List F) (acc : AlgElem E),
      cs.foldl (fun a c => σ.toFun a + AlgElem.smul c v) acc =
        iterateHom σ cs.length acc + evalOpCoeffs σ cs v
  | [], acc => by
      change acc = acc + 0
      rw [add_zero]
  | c :: cs, acc => by
      change cs.foldl (fun a b => σ.toFun a + AlgElem.smul b v) (σ.toFun acc + AlgElem.smul c v) =
        iterateHom σ (cs.length + 1) acc +
          cs.foldl (fun a b => σ.toFun a + AlgElem.smul b v) (σ.toFun 0 + AlgElem.smul c v)
      rw [foldl_evalOp_expansion σ v cs (σ.toFun acc + AlgElem.smul c v),
        foldl_evalOp_expansion σ v cs (σ.toFun 0 + AlgElem.smul c v),
        σ.map_zero, zero_add, iterateHom_add_elem σ cs.length, iterateHom_succ_right σ cs.length acc,
        add_assoc]

omit [DecidableEq F] in
theorem evalOpCoeffs_cons_zero (σ : AlgHom E E) (cs : List F) (v : AlgElem E) :
    evalOpCoeffs σ (0 :: cs) v = evalOpCoeffs σ cs v := by
  change cs.foldl (fun a b => σ.toFun a + AlgElem.smul b v) (σ.toFun 0 + AlgElem.smul 0 v) = _
  rw [σ.map_zero, AlgElem.zero_smul, add_zero]
  rfl

omit [DecidableEq F] in
theorem evalOpCoeffs_cons_expansion (σ : AlgHom E E) (a : F) (cs : List F) (v : AlgElem E) :
    evalOpCoeffs σ (a :: cs) v =
      AlgElem.smul a (iterateHom σ cs.length v) + evalOpCoeffs σ cs v := by
  change cs.foldl (fun acc b => σ.toFun acc + AlgElem.smul b v) (σ.toFun 0 + AlgElem.smul a v) = _
  rw [σ.map_zero, zero_add, foldl_evalOp_expansion σ v cs (AlgElem.smul a v), iterateHom_smul_elem]

theorem evalOpCoeffs_dropWhile_zero (σ : AlgHom E E) (cs : List F) (v : AlgElem E) :
    evalOpCoeffs σ (cs.dropWhile (· = 0)) v = evalOpCoeffs σ cs v := by
  induction cs with
  | nil => rfl
  | cons a as ih =>
      by_cases h0 : a = 0
      · subst h0
        rw [DropWhile.cons_of_true (fun x : F => decide (x = 0)) 0 as (decide_eq_true rfl),
          ih, evalOpCoeffs_cons_zero]
      · rw [DropWhile.cons_of_false (fun x : F => decide (x = 0)) a as (decide_eq_false h0)]

/-- Leading-zero normalization preserves `evalOp`. -/
theorem evalOp_normalize (σ : AlgHom E E) (f : DensePolynomial F) (v : AlgElem E) :
    evalOp σ f.normalize v = evalOp σ f v :=
  evalOpCoeffs_dropWhile_zero σ f.coeffs v

omit [DecidableEq F] in
theorem evalOp_zero (σ : AlgHom E E) (v : AlgElem E) :
    evalOp σ (0 : DensePolynomial F) v = 0 := rfl

omit [DecidableEq F] in
theorem evalOp_constant (σ : AlgHom E E) (c : F) (v : AlgElem E) :
    evalOp σ (DensePolynomial.constant c) v = AlgElem.smul c v := by
  change σ.toFun 0 + AlgElem.smul c v = AlgElem.smul c v
  rw [σ.map_zero, zero_add]

theorem evalOp_eq_zero_of_isZero (σ : AlgHom E E) {f : DensePolynomial F}
    (hf : f.isZero = true) (v : AlgElem E) : evalOp σ f v = 0 := by
  rw [← evalOp_normalize, DensePolynomial.normalize_eq_zero_of_isZero hf]; rfl

omit [DecidableEq F] in
theorem evalOp_zero_vec (σ : AlgHom E E) (f : DensePolynomial F) :
    evalOp σ f 0 = 0 := by
  have hGo : ∀ cs : List F, evalOpCoeffs σ cs (0 : AlgElem E) = 0 := by
    intro cs
    induction cs with
    | nil => rfl
    | cons a as ih =>
        rw [evalOpCoeffs_cons_expansion, iterateHom_zero_elem, AlgElem.smul_zero, zero_add, ih]
  exact hGo f.coeffs

omit [DecidableEq F] in
private theorem evalOpCoeffs_replicate_zero_append (σ : AlgHom E E) (n : Nat) (cs : List F)
    (v : AlgElem E) : evalOpCoeffs σ (List.replicate n 0 ++ cs) v = evalOpCoeffs σ cs v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, evalOpCoeffs_cons_zero, ih]

omit [DecidableEq F] in
private theorem foldl_evalOp_zipWith_add (σ : AlgHom E E) (v : AlgElem E) :
    ∀ (as bs : List F) (accA accB : AlgElem E), as.length = bs.length →
      (List.zipWith (· + ·) as bs).foldl (fun a c => σ.toFun a + AlgElem.smul c v) (accA + accB) =
        as.foldl (fun a c => σ.toFun a + AlgElem.smul c v) accA +
          bs.foldl (fun a c => σ.toFun a + AlgElem.smul c v) accB
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | a :: as, b :: bs, accA, accB, h => by
      have hTail : as.length = bs.length := Nat.succ.inj h
      change (List.zipWith (· + ·) as bs).foldl _ (σ.toFun (accA + accB) + AlgElem.smul (a + b) v) =
        as.foldl _ (σ.toFun accA + AlgElem.smul a v) + bs.foldl _ (σ.toFun accB + AlgElem.smul b v)
      have hStep : σ.toFun (accA + accB) + AlgElem.smul (a + b) v =
          (σ.toFun accA + AlgElem.smul a v) + (σ.toFun accB + AlgElem.smul b v) := by
        rw [σ.map_add, AlgElem.add_smul]; ring1
      rw [hStep]
      exact foldl_evalOp_zipWith_add σ v as bs _ _ hTail

/-- Operator evaluation distributes over polynomial addition. -/
theorem evalOp_add (σ : AlgHom E E) (f g : DensePolynomial F) (v : AlgElem E) :
    evalOp σ (f + g) v = evalOp σ f v + evalOp σ g v := by
  change evalOp σ (DensePolynomial.add f g) v = _
  unfold DensePolynomial.add
  rw [evalOp_normalize]
  let n := max f.coeffs.length g.coeffs.length
  let ps := DensePolynomial.padLeft (n - f.coeffs.length) f.coeffs
  let qs := DensePolynomial.padLeft (n - g.coeffs.length) g.coeffs
  have hLen : ps.length = qs.length := by
    dsimp only [ps, qs, DensePolynomial.padLeft]
    rw [Append.length_append, Append.length_append, Replicate.length_replicate,
      Replicate.length_replicate, Nat.add_comm (n - f.coeffs.length),
      Subtraction.add_sub_of_le (Order.le_max_left _ _),
      Nat.add_comm (n - g.coeffs.length),
      Subtraction.add_sub_of_le (Order.le_max_right _ _)]
  have hZip := foldl_evalOp_zipWith_add σ v ps qs 0 0 hLen
  rw [add_zero] at hZip
  change evalOpCoeffs σ (List.zipWith (· + ·) ps qs) v = _
  exact hZip.trans (congrArg₂ (· + ·)
    (evalOpCoeffs_replicate_zero_append σ _ _ v)
    (evalOpCoeffs_replicate_zero_append σ _ _ v))

omit [DecidableEq F] in
private theorem foldl_evalOp_map_scale (σ : AlgHom E E) (c : F) (v : AlgElem E) :
    ∀ (cs : List F) (acc : AlgElem E),
      (cs.map (c * ·)).foldl (fun a b => σ.toFun a + AlgElem.smul b v) (AlgElem.smul c acc) =
        AlgElem.smul c (cs.foldl (fun a b => σ.toFun a + AlgElem.smul b v) acc)
  | [], _ => rfl
  | a :: as, acc => by
      change (as.map (c * ·)).foldl _ (σ.toFun (AlgElem.smul c acc) + AlgElem.smul (c * a) v) =
        AlgElem.smul c (as.foldl _ (σ.toFun acc + AlgElem.smul a v))
      have hStep : σ.toFun (AlgElem.smul c acc) + AlgElem.smul (c * a) v =
          AlgElem.smul c (σ.toFun acc + AlgElem.smul a v) := by
        rw [σ.map_smul, AlgElem.smul_add, AlgElem.smul_smul]
      rw [hStep]
      exact foldl_evalOp_map_scale σ c v as (σ.toFun acc + AlgElem.smul a v)

/-- Operator evaluation commutes with scalar multiplication of polynomials. -/
theorem evalOp_scale (σ : AlgHom E E) (c : F) (f : DensePolynomial F) (v : AlgElem E) :
    evalOp σ (DensePolynomial.scale c f) v = AlgElem.smul c (evalOp σ f v) := by
  unfold DensePolynomial.scale
  rw [evalOp_normalize]
  have h := foldl_evalOp_map_scale σ c v f.coeffs 0
  rw [AlgElem.smul_zero] at h
  exact h

/-- Operator evaluation commutes with negation of polynomials. -/
theorem evalOp_neg (σ : AlgHom E E) (f : DensePolynomial F) (v : AlgElem E) :
    evalOp σ (-f) v = -evalOp σ f v := by
  have hNeg : -f = DensePolynomial.scale (-1 : F) f := by
    apply DensePolynomial.ext
    rw [DensePolynomial.neg_coeffs]
    change f.normalize.coeffs.map (-·) = (DensePolynomial.scale (-1 : F) f).coeffs
    rw [← DensePolynomial.scale_normalize (-1 : F) f]
    unfold DensePolynomial.scale
    have hMap : f.normalize.coeffs.map ((-1 : F) * ·) = f.normalize.coeffs.map (-·) := by
      have hM : ∀ cs : List F, cs.map ((-1 : F) * ·) = cs.map (-·) := by
        intro cs
        induction cs with
        | nil => rfl
        | cons a as ih =>
            rw [List.map_cons, List.map_cons, ih]
            exact congrArg (· :: _) (by ring1)
      exact hM f.normalize.coeffs
    rw [hMap]
    have hNorm : (DensePolynomial.normalize ⟨f.normalize.coeffs.map (-·)⟩).coeffs =
        f.normalize.coeffs.map (-·) := by
      have hNegEq : (-f).coeffs = f.normalize.coeffs.map (-·) := DensePolynomial.neg_coeffs f
      have hEq := congrArg DensePolynomial.coeffs (DensePolynomial.normalize_neg f)
      rw [hNegEq] at hEq
      have hSub : (⟨f.normalize.coeffs.map (-·)⟩ : DensePolynomial F) = -f :=
        DensePolynomial.ext hNegEq.symm
      rw [hSub]; exact hEq
    exact hNorm.symm
  rw [hNeg, evalOp_scale]
  apply AlgElem.ext; intro i
  rw [AlgElem.smul_val, vecSmul_apply, AlgElem.neg_val, vecNeg_apply]; ring1

/-- Operator evaluation distributes over polynomial subtraction. -/
theorem evalOp_sub (σ : AlgHom E E) (f g : DensePolynomial F) (v : AlgElem E) :
    evalOp σ (f - g) v = evalOp σ f v - evalOp σ g v := by
  change evalOp σ (f + -g) v = _
  rw [evalOp_add, evalOp_neg]; ring1

omit [DecidableEq F] in
private theorem evalOpCoeffs_append_replicate_zero (σ : AlgHom E E) (cs : List F) (n : Nat)
    (v : AlgElem E) :
    evalOpCoeffs σ (cs ++ List.replicate n 0) v = iterateHom σ n (evalOpCoeffs σ cs v) := by
  unfold evalOpCoeffs
  rw [Fold.foldl_append]
  have hRep : ∀ (k : Nat) (acc : AlgElem E),
      (List.replicate k 0).foldl (fun a c => σ.toFun a + AlgElem.smul c v) acc =
        iterateHom σ k acc := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro acc
        rw [List.replicate_succ]
        change (List.replicate k 0).foldl _ (σ.toFun acc + AlgElem.smul 0 v) =
          iterateHom σ (k + 1) acc
        rw [AlgElem.zero_smul, add_zero, ih, iterateHom_succ_right]
  exact hRep n _

/-- Shifting a polynomial by `n` composes operator evaluation with `σ^n`. -/
theorem evalOp_shift (σ : AlgHom E E) (n : Nat) (f : DensePolynomial F) (v : AlgElem E) :
    evalOp σ (DensePolynomial.shift n f) v = iterateHom σ n (evalOp σ f v) := by
  unfold DensePolynomial.shift
  cases hZ : f.isZero with
  | true =>
      rw [ite_eq_left rfl, evalOp_zero, evalOp_eq_zero_of_isZero σ hZ, iterateHom_zero_elem]
  | false =>
      rw [ite_eq_right (fun h => Bool.noConfusion h)]
      change evalOpCoeffs σ (f.normalize.coeffs ++ List.replicate n 0) v = _
      rw [evalOpCoeffs_append_replicate_zero]
      exact congrArg (iterateHom σ n) (evalOp_normalize σ f v)

private theorem evalOp_foldl_mul (σ : AlgHom E E) (g : DensePolynomial F) (v : AlgElem E) :
    ∀ (cs : List F) (acc : DensePolynomial F),
      evalOp σ (cs.foldl (fun a c => DensePolynomial.shift 1 a + DensePolynomial.scale c g) acc) v =
        cs.foldl (fun a c => σ.toFun a + AlgElem.smul c (evalOp σ g v)) (evalOp σ acc v)
  | [], _ => rfl
  | c :: cs, acc => by
      change evalOp σ (cs.foldl _ (DensePolynomial.shift 1 acc + DensePolynomial.scale c g)) v =
        cs.foldl _ (σ.toFun (evalOp σ acc v) + AlgElem.smul c (evalOp σ g v))
      rw [evalOp_foldl_mul σ g v cs, evalOp_add, evalOp_shift, evalOp_scale]
      rfl

/-- Operator evaluation turns polynomial multiplication into operator composition. -/
theorem evalOp_mul (σ : AlgHom E E) (f g : DensePolynomial F) (v : AlgElem E) :
    evalOp σ (f * g) v = evalOp σ f (evalOp σ g v) := by
  change evalOp σ (DensePolynomial.mulPolynomial f g) v = _
  unfold DensePolynomial.mulPolynomial
  rw [evalOp_foldl_mul, evalOp_zero]
  rfl

omit [DecidableEq F] in
/-- Operator evaluation is additive in the vector argument. -/
theorem evalOp_add_vec (σ : AlgHom E E) (f : DensePolynomial F) (v w : AlgElem E) :
    evalOp σ f (v + w) = evalOp σ f v + evalOp σ f w := by
  have hGo : ∀ (cs : List F) (accV accW : AlgElem E),
      cs.foldl (fun a c => σ.toFun a + AlgElem.smul c (v + w)) (accV + accW) =
        cs.foldl (fun a c => σ.toFun a + AlgElem.smul c v) accV +
          cs.foldl (fun a c => σ.toFun a + AlgElem.smul c w) accW := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons c cs ih =>
        intro accV accW
        change cs.foldl _ (σ.toFun (accV + accW) + AlgElem.smul c (v + w)) =
          cs.foldl _ (σ.toFun accV + AlgElem.smul c v) +
            cs.foldl _ (σ.toFun accW + AlgElem.smul c w)
        have hStep : σ.toFun (accV + accW) + AlgElem.smul c (v + w) =
            (σ.toFun accV + AlgElem.smul c v) + (σ.toFun accW + AlgElem.smul c w) := by
          rw [σ.map_add, AlgElem.smul_add]; ring1
        rw [hStep]; exact ih _ _
  have h := hGo f.coeffs 0 0
  rw [add_zero] at h
  exact h

omit [DecidableEq F] in
/-- Operator evaluation commutes with scalar multiplication in the vector argument. -/
theorem evalOp_smul_vec (σ : AlgHom E E) (f : DensePolynomial F) (c : F) (v : AlgElem E) :
    evalOp σ f (AlgElem.smul c v) = AlgElem.smul c (evalOp σ f v) := by
  have hGo : ∀ (cs : List F) (acc : AlgElem E),
      cs.foldl (fun a b => σ.toFun a + AlgElem.smul b (AlgElem.smul c v)) (AlgElem.smul c acc) =
        AlgElem.smul c (cs.foldl (fun a b => σ.toFun a + AlgElem.smul b v) acc) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons b bs ih =>
        intro acc
        change bs.foldl _ (σ.toFun (AlgElem.smul c acc) + AlgElem.smul b (AlgElem.smul c v)) =
          AlgElem.smul c (bs.foldl _ (σ.toFun acc + AlgElem.smul b v))
        have hStep : σ.toFun (AlgElem.smul c acc) + AlgElem.smul b (AlgElem.smul c v) =
            AlgElem.smul c (σ.toFun acc + AlgElem.smul b v) := by
          rw [σ.map_smul, AlgElem.smul_add, AlgElem.smul_smul, AlgElem.smul_smul, mul_comm b c]
        rw [hStep]; exact ih _
  have h := hGo f.coeffs 0
  rw [AlgElem.smul_zero] at h
  exact h

/-- Dense polynomial built from `Fin n` coefficients in ascending degree order. -/
@[expose] def polyOfAscCoeffs {n : Nat} (cs : Fin n → F) : DensePolynomial F :=
  ⟨List.ofFn fun i : Fin n => cs ⟨n - 1 - i.val, by omega0⟩⟩

omit [DecidableEq F] in
theorem evalOp_polyOfAscCoeffs (σ : AlgHom E E) {n : Nat} (cs : Fin n → F) (v : AlgElem E) :
    evalOp σ (polyOfAscCoeffs cs) v = sumFin (fun i : Fin n => AlgElem.smul (cs i) (iterateHom σ i.val v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold polyOfAscCoeffs evalOp
      have hOfFn : List.ofFn (fun i : Fin (n + 1) => cs ⟨n + 1 - 1 - i.val, by omega0⟩) =
          cs ⟨n, Nat.lt_succ_self n⟩ ::
            List.ofFn (fun i : Fin n => cs ⟨n - 1 - i.val, by have := i.isLt; omega0⟩) := by
        rw [OfFn.Basic.ofFn_succ]
        congr 1
        apply OfFn.Basic.ofFn_congr; intro i
        apply congrArg cs; apply Fin.ext
        change n + 1 - 1 - (i.val + 1) = n - 1 - i.val
        omega0
      rw [hOfFn, evalOpCoeffs_cons_expansion, OfFn.Basic.length_ofFn]
      have hTail : evalOpCoeffs σ
          (List.ofFn (fun i : Fin n => cs ⟨n - 1 - i.val, by have := i.isLt; omega0⟩)) v =
          sumFin (fun i : Fin n => AlgElem.smul (cs i.castSucc) (iterateHom σ i.val v)) := by
        exact ih (fun i : Fin n => cs i.castSucc)
      rw [hTail, sumFin_split (left := n) (right := 1), sumFin_succ]
      have hZ0 : sumFin (fun i : Fin 0 =>
          AlgElem.smul (cs (Fin.natAdd n i.succ)) (iterateHom σ (Fin.natAdd n i.succ).val v)) = 0 := rfl
      rw [hZ0, add_zero]
      have hLast : Fin.natAdd n (0 : Fin 1) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.add_zero n)
      rw [hLast, add_comm]
      rfl

/-- The polynomial `X^p - 1` over `F`. -/
@[expose] def polyXPowSubOne (p : Nat) : DensePolynomial F :=
  DensePolynomial.shift p (DensePolynomial.constant 1) - DensePolynomial.constant 1

theorem eval_polyXPowSubOne (p : Nat) (x : F) :
    (polyXPowSubOne p).eval x = x ^ p - 1 := by
  unfold polyXPowSubOne
  rw [DensePolynomial.eval_sub, DensePolynomial.eval_shift, DensePolynomial.eval_constant, one_mul]

theorem evalOp_polyXPowSubOne (σ : AlgHom E E) (p : Nat) (v : AlgElem E) :
    evalOp σ (polyXPowSubOne p) v = iterateHom σ p v - v := by
  unfold polyXPowSubOne
  rw [evalOp_sub, evalOp_shift, evalOp_constant, AlgElem.one_smul]

theorem eval_derivative_shift_one_pow (hF : CharZeroField F) (k : Nat) (x : F) :
    (derivative (DensePolynomial.shift (k + 1) (DensePolynomial.constant (1 : F)))).eval x =
      ((k + 1 : Nat) : F) * x ^ k := by
  induction k with
  | zero =>
      have hS := eval_derivative_shift_one (DensePolynomial.constant (1 : F)) x
      rw [derivative_constant, DensePolynomial.eval_zero, zero_mul, zero_add,
        DensePolynomial.eval_constant] at hS
      rw [hS, pow_zero, mul_one]
      exact ((AddMonoidWithOne.natCast_succ (R := F) 0).trans
        ((congrArg (· + 1) (AddMonoidWithOne.natCast_zero (R := F))).trans (zero_add 1))).symm
  | succ k ih =>
      have hShift : DensePolynomial.shift (k + 2) (DensePolynomial.constant (1 : F)) =
          DensePolynomial.shift 1 (DensePolynomial.shift (k + 1) (DensePolynomial.constant (1 : F))) := by
        apply charZero_normalized_eq_of_eval_eq hF (DensePolynomial.normalize_shift _ _)
          (DensePolynomial.normalize_shift _ _)
        intro y
        rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_shift,
          DensePolynomial.eval_constant, one_mul, one_mul, pow_one, pow_succ]
      have hCast : ((k + 2 : Nat) : F) = ((k + 1 : Nat) : F) + 1 :=
        AddMonoidWithOne.natCast_succ (R := F) (k + 1)
      rw [hShift, eval_derivative_shift_one, ih, DensePolynomial.eval_shift,
        DensePolynomial.eval_constant, one_mul, hCast, pow_succ]; ring1

theorem eval_derivative_polyXPowSubOne (hF : CharZeroField F) {p : Nat} (hp : 1 ≤ p) (x : F) :
    (derivative (polyXPowSubOne p)).eval x = (p : F) * x ^ (p - 1) := by
  cases p with
  | zero => cases hp
  | succ k =>
      unfold polyXPowSubOne
      rw [eval_derivative_sub, derivative_constant, DensePolynomial.eval_zero,
        eval_derivative_shift_one_pow hF k x]
      change ((k + 1 : Nat) : F) * x ^ k - 0 = ((k + 1 : Nat) : F) * x ^ k
      ring1

/-- Over a characteristic-zero field, `X^p - 1` is squarefree: no nonconstant polynomial has `h^2 ∣ X^p - 1`. -/
theorem charZero_polyXPowSubOne_squarefree (hF : CharZeroField F) {p : Nat} (hp : 1 ≤ p)
    {h q : DensePolynomial F}
    (hDiv : ∀ x : F, (polyXPowSubOne p).eval x = h.eval x * (h.eval x * q.eval x)) :
    h.natDegree = 0 ∧ h.isZero = false := by
  have hEqPoly : polyXPowSubOne p = h * (h * q) :=
    charZero_normalized_eq_of_eval_eq hF (DensePolynomial.normalize_sub _ _)
      (DensePolynomial.normalize_mul _ _) (fun x => by
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul]; exact hDiv x)
  have hDeriv : ∀ x : F, (derivative (polyXPowSubOne p)).eval x =
      h.eval x * ((derivative h).eval x * q.eval x + (derivative (h * q)).eval x) := by
    intro x
    rw [hEqPoly, eval_derivative_mul, DensePolynomial.eval_mul]; ring1
  have hConst : ∀ x : F, (p : F) = h.eval x *
      (x * ((derivative h).eval x * q.eval x + (derivative (h * q)).eval x) -
        (p : F) * (h.eval x * q.eval x)) := by
    intro x
    have hD := hDeriv x
    rw [eval_derivative_polyXPowSubOne hF hp x] at hD
    have hXp : x * ((p : F) * x ^ (p - 1)) - (p : F) * (x ^ p - 1) = (p : F) := by
      cases p with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hp)
      | succ k =>
          change x * (((k + 1 : Nat) : F) * x ^ k) - ((k + 1 : Nat) : F) * (x ^ (k + 1) - 1) = _
          rw [pow_succ]; ring1
    calc
      (p : F) = x * ((p : F) * x ^ (p - 1)) - (p : F) * (x ^ p - 1) := hXp.symm
      _ = x * ((p : F) * x ^ (p - 1)) - (p : F) * (polyXPowSubOne p).eval x := by
            rw [eval_polyXPowSubOne]
      _ = x * (h.eval x * ((derivative h).eval x * q.eval x + (derivative (h * q)).eval x)) -
          (p : F) * (h.eval x * (h.eval x * q.eval x)) := by rw [hD, hDiv x]
      _ = h.eval x * _ := by ring1
  let factor : DensePolynomial F :=
    DensePolynomial.shift 1 (derivative h * q + derivative (h * q)) -
      DensePolynomial.scale (p : F) (h * q)
  have hConstPoly : DensePolynomial.constant (p : F) = h * factor := by
    apply charZero_normalized_eq_of_eval_eq hF
      (DensePolynomial.normalize_constant_of_ne (hF p hp))
      (DensePolynomial.normalize_mul h factor)
    intro x
    dsimp only [factor]
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
      DensePolynomial.eval_shift, pow_one, DensePolynomial.eval_add, DensePolynomial.eval_mul,
      DensePolynomial.eval_scale, DensePolynomial.eval_mul]
    calc
      (p : F) = h.eval x *
          (x * ((derivative h).eval x * q.eval x + (derivative (h * q)).eval x) -
            (p : F) * (h.eval x * q.eval x)) := hConst x
      _ = h.eval x * (((derivative h).eval x * q.eval x + (derivative (h * q)).eval x) * x -
          (p : F) * (h.eval x * q.eval x)) := by ring1
  have hNz : h.isZero = false := by
    cases hZ : h.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 := hConst 0
        rw [DensePolynomial.eval_eq_zero_of_isZero hZ, zero_mul] at h0
        exact hF p hp h0
  have hFacNz : factor.isZero = false := by
    cases hZ : factor.isZero with
    | false => rfl
    | true =>
        exfalso
        have h0 := congrArg (fun r : DensePolynomial F => r.eval 0) hConstPoly
        rw [DensePolynomial.eval_constant, DensePolynomial.eval_mul,
          DensePolynomial.eval_eq_zero_of_isZero hZ, mul_zero] at h0
        exact hF p hp h0
  have hDeg := charZero_natDegree_mul hNz hFacNz
  rw [← hConstPoly] at hDeg
  have hCDeg : (DensePolynomial.constant (p : F)).natDegree = 0 := by
    unfold DensePolynomial.natDegree DensePolynomial.degreeCount
    rw [DensePolynomial.normalize_constant_of_ne (hF p hp)]
    rfl
  rw [hCDeg] at hDeg
  exact ⟨by omega0, hNz⟩

end EvalOp

/-! ### Krylov minimal `σ`-annihilator `minPolyOp` -/

section MinPolyOp

variable {F : Type*} [ExplicitField F] [DecidableEq F]

/-- The `p × k` Krylov matrix whose column `j : Fin k` is `(σ^j(v)).val`. -/
@[expose] def krylovMatrix {p : Nat} (ext : CyclicPrimeExt F p)
    (v : AlgElem ext.E.toFinAlgebra) (k : Nat) : Rectangular F p k :=
  Rectangular.ofFn fun i j => (iterateHom ext.sigma j.val v).val i

omit [DecidableEq F] in
theorem krylovMatrix_apply {p : Nat} (ext : CyclicPrimeExt F p)
    (v : AlgElem ext.E.toFinAlgebra) (k : Nat) (cs : Vec F k) :
    Rectangular.apply (krylovMatrix ext v k) cs =
      (sumFin (fun j : Fin k => AlgElem.smul (cs j) (iterateHom ext.sigma j.val v))).val := by
  apply vector_ext; intro i
  rw [Rectangular.apply_at, AlgElem.sumFin_val]
  apply sumFin_congr; intro j
  dsimp only [krylovMatrix]
  rw [Rectangular.ofFn_apply, AlgElem.smul_val, vecSmul_apply, mul_comm]

/-- Boolean equality test on structural vectors using `vecDecidableEq`. -/
@[expose] def vecEqBool {n : Nat} (u v : Vec F n) : Bool :=
  @decide (u = v) (vecDecidableEq u v)

/-- First degree `d ≤ p` where `σ^d(v)` lies in the `F`-span of `v, σ(v), ..., σ^{d-1}(v)`. -/
@[expose] def minPolyDegAux {p : Nat} (ext : CyclicPrimeExt F p)
    (v : AlgElem ext.E.toFinAlgebra) : Nat → Nat → Nat
  | 0, d => d
  | fuel + 1, d =>
      let nf := NormalForm.compute (krylovMatrix ext v d)
      match vecEqBool (nf.cokernelCoordinates (iterateHom ext.sigma d v).val) (vectorOfFn fun _ => 0) with
      | true => d
      | false => minPolyDegAux ext v fuel (d + 1)

private theorem minPolyDegAux_spec {p : Nat} (ext : CyclicPrimeExt F p)
    (v : AlgElem ext.E.toFinAlgebra) :
    ∀ (fuel d : Nat),
      (∀ k, k < d →
        (NormalForm.compute (krylovMatrix ext v k)).cokernelCoordinates (iterateHom ext.sigma k v).val ≠
          vectorOfFn (fun _ => 0)) →
      (∃ m, d ≤ m ∧ m ≤ d + fuel ∧
        (NormalForm.compute (krylovMatrix ext v m)).cokernelCoordinates (iterateHom ext.sigma m v).val =
          vectorOfFn (fun _ => 0)) →
      let r := minPolyDegAux ext v fuel d
      r ≤ d + fuel ∧
      (NormalForm.compute (krylovMatrix ext v r)).cokernelCoordinates (iterateHom ext.sigma r v).val =
        vectorOfFn (fun _ => 0) ∧
      ∀ k, k < r →
        (NormalForm.compute (krylovMatrix ext v k)).cokernelCoordinates (iterateHom ext.sigma k v).val ≠
          vectorOfFn (fun _ => 0)
  | 0, d, hPrev, ⟨m, hm1, hm2, hmEq⟩ => by
      have hEq : m = d := Nat.le_antisymm (Nat.add_zero d ▸ hm2) hm1
      subst hEq
      exact ⟨Nat.le_refl _, hmEq, hPrev⟩
  | fuel + 1, d, hPrev, ⟨m, hm1, hm2, hmEq⟩ => by
      let nf := NormalForm.compute (krylovMatrix ext v d)
      cases hB : vecEqBool (nf.cokernelCoordinates (iterateHom ext.sigma d v).val) (vectorOfFn fun _ => 0) with
      | true =>
          have hCur : nf.cokernelCoordinates (iterateHom ext.sigma d v).val = vectorOfFn (fun _ => 0) :=
            @of_decide_eq_true _ (vecDecidableEq _ _) hB
          have hVal : minPolyDegAux ext v (fuel + 1) d = d := by
            change (match vecEqBool _ _ with | true => d | false => _) = d
            rw [hB]
          refine ⟨?_, ?_, fun k hk => ?_⟩
          · rw [hVal]; exact Nat.le_add_right d (fuel + 1)
          · rw [hVal]; exact hCur
          · rw [hVal] at hk; exact hPrev k hk
      | false =>
          have hCur : nf.cokernelCoordinates (iterateHom ext.sigma d v).val ≠ vectorOfFn (fun _ => 0) :=
            @of_decide_eq_false _ (vecDecidableEq _ _) hB
          have hVal : minPolyDegAux ext v (fuel + 1) d = minPolyDegAux ext v fuel (d + 1) := by
            change (match vecEqBool _ _ with | true => d | false => _) = _
            rw [hB]
          have hRec := minPolyDegAux_spec ext v fuel (d + 1)
            (fun k hk => by
              by_cases hEq : k = d
              · rw [hEq]; exact hCur
              · exact hPrev k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hEq))
            ⟨m,
              by
                by_cases hEq : m = d
                · rw [hEq] at hmEq; exact False.elim (hCur hmEq)
                · exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hm1 (Ne.symm hEq)),
              by rw [Nat.succ_add, ← Nat.add_succ]; exact hm2,
              hmEq⟩
          refine ⟨?_, ?_, fun k hk => ?_⟩
          · rw [hVal]; exact Nat.le_trans hRec.1 (by rw [Nat.succ_add, ← Nat.add_succ])
          · rw [hVal]; exact hRec.2.1
          · rw [hVal] at hk; exact hRec.2.2 k hk

/-- Degree of the minimal `σ`-annihilator of `v`. -/
@[expose] def minPolyDeg {p : Nat} (ext : CyclicPrimeExt F p) (v : AlgElem ext.E.toFinAlgebra) : Nat :=
  minPolyDegAux ext v p 0

theorem minPolyDeg_spec {p : Nat} (ext : CyclicPrimeExt F p) (v : AlgElem ext.E.toFinAlgebra) :
    minPolyDeg ext v ≤ p ∧
    (NormalForm.compute (krylovMatrix ext v (minPolyDeg ext v))).cokernelCoordinates
        (iterateHom ext.sigma (minPolyDeg ext v) v).val = vectorOfFn (fun _ => 0) ∧
    ∀ k, k < minPolyDeg ext v →
      (NormalForm.compute (krylovMatrix ext v k)).cokernelCoordinates (iterateHom ext.sigma k v).val ≠
        vectorOfFn (fun _ => 0) := by
  have hAtP : (NormalForm.compute (krylovMatrix ext v p)).cokernelCoordinates
      (iterateHom ext.sigma p v).val = vectorOfFn (fun _ => 0) := by
    apply ((NormalForm.compute (krylovMatrix ext v p)).image_iff _).mp
    refine ⟨unitVec ⟨0, ext.pPrime.pos⟩, ?_⟩
    rw [krylovMatrix_apply]
    apply congrArg AlgElem.val
    rw [ext.sigma_pow_p v]
    calc
      sumFin (fun j : Fin p => AlgElem.smul (unitVec ⟨0, ext.pPrime.pos⟩ j) (iterateHom ext.sigma j.val v))
          = sumFin (fun j : Fin p => if j = ⟨0, ext.pPrime.pos⟩ then v else 0) := by
            apply sumFin_congr; intro j
            rw [unitVec_apply]
            by_cases hj : j = ⟨0, ext.pPrime.pos⟩
            · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl, AlgElem.one_smul]; rfl
            · rw [ite_eq_right hj, ite_eq_right hj, AlgElem.zero_smul]
      _ = v := sumFin_ite_eq ⟨0, ext.pPrime.pos⟩ (fun _ => v)
  have h := minPolyDegAux_spec ext v p 0 (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    ⟨p, Nat.zero_le p, by rw [Nat.zero_add], hAtP⟩
  have h1 : minPolyDeg ext v ≤ p := by
    change minPolyDegAux ext v p 0 ≤ p
    have hLe := h.1
    rw [Nat.zero_add] at hLe
    exact hLe
  exact ⟨h1, h.2.1, h.2.2⟩

/-- Monic minimal `σ`-annihilator polynomial `μ_v ∈ F[X]` of `v ∈ ext.E`. -/
@[expose] def minPolyOp {p : Nat} (ext : CyclicPrimeExt F p) (v : AlgElem ext.E.toFinAlgebra) :
    DensePolynomial F :=
  let d := minPolyDeg ext v
  let nf := NormalForm.compute (krylovMatrix ext v d)
  let cs := nf.imagePreimage (nf.imageCoordinates (iterateHom ext.sigma d v).val)
  DensePolynomial.shift d (DensePolynomial.constant 1) - polyOfAscCoeffs (fun j : Fin d => cs j)

theorem minPolyOp_normalize {p : Nat} (ext : CyclicPrimeExt F p) (v : AlgElem ext.E.toFinAlgebra) :
    (minPolyOp ext v).normalize = minPolyOp ext v :=
  DensePolynomial.normalize_sub _ _

theorem minPolyOp_degree (hF : CharZeroField F) {p : Nat} (ext : CyclicPrimeExt F p)
    (v : AlgElem ext.E.toFinAlgebra) :
    (minPolyOp ext v).isZero = false ∧
    (minPolyOp ext v).natDegree = minPolyDeg ext v ∧
    (minPolyOp ext v).leadingCoeff = 1 := by
  have h1Ne : (1 : F) ≠ 0 := one_ne_zero_of_charZero hF
  let d := minPolyDeg ext v
  let nf := NormalForm.compute (krylovMatrix ext v d)
  let cs := nf.imagePreimage (nf.imageCoordinates (iterateHom ext.sigma d v).val)
  let q := polyOfAscCoeffs (fun j : Fin d => cs j)
  let s := DensePolynomial.shift d (DensePolynomial.constant (1 : F))
  have hS : s.coeffs = (1 : F) :: List.replicate d 0 := by
    dsimp only [s]
    unfold DensePolynomial.shift
    have h1Nz : (DensePolynomial.constant (1 : F)).isZero = false := by
      unfold DensePolynomial.isZero
      rw [DensePolynomial.normalize_constant_of_ne h1Ne]; rfl
    rw [ite_eq_right (by rw [h1Nz]; intro h; exact Bool.noConfusion h),
      DensePolynomial.normalize_constant_of_ne h1Ne]
    rfl
  have hNegQLen : (-q).coeffs.length ≤ d := by
    have h1 : (-q).coeffs.length = (-q).degreeCount := by
      unfold DensePolynomial.degreeCount; rw [DensePolynomial.normalize_neg]
    rw [h1, DensePolynomial.degreeCount_neg]
    exact (DensePolynomial.degreeCount_le_coeffs_length q).trans (by
      dsimp only [q, polyOfAscCoeffs]; rw [OfFn.Basic.length_ofFn])
  have hLenLt : (-q).coeffs.length < s.coeffs.length := by
    rw [hS, List.length_cons, Replicate.length_replicate]
    exact Nat.lt_succ_of_le hNegQLen
  have hSLen : s.coeffs.length = d + 1 := by
    rw [hS, List.length_cons, Replicate.length_replicate]
  have hSubCoeffs : ∃ bs : List F, (s - q).coeffs = (1 : F) :: bs ∧ bs.length = d := by
    let tail := List.zipWith (· + ·) (List.replicate d 0)
      (List.replicate (s.coeffs.length - (-q).coeffs.length - 1) 0 ++ (-q).coeffs)
    refine ⟨tail, ?_, ?_⟩
    · change (DensePolynomial.add s (-q)).coeffs = (1 : F) :: tail
      unfold DensePolynomial.add
      dsimp only
      have hMax : max s.coeffs.length (-q).coeffs.length = s.coeffs.length := by
        change (if s.coeffs.length ≤ (-q).coeffs.length then (-q).coeffs.length else s.coeffs.length) = _
        rw [ite_eq_right (Nat.not_le_of_gt hLenLt)]
      have hPadPos : 1 ≤ s.coeffs.length - (-q).coeffs.length := Nat.sub_pos_of_lt hLenLt
      have hPadEq : s.coeffs.length - (-q).coeffs.length = (s.coeffs.length - (-q).coeffs.length - 1) + 1 :=
        (Nat.sub_add_cancel hPadPos).symm
      have hPadQ : DensePolynomial.padLeft (s.coeffs.length - (-q).coeffs.length) (-q).coeffs =
          0 :: (List.replicate (s.coeffs.length - (-q).coeffs.length - 1) 0 ++ (-q).coeffs) := by
        unfold DensePolynomial.padLeft
        conv_lhs => rw [hPadEq]
        rw [List.replicate_succ, List.cons_append]
      have hPadS : DensePolynomial.padLeft 0 s.coeffs = (1 : F) :: List.replicate d 0 := by
        unfold DensePolynomial.padLeft; rw [List.replicate_zero, List.nil_append, hS]
      rw [hMax, Nat.sub_self, hPadS, hPadQ, List.zipWith_cons_cons, add_zero]
      change ((1 : F) :: tail).dropWhile (· = 0) = (1 : F) :: tail
      exact DropWhile.cons_of_false (fun x : F => decide (x = 0)) 1 tail (decide_eq_false h1Ne)
    · dsimp only [tail]
      have hRightLen : (List.replicate (s.coeffs.length - (-q).coeffs.length - 1) 0 ++ (-q).coeffs).length = d := by
        rw [Append.length_append, Replicate.length_replicate, hSLen]
        omega0
      have hSameLen : (List.replicate d (0 : F)).length =
          (List.replicate (s.coeffs.length - (-q).coeffs.length - 1) 0 ++ (-q).coeffs).length :=
        (Replicate.length_replicate d 0).trans hRightLen.symm
      exact (Zip.length_zipWith_of_length_eq (· + ·) _ _ hSameLen).trans (Replicate.length_replicate d 0)
  obtain ⟨bs, hCoeffs, hBsLen⟩ := hSubCoeffs
  have hNorm : (minPolyOp ext v).normalize.coeffs = (1 : F) :: bs := by
    rw [minPolyOp_normalize]; exact hCoeffs
  refine ⟨?_, ?_, ?_⟩
  · unfold DensePolynomial.isZero; rw [hNorm]; rfl
  · unfold DensePolynomial.natDegree DensePolynomial.degreeCount
    rw [hNorm, List.length_cons, hBsLen]; rfl
  · unfold DensePolynomial.leadingCoeff; rw [hNorm]; rfl

theorem evalOp_minPolyOp {p : Nat} (ext : CyclicPrimeExt F p) (v : AlgElem ext.E.toFinAlgebra) :
    evalOp ext.sigma (minPolyOp ext v) v = 0 := by
  let d := minPolyDeg ext v
  let nf := NormalForm.compute (krylovMatrix ext v d)
  let cs := nf.imagePreimage (nf.imageCoordinates (iterateHom ext.sigma d v).val)
  have hCok := (minPolyDeg_spec ext v).2.1
  have hPre : Rectangular.apply (krylovMatrix ext v d) cs = (iterateHom ext.sigma d v).val :=
    (nf.matrix_imagePreimage _).trans (nf.imageVector_coordinates _ hCok)
  rw [krylovMatrix_apply] at hPre
  have hEq : sumFin (fun j : Fin d => AlgElem.smul (cs j) (iterateHom ext.sigma j.val v)) =
      iterateHom ext.sigma d v := AlgElem.ext_val hPre
  change evalOp ext.sigma (DensePolynomial.shift d (DensePolynomial.constant 1) -
    polyOfAscCoeffs (fun j : Fin d => cs j)) v = 0
  rw [evalOp_sub, evalOp_shift, evalOp_constant, AlgElem.one_smul, evalOp_polyOfAscCoeffs, hEq]
  ring1

/-- Every polynomial annihilating `v` under `σ` is divisible by `minPolyOp ext v`. -/
theorem minPolyOp_dvd_of_evalOp_zero (hF : CharZeroField F) {p : Nat} (ext : CyclicPrimeExt F p)
    (v : AlgElem ext.E.toFinAlgebra) {f : DensePolynomial F}
    (hf : evalOp ext.sigma f v = 0) :
    (DensePolynomial.divMod f (minPolyOp ext v)).remainder = 0 ∧
    f.normalize = minPolyOp ext v * (DensePolynomial.divMod f (minPolyOp ext v)).quotient := by
  let μ := minPolyOp ext v
  let div := DensePolynomial.divMod f μ
  have hMuNz : μ.isZero = false := (minPolyOp_degree hF ext v).1
  have hMuDeg : μ.natDegree = minPolyDeg ext v := (minPolyOp_degree hF ext v).2.1
  have hEq := charZero_divMod_eq hF f μ
  have hRemZeroEval : evalOp ext.sigma div.remainder v = 0 := by
    have h1 := congrArg (fun g => evalOp ext.sigma g v) hEq
    rw [evalOp_add, evalOp_normalize, hf] at h1
    have h0 : evalOp ext.sigma (μ * div.quotient) v = 0 := by
      rw [charZero_poly_mul_comm hF μ div.quotient, evalOp_mul, evalOp_minPolyOp, evalOp_zero_vec]
    rw [h0, add_zero] at h1
    exact h1
  have hRemZ : div.remainder.isZero = true := by
    cases hRZ : div.remainder.isZero with
    | true => rfl
    | false =>
        exfalso
        have hCntLt := DensePolynomial.divMod_remainder_degreeCount_lt f μ hMuNz
        have hMuCnt : μ.degreeCount = minPolyDeg ext v + 1 := by
          rw [← DensePolynomial.natDegree_add_one_eq_degreeCount hMuNz, hMuDeg]
        have hRCnt : div.remainder.degreeCount = div.remainder.natDegree + 1 :=
          (DensePolynomial.natDegree_add_one_eq_degreeCount hRZ).symm
        let m := div.remainder.natDegree
        have hmLt : m < minPolyDeg ext v := by
          change div.remainder.natDegree < minPolyDeg ext v
          have h1 : div.remainder.natDegree + 1 < minPolyDeg ext v + 1 := by
            rw [← hRCnt, ← hMuCnt]; exact hCntLt
          exact Nat.lt_of_succ_lt_succ h1
        have hRNorm : div.remainder.normalize = div.remainder :=
          DensePolynomial.divMod_remainder_normalize f μ
        have hRLen : div.remainder.coeffs.length = m + 1 := by
          have hC : div.remainder.degreeCount = div.remainder.coeffs.length := by
            unfold DensePolynomial.degreeCount; rw [hRNorm]
          exact hC.symm.trans hRCnt
        cases hRCs : div.remainder.coeffs with
        | nil => rw [hRCs] at hRLen; exact Nat.noConfusion hRLen
        | cons lead tail =>
            have hTailLen : tail.length = m := by
              rw [hRCs, List.length_cons] at hRLen; exact Nat.succ.inj hRLen
            have hLeadNe : lead ≠ 0 := by
              have hL := DensePolynomial.leadingCoeff_ne_zero hRZ
              unfold DensePolynomial.leadingCoeff at hL
              rw [hRNorm, hRCs] at hL; exact hL
            have hExpand : evalOp ext.sigma div.remainder v =
                AlgElem.smul lead (iterateHom ext.sigma m v) + evalOpCoeffs ext.sigma tail v := by
              unfold evalOp; rw [hRCs, evalOpCoeffs_cons_expansion, hTailLen]
            rw [hRemZeroEval] at hExpand
            have hTailSum : ∃ cs : Vec F m,
                evalOpCoeffs ext.sigma tail v =
                  sumFin (fun j : Fin m => AlgElem.smul (cs j) (iterateHom ext.sigma j.val v)) := by
              let rec go : (k : Nat) → (ls : List F) → ls.length = k →
                  ∃ cs : Vec F k, evalOpCoeffs ext.sigma ls v =
                    sumFin (fun j : Fin k => AlgElem.smul (cs j) (iterateHom ext.sigma j.val v))
                | 0, [], _ => ⟨vectorOfFn fun i => Fin.elim0 i, rfl⟩
                | 0, _ :: _, h => Nat.noConfusion h
                | _ + 1, [], h => Nat.noConfusion h
                | k + 1, a :: as, h => by
                    have hT := Nat.succ.inj h
                    obtain ⟨csT, hCsT⟩ := go k as hT
                    refine ⟨vectorOfFn (fun j : Fin (k + 1) =>
                      if hJ : j.val < k then csT ⟨j.val, hJ⟩ else a), ?_⟩
                    rw [evalOpCoeffs_cons_expansion, hT, hCsT,
                      sumFin_split (left := k) (right := 1), sumFin_succ]
                    have hZ0 : sumFin (fun i : Fin 0 => AlgElem.smul
                        ((vectorOfFn fun j : Fin (k + 1) =>
                          if hJ : j.val < k then csT ⟨j.val, hJ⟩ else a) (Fin.natAdd k i.succ))
                        (iterateHom ext.sigma (Fin.natAdd k i.succ).val v)) = 0 := rfl
                    rw [hZ0, add_zero]
                    have hLast : Fin.natAdd k (0 : Fin 1) = ⟨k, Nat.lt_succ_self k⟩ :=
                      Fin.ext (Nat.add_zero k)
                    rw [hLast, vectorOfFn_apply, dite_eq_right (Nat.lt_irrefl k),
                      add_comm (AlgElem.smul a (iterateHom ext.sigma k v))]
                    apply congrArg (· + AlgElem.smul a (iterateHom ext.sigma k v))
                    apply sumFin_congr; intro j
                    have hLtJ : (Fin.castAdd 1 j).val < k := j.isLt
                    rw [vectorOfFn_apply, dite_eq_left hLtJ]; rfl
              exact go m tail hTailLen
            obtain ⟨cs, hCs⟩ := hTailSum
            let coeffs : Vec F m := vectorOfFn fun j => -(lead⁻¹ * cs j)
            have hInSpan : Rectangular.apply (krylovMatrix ext v m) coeffs =
                (iterateHom ext.sigma m v).val := by
              rw [krylovMatrix_apply]
              apply congrArg AlgElem.val
              have hNeg : AlgElem.smul lead (iterateHom ext.sigma m v) = -evalOpCoeffs ext.sigma tail v := by
                calc
                  AlgElem.smul lead (iterateHom ext.sigma m v) =
                      (AlgElem.smul lead (iterateHom ext.sigma m v) + evalOpCoeffs ext.sigma tail v) -
                        evalOpCoeffs ext.sigma tail v := by ring1
                  _ = 0 - evalOpCoeffs ext.sigma tail v := by rw [← hExpand]
                  _ = -evalOpCoeffs ext.sigma tail v := by ring1
              have hScaled := congrArg (AlgElem.smul lead⁻¹) hNeg
              rw [AlgElem.smul_smul, mul_comm lead⁻¹ lead, ExplicitField.mul_inv_cancel _ hLeadNe,
                AlgElem.one_smul, hCs] at hScaled
              rw [hScaled, ← sumFin_neg, AlgElem.smul_sumFin]
              apply sumFin_congr; intro j
              dsimp only [coeffs]; rw [vectorOfFn_apply]
              apply AlgElem.ext; intro i
              rw [AlgElem.smul_val, vecSmul_apply, AlgElem.smul_val, vecSmul_apply,
                AlgElem.neg_val, vecNeg_apply, AlgElem.smul_val, vecSmul_apply]; ring1
            have hCok0 := ((NormalForm.compute (krylovMatrix ext v m)).image_iff _).mp ⟨coeffs, hInSpan⟩
            exact (minPolyDeg_spec ext v).2.2 m hmLt hCok0
  have hRemEq0 : div.remainder = 0 := by
    rw [← DensePolynomial.divMod_remainder_normalize f μ]
    exact DensePolynomial.normalize_eq_zero_of_isZero hRemZ
  refine ⟨hRemEq0, ?_⟩
  rw [hRemEq0, DensePolynomial.zero_add_normalize, DensePolynomial.normalize_mul] at hEq
  exact hEq.symm

/-- `minPolyOp ext v` divides `X^p - 1`. -/
theorem minPolyOp_dvd_polyXPowSubOne (hF : CharZeroField F) {p : Nat} (ext : CyclicPrimeExt F p)
    (v : AlgElem ext.E.toFinAlgebra) :
    ∃ q : DensePolynomial F, ∀ x : F, (polyXPowSubOne p).eval x = (minPolyOp ext v).eval x * q.eval x := by
  have h0 : evalOp ext.sigma (polyXPowSubOne p) v = 0 := by
    rw [evalOp_polyXPowSubOne, ext.sigma_pow_p v]; ring1
  have hDvd := (minPolyOp_dvd_of_evalOp_zero hF ext v h0).2
  refine ⟨(DensePolynomial.divMod (polyXPowSubOne p) (minPolyOp ext v)).quotient, fun x => ?_⟩
  have hE := congrArg (fun g : DensePolynomial F => g.eval x) hDvd
  rw [DensePolynomial.eval_normalize, DensePolynomial.eval_mul] at hE
  exact hE

end MinPolyOp

/-! ### Squarefree Bézout combining and constructive Normal Basis Theorem -/

section CyclicNormalBasis

variable {F : Type*} [ExplicitField F] [DecidableEq F]

/-- Combine two vectors `v, w ∈ E` into a single vector `z = v + g(σ)(w)` whose minimal
`σ`-annihilator is divisible by both `minPolyOp ext v` and `minPolyOp ext w`. -/
def combineMinPoly (hF : CharZeroField F) {p : Nat} (ext : CyclicPrimeExt F p)
    (v w : AlgElem ext.E.toFinAlgebra) :
    { z : AlgElem ext.E.toFinAlgebra //
      (∃ q1 : DensePolynomial F, ∀ x : F, (minPolyOp ext z).eval x = (minPolyOp ext v).eval x * q1.eval x) ∧
      (∃ q2 : DensePolynomial F, ∀ x : F, (minPolyOp ext z).eval x = (minPolyOp ext w).eval x * q2.eval x) } := by
  let μv := minPolyOp ext v
  let μw := minPolyOp ext w
  let bz := extendedGCD μv μw
  let g := bz.gcd
  let b := bz.qFactor
  let w' := evalOp ext.sigma g w
  let z := v + w'
  refine ⟨z, ?_⟩
  have hMuVNz : μv.isZero = false := (minPolyOp_degree hF ext v).1
  have hGNz : g.isZero = false := bz.nonzero (Or.inl hMuVNz)
  have hG_b_coprime : ∃ u1 v1 : DensePolynomial F, ∀ x : F, u1.eval x * g.eval x + v1.eval x * b.eval x = 1 := by
    let bzGB := extendedGCD g b
    obtain ⟨qw, hqw⟩ := minPolyOp_dvd_polyXPowSubOne hF ext w
    have hSq : ∀ x : F, (polyXPowSubOne p).eval x =
        bzGB.gcd.eval x * (bzGB.gcd.eval x * (bzGB.pFactor.eval x * bzGB.qFactor.eval x * qw.eval x)) := by
      intro x
      rw [hqw x, bz.qIdentity x, bzGB.pIdentity x, bzGB.qIdentity x]; ring1
    have hDeg0 := charZero_polyXPowSubOne_squarefree hF ext.pPrime.pos
      (h := bzGB.gcd) (q := bzGB.pFactor * bzGB.qFactor * qw) (fun x => by
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul]; exact hSq x)
    have hConst := DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hDeg0.2 hDeg0.1
    rw [bzGB.normalized] at hConst
    have hLcNe : bzGB.gcd.leadingCoeff ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hDeg0.2
    let invLc := bzGB.gcd.leadingCoeff⁻¹
    refine ⟨DensePolynomial.scale invLc bzGB.left, DensePolynomial.scale invLc bzGB.right, fun x => ?_⟩
    rw [DensePolynomial.eval_scale, DensePolynomial.eval_scale]
    have hId := bzGB.identity x
    rw [hConst, DensePolynomial.eval_constant] at hId
    calc
      invLc * bzGB.left.eval x * g.eval x + invLc * bzGB.right.eval x * b.eval x
          = invLc * (bzGB.left.eval x * g.eval x + bzGB.right.eval x * b.eval x) := by ring1
      _ = invLc * bzGB.gcd.leadingCoeff := by rw [← hId]
      _ = 1 := by rw [mul_comm]; exact ExplicitField.mul_inv_cancel _ hLcNe
  obtain ⟨u1, v1, hBez1⟩ := hG_b_coprime
  have hMuV_b_coprime : ∃ u2 v2 : DensePolynomial F,
      ∀ x : F, u2.eval x * μv.eval x + v2.eval x * b.eval x = 1 := by
    refine ⟨u1 * bz.factorLeft,
      v1 * (bz.factorLeft * bz.pFactor) + bz.factorRight, fun x => ?_⟩
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, bz.pIdentity x]
    have h1 := hBez1 x
    have h2 := bz.factorIdentity x
    calc
      u1.eval x * bz.factorLeft.eval x * (g.eval x * bz.pFactor.eval x) +
          (v1.eval x * (bz.factorLeft.eval x * bz.pFactor.eval x) + bz.factorRight.eval x) * b.eval x
          = (u1.eval x * g.eval x + v1.eval x * b.eval x) *
              (bz.factorLeft.eval x * bz.pFactor.eval x) +
            bz.factorRight.eval x * b.eval x := by ring1
      _ = bz.factorLeft.eval x * bz.pFactor.eval x + bz.factorRight.eval x * b.eval x := by
            rw [h1, one_mul]
      _ = 1 := h2.symm
  obtain ⟨u2, v2, hBez2⟩ := hMuV_b_coprime
  have hBW' : evalOp ext.sigma b w' = 0 := by
    dsimp only [w']
    rw [← evalOp_mul]
    have hEq : (b * g).normalize = μw := by
      apply charZero_normalized_eq_of_eval_eq hF (DensePolynomial.normalize_normalize _)
        (minPolyOp_normalize ext w)
      intro x
      rw [DensePolynomial.eval_normalize, DensePolynomial.eval_mul, bz.qIdentity x, mul_comm]
    rw [← evalOp_normalize, hEq]
    exact evalOp_minPolyOp ext w
  let μz := minPolyOp ext z
  have hDvdV : ∃ q1 : DensePolynomial F, ∀ x : F, μz.eval x = μv.eval x * q1.eval x := by
    have hAnnV : evalOp ext.sigma (b * μz) v = 0 := by
      have hZ0 : evalOp ext.sigma (b * μz) z = 0 := by
        rw [evalOp_mul, evalOp_minPolyOp, evalOp_zero_vec]
      have hW0 : evalOp ext.sigma (b * μz) w' = 0 := by
        rw [charZero_poly_mul_comm hF b μz, evalOp_mul, hBW', evalOp_zero_vec]
      dsimp only [z] at hZ0
      rw [evalOp_add_vec, hW0, add_zero] at hZ0
      exact hZ0
    have hDvd := (minPolyOp_dvd_of_evalOp_zero hF ext v hAnnV).2
    refine charZero_dvd_right_of_coprime
      (q1 := (DensePolynomial.divMod (b * μz) (minPolyOp ext v)).quotient) hBez2 (fun x => ?_)
    have hE := congrArg (fun r : DensePolynomial F => r.eval x) hDvd
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_mul, DensePolynomial.eval_mul] at hE
    exact hE
  have hDvdB : ∃ qb : DensePolynomial F, ∀ x : F, μz.eval x = b.eval x * qb.eval x := by
    have hAnnW' : evalOp ext.sigma (μv * μz) w' = 0 := by
      have hZ0 : evalOp ext.sigma (μv * μz) z = 0 := by
        rw [evalOp_mul, evalOp_minPolyOp, evalOp_zero_vec]
      have hV0 : evalOp ext.sigma (μv * μz) v = 0 := by
        rw [charZero_poly_mul_comm hF μv μz, evalOp_mul, evalOp_minPolyOp, evalOp_zero_vec]
      dsimp only [z] at hZ0
      rw [evalOp_add_vec, hV0, zero_add] at hZ0
      exact hZ0
    have hAnnW : evalOp ext.sigma ((μv * μz) * g) w = 0 := by
      rw [evalOp_mul]; exact hAnnW'
    have hDvd := (minPolyOp_dvd_of_evalOp_zero hF ext w hAnnW).2
    have hMuV_MuZ : ∀ x : F, μv.eval x * μz.eval x =
        b.eval x * (DensePolynomial.divMod ((μv * μz) * g) μw).quotient.eval x := by
      have hEqPoly : μv * μz = b * (DensePolynomial.divMod ((μv * μz) * g) μw).quotient := by
        let qW := (DensePolynomial.divMod ((μv * μz) * g) μw).quotient
        have hDiffZero : ((μv * μz - b * qW) * g).isZero = true := by
          apply charZero_isZero_of_eval_zero hF
          intro x
          rw [DensePolynomial.eval_mul, DensePolynomial.eval_sub, DensePolynomial.eval_mul,
            DensePolynomial.eval_mul]
          have hE := congrArg (fun r : DensePolynomial F => r.eval x) hDvd
          rw [DensePolynomial.eval_normalize, DensePolynomial.eval_mul, DensePolynomial.eval_mul,
            DensePolynomial.eval_mul, bz.qIdentity x] at hE
          calc
            (μv.eval x * μz.eval x - b.eval x * qW.eval x) * g.eval x
                = μv.eval x * μz.eval x * g.eval x - g.eval x * b.eval x * qW.eval x := by ring1
            _ = 0 := by rw [hE]; ring1
        have hSubZ : (μv * μz - b * qW).isZero = true := by
          cases hSZ : (μv * μz - b * qW).isZero with
          | true => rfl
          | false =>
              rw [charZero_poly_mul_eq_zero hF hSZ hGNz] at hDiffZero
              exact Bool.noConfusion hDiffZero
        exact normalized_eq_of_sub_isZero (DensePolynomial.normalize_mul _ _)
          (DensePolynomial.normalize_mul _ _) hSubZ
      intro x
      have hE := congrArg (fun r : DensePolynomial F => r.eval x) hEqPoly
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul] at hE
      exact hE
    have hBez2' : ∀ x : F, v2.eval x * b.eval x + u2.eval x * μv.eval x = 1 :=
      fun x => by rw [add_comm]; exact hBez2 x
    exact charZero_dvd_right_of_coprime hBez2' hMuV_MuZ
  obtain ⟨q1, hq1⟩ := hDvdV
  obtain ⟨qb, hqb⟩ := hDvdB
  have hDvdW : ∃ q2 : DensePolynomial F, ∀ x : F, μz.eval x = μw.eval x * q2.eval x := by
    have hG_dvd_q1 : ∀ x : F, g.eval x * (bz.pFactor.eval x * q1.eval x) = b.eval x * qb.eval x := by
      intro x
      calc
        g.eval x * (bz.pFactor.eval x * q1.eval x) = (g.eval x * bz.pFactor.eval x) * q1.eval x := by ring1
        _ = μv.eval x * q1.eval x := by rw [← bz.pIdentity x]
        _ = μz.eval x := (hq1 x).symm
        _ = b.eval x * qb.eval x := hqb x
    obtain ⟨q2, hq2⟩ := charZero_dvd_right_of_coprime (g := g) (a := b) (b := qb)
      (q1 := bz.pFactor * q1) hBez1 (fun x => by
        rw [DensePolynomial.eval_mul]; exact (hG_dvd_q1 x).symm)
    refine ⟨q2, fun x => ?_⟩
    rw [hqb x, bz.qIdentity x, hq2 x]; ring1
  exact ⟨⟨q1, hq1⟩, hDvdW⟩

omit [DecidableEq F] in
private theorem extractAscCoeffs {p : Nat} (ext : CyclicPrimeExt F p) :
    (k : Nat) → (ls : List F) → ls.length = k →
    ∃ cs : Fin k → F,
      (∀ (a : F) (as : List F), ls = a :: as → ∀ (hLt : as.length < k), cs ⟨as.length, hLt⟩ = a) ∧
      ∀ x : AlgElem ext.E.toFinAlgebra,
        evalOpCoeffs ext.sigma ls x =
          sumFin (fun j : Fin k => AlgElem.smul (cs j) (iterateHom ext.sigma j.val x))
  | 0, [], _ => ⟨fun i => Fin.elim0 i, ⟨fun _ _ h _ => (by cases h), fun _ => rfl⟩⟩
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | k + 1, a :: as, h => by
      have hT := Nat.succ.inj h
      obtain ⟨csT, _, hCsT⟩ := extractAscCoeffs ext k as hT
      refine ⟨fun j => if hJ : j.val < k then csT ⟨j.val, hJ⟩ else a, ?_, ?_⟩
      · intro a' as' hEqL hLt
        have ha' : a = a' := (List.cons.inj hEqL).1
        have has' : as = as' := (List.cons.inj hEqL).2
        subst has'; subst ha'
        have hNotLt : ¬as.length < k := by rw [hT]; exact Nat.lt_irrefl k
        exact dite_eq_right hNotLt
      · intro x
        rw [evalOpCoeffs_cons_expansion, hT, hCsT x,
          sumFin_split (left := k) (right := 1), sumFin_succ]
        have hZ0 : sumFin (fun i : Fin 0 => AlgElem.smul
            (if hJ : (Fin.natAdd k i.succ).val < k then csT ⟨(Fin.natAdd k i.succ).val, hJ⟩ else a)
            (iterateHom ext.sigma (Fin.natAdd k i.succ).val x)) = 0 := rfl
        rw [hZ0, add_zero]
        have hLast : Fin.natAdd k (0 : Fin 1) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.add_zero k)
        rw [hLast]
        dsimp only
        rw [dite_eq_right (Nat.lt_irrefl k), add_comm (AlgElem.smul a (iterateHom ext.sigma k x))]
        apply congrArg (· + AlgElem.smul a (iterateHom ext.sigma k x))
        apply sumFin_congr; intro j
        have hLtJ : (Fin.castAdd 1 j).val < k := j.isLt
        rw [dite_eq_left hLtJ]; rfl

/-- Executable fold across the `F`-basis of `ext.E`, producing a normal basis generator `α ∈ ext.E`. -/
def computeNormalGen (hF : CharZeroField F) {p : Nat} (ext : CyclicPrimeExt F p) :
    { α : AlgElem ext.E.toFinAlgebra // (minPolyOp ext α).natDegree = p } := by
  let rec go : (k : Nat) → k ≤ p →
      { v : AlgElem ext.E.toFinAlgebra //
        ∀ i : Fin p, i.val < k → evalOp ext.sigma (minPolyOp ext v) (AlgElem.basisVec i) = 0 }
    | 0, _ => ⟨0, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    | k + 1, hk => by
        let prev := go k (Nat.le_of_lt hk)
        let cur := combineMinPoly hF ext prev.val (AlgElem.basisVec ⟨k, hk⟩)
        refine ⟨cur.val, fun i hi => ?_⟩
        by_cases hEq : i.val = k
        · have hI : i = ⟨k, hk⟩ := Fin.ext hEq
          rw [hI]
          obtain ⟨q2, hq2⟩ := cur.property.2
          have hPoly : minPolyOp ext cur.val = q2 * minPolyOp ext (AlgElem.basisVec ⟨k, hk⟩) :=
            charZero_normalized_eq_of_eval_eq hF (minPolyOp_normalize ext cur.val)
              (DensePolynomial.normalize_mul _ _) (fun x => by
                rw [DensePolynomial.eval_mul, hq2 x, mul_comm])
          rw [hPoly, evalOp_mul, evalOp_minPolyOp, evalOp_zero_vec]
        · obtain ⟨q1, hq1⟩ := cur.property.1
          have hPoly : minPolyOp ext cur.val = q1 * minPolyOp ext prev.val :=
            charZero_normalized_eq_of_eval_eq hF (minPolyOp_normalize ext cur.val)
              (DensePolynomial.normalize_mul _ _) (fun x => by
                rw [DensePolynomial.eval_mul, hq1 x, mul_comm])
          rw [hPoly, evalOp_mul, prev.property i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hEq),
            evalOp_zero_vec]
  let res := go p (Nat.le_refl p)
  let α := res.val
  let μ := minPolyOp ext α
  have hAnnAll : ∀ x : AlgElem ext.E.toFinAlgebra, evalOp ext.sigma μ x = 0 := by
    intro x
    rw [AlgElem.eq_sumFin_basisVec x]
    have hSum : ∀ {n : Nat} (f : Fin n → AlgElem ext.E.toFinAlgebra),
        evalOp ext.sigma μ (sumFin f) = sumFin (fun i => evalOp ext.sigma μ (f i)) := by
      intro n
      induction n with
      | zero => intro _; exact evalOp_zero_vec ext.sigma μ
      | succ n ih =>
          intro f
          rw [sumFin_succ, evalOp_add_vec, ih, sumFin_succ]
    rw [hSum]
    calc
      sumFin (fun i : Fin p => evalOp ext.sigma μ (AlgElem.smul (x.val i) (AlgElem.basisVec i)))
          = sumFin (fun _ : Fin p => (0 : AlgElem ext.E.toFinAlgebra)) := by
            apply sumFin_congr; intro i
            rw [evalOp_smul_vec, res.property i i.isLt, AlgElem.smul_zero]
      _ = 0 := sumFin_zero
  have hDegLe : μ.natDegree ≤ p := by
    rw [(minPolyOp_degree hF ext α).2.1]
    exact (minPolyDeg_spec ext α).1
  have hDegEq : μ.natDegree = p := by
    by_cases hEq : μ.natDegree = p
    · exact hEq
    · exfalso
      have hDegLt : μ.natDegree < p := Nat.lt_of_le_of_ne hDegLe hEq
      have hMuNz : μ.isZero = false := (minPolyOp_degree hF ext α).1
      have hMuNorm : μ.normalize = μ := minPolyOp_normalize ext α
      let d := μ.natDegree
      have hLen : μ.coeffs.length = d + 1 := by
        have hC : μ.degreeCount = μ.coeffs.length := by
          unfold DensePolynomial.degreeCount; rw [hMuNorm]
        exact hC.symm.trans (DensePolynomial.natDegree_add_one_eq_degreeCount hMuNz).symm
      obtain ⟨cs, hTop, hEval⟩ := extractAscCoeffs ext (d + 1) μ.coeffs hLen
      have hCsTop : cs ⟨d, Nat.lt_succ_self d⟩ ≠ 0 := by
        cases hCs : μ.coeffs with
        | nil => rw [hCs] at hLen; exact Nat.noConfusion hLen
        | cons a as =>
            have hAsLen : as.length = d := Nat.succ.inj (by
              have h1 := hLen; rw [hCs, List.length_cons] at h1; exact h1)
            have hANe : a ≠ 0 := by
              have hL := DensePolynomial.leadingCoeff_ne_zero hMuNz
              unfold DensePolynomial.leadingCoeff at hL
              rw [hMuNorm, hCs] at hL; exact hL
            have hAsLt : as.length < d + 1 := by rw [hAsLen]; exact Nat.lt_succ_self d
            have hTopEq := hTop a as hCs hAsLt
            have hIdxEq : (⟨as.length, hAsLt⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
              Fin.ext hAsLen
            rw [hIdxEq] at hTopEq
            rw [hTopEq]; exact hANe
      have hDist : ∀ i j : Fin (d + 1), i ≠ j →
          ∃ x : AlgElem ext.E.toFinAlgebra,
            (iterateAlgHom ext.sigma i.val).toFun x ≠ (iterateAlgHom ext.sigma j.val).toFun x := by
        intro i j hij
        by_cases hLt : i.val < j.val
        · obtain ⟨x, hx⟩ := ext.sigma_pow_ne_id (j.val - i.val) (Nat.sub_pos_of_lt hLt)
            (by have := j.isLt; omega0)
          refine ⟨x, fun hEq => hx ?_⟩
          have hSub : (j.val - i.val) + i.val = j.val := by
            rw [Nat.add_comm]; exact Nat.add_sub_cancel' (Nat.le_of_lt hLt)
          have hEq' : iterateHom ext.sigma i.val x = iterateHom ext.sigma j.val x := hEq
          rw [← hSub, iterateHom_add] at hEq'
          have hAp := congrArg (iterateHom ext.sigma (p - i.val)) hEq'
          have hPSub : i.val + (p - i.val) = p := Nat.add_sub_cancel' (by have := i.isLt; omega0)
          have hL : iterateHom ext.sigma (p - i.val) (iterateHom ext.sigma i.val x) = x := by
            rw [← iterateHom_add, hPSub, ext.sigma_pow_p]
          have hR : iterateHom ext.sigma (p - i.val)
              (iterateHom ext.sigma i.val (iterateHom ext.sigma (j.val - i.val) x)) =
              iterateHom ext.sigma (j.val - i.val) x := by
            rw [← iterateHom_add, hPSub, ext.sigma_pow_p]
          rw [hL, hR] at hAp
          exact hAp.symm
        · have hGt : j.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hLt)
            (fun h => hij (Fin.ext h.symm))
          obtain ⟨x, hx⟩ := ext.sigma_pow_ne_id (i.val - j.val) (Nat.sub_pos_of_lt hGt)
            (by have := i.isLt; omega0)
          refine ⟨x, fun hEq => hx ?_⟩
          have hSub : (i.val - j.val) + j.val = i.val := by
            rw [Nat.add_comm]; exact Nat.add_sub_cancel' (Nat.le_of_lt hGt)
          have hEq' : iterateHom ext.sigma i.val x = iterateHom ext.sigma j.val x := hEq
          rw [← hSub, iterateHom_add] at hEq'
          have hAp := congrArg (iterateHom ext.sigma (p - j.val)) hEq'
          have hPSub : j.val + (p - j.val) = p := Nat.add_sub_cancel' (by have := j.isLt; omega0)
          have hL : iterateHom ext.sigma (p - j.val)
              (iterateHom ext.sigma j.val (iterateHom ext.sigma (i.val - j.val) x)) =
              iterateHom ext.sigma (i.val - j.val) x := by
            rw [← iterateHom_add, hPSub, ext.sigma_pow_p]
          have hR : iterateHom ext.sigma (p - j.val) (iterateHom ext.sigma j.val x) = x := by
            rw [← iterateHom_add, hPSub, ext.sigma_pow_p]
          rw [hL, hR] at hAp
          exact hAp
      have hLin0 : ∀ x : AlgElem ext.E.toFinAlgebra,
          sumFin (fun j : Fin (d + 1) =>
            AlgElem.scalar (cs j) * (iterateAlgHom ext.sigma j.val).toFun x) = 0 := by
        intro x
        have hA : evalOpCoeffs ext.sigma μ.coeffs x = 0 := hAnnAll x
        rw [← hA, hEval x]
        apply sumFin_congr; intro j
        exact AlgElem.scalar_mul_eq_smul (cs j) (iterateHom ext.sigma j.val x)
      have hZero := AutoGroup.dedekind_indep (fun j : Fin (d + 1) => iterateAlgHom ext.sigma j.val) hDist
        (fun j => AlgElem.scalar (cs j)) hLin0 ⟨d, Nat.lt_succ_self d⟩
      exact hCsTop (ext.E.scalar_injective (hZero.trans AlgElem.scalar_zero.symm))
  exact ⟨α, hDegEq⟩

/-! ### Executable trace, normal basis certification, and invertible trace Gram matrix -/

/-- Executable first nonzero coordinate of `ext.E.one : Vec F p`. -/
def oneNonzeroCoord {p : Nat} (ext : CyclicPrimeExt F p) :
    { i : Fin p // ext.E.one i ≠ 0 } :=
  match hF : findFin? (fun i : Fin p => !decide (ext.E.one i = 0)) with
  | some i =>
      ⟨i, fun h0 => by
        have hT := findFin?_eq_some hF
        rw [decide_eq_true h0] at hT; exact Bool.noConfusion hT⟩
  | none =>
      False.elim (ext.E.one_ne_zero (vector_ext fun i => by
        have hNo := findFin?_eq_none hF i
        rw [vecZero_apply]
        by_cases h0 : ext.E.one i = 0
        · exact h0
        · rw [decide_eq_false h0] at hNo; exact Bool.noConfusion hNo))

/-- Trace element `Tr_{E/F}(x) = ∑_{j < p} σ^j(x)` in `ext.E`. -/
@[expose] def traceElem {p : Nat} (ext : CyclicPrimeExt F p) (x : AlgElem ext.E.toFinAlgebra) :
    AlgElem ext.E.toFinAlgebra :=
  sumFin fun j : Fin p => iterateHom ext.sigma j.val x

omit [DecidableEq F] in
/-- `Tr_{E/F}(x)` is fixed by `σ`. -/
theorem traceElem_sigma_fixed {p : Nat} (ext : CyclicPrimeExt F p) (x : AlgElem ext.E.toFinAlgebra) :
    ext.sigma.toFun (traceElem ext x) = traceElem ext x := by
  unfold traceElem
  rw [ext.sigma.map_sumFin]
  let fwd : Fin p → Fin p := fun j => ⟨(j.val + 1) % p, Nat.mod_lt _ ext.pPrime.pos⟩
  let bwd : Fin p → Fin p := fun j => ⟨(j.val + (p - 1)) % p, Nat.mod_lt _ ext.pPrime.pos⟩
  have hModAdd : ∀ a b : Nat, (a % p + b) % p = (a + b) % p := by
    intro a b
    have hD := Division.mod_add_div a p
    have hEq : a + b = p * (a / p) + (a % p + b) := by omega0
    rw [hEq, Remainder.mul_add_mod]
  have hFB : ∀ j : Fin p, fwd (bwd j) = j := by
    intro j
    apply Fin.ext
    dsimp only [fwd, bwd]
    have hp := ext.pPrime.pos
    rw [hModAdd (j.val + (p - 1)) 1]
    have hEq : j.val + (p - 1) + 1 = p * 1 + j.val := by omega0
    rw [hEq, Remainder.mul_add_mod, Remainder.mod_eq_of_lt j.isLt]
  have hBF : ∀ j : Fin p, bwd (fwd j) = j := by
    intro j
    apply Fin.ext
    dsimp only [fwd, bwd]
    have hp := ext.pPrime.pos
    rw [hModAdd (j.val + 1) (p - 1)]
    have hEq : j.val + 1 + (p - 1) = p * 1 + j.val := by omega0
    rw [hEq, Remainder.mul_add_mod, Remainder.mod_eq_of_lt j.isLt]
  let bij : Bijection p p := ⟨fwd, bwd, hBF, hFB⟩
  calc
    sumFin (fun j : Fin p => ext.sigma.toFun (iterateHom ext.sigma j.val x))
        = sumFin (fun j : Fin p => iterateHom ext.sigma (bij.forward j).val x) := by
          apply sumFin_congr; intro j
          change ext.sigma.toFun (iterateHom ext.sigma j.val x) =
            iterateHom ext.sigma ((j.val + 1) % p) x
          rw [← iterateHom_succ]
          by_cases hLt : j.val + 1 < p
          · rw [Remainder.mod_eq_of_lt hLt]
          · have hEq : j.val + 1 = p := by have := j.isLt; omega0
            rw [hEq, Nat.mod_self, ext.sigma_pow_p x]; rfl
    _ = sumFin (fun j : Fin p => iterateHom ext.sigma j.val x) :=
          sumFin_bijection bij (fun j => iterateHom ext.sigma j.val x)

/-- Executable scalar trace `Tr_{E/F}(x) ∈ F`. -/
@[expose] def traceScalar {p : Nat} (ext : CyclicPrimeExt F p) (x : AlgElem ext.E.toFinAlgebra) : F :=
  let i0 := (oneNonzeroCoord ext).val
  (traceElem ext x).val i0 * (ext.E.one i0)⁻¹

/-- Embedding `traceScalar ext x` as a scalar in `ext.E` recovers `traceElem ext x`. -/
theorem scalar_traceScalar {p : Nat} (ext : CyclicPrimeExt F p) (x : AlgElem ext.E.toFinAlgebra) :
    AlgElem.scalar (traceScalar ext x) = traceElem ext x := by
  obtain ⟨c, hc⟩ := ext.fix_eq_scalar (traceElem ext x) (traceElem_sigma_fixed ext x)
  have hEq : traceScalar ext x = c := by
    unfold traceScalar
    let i0 := (oneNonzeroCoord ext).val
    have hNe : ext.E.one i0 ≠ 0 := (oneNonzeroCoord ext).property
    have hAt := congrArg (fun z : AlgElem ext.E.toFinAlgebra => z.val i0) hc
    change (traceElem ext x).val i0 = (AlgElem.smul c (1 : AlgElem ext.E.toFinAlgebra)).val i0 at hAt
    rw [AlgElem.smul_val, vecSmul_apply] at hAt
    change (traceElem ext x).val i0 * (ext.E.one i0)⁻¹ = c
    rw [hAt]
    change (c * ext.E.one i0) * (ext.E.one i0)⁻¹ = c
    rw [mul_assoc, ExplicitField.mul_inv_cancel _ hNe, mul_one]
  rw [hEq, ← hc]

theorem traceScalar_add {p : Nat} (ext : CyclicPrimeExt F p)
    (x y : AlgElem ext.E.toFinAlgebra) :
    traceScalar ext (x + y) = traceScalar ext x + traceScalar ext y := by
  apply ext.E.scalar_injective
  rw [AlgElem.scalar_add, scalar_traceScalar, scalar_traceScalar, scalar_traceScalar]
  unfold traceElem
  rw [← sumFin_add]
  apply sumFin_congr; intro j; exact iterateHom_add_elem ext.sigma j.val x y

theorem traceScalar_smul {p : Nat} (ext : CyclicPrimeExt F p)
    (c : F) (x : AlgElem ext.E.toFinAlgebra) :
    traceScalar ext (AlgElem.smul c x) = c * traceScalar ext x := by
  apply ext.E.scalar_injective
  rw [AlgElem.scalar_mul, scalar_traceScalar, scalar_traceScalar]
  unfold traceElem
  rw [AlgElem.scalar_mul_eq_smul, AlgElem.smul_sumFin]
  apply sumFin_congr; intro j; exact iterateHom_smul_elem ext.sigma j.val c x

theorem traceScalar_sumFin {p n : Nat} (ext : CyclicPrimeExt F p)
    (f : Fin n → AlgElem ext.E.toFinAlgebra) :
    traceScalar ext (sumFin f) = sumFin (fun i => traceScalar ext (f i)) := by
  induction n with
  | zero =>
      apply ext.E.scalar_injective
      rw [scalar_traceScalar]
      change traceElem ext 0 = AlgElem.scalar 0
      rw [AlgElem.scalar_zero]
      unfold traceElem
      calc
        sumFin (fun j : Fin p => iterateHom ext.sigma j.val (0 : AlgElem ext.E.toFinAlgebra))
            = sumFin (fun _ : Fin p => (0 : AlgElem ext.E.toFinAlgebra)) :=
              sumFin_congr fun j => iterateHom_zero_elem ext.sigma j.val
        _ = 0 := sumFin_zero
  | succ n ih =>
      rw [sumFin_succ, traceScalar_add, ih, sumFin_succ]

theorem traceScalar_one {p : Nat} (ext : CyclicPrimeExt F p) :
    traceScalar ext 1 = (p : F) := by
  apply ext.E.scalar_injective
  rw [scalar_traceScalar]
  unfold traceElem
  have hSum : sumFin (fun j : Fin p => iterateHom ext.sigma j.val (1 : AlgElem ext.E.toFinAlgebra)) =
      sumFin (fun _ : Fin p => (1 : AlgElem ext.E.toFinAlgebra)) :=
    sumFin_congr fun j => iterateHom_one ext.sigma j.val
  rw [hSum, ← AlgElem.natCast_eq_scalar]
  have hOnes : ∀ k : Nat, sumFin (fun _ : Fin k => (1 : AlgElem ext.E.toFinAlgebra)) =
      (k : AlgElem ext.E.toFinAlgebra) := by
    intro k
    induction k with
    | zero => exact (AddMonoidWithOne.natCast_zero (R := AlgElem ext.E.toFinAlgebra)).symm
    | succ k ih =>
        rw [sumFin_succ, ih]
        exact (add_comm 1 (k : AlgElem ext.E.toFinAlgebra)).trans
          (AddMonoidWithOne.natCast_succ (R := AlgElem ext.E.toFinAlgebra) k).symm
  exact hOnes p

theorem traceScalar_sigma {p : Nat} (ext : CyclicPrimeExt F p) (x : AlgElem ext.E.toFinAlgebra) :
    traceScalar ext (ext.sigma.toFun x) = traceScalar ext x := by
  apply ext.E.scalar_injective
  rw [scalar_traceScalar, scalar_traceScalar]
  have h := traceElem_sigma_fixed ext x
  unfold traceElem at h ⊢
  rw [ext.sigma.map_sumFin] at h
  rw [← h]
  apply sumFin_congr; intro j
  rw [← iterateHom_succ, iterateHom_succ_right]

theorem traceScalar_iterate_sigma {p : Nat} (ext : CyclicPrimeExt F p) :
    (k : Nat) → (x : AlgElem ext.E.toFinAlgebra) →
      traceScalar ext (iterateHom ext.sigma k x) = traceScalar ext x
  | 0, _ => rfl
  | k + 1, x => by
      rw [iterateHom_succ, traceScalar_sigma, traceScalar_iterate_sigma ext k x]

private theorem mem_ofFn_direct {α : Type*} {n : Nat} (f : Fin n → α) (k : Fin n) :
    f k ∈ List.ofFn f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      rw [OfFn.Basic.ofFn_succ]
      cases hK : k.val with
      | zero =>
          have h0 : k = 0 := Fin.ext hK
          rw [h0]; exact List.Mem.head _
      | succ m =>
          have hLtM : m < n := Nat.lt_of_succ_lt_succ (by
            have hkLt := k.isLt; rw [hK] at hkLt; exact hkLt)
          have hS : k = (⟨m, hLtM⟩ : Fin n).succ := Fin.ext hK
          rw [hS]
          exact List.Mem.tail _ (ih (fun i => f i.succ) ⟨m, hLtM⟩)

set_option genInjectivity false in
/-- Algebraic expansion, independence, linearity, and nonzero-trace laws for a cyclic normal basis. -/
structure CyclicNormalBasisLaws {p : Nat} (ext : CyclicPrimeExt F p)
    (gen : AlgElem ext.E.toFinAlgebra) (coords : AlgElem ext.E.toFinAlgebra → Fin p → F) : Prop where
  /-- Every `x ∈ E` equals `∑_{j < p} coords x j • σ^j(α)`. -/
  span_eq : ∀ x : AlgElem ext.E.toFinAlgebra,
    x = sumFin (fun j : Fin p => AlgElem.smul (coords x j) (iterateHom ext.sigma j.val gen))
  /-- Linear independence of `{σ^j(α) : j ∈ Fin p}` over `F`. -/
  indep : ∀ cs : Fin p → F,
    sumFin (fun j : Fin p => AlgElem.smul (cs j) (iterateHom ext.sigma j.val gen)) = 0 →
    ∀ j : Fin p, cs j = 0
  /-- `coords` is additive. -/
  coords_add : ∀ x y : AlgElem ext.E.toFinAlgebra, ∀ j : Fin p,
    coords (x + y) j = coords x j + coords y j
  /-- `coords` is `F`-linear. -/
  coords_smul : ∀ (c : F) (x : AlgElem ext.E.toFinAlgebra) (j : Fin p),
    coords (AlgElem.smul c x) j = c * coords x j
  /-- Coordinate of `σ^k(gen)` is the Kronecker delta at `k`. -/
  coords_basis : ∀ j k : Fin p,
    coords (iterateHom ext.sigma k.val gen) j = if j = k then 1 else 0
  /-- Nonzero trace `Tr_{E/F}(gen) ∈ F^×`. -/
  traceGen_ne_zero : traceScalar ext gen ≠ 0

set_option genInjectivity false in
/-- Trace Gram matrix `T_{i,j} = Tr_{E/F}(σ^i(α) * σ^j(α))` with its explicit two-sided inverse. -/
structure CyclicNormalTraceGram {p : Nat} (ext : CyclicPrimeExt F p)
    (gen : AlgElem ext.E.toFinAlgebra) where
  /-- Trace Gram matrix `T_{i,j} = Tr_{E/F}(σ^i(α) * σ^j(α))` over `F`. -/
  matrix : Fin p → Fin p → F
  /-- Defining equation of the trace Gram matrix. -/
  matrix_def : ∀ i j : Fin p,
    matrix i j = traceScalar ext (iterateHom ext.sigma i.val gen * iterateHom ext.sigma j.val gen)
  /-- Explicit two-sided inverse of `matrix` over `F`. -/
  inv : Fin p → Fin p → F
  /-- Left inverse identity `inv * matrix = I`. -/
  inv_mul : ∀ i j : Fin p,
    sumFin (fun k : Fin p => inv i k * matrix k j) = if i = j then 1 else 0
  /-- Right inverse identity `matrix * inv = I`. -/
  mul_inv : ∀ i j : Fin p,
    sumFin (fun k : Fin p => matrix i k * inv k j) = if i = j then 1 else 0

set_option genInjectivity false in
/-- Complete constructive normal basis certificate for a prime-cyclic extension `ext : CyclicPrimeExt F p`.

Retains the normal generator `gen`, the normal-basis coordinate extraction map
and exact expansion/uniqueness laws in `laws`, and the trace Gram matrix with
its explicit two-sided inverse in `gram`. -/
structure CyclicNormalBasis {p : Nat} (ext : CyclicPrimeExt F p) where
  /-- Normal basis generator `α ∈ E` such that `{σ^j(α) : j ∈ Fin p}` is an `F`-basis of `E`. -/
  gen : AlgElem ext.E.toFinAlgebra
  /-- Coordinate extraction `E → Fin p → F` in the normal basis `{σ^j(α)}`. -/
  coords : AlgElem ext.E.toFinAlgebra → Fin p → F
  /-- Normal-basis expansion, independence, linearity, and nonzero-trace laws. -/
  laws : CyclicNormalBasisLaws ext gen coords
  /-- Trace Gram matrix and its explicit two-sided inverse over `F`. -/
  gram : CyclicNormalTraceGram ext gen

/-- Construct an explicit `CyclicNormalBasis` for any prime-cyclic extension over a char-0 field. -/
def cyclicNormalBasis (hF : CharZeroField F) {p : Nat} (ext : CyclicPrimeExt F p) :
    CyclicNormalBasis ext := by
  have h1Ne : (1 : F) ≠ 0 := one_ne_zero_of_charZero hF
  let genPair := computeNormalGen hF ext
  let α := genPair.val
  have hIndep : ∀ cs : Fin p → F,
      sumFin (fun j : Fin p => AlgElem.smul (cs j) (iterateHom ext.sigma j.val α)) = 0 →
      ∀ j : Fin p, cs j = 0 := by
    intro cs hSum
    let f := polyOfAscCoeffs cs
    have hEval : evalOp ext.sigma f α = 0 := by rw [evalOp_polyOfAscCoeffs, hSum]
    have hFZ : f.isZero = true := by
      cases hZ : f.isZero with
      | true => rfl
      | false =>
          exfalso
          have hCntLe : f.degreeCount ≤ p :=
            (DensePolynomial.degreeCount_le_coeffs_length f).trans (by
              dsimp only [f, polyOfAscCoeffs]; rw [OfFn.Basic.length_ofFn])
          have hDegLt : f.natDegree < p := by
            have h1 := DensePolynomial.natDegree_add_one_eq_degreeCount hZ
            omega0
          have hDvd := (minPolyOp_dvd_of_evalOp_zero hF ext α hEval).2
          let q := (DensePolynomial.divMod f (minPolyOp ext α)).quotient
          have hQNz : q.isZero = false := by
            cases hQZ : q.isZero with
            | false => rfl
            | true =>
                exfalso
                have hFN : f.normalize = 0 := by
                  rw [hDvd]
                  exact charZero_normalized_eq_of_eval_eq hF (DensePolynomial.normalize_mul _ _)
                    DensePolynomial.normalize_zero (fun x => by
                      rw [DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero hQZ,
                        mul_zero, DensePolynomial.eval_zero])
                have hFZ' : f.isZero = true := by unfold DensePolynomial.isZero; rw [hFN]; rfl
                rw [hFZ'] at hZ; exact Bool.noConfusion hZ
          have hMuNz := (minPolyOp_degree hF ext α).1
          have hDegEq := charZero_natDegree_mul hMuNz hQNz
          rw [← hDvd, DensePolynomial.natDegree_normalize, genPair.property] at hDegEq
          omega0
    have hAllZ := coefficient_mem_eq_zero_of_isZero f hFZ
    intro j
    have hMem : cs j ∈ f.coeffs := by
      dsimp only [f, polyOfAscCoeffs]
      let k : Fin p := ⟨p - 1 - j.val, by have := j.isLt; omega0⟩
      have hEqJ : (⟨p - 1 - k.val, by omega0⟩ : Fin p) = j :=
        Fin.ext (by change p - 1 - (p - 1 - j.val) = j.val; have := j.isLt; omega0)
      rw [← hEqJ]
      exact mem_ofFn_direct (fun i : Fin p => cs ⟨p - 1 - i.val, by omega0⟩) k
    exact hAllZ (cs j) hMem
  let M := krylovMatrix ext α p
  let nf := NormalForm.compute M
  have hMInj : ∀ v1 v2 : Vec F p, Rectangular.apply M v1 = Rectangular.apply M v2 → v1 = v2 := by
    intro v1 v2 hEq
    have hDiff : sumFin (fun j : Fin p => AlgElem.smul (v1 j - v2 j) (iterateHom ext.sigma j.val α)) = 0 := by
      have h1 := krylovMatrix_apply ext α p v1
      have h2 := krylovMatrix_apply ext α p v2
      have hS := AlgElem.ext_val (h1.symm.trans (hEq.trans h2))
      calc
        sumFin (fun j : Fin p => AlgElem.smul (v1 j - v2 j) (iterateHom ext.sigma j.val α))
            = sumFin (fun j : Fin p => AlgElem.smul (v1 j) (iterateHom ext.sigma j.val α)) -
                sumFin (fun j : Fin p => AlgElem.smul (v2 j) (iterateHom ext.sigma j.val α)) := by
              rw [← sumFin_sub]; apply sumFin_congr; intro j; rw [AlgElem.sub_smul]
        _ = 0 := by rw [hS]; ring1
    apply vector_ext; intro j
    have hZ := hIndep (fun k => v1 k - v2 k) hDiff j
    calc v1 j = (v1 j - v2 j) + v2 j := by ring1
    _ = v2 j := by rw [hZ, zero_add]
  have hRank : nf.rank = p := by
    by_cases hEq : nf.rank = p
    · exact hEq
    · exfalso
      have hLe := nf.rank_le_columns
      have hLt : nf.rank < p := Nat.lt_of_le_of_ne hLe hEq
      have hPos : 0 < p - nf.rank := Nat.sub_pos_of_lt hLt
      let e0 : Vec F (p - nf.rank) := unitVec ⟨0, hPos⟩
      let kv := nf.kernelVector e0
      have hKer := nf.matrix_kernelVector e0
      have hZero : Rectangular.apply M (vectorOfFn fun _ => (0 : F)) = vectorOfFn fun _ => 0 := by
        apply vector_ext; intro i
        rw [Rectangular.apply_at, vectorOfFn_apply]
        calc
          sumFin (fun j : Fin p => M i j * (vectorOfFn fun _ => (0 : F)) j)
              = sumFin (fun _ : Fin p => (0 : F)) :=
                sumFin_congr fun j => by rw [vectorOfFn_apply, mul_zero]
          _ = 0 := sumFin_zero
      have hKvZ := hMInj kv (vectorOfFn fun _ => 0) (hKer.trans hZero.symm)
      have hKV0 : nf.kernelVector (vectorOfFn fun _ => (0 : F)) = vectorOfFn fun _ => 0 := by
        apply hMInj
        exact (nf.matrix_kernelVector _).trans hZero.symm
      have hE0Z : e0 = vectorOfFn fun _ => 0 :=
        nf.kernelVector_injective e0 (vectorOfFn fun _ => 0) (hKvZ.trans hKV0.symm)
      have hAt0 := congrArg (fun v : Vec F (p - nf.rank) => v ⟨0, hPos⟩) hE0Z
      rw [unitVec_apply, ite_eq_left rfl, vectorOfFn_apply] at hAt0
      exact h1Ne hAt0
  have hSurj : ∀ y : Vec F p, Rectangular.apply M (nf.imagePreimage (nf.imageCoordinates y)) = y := fun y =>
    (nf.matrix_imagePreimage _).trans (nf.imageVector_coordinates y (vector_ext fun i => by
      have hLt := i.isLt; omega0))
  let coords : AlgElem ext.E.toFinAlgebra → Fin p → F :=
    fun x j => nf.imagePreimage (nf.imageCoordinates x.val) j
  have hSpan : ∀ x : AlgElem ext.E.toFinAlgebra,
      x = sumFin (fun j : Fin p => AlgElem.smul (coords x j) (iterateHom ext.sigma j.val α)) := fun x =>
    AlgElem.ext_val ((hSurj x.val).symm.trans
      (krylovMatrix_apply ext α p (nf.imagePreimage (nf.imageCoordinates x.val))))
  have hCoordsUniq : ∀ (x : AlgElem ext.E.toFinAlgebra) (cs : Fin p → F),
      x = sumFin (fun j : Fin p => AlgElem.smul (cs j) (iterateHom ext.sigma j.val α)) →
      ∀ j : Fin p, coords x j = cs j := by
    intro x cs hx
    have hDiff : sumFin (fun j : Fin p =>
        AlgElem.smul (coords x j - cs j) (iterateHom ext.sigma j.val α)) = 0 := by
      calc
        sumFin (fun j : Fin p => AlgElem.smul (coords x j - cs j) (iterateHom ext.sigma j.val α))
            = sumFin (fun j : Fin p => AlgElem.smul (coords x j) (iterateHom ext.sigma j.val α)) -
                sumFin (fun j : Fin p => AlgElem.smul (cs j) (iterateHom ext.sigma j.val α)) := by
              rw [← sumFin_sub]; apply sumFin_congr; intro j; rw [AlgElem.sub_smul]
        _ = x - x := by rw [← hSpan x, ← hx]
        _ = 0 := by ring1
    intro j
    have hZ := hIndep (fun k => coords x k - cs k) hDiff j
    calc coords x j = (coords x j - cs j) + cs j := by ring1
    _ = cs j := by rw [hZ, zero_add]
  have hCoordsAdd : ∀ x y j, coords (x + y) j = coords x j + coords y j := fun x y j =>
    hCoordsUniq (x + y) (fun k => coords x k + coords y k) (by
      calc
        x + y = sumFin (fun k : Fin p => AlgElem.smul (coords x k) (iterateHom ext.sigma k.val α)) +
            sumFin (fun k : Fin p => AlgElem.smul (coords y k) (iterateHom ext.sigma k.val α)) :=
          congrArg₂ (· + ·) (hSpan x) (hSpan y)
        _ = sumFin (fun k : Fin p => AlgElem.smul (coords x k + coords y k) (iterateHom ext.sigma k.val α)) := by
          rw [← sumFin_add]; apply sumFin_congr; intro k; rw [AlgElem.add_smul]) j
  have hCoordsSmul : ∀ c x j, coords (AlgElem.smul c x) j = c * coords x j := fun c x j =>
    hCoordsUniq (AlgElem.smul c x) (fun k => c * coords x k) (by
      calc
        AlgElem.smul c x = AlgElem.smul c (sumFin fun k : Fin p =>
            AlgElem.smul (coords x k) (iterateHom ext.sigma k.val α)) := congrArg (AlgElem.smul c) (hSpan x)
        _ = sumFin (fun k : Fin p => AlgElem.smul (c * coords x k) (iterateHom ext.sigma k.val α)) := by
          rw [AlgElem.smul_sumFin]; apply sumFin_congr; intro k; rw [AlgElem.smul_smul]) j
  have hCoordsBasis : ∀ j k : Fin p,
      coords (iterateHom ext.sigma k.val α) j = if j = k then 1 else 0 := fun j k =>
    hCoordsUniq (iterateHom ext.sigma k.val α) (fun i => if i = k then 1 else 0) (by
      symm
      calc
        sumFin (fun i : Fin p => AlgElem.smul (if i = k then (1 : F) else 0) (iterateHom ext.sigma i.val α))
            = sumFin (fun i : Fin p => if i = k then iterateHom ext.sigma k.val α else 0) := by
              apply sumFin_congr; intro i
              by_cases hi : i = k
              · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, AlgElem.one_smul]
              · rw [ite_eq_right hi, ite_eq_right hi, AlgElem.zero_smul]
        _ = iterateHom ext.sigma k.val α := sumFin_ite_eq k (fun _ => iterateHom ext.sigma k.val α)) j
  have hTrNe : traceScalar ext α ≠ 0 := by
    intro h0
    have hTrZ : traceElem ext α = 0 := by
      rw [← scalar_traceScalar ext α, h0, AlgElem.scalar_zero]
    have hOnes : sumFin (fun j : Fin p => AlgElem.smul (1 : F) (iterateHom ext.sigma j.val α)) = 0 := by
      rw [← hTrZ]; unfold traceElem
      apply sumFin_congr; intro j; rw [AlgElem.one_smul]
    exact h1Ne (hIndep (fun _ => 1) hOnes ⟨0, ext.pPrime.pos⟩)
  let T : Rectangular F p p := Rectangular.ofFn fun i j =>
    traceScalar ext (iterateHom ext.sigma i.val α * iterateHom ext.sigma j.val α)
  let nfT := NormalForm.compute T
  have hTInj : ∀ v1 v2 : Vec F p, Rectangular.apply T v1 = Rectangular.apply T v2 → v1 = v2 := by
    intro v1 v2 hEq
    let c : Fin p → F := fun j => v1 j - v2 j
    let y : AlgElem ext.E.toFinAlgebra :=
      sumFin fun j : Fin p => AlgElem.smul (c j) (iterateHom ext.sigma j.val α)
    have hTrBasis : ∀ i : Fin p, traceScalar ext (iterateHom ext.sigma i.val α * y) = 0 := by
      intro i
      dsimp only [y]
      rw [← sumFin_mul_left, traceScalar_sumFin]
      have hAt := congrArg (fun w : Vec F p => w i) hEq
      rw [Rectangular.apply_at, Rectangular.apply_at] at hAt
      calc
        sumFin (fun j : Fin p => traceScalar ext (iterateHom ext.sigma i.val α *
            AlgElem.smul (c j) (iterateHom ext.sigma j.val α)))
            = sumFin (fun j : Fin p => c j * T i j) := by
              apply sumFin_congr; intro j
              rw [AlgElem.smul_mul_right, traceScalar_smul, Rectangular.ofFn_apply]
        _ = sumFin (fun j : Fin p => T i j * v1 j) - sumFin (fun j : Fin p => T i j * v2 j) := by
              rw [← sumFin_sub]; apply sumFin_congr; intro j; dsimp only [c]; ring1
        _ = 0 := by rw [hAt]; ring1
    have hTrAll : ∀ z : AlgElem ext.E.toFinAlgebra, traceScalar ext (z * y) = 0 := by
      intro z
      rw [hSpan z, ← sumFin_mul_right, traceScalar_sumFin]
      calc
        sumFin (fun i : Fin p => traceScalar ext
            (AlgElem.smul (coords z i) (iterateHom ext.sigma i.val α) * y))
            = sumFin (fun _ : Fin p => (0 : F)) := by
              apply sumFin_congr; intro i
              rw [AlgElem.smul_mul_left, traceScalar_smul, hTrBasis i, mul_zero]
        _ = 0 := sumFin_zero
    have hy0 : y = 0 := by
      by_cases hY : y = 0
      · exact hY
      · exfalso
        have h1 := hTrAll y⁻¹
        rw [mul_comm, ext.E.mul_inv_cancel_elem y hY, traceScalar_one] at h1
        exact hF p ext.pPrime.pos h1
    apply vector_ext; intro j
    have hCJ : v1 j - v2 j = 0 := hIndep c hy0 j
    calc v1 j = (v1 j - v2 j) + v2 j := by ring1
    _ = v2 j := by rw [hCJ, zero_add]
  have hTRank : nfT.rank = p := by
    by_cases hEq : nfT.rank = p
    · exact hEq
    · exfalso
      have hLt : nfT.rank < p := Nat.lt_of_le_of_ne nfT.rank_le_columns hEq
      have hPos : 0 < p - nfT.rank := Nat.sub_pos_of_lt hLt
      let e0 : Vec F (p - nfT.rank) := unitVec ⟨0, hPos⟩
      let kv := nfT.kernelVector e0
      have hZero : Rectangular.apply T (vectorOfFn fun _ => (0 : F)) = vectorOfFn fun _ => 0 := by
        apply vector_ext; intro i
        rw [Rectangular.apply_at, vectorOfFn_apply]
        calc
          sumFin (fun j : Fin p => T i j * (vectorOfFn fun _ => (0 : F)) j)
              = sumFin (fun _ : Fin p => (0 : F)) :=
                sumFin_congr fun j => by rw [vectorOfFn_apply, mul_zero]
          _ = 0 := sumFin_zero
      have hKvZ := hTInj kv (vectorOfFn fun _ => 0) ((nfT.matrix_kernelVector e0).trans hZero.symm)
      have hKV0 : nfT.kernelVector (vectorOfFn fun _ => (0 : F)) = vectorOfFn fun _ => 0 := by
        apply hTInj
        exact (nfT.matrix_kernelVector _).trans hZero.symm
      have hE0Z : e0 = vectorOfFn fun _ => 0 :=
        nfT.kernelVector_injective e0 (vectorOfFn fun _ => 0) (hKvZ.trans hKV0.symm)
      have hAt0 := congrArg (fun v : Vec F (p - nfT.rank) => v ⟨0, hPos⟩) hE0Z
      rw [unitVec_apply, ite_eq_left rfl, vectorOfFn_apply] at hAt0
      exact h1Ne hAt0
  have hTSurj : ∀ y : Vec F p, Rectangular.apply T (nfT.imagePreimage (nfT.imageCoordinates y)) = y := fun y =>
    (nfT.matrix_imagePreimage _).trans (nfT.imageVector_coordinates y (vector_ext fun i => by
      have hLt := i.isLt; omega0))
  let TInv : Fin p → Fin p → F := fun i j => nfT.imagePreimage (nfT.imageCoordinates (unitVec j)) i
  have hTRight : ∀ i j : Fin p,
      sumFin (fun k : Fin p => T i k * TInv k j) = if i = j then 1 else 0 := by
    intro i j
    have hAt := congrArg (fun w : Vec F p => w i) (hTSurj (unitVec j))
    rw [Rectangular.apply_at] at hAt
    exact hAt.trans (unitVec_apply j i)
  have hTLeft : ∀ i j : Fin p,
      sumFin (fun k : Fin p => TInv i k * T k j) = if i = j then 1 else 0 := by
    intro i j
    let col : Vec F p := vectorOfFn fun r => sumFin (fun k : Fin p => TInv r k * T k j)
    have hApplyEq : Rectangular.apply T col = Rectangular.apply T (unitVec j) := by
      apply vector_ext; intro r
      rw [Rectangular.apply_at, Rectangular.apply_at]
      calc
        sumFin (fun s : Fin p => T r s * col s)
            = sumFin (fun s : Fin p => sumFin (fun k : Fin p => T r s * (TInv s k * T k j))) := by
              apply sumFin_congr; intro s
              dsimp only [col]; rw [vectorOfFn_apply, ← sumFin_mul_left]
        _ = sumFin (fun k : Fin p => sumFin (fun s : Fin p => (T r s * TInv s k) * T k j)) := by
              rw [sumFin_swap]
              apply sumFin_congr; intro k
              apply sumFin_congr; intro s; ring1
        _ = sumFin (fun k : Fin p => (if r = k then (1 : F) else 0) * T k j) := by
              apply sumFin_congr; intro k
              rw [sumFin_mul_right, hTRight r k]
        _ = sumFin (fun k : Fin p => if k = r then T r j else 0) := by
              apply sumFin_congr; intro k
              by_cases hrk : k = r
              · subst hrk; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
              · rw [ite_eq_right hrk, ite_eq_right (Ne.symm hrk), zero_mul]
        _ = T r j := sumFin_ite_eq r (fun _ => T r j)
        _ = sumFin (fun s : Fin p => if s = j then T r j else 0) :=
              (sumFin_ite_eq j (fun _ => T r j)).symm
        _ = sumFin (fun s : Fin p => T r s * unitVec j s) := by
              apply sumFin_congr; intro s
              rw [unitVec_apply]
              by_cases hsj : s = j
              · subst hsj; rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
              · rw [ite_eq_right hsj, ite_eq_right hsj, mul_zero]
    have hEqVec := hTInj col (unitVec j) hApplyEq
    have hAt := congrArg (fun w : Vec F p => w i) hEqVec
    dsimp only [col] at hAt; rw [vectorOfFn_apply] at hAt
    exact hAt.trans (unitVec_apply j i)
  exact
    { gen := α
      coords := coords
      laws :=
        { span_eq := hSpan
          indep := hIndep
          coords_add := hCoordsAdd
          coords_smul := hCoordsSmul
          coords_basis := hCoordsBasis
          traceGen_ne_zero := hTrNe }
      gram :=
        { matrix := fun i j => T i j
          matrix_def := fun i j => Rectangular.ofFn_apply _ i j
          inv := TInv
          inv_mul := hTLeft
          mul_inv := hTRight } }

end CyclicNormalBasis

end Purelib.Algebra.Galois

end
