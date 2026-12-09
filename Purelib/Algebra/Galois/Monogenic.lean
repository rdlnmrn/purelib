module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.NormalBasis
public import Purelib.Algebra.Galois.SolvableSeries
public import Purelib.Data.Vector.Basic
public import Purelib.Polynomial.Dense.Basic
public import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Data.List.Append
import Purelib.Data.List.Fold
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Replicate
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Subtraction
import Purelib.Polynomial.Dense.Division.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.GCD
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Monogenic field extensions `K[X]/(m)` and polynomial evaluation in `K`-algebras

Defines polynomial evaluation `evalPolyAlg` in finite-dimensional `K`-algebras,
constructive polynomial irreducibility `PolyIrreducible`, and explicit monogenic
field extensions `monogenicFieldExt` with their universal homomorphism `monogenicHom`.
-/

public section

namespace Purelib.Algebra.Galois

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.FiniteSum.Fin
  (sumFin sumFin_zero sumFin_succ sumFin_congr sumFin_add sumFin_sub sumFin_neg
   sumFin_mul_left sumFin_mul_right sumFin_swap sumFin_ite_eq sumFin_split)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Bool
open Purelib.Data.List
open Purelib.Data.Nat
open Purelib.Data.Vector.Basic (vector_ext vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

private theorem nat_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; exact hb
  · rw [ite_eq_right h]; exact ha

section Monogenic

variable {K : Type*} [ExplicitField K] [DecidableEq K]

/-- Evaluate a descending coefficient list over `K` at an element `a` of a `K`-algebra `A`. -/
@[expose] def evalPolyAlgCoeffs {d : Nat} {A : FinAlgebra K d} (cs : List K) (a : AlgElem A) : AlgElem A :=
  cs.foldl (fun acc c => acc * a + AlgElem.scalar c) 0

/-- Evaluate `f : DensePolynomial K` at an element `a : AlgElem A` of any `K`-algebra `A`. -/
@[expose] def evalPolyAlg {d : Nat} {A : FinAlgebra K d} (f : DensePolynomial K) (a : AlgElem A) : AlgElem A :=
  evalPolyAlgCoeffs f.coeffs a

omit [DecidableEq K] in
private theorem evalPolyAlg_foldl_add {d : Nat} {A : FinAlgebra K d} (a : AlgElem A) :
    ∀ (cs : List K) (acc1 acc2 : AlgElem A),
      cs.foldl (fun acc c => acc * a + AlgElem.scalar c) (acc1 + acc2) =
        cs.foldl (fun acc c => acc * a + AlgElem.scalar c) acc1 + acc2 * a ^ cs.length
  | [], acc1, acc2 => by
      change acc1 + acc2 = acc1 + acc2 * a ^ 0
      rw [pow_zero, mul_one]
  | c :: rest, acc1, acc2 => by
      change rest.foldl _ ((acc1 + acc2) * a + AlgElem.scalar c) =
        rest.foldl _ (acc1 * a + AlgElem.scalar c) + acc2 * a ^ (rest.length + 1)
      have hStep : (acc1 + acc2) * a + AlgElem.scalar c = (acc1 * a + AlgElem.scalar c) + acc2 * a := by ring1
      rw [hStep, evalPolyAlg_foldl_add a rest, pow_succ]; ring1

omit [DecidableEq K] in
theorem evalPolyAlgCoeffs_cons {d : Nat} {A : FinAlgebra K d} (c : K) (cs : List K) (a : AlgElem A) :
    evalPolyAlgCoeffs (c :: cs) a = AlgElem.scalar c * a ^ cs.length + evalPolyAlgCoeffs cs a := by
  unfold evalPolyAlgCoeffs
  change cs.foldl _ (0 * a + AlgElem.scalar c) = AlgElem.scalar c * a ^ cs.length + cs.foldl _ 0
  rw [zero_mul, zero_add]
  have h := evalPolyAlg_foldl_add a cs 0 (AlgElem.scalar c)
  rw [zero_add] at h
  rw [h, add_comm]

theorem evalPolyAlgCoeffs_dropWhile_zero {d : Nat} {A : FinAlgebra K d} (cs : List K) (a : AlgElem A) :
    evalPolyAlgCoeffs (cs.dropWhile (fun c => decide (c = 0))) a = evalPolyAlgCoeffs cs a := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      by_cases hc : c = 0
      · subst hc
        have hDrop : ((0 : K) :: rest).dropWhile (fun x => decide (x = 0)) =
            rest.dropWhile (fun x => decide (x = 0)) := by
          change (match decide ((0 : K) = 0) with | true => rest.dropWhile _ | false => (0 : K) :: rest) = _
          rw [decide_eq_true rfl]
        rw [hDrop, ih, evalPolyAlgCoeffs_cons, AlgElem.scalar_zero, zero_mul, zero_add]
      · have hDrop : (c :: rest).dropWhile (fun x => decide (x = 0)) = c :: rest := by
          change (match decide (c = 0) with | true => rest.dropWhile _ | false => c :: rest) = _
          rw [decide_eq_false hc]
        rw [hDrop]

theorem evalPolyAlg_normalize {d : Nat} {A : FinAlgebra K d} (f : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg f.normalize a = evalPolyAlg f a :=
  evalPolyAlgCoeffs_dropWhile_zero f.coeffs a

omit [DecidableEq K] in
theorem evalPolyAlg_zero {d : Nat} {A : FinAlgebra K d} (a : AlgElem A) :
    evalPolyAlg (0 : DensePolynomial K) a = 0 := rfl

omit [DecidableEq K] in
theorem evalPolyAlg_constant {d : Nat} {A : FinAlgebra K d} (c : K) (a : AlgElem A) :
    evalPolyAlg (DensePolynomial.constant c) a = AlgElem.scalar c := by
  unfold evalPolyAlg DensePolynomial.constant
  rw [evalPolyAlgCoeffs_cons, List.length_nil, pow_zero, mul_one]
  change AlgElem.scalar c + 0 = AlgElem.scalar c
  exact add_zero _

theorem evalPolyAlg_eq_zero_of_isZero {d : Nat} {A : FinAlgebra K d} {f : DensePolynomial K}
    (hf : f.isZero = true) (a : AlgElem A) : evalPolyAlg f a = 0 := by
  rw [← evalPolyAlg_normalize, DensePolynomial.normalize_eq_zero_of_isZero hf]; rfl

omit [DecidableEq K] in
theorem evalPolyAlg_hom {d1 d2 : Nat} {A1 : FinAlgebra K d1} {A2 : FinAlgebra K d2}
    (φ : AlgHom A1 A2) (f : DensePolynomial K) (a : AlgElem A1) :
    φ.toFun (evalPolyAlg f a) = evalPolyAlg f (φ.toFun a) := by
  unfold evalPolyAlg
  induction f.coeffs with
  | nil => exact φ.map_zero
  | cons c rest ih =>
      rw [evalPolyAlgCoeffs_cons, evalPolyAlgCoeffs_cons, φ.map_add, φ.map_mul,
        φ.map_scalar, φ.map_pow, ih]

omit [DecidableEq K] in
private theorem evalPolyAlgCoeffs_replicate_zero_append {d : Nat} {A : FinAlgebra K d}
    (n : Nat) (cs : List K) (a : AlgElem A) :
    evalPolyAlgCoeffs (List.replicate n 0 ++ cs) a = evalPolyAlgCoeffs cs a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.cons_append, evalPolyAlgCoeffs_cons,
        AlgElem.scalar_zero, zero_mul, zero_add, ih]

omit [DecidableEq K] in
private theorem foldl_evalPolyAlg_zipWith_add {d : Nat} {A : FinAlgebra K d} (a : AlgElem A) :
    ∀ (xs ys : List K) (acc1 acc2 : AlgElem A), xs.length = ys.length →
      (List.zipWith (· + ·) xs ys).foldl (fun acc c => acc * a + AlgElem.scalar c) (acc1 + acc2) =
        xs.foldl (fun acc c => acc * a + AlgElem.scalar c) acc1 +
        ys.foldl (fun acc c => acc * a + AlgElem.scalar c) acc2
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | x :: xs, y :: ys, acc1, acc2, h => by
      have hTail : xs.length = ys.length := Nat.succ.inj h
      change (List.zipWith (· + ·) xs ys).foldl _ ((acc1 + acc2) * a + AlgElem.scalar (x + y)) =
        xs.foldl _ (acc1 * a + AlgElem.scalar x) + ys.foldl _ (acc2 * a + AlgElem.scalar y)
      have hStep : (acc1 + acc2) * a + AlgElem.scalar (x + y) =
          (acc1 * a + AlgElem.scalar x) + (acc2 * a + AlgElem.scalar y) := by
        rw [AlgElem.scalar_add]; ring1
      rw [hStep]
      exact foldl_evalPolyAlg_zipWith_add a xs ys _ _ hTail

theorem evalPolyAlg_add {d : Nat} {A : FinAlgebra K d} (f g : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (f + g) a = evalPolyAlg f a + evalPolyAlg g a := by
  change evalPolyAlg (DensePolynomial.add f g) a = _
  unfold DensePolynomial.add
  rw [evalPolyAlg_normalize]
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
  have hZip := foldl_evalPolyAlg_zipWith_add a ps qs 0 0 hLen
  rw [add_zero] at hZip
  change evalPolyAlgCoeffs (List.zipWith (· + ·) ps qs) a = _
  exact hZip.trans (congrArg₂ (· + ·)
    (evalPolyAlgCoeffs_replicate_zero_append _ _ a)
    (evalPolyAlgCoeffs_replicate_zero_append _ _ a))

omit [DecidableEq K] in
private theorem foldl_evalPolyAlg_map_scale {d : Nat} {A : FinAlgebra K d} (c : K) (a : AlgElem A) :
    ∀ (cs : List K) (acc : AlgElem A),
      (cs.map (c * ·)).foldl (fun acc b => acc * a + AlgElem.scalar b) (AlgElem.smul c acc) =
        AlgElem.smul c (cs.foldl (fun acc b => acc * a + AlgElem.scalar b) acc)
  | [], _ => rfl
  | x :: xs, acc => by
      change (xs.map (c * ·)).foldl _ (AlgElem.smul c acc * a + AlgElem.scalar (c * x)) =
        AlgElem.smul c (xs.foldl _ (acc * a + AlgElem.scalar x))
      have hStep : AlgElem.smul c acc * a + AlgElem.scalar (c * x) =
          AlgElem.smul c (acc * a + AlgElem.scalar x) := by
        rw [AlgElem.smul_add, AlgElem.smul_mul_left, ← AlgElem.scalar_mul_eq_smul c (AlgElem.scalar x),
          ← AlgElem.scalar_mul]
      rw [hStep]
      exact foldl_evalPolyAlg_map_scale c a xs _

theorem evalPolyAlg_scale {d : Nat} {A : FinAlgebra K d} (c : K) (f : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (DensePolynomial.scale c f) a = AlgElem.smul c (evalPolyAlg f a) := by
  unfold DensePolynomial.scale
  rw [evalPolyAlg_normalize]
  have h := foldl_evalPolyAlg_map_scale c a f.coeffs 0
  rw [AlgElem.smul_zero] at h
  exact h

theorem evalPolyAlg_neg {d : Nat} {A : FinAlgebra K d} (f : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (-f) a = -(evalPolyAlg f a) := by
  have hNeg : -f = DensePolynomial.scale (-1 : K) f := by
    apply DensePolynomial.ext
    rw [DensePolynomial.neg_coeffs]
    change f.normalize.coeffs.map (-·) = (DensePolynomial.scale (-1 : K) f).coeffs
    rw [← DensePolynomial.scale_normalize (-1 : K) f]
    unfold DensePolynomial.scale
    have hMap : ∀ cs : List K, cs.map ((-1 : K) * ·) = cs.map (-·) := by
      intro cs
      induction cs with
      | nil => rfl
      | cons x xs ih => rw [List.map_cons, List.map_cons, ih]; exact congrArg (· :: _) (by ring1)
    rw [hMap]
    have hNegEq : (-f).coeffs = f.normalize.coeffs.map (-·) := DensePolynomial.neg_coeffs f
    have hEq := congrArg DensePolynomial.coeffs (DensePolynomial.normalize_neg f)
    rw [hNegEq] at hEq
    have hSub : (⟨f.normalize.coeffs.map (-·)⟩ : DensePolynomial K) = -f := DensePolynomial.ext hNegEq.symm
    rw [hSub]; exact hEq.symm
  rw [hNeg, evalPolyAlg_scale]
  apply AlgElem.ext; intro i
  rw [AlgElem.smul_val, vecSmul_apply, AlgElem.neg_val, vecNeg_apply]; ring1

theorem evalPolyAlg_sub {d : Nat} {A : FinAlgebra K d} (f g : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (f - g) a = evalPolyAlg f a - evalPolyAlg g a := by
  change evalPolyAlg (f + (-g)) a = _
  rw [evalPolyAlg_add, evalPolyAlg_neg]; ring1

theorem evalPolyAlg_shift {d : Nat} {A : FinAlgebra K d} (n : Nat) (f : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (DensePolynomial.shift n f) a = evalPolyAlg f a * a ^ n := by
  unfold DensePolynomial.shift
  cases hZ : f.isZero with
  | true =>
      rw [ite_eq_left rfl, evalPolyAlg_zero, evalPolyAlg_eq_zero_of_isZero hZ, zero_mul]
  | false =>
      rw [ite_eq_right (fun h => Bool.noConfusion h)]
      change evalPolyAlgCoeffs (f.normalize.coeffs ++ List.replicate n 0) a = _
      unfold evalPolyAlgCoeffs
      rw [Fold.foldl_append]
      have hRep : ∀ (k : Nat) (acc : AlgElem A),
          (List.replicate k 0).foldl (fun acc c => acc * a + AlgElem.scalar c) acc = acc * a ^ k := by
        intro k
        induction k with
        | zero => intro acc; change acc = acc * a ^ 0; rw [pow_zero, mul_one]
        | succ k ih =>
            intro acc
            rw [List.replicate_succ]
            change (List.replicate k 0).foldl _ (acc * a + AlgElem.scalar 0) = acc * a ^ (k + 1)
            rw [AlgElem.scalar_zero, add_zero, ih, pow_succ]; ring1
      rw [hRep n _]
      exact congrArg (· * a ^ n) (evalPolyAlg_normalize f a)

theorem evalPolyAlg_mul {d : Nat} {A : FinAlgebra K d} (f g : DensePolynomial K) (a : AlgElem A) :
    evalPolyAlg (f * g) a = evalPolyAlg f a * evalPolyAlg g a := by
  change evalPolyAlg (DensePolynomial.mulPolynomial f g) a = _
  unfold DensePolynomial.mulPolynomial
  have hGo : ∀ (cs : List K) (acc : DensePolynomial K),
      evalPolyAlg (cs.foldl (fun acc c => DensePolynomial.shift 1 acc + DensePolynomial.scale c g) acc) a =
        cs.foldl (fun acc c => acc * a + AlgElem.scalar c * evalPolyAlg g a) (evalPolyAlg acc a) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc
        change evalPolyAlg (rest.foldl _ (DensePolynomial.shift 1 acc + DensePolynomial.scale c g)) a =
          rest.foldl _ (evalPolyAlg acc a * a + AlgElem.scalar c * evalPolyAlg g a)
        rw [ih, evalPolyAlg_add, evalPolyAlg_shift, evalPolyAlg_scale, pow_one,
          AlgElem.scalar_mul_eq_smul]
  have hPull : ∀ (cs : List K) (acc : AlgElem A),
      cs.foldl (fun acc c => acc * a + AlgElem.scalar c * evalPolyAlg g a) (acc * evalPolyAlg g a) =
        cs.foldl (fun acc c => acc * a + AlgElem.scalar c) acc * evalPolyAlg g a := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro acc
        change rest.foldl _ ((acc * evalPolyAlg g a) * a + AlgElem.scalar c * evalPolyAlg g a) =
          rest.foldl _ (acc * a + AlgElem.scalar c) * evalPolyAlg g a
        have hStep : (acc * evalPolyAlg g a) * a + AlgElem.scalar c * evalPolyAlg g a =
            (acc * a + AlgElem.scalar c) * evalPolyAlg g a := by ring1
        rw [hStep]; exact ih _
  rw [hGo f.coeffs 0, evalPolyAlg_zero]
  have h0 := hPull f.coeffs 0
  rw [zero_mul] at h0
  exact h0

omit [DecidableEq K] in
theorem evalPolyAlg_polyOfAscCoeffs {d n : Nat} {A : FinAlgebra K d}
    (cs : Fin n → K) (a : AlgElem A) :
    evalPolyAlg (polyOfAscCoeffs cs) a = sumFin (fun i : Fin n => AlgElem.scalar (cs i) * a ^ i.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold polyOfAscCoeffs evalPolyAlg
      have hOfFn : List.ofFn (fun i : Fin (n + 1) => cs ⟨n + 1 - 1 - i.val, by omega0⟩) =
          cs ⟨n, Nat.lt_succ_self n⟩ ::
            List.ofFn (fun i : Fin n => cs ⟨n - 1 - i.val, by have := i.isLt; omega0⟩) := by
        rw [OfFn.Basic.ofFn_succ]
        congr 1
        apply OfFn.Basic.ofFn_congr; intro i
        apply congrArg cs; apply Fin.ext
        change n + 1 - 1 - (i.val + 1) = n - 1 - i.val; omega0
      rw [hOfFn, evalPolyAlgCoeffs_cons, OfFn.Basic.length_ofFn]
      have hTail : evalPolyAlgCoeffs
          (List.ofFn (fun i : Fin n => cs ⟨n - 1 - i.val, by have := i.isLt; omega0⟩)) a =
          sumFin (fun i : Fin n => AlgElem.scalar (cs i.castSucc) * a ^ i.val) :=
        ih (fun i : Fin n => cs i.castSucc)
      rw [hTail, sumFin_split (left := n) (right := 1), sumFin_succ]
      have hZ0 : sumFin (fun i : Fin 0 => AlgElem.scalar (cs (Fin.natAdd n i.succ)) *
          a ^ (Fin.natAdd n i.succ).val) = 0 := rfl
      rw [hZ0, add_zero]
      have hLast : Fin.natAdd n (0 : Fin 1) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (Nat.add_zero n)
      rw [hLast, add_comm]; rfl

omit [DecidableEq K] in
theorem eval_polyOfAscCoeffs {n : Nat} (cs : Fin n → K) (x : K) :
    (polyOfAscCoeffs cs).eval x = sumFin (fun i : Fin n => cs i * x ^ i.val) := by
  have h := evalPolyAlg_polyOfAscCoeffs (A := baseAlg K) cs (AlgElem.scalar x)
  have hEval : ∀ (f : DensePolynomial K),
      evalPolyAlg (A := baseAlg K) f (AlgElem.scalar x) = AlgElem.scalar (f.eval x) := by
    intro f
    unfold evalPolyAlg DensePolynomial.eval
    induction f.coeffs with
    | nil => exact (AlgElem.scalar_zero (A := baseAlg K)).symm
    | cons c rest ih =>
        rw [evalPolyAlgCoeffs_cons, DensePolynomial.evalCoeffs_cons_expansion, ih,
          AlgElem.scalar_add, AlgElem.scalar_mul, AlgElem.scalar_pow]
  rw [hEval] at h
  have hSumSc : ∀ {m : Nat} (g : Fin m → K),
      sumFin (fun i => AlgElem.scalar (A := baseAlg K) (g i)) = AlgElem.scalar (sumFin g) := by
    intro m
    induction m with
    | zero => intro _; exact (AlgElem.scalar_zero (A := baseAlg K)).symm
    | succ m ih => intro g; rw [sumFin_succ, ih, sumFin_succ, AlgElem.scalar_add]
  have hR : sumFin (fun i : Fin n => AlgElem.scalar (A := baseAlg K) (cs i) * (AlgElem.scalar x) ^ i.val) =
      AlgElem.scalar (sumFin fun i : Fin n => cs i * x ^ i.val) := by
    rw [← hSumSc]
    apply sumFin_congr; intro i
    rw [← AlgElem.scalar_pow, AlgElem.scalar_mul]
  rw [hR] at h
  have hSc : ∀ k : K, (AlgElem.scalar (A := baseAlg K) k).val ⟨0, Nat.zero_lt_one⟩ = k := fun k => by
    change (vecSmul k (baseAlg K).one).get ⟨0, Nat.zero_lt_one⟩ = k
    rw [vecSmul_apply]
    change k * (vectorOfFn fun _ : Fin 1 => (1 : K)) ⟨0, Nat.zero_lt_one⟩ = k
    rw [vectorOfFn_apply, mul_one]
  have hVal := congrArg (fun v : AlgElem (baseAlg K) => v.val ⟨0, Nat.zero_lt_one⟩) h
  rw [hSc, hSc] at hVal
  exact hVal

/-- Read the ascending degree-`k` coefficient of a normalized dense polynomial. -/
@[expose] def coeffAsc (f : DensePolynomial K) (k : Nat) : K :=
  let cs := f.normalize.coeffs
  if h : k < cs.length then cs.get ⟨cs.length - 1 - k, by omega0⟩ else 0

/-- Extract a `Vec K d` of ascending coefficients of `f` (truncating above degree `d - 1`). -/
@[expose] def vecOfPoly (d : Nat) (f : DensePolynomial K) : Vec K d :=
  vectorOfFn fun i : Fin d => coeffAsc f i.val

/-- Convert `v : Vec K d` to the dense polynomial `∑_{i < d} v_i X^i`. -/
@[expose] def polyOfVec {d : Nat} (v : Vec K d) : DensePolynomial K :=
  polyOfAscCoeffs (fun i : Fin d => v.get i)

theorem eval_polyOfVec_vecOfPoly (d : Nat) (f : DensePolynomial K)
    (hDeg : f.degreeCount ≤ d) (x : K) :
    (polyOfVec (vecOfPoly d f)).eval x = f.eval x := by
  unfold polyOfVec
  rw [eval_polyOfAscCoeffs]
  let cs := f.normalize.coeffs
  have hLen : cs.length ≤ d := hDeg
  have hEvalCs : ∀ (ls : List K),
      DensePolynomial.evalCoeffs x ls =
        sumFin (fun i : Fin ls.length => ls.get ⟨ls.length - 1 - i.val, by omega0⟩ * x ^ i.val) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons c rest ih =>
        rw [DensePolynomial.evalCoeffs_cons_expansion, ih,
          sumFin_split (left := rest.length) (right := 1), sumFin_succ]
        have hZ0 : sumFin (fun i : Fin 0 =>
            (c :: rest).get ⟨(c :: rest).length - 1 - (Fin.natAdd rest.length i.succ).val,
              Fin.elim0 i⟩ *
              x ^ (Fin.natAdd rest.length i.succ).val) = 0 := rfl
        rw [hZ0, add_zero]
        conv_rhs => rw [add_comm]
        congr 1
        · have hIdx : (⟨(c :: rest).length - 1 - (Fin.natAdd rest.length (0 : Fin 1)).val,
              by change rest.length + 1 - 1 - (rest.length + 0) < rest.length + 1; omega0⟩ : Fin (c :: rest).length) =
              ⟨0, Nat.zero_lt_succ _⟩ := by
            apply Fin.ext; change rest.length + 1 - 1 - (rest.length + 0) = 0; omega0
          have hExp : (Fin.natAdd rest.length (0 : Fin 1)).val = rest.length := Nat.add_zero _
          rw [hIdx, hExp]; rfl
        · apply sumFin_congr; intro i
          have hIdx : (⟨(c :: rest).length - 1 - (Fin.castAdd 1 i).val,
              by have := i.isLt; change rest.length + 1 - 1 - i.val < rest.length + 1; omega0⟩ :
                Fin (c :: rest).length) =
              (⟨rest.length - 1 - i.val, by have := i.isLt; omega0⟩ : Fin rest.length).succ := by
            apply Fin.ext; change rest.length + 1 - 1 - i.val = (rest.length - 1 - i.val) + 1
            have := i.isLt; omega0
          rw [hIdx]; rfl
  rw [← DensePolynomial.eval_normalize f x]
  change _ = DensePolynomial.evalCoeffs x cs
  rw [hEvalCs cs]
  have hSplit : d = cs.length + (d - cs.length) := (Nat.add_sub_of_le hLen).symm
  let g : Fin d → K := fun i => (vecOfPoly d f).get i * x ^ i.val
  have hCast : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → K),
      sumFin f1 = sumFin (fun i : Fin n2 => f1 ⟨i.val, by omega0⟩) := by
    intro n1 n2 h f1; subst h; rfl
  change sumFin g = _
  rw [hCast d (cs.length + (d - cs.length)) hSplit g, sumFin_split]
  have hRight0 : sumFin (fun i : Fin (d - cs.length) =>
      g ⟨(Fin.natAdd cs.length i).val, by have := (Fin.natAdd cs.length i).isLt; omega0⟩) = 0 := by
    calc
      _ = sumFin (fun _ : Fin (d - cs.length) => (0 : K)) := by
            apply sumFin_congr; intro i
            dsimp only [g, vecOfPoly, coeffAsc]
            rw [vectorOfFn_apply]
            have hNotLt : ¬(Fin.natAdd cs.length i).val < cs.length := by
              change ¬cs.length + i.val < cs.length; omega0
            rw [dite_eq_right hNotLt, zero_mul]
      _ = 0 := sumFin_zero
  rw [hRight0, add_zero]
  apply sumFin_congr; intro i
  dsimp only [g, vecOfPoly, coeffAsc]
  rw [vectorOfFn_apply]
  have hLt : (Fin.castAdd (d - cs.length) i).val < cs.length := i.isLt
  rw [dite_eq_left hLt]
  rfl

/-- Irreducibility predicate for a nonzero polynomial `m` over `K`. -/
@[expose] def PolyIrreducible (m : DensePolynomial K) : Prop :=
  ∀ a b : DensePolynomial K, a.isZero = false → b.isZero = false →
    (∀ x : K, m.eval x = a.eval x * b.eval x) → a.natDegree = 0 ∨ b.natDegree = 0

/-- Construct the explicit monogenic field extension `K[X]/(m)` as a `FinFieldExt K m.natDegree`
for any irreducible polynomial `m` over a characteristic-zero explicit field `K`. -/
def monogenicFieldExt (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    FinFieldExt K m.natDegree := by
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : ∀ p : DensePolynomial K, (DensePolynomial.divMod p m).remainder.degreeCount ≤ d := fun p => by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p m hNz
    rw [hMCount] at hLt
    exact Nat.le_of_lt_succ hLt
  let red (p : DensePolynomial K) : Vec K d := vecOfPoly d (DensePolynomial.divMod p m).remainder
  have hRed_congr : ∀ p q : DensePolynomial K,
      (∃ u : DensePolynomial K, ∀ x : K, p.eval x - q.eval x = u.eval x * m.eval x) →
      red p = red q := by
    intro p q ⟨u, hu⟩
    let rp := (DensePolynomial.divMod p m).remainder
    let rq := (DensePolynomial.divMod q m).remainder
    let qp := (DensePolynomial.divMod p m).quotient
    let qq := (DensePolynomial.divMod q m).quotient
    have hDiffEval : ∀ x : K, (rp - rq).eval x = ((u - qp + qq) * m).eval x := fun x => by
      have hp := DensePolynomial.divMod_eval_equation p m x
      have hq := DensePolynomial.divMod_eval_equation q m x
      have hSub := hu x
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_add,
        DensePolynomial.eval_sub]
      calc rp.eval x - rq.eval x
          = (p.eval x - q.eval x) - m.eval x * qp.eval x + m.eval x * qq.eval x := by
            rw [← hp, ← hq]; ring1
      _ = u.eval x * m.eval x - m.eval x * qp.eval x + m.eval x * qq.eval x := by rw [hSub]
      _ = (u.eval x - qp.eval x + qq.eval x) * m.eval x := by ring1
    have hEqNorm : rp.normalize = rq.normalize := by
      by_cases hZero : (rp - rq).isZero = true
      · apply charZero_normalized_eq_of_eval_eq hK (DensePolynomial.normalize_normalize rp)
          (DensePolynomial.normalize_normalize rq)
        intro x
        have h0 := DensePolynomial.eval_eq_zero_of_isZero hZero x
        rw [DensePolynomial.eval_sub] at h0
        rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize]
        calc rp.eval x = (rp.eval x - rq.eval x) + rq.eval x := by ring1
        _ = 0 + rq.eval x := by rw [h0]
        _ = rq.eval x := zero_add _
      · exfalso
        have hNzDiff : (rp - rq).isZero = false := by
          cases h : (rp - rq).isZero with
          | false => rfl
          | true => exact False.elim (hZero h)
        have hNormEq := charZero_normalize_eq_of_eval_eq hK hDiffEval
        have hProdNz : (u - qp + qq).isZero = false := by
          cases h : (u - qp + qq).isZero with
          | false => rfl
          | true =>
              exfalso
              have h0 : ∀ x : K, (rp - rq).eval x = 0 := fun x => by
                rw [hDiffEval x, DensePolynomial.eval_mul,
                  DensePolynomial.eval_eq_zero_of_isZero h x, zero_mul]
              have hZ := charZero_isZero_of_eval_zero hK h0
              rw [hZ] at hNzDiff; exact Bool.noConfusion hNzDiff
        have hDegDiff : (rp - rq).natDegree = (u - qp + qq).natDegree + m.natDegree := by
          have h1 : (rp - rq).natDegree = (rp - rq).normalize.natDegree :=
            (DensePolynomial.natDegree_normalize _).symm
          rw [h1, hNormEq, DensePolynomial.natDegree_normalize]
          exact charZero_natDegree_mul hProdNz hNz
        have hDegLe : (rp - rq).degreeCount ≤ d := by
          have hRpNorm : rp.normalize = rp := DensePolynomial.divMod_remainder_normalize p m
          have hSub := DensePolynomial.degreeCount_sub_le_of_normalized (q := rq) hRpNorm
          have hRp := hRemDeg p
          have hRq := hRemDeg q
          have hMax : max rp.degreeCount rq.degreeCount ≤ d := nat_max_le hRp hRq
          exact Nat.le_trans hSub hMax
        have hDiffCount := DensePolynomial.natDegree_add_one_eq_degreeCount hNzDiff
        omega0
    have hRpNorm : rp.normalize = rp := DensePolynomial.divMod_remainder_normalize p m
    have hRqNorm : rq.normalize = rq := DensePolynomial.divMod_remainder_normalize q m
    have hRpRq : rp = rq := hRpNorm.symm.trans (hEqNorm.trans hRqNorm)
    change vecOfPoly d rp = vecOfPoly d rq; rw [hRpRq]
  have hRed_polyOfVec : ∀ v : Vec K d, red (polyOfVec v) = v := by
    intro v
    have hDegV : (polyOfVec v).degreeCount ≤ d := by
      unfold polyOfVec polyOfAscCoeffs
      have hLen : (List.ofFn fun i : Fin d => v.get ⟨d - 1 - i.val, by omega0⟩).length = d :=
        OfFn.Basic.length_ofFn
      exact Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length _) (Nat.le_of_eq hLen)
    have hRemEq : (DensePolynomial.divMod (polyOfVec v) m).remainder.normalize = (polyOfVec v).normalize := by
      have h1 : ∀ x : K, ((DensePolynomial.divMod (polyOfVec v) m).remainder).eval x = (polyOfVec v).eval x := by
        by_cases hZ : (polyOfVec v).isZero = true
        · intro x
          have hEq := DensePolynomial.divMod_eval_equation (polyOfVec v) m x
          have hQ0 : (DensePolynomial.divMod (polyOfVec v) m).quotient.isZero = true := by
            by_cases hQF : (DensePolynomial.divMod (polyOfVec v) m).quotient.isZero = true
            · exact hQF
            · exfalso
              have hQFalse : (DensePolynomial.divMod (polyOfVec v) m).quotient.isZero = false := by
                cases h : (DensePolynomial.divMod (polyOfVec v) m).quotient.isZero with
                | false => rfl
                | true => exact False.elim (hQF h)
              have hEqR : ∀ y, ((DensePolynomial.divMod (polyOfVec v) m).remainder).eval y =
                  (-(DensePolynomial.divMod (polyOfVec v) m).quotient * m).eval y := fun y => by
                have hE := DensePolynomial.divMod_eval_equation (polyOfVec v) m y
                rw [DensePolynomial.eval_eq_zero_of_isZero hZ y] at hE
                rw [DensePolynomial.eval_mul, DensePolynomial.eval_neg]
                calc (DensePolynomial.divMod (polyOfVec v) m).remainder.eval y
                    = ((DensePolynomial.divMod (polyOfVec v) m).remainder.eval y +
                        m.eval y * (DensePolynomial.divMod (polyOfVec v) m).quotient.eval y) -
                        m.eval y * (DensePolynomial.divMod (polyOfVec v) m).quotient.eval y := by ring1
                _ = 0 - m.eval y * (DensePolynomial.divMod (polyOfVec v) m).quotient.eval y := by rw [hE]
                _ = -((DensePolynomial.divMod (polyOfVec v) m).quotient.eval y) * m.eval y := by ring1
              have hNormE := charZero_normalize_eq_of_eval_eq hK hEqR
              have hNegNz : (-(DensePolynomial.divMod (polyOfVec v) m).quotient).isZero = false := by
                cases h : (-(DensePolynomial.divMod (polyOfVec v) m).quotient).isZero with
                | false => rfl
                | true =>
                    exfalso
                    have h0Q : ∀ y, (DensePolynomial.divMod (polyOfVec v) m).quotient.eval y = 0 := fun y => by
                      have h1 := DensePolynomial.eval_eq_zero_of_isZero h y
                      rw [DensePolynomial.eval_neg] at h1
                      calc _ = -(-((DensePolynomial.divMod (polyOfVec v) m).quotient.eval y)) := by ring1
                      _ = -0 := by rw [h1]
                      _ = 0 := by ring1
                    have hZQ := charZero_isZero_of_eval_zero hK h0Q
                    rw [hZQ] at hQFalse; exact Bool.noConfusion hQFalse
              have hDegR := hRemDeg (polyOfVec v)
              have hRemNz : (DensePolynomial.divMod (polyOfVec v) m).remainder.isZero = false := by
                cases h : (DensePolynomial.divMod (polyOfVec v) m).remainder.isZero with
                | false => rfl
                | true =>
                    exfalso
                    have h0M : ∀ y, ((-(DensePolynomial.divMod (polyOfVec v) m).quotient) * m).eval y = 0 :=
                      fun y => (hEqR y).symm.trans (DensePolynomial.eval_eq_zero_of_isZero h y)
                    have hProdNz := charZero_poly_mul_eq_zero hK hNegNz hNz
                    rw [charZero_isZero_of_eval_zero hK h0M] at hProdNz
                    exact Bool.noConfusion hProdNz
              have hR1 : (DensePolynomial.divMod (polyOfVec v) m).remainder.natDegree =
                  (-(DensePolynomial.divMod (polyOfVec v) m).quotient).natDegree + m.natDegree := by
                rw [← DensePolynomial.natDegree_normalize, hNormE, DensePolynomial.natDegree_normalize]
                exact charZero_natDegree_mul hNegNz hNz
              have hRC := DensePolynomial.natDegree_add_one_eq_degreeCount hRemNz
              omega0
          rw [DensePolynomial.eval_eq_zero_of_isZero hQ0 x, mul_zero, add_zero] at hEq
          exact hEq
        · have hVFalse : (polyOfVec v).isZero = false := by
            cases h : (polyOfVec v).isZero with
            | false => rfl
            | true => exact False.elim (hZ h)
          have hDegLt : (polyOfVec v).natDegree < m.natDegree := by
            have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hVFalse; omega0
          have hDiv := DensePolynomial.divMod_of_natDegree_lt hDegLt
          intro x
          rw [hDiv.2, DensePolynomial.eval_normalize]
      exact charZero_normalize_eq_of_eval_eq hK h1
    have hEvalEq : ∀ x : K, (polyOfVec (red (polyOfVec v))).eval x = (polyOfVec v).eval x := fun x => by
      rw [eval_polyOfVec_vecOfPoly d _ (hRemDeg _), ← DensePolynomial.eval_normalize, hRemEq,
        DensePolynomial.eval_normalize]
    have hZeroDiff : ∀ x : K, (polyOfVec (vecSub (red (polyOfVec v)) v)).eval x = 0 := fun x => by
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      have h1 : sumFin (fun i : Fin d => (vecSub (red (polyOfVec v)) v).get i * x ^ i.val) =
          (polyOfVec (red (polyOfVec v))).eval x - (polyOfVec v).eval x := by
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_sub]
        apply sumFin_congr; intro i; rw [vecSub_apply]; ring1
      change sumFin (fun i : Fin d => (vecSub (red (polyOfVec v)) v).get i * x ^ i.val) = 0
      rw [h1, hEvalEq x, sub_self]
    have hDiffZ := charZero_isZero_of_eval_zero hK hZeroDiff
    apply vector_ext; intro i
    have hZeroCoord : (vecSub (red (polyOfVec v)) v).get i = 0 := by
      have hAll0 : ∀ (n : Nat) (cs : Fin n → K), (polyOfAscCoeffs cs).isZero = true → ∀ j : Fin n, cs j = 0 := by
        intro n
        induction n with
        | zero => intro _ _ j; exact Fin.elim0 j
        | succ n ih =>
            intro cs hZ j
            have hOfFn : (polyOfAscCoeffs cs).coeffs =
                cs ⟨n, Nat.lt_succ_self n⟩ ::
                  (polyOfAscCoeffs (fun k : Fin n => cs k.castSucc)).coeffs := by
              change List.ofFn (fun i : Fin (n + 1) => cs ⟨n + 1 - 1 - i.val, by omega0⟩) =
                cs ⟨n, Nat.lt_succ_self n⟩ ::
                  List.ofFn (fun k : Fin n => cs (⟨n - 1 - k.val, by omega0⟩ : Fin n).castSucc)
              rw [OfFn.Basic.ofFn_succ]
              congr 1
              apply OfFn.Basic.ofFn_congr; intro k
              apply congrArg cs; apply Fin.ext; change n + 1 - 1 - (k.val + 1) = n - 1 - k.val; omega0
            have hNorm0 := DensePolynomial.normalize_eq_zero_of_isZero hZ
            have hHead0 : cs ⟨n, Nat.lt_succ_self n⟩ = 0 := by
              by_cases hc0 : cs ⟨n, Nat.lt_succ_self n⟩ = 0
              · exact hc0
              · exfalso
                have hDrop : ((polyOfAscCoeffs cs).coeffs).dropWhile (fun c => decide (c = 0)) =
                    (polyOfAscCoeffs cs).coeffs := by
                  rw [hOfFn]
                  change (match decide (cs ⟨n, Nat.lt_succ_self n⟩ = 0) with
                    | true => _ | false => cs ⟨n, Nat.lt_succ_self n⟩ :: _) = _
                  rw [decide_eq_false hc0]
                have hC0 : (polyOfAscCoeffs cs).normalize.coeffs = [] := congrArg DensePolynomial.coeffs hNorm0
                change ((polyOfAscCoeffs cs).coeffs).dropWhile (fun c => decide (c = 0)) = [] at hC0
                rw [hDrop, hOfFn] at hC0
                cases hC0
            have hTailZ : (polyOfAscCoeffs (fun k : Fin n => cs k.castSucc)).isZero = true := by
              apply charZero_isZero_of_eval_zero hK; intro x
              have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ x
              unfold DensePolynomial.eval at h0
              rw [hOfFn, DensePolynomial.evalCoeffs_cons_expansion, hHead0, zero_mul, zero_add] at h0
              exact h0
            by_cases hj : j.val = n
            · have hJEq : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
              rw [hJEq]; exact hHead0
            · have hjLt : j.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
              have hJEq : j = (⟨j.val, hjLt⟩ : Fin n).castSucc := Fin.ext rfl
              rw [hJEq]; exact ih _ hTailZ ⟨j.val, hjLt⟩
      exact hAll0 d _ hDiffZ i
    rw [vecSub_apply] at hZeroCoord
    calc (red (polyOfVec v)).get i = ((red (polyOfVec v)).get i - v.get i) + v.get i := by ring1
    _ = 0 + v.get i := by rw [hZeroCoord]
    _ = v.get i := zero_add _
  have hRed_eval : ∀ p : DensePolynomial K,
      ∃ u : DensePolynomial K, ∀ x : K, (polyOfVec (red p)).eval x - p.eval x = u.eval x * m.eval x := fun p => by
    refine ⟨-(DensePolynomial.divMod p m).quotient, fun x => ?_⟩
    rw [eval_polyOfVec_vecOfPoly d _ (hRemDeg p) x, DensePolynomial.eval_neg]
    have hEq := DensePolynomial.divMod_eval_equation p m x
    calc (DensePolynomial.divMod p m).remainder.eval x - p.eval x
        = (DensePolynomial.divMod p m).remainder.eval x -
            ((DensePolynomial.divMod p m).remainder.eval x +
              m.eval x * (DensePolynomial.divMod p m).quotient.eval x) := by rw [hEq]
    _ = -((DensePolynomial.divMod p m).quotient.eval x) * m.eval x := by ring1
  let oneVec : Vec K d := unitVec ⟨0, hDeg⟩
  have hPolyOne : ∀ x : K, (polyOfVec oneVec).eval x = 1 := fun x => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    calc
      sumFin (fun i : Fin d => (unitVec ⟨0, hDeg⟩).get i * x ^ i.val)
          = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
            apply sumFin_congr; intro i
            rw [unitVec_apply]
            by_cases hi : i = ⟨0, hDeg⟩
            · subst hi; rw [ite_eq_left rfl]; change (1 : K) * x ^ 0 = 1; rw [pow_zero, mul_one]
            · rw [ite_eq_right hi, zero_mul]
      _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
  have hPolyAdd : ∀ u v : Vec K d, ∀ x : K,
      (polyOfVec (vecAdd u v)).eval x = (polyOfVec u).eval x + (polyOfVec v).eval x := fun u v x => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
    apply sumFin_congr; intro i; rw [vecAdd_apply]; ring1
  have hPolySmul : ∀ (c : K) (u : Vec K d) (x : K),
      (polyOfVec (vecSmul c u)).eval x = c * (polyOfVec u).eval x := fun c u x => by
    unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_mul_left]
    apply sumFin_congr; intro i; rw [vecSmul_apply]; ring1
  let mulVec (u v : Vec K d) : Vec K d := red (polyOfVec u * polyOfVec v)
  let alg : FinAlgebra K d :=
    { one := oneVec
      mul := mulVec
      mul_comm := fun u v => hRed_congr _ _ ⟨0, fun x => by
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_zero, zero_mul]; ring1⟩
      mul_assoc := fun u v w => by
        obtain ⟨q1, hq1⟩ := hRed_eval (polyOfVec u * polyOfVec v)
        obtain ⟨q2, hq2⟩ := hRed_eval (polyOfVec v * polyOfVec w)
        apply hRed_congr
        refine ⟨q1 * polyOfVec w - polyOfVec u * q2, fun x => ?_⟩
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
          DensePolynomial.eval_mul, DensePolynomial.eval_mul]
        have h1 := hq1 x; rw [DensePolynomial.eval_mul] at h1
        have h2 := hq2 x; rw [DensePolynomial.eval_mul] at h2
        have hp1 : (polyOfVec (mulVec u v)).eval x =
            (polyOfVec u).eval x * (polyOfVec v).eval x + q1.eval x * m.eval x := by
          calc _ = ((polyOfVec (mulVec u v)).eval x - (polyOfVec u).eval x * (polyOfVec v).eval x) +
              (polyOfVec u).eval x * (polyOfVec v).eval x := by ring1
          _ = _ := by rw [h1]; ring1
        have hp2 : (polyOfVec (mulVec v w)).eval x =
            (polyOfVec v).eval x * (polyOfVec w).eval x + q2.eval x * m.eval x := by
          calc _ = ((polyOfVec (mulVec v w)).eval x - (polyOfVec v).eval x * (polyOfVec w).eval x) +
              (polyOfVec v).eval x * (polyOfVec w).eval x := by ring1
          _ = _ := by rw [h2]; ring1
        rw [hp1, hp2]; ring1
      one_mul := fun u => by
        have hEq := hRed_congr (polyOfVec oneVec * polyOfVec u) (polyOfVec u) ⟨0, fun x => by
          rw [DensePolynomial.eval_mul, hPolyOne x, one_mul, DensePolynomial.eval_zero, zero_mul, sub_self]⟩
        exact hEq.trans (hRed_polyOfVec u)
      mul_add_left := fun u v w => by
        have h1 := hRed_congr (polyOfVec u * polyOfVec (vecAdd v w))
          (polyOfVec (mulVec u v) + polyOfVec (mulVec u w)) (by
            obtain ⟨q1, hq1⟩ := hRed_eval (polyOfVec u * polyOfVec v)
            obtain ⟨q2, hq2⟩ := hRed_eval (polyOfVec u * polyOfVec w)
            refine ⟨-(q1 + q2), fun x => ?_⟩
            rw [DensePolynomial.eval_mul, hPolyAdd v w x, DensePolynomial.eval_add,
              DensePolynomial.eval_neg, DensePolynomial.eval_add]
            have e1 := hq1 x; rw [DensePolynomial.eval_mul] at e1
            have e2 := hq2 x; rw [DensePolynomial.eval_mul] at e2
            calc (polyOfVec u).eval x * ((polyOfVec v).eval x + (polyOfVec w).eval x) -
                ((polyOfVec (mulVec u v)).eval x + (polyOfVec (mulVec u w)).eval x)
                = -((polyOfVec (mulVec u v)).eval x - (polyOfVec u).eval x * (polyOfVec v).eval x) -
                  ((polyOfVec (mulVec u w)).eval x - (polyOfVec u).eval x * (polyOfVec w).eval x) := by ring1
            _ = -(q1.eval x * m.eval x) - (q2.eval x * m.eval x) := by rw [e1, e2]
            _ = -(q1.eval x + q2.eval x) * m.eval x := by ring1)
        have h2 := hRed_congr (polyOfVec (mulVec u v) + polyOfVec (mulVec u w))
          (polyOfVec (vecAdd (mulVec u v) (mulVec u w))) ⟨0, fun x => by
            rw [DensePolynomial.eval_add, hPolyAdd, DensePolynomial.eval_zero, zero_mul, sub_self]⟩
        exact h1.trans (h2.trans (hRed_polyOfVec _))
      mul_smul_left := fun c u v => by
        obtain ⟨q1, hq1⟩ := hRed_eval (polyOfVec u * polyOfVec v)
        have h1 := hRed_congr (polyOfVec (vecSmul c u) * polyOfVec v)
          (polyOfVec (vecSmul c (mulVec u v))) ⟨-DensePolynomial.scale c q1, fun x => by
            rw [DensePolynomial.eval_mul, hPolySmul c u x, hPolySmul c (mulVec u v) x,
              DensePolynomial.eval_neg, DensePolynomial.eval_scale]
            have e1 := hq1 x; rw [DensePolynomial.eval_mul] at e1
            calc c * (polyOfVec u).eval x * (polyOfVec v).eval x - c * (polyOfVec (mulVec u v)).eval x
                = -(c * ((polyOfVec (mulVec u v)).eval x - (polyOfVec u).eval x * (polyOfVec v).eval x)) := by ring1
            _ = -(c * (q1.eval x * m.eval x)) := by rw [e1]
            _ = -(c * q1.eval x) * m.eval x := by ring1⟩
        exact h1.trans (hRed_polyOfVec _) }
  letI : DecidableEq (Vec K d) := vecDecidableEq
  let invFn (v : Vec K d) : Vec K d :=
    if _ : v = vecZero d then vecZero d
    else
      let res := GCD.extendedGCD (polyOfVec v) m
      let u := res.gcd.leadingCoeff
      red (DensePolynomial.scale u⁻¹ res.left)
  have hInvSpec : ∀ v : Vec K d, v ≠ vecZero d → alg.mul v (invFn v) = alg.one := by
    intro v hNe
    have hPolyNz : (polyOfVec v).isZero = false := by
      cases h : (polyOfVec v).isZero with
      | false => rfl
      | true =>
          exfalso; apply hNe
          have h0 := hRed_congr (polyOfVec v) (0 : DensePolynomial K) ⟨(0 : DensePolynomial K), fun t => by
            rw [DensePolynomial.eval_eq_zero_of_isZero h t, DensePolynomial.eval_zero, zero_mul, sub_self]⟩
          have hR0 : red (0 : DensePolynomial K) = vecZero d := by
            have hZero : (polyOfVec (vecZero (K := K) d)).isZero = true := by
              apply charZero_isZero_of_eval_zero hK; intro t
              unfold polyOfVec; rw [eval_polyOfAscCoeffs]
              calc sumFin (fun i : Fin d => (vecZero d).get i * t ^ i.val)
                  = sumFin (fun _ : Fin d => (0 : K)) :=
                    sumFin_congr fun i => by rw [vecZero_apply, zero_mul]
                _ = 0 := sumFin_zero
            have hC := hRed_congr (0 : DensePolynomial K) (polyOfVec (vecZero (K := K) d))
              ⟨(0 : DensePolynomial K), fun t => by
              rw [DensePolynomial.eval_zero, DensePolynomial.eval_eq_zero_of_isZero hZero t, zero_mul, sub_self]⟩
            exact hC.trans (hRed_polyOfVec (vecZero d))
          exact (hRed_polyOfVec v).symm.trans (h0.trans hR0)
    let res := GCD.extendedGCD (polyOfVec v) m
    have hGcdNz : res.gcd.isZero = false := res.nonzero (Or.inr hNz)
    have hQFacNz : res.qFactor.isZero = false := by
      cases h : res.qFactor.isZero with
      | false => rfl
      | true =>
          exfalso
          have hM0 : ∀ t : K, m.eval t = 0 := fun t => by
            rw [res.qIdentity t, DensePolynomial.eval_eq_zero_of_isZero h t, mul_zero]
          have hMZ := charZero_isZero_of_eval_zero hK hM0
          rw [hMZ] at hNz; exact Bool.noConfusion hNz
    have hGcdDeg0 : res.gcd.natDegree = 0 := by
      rcases hIrred res.gcd res.qFactor hGcdNz hQFacNz res.qIdentity with hG0 | hQ0
      · exact hG0
      · exfalso
        have hMDeg : m.natDegree = res.gcd.natDegree + res.qFactor.natDegree := by
          have hNorm := charZero_normalize_eq_of_eval_eq hK (fun t =>
            (res.qIdentity t).trans (DensePolynomial.eval_mul res.gcd res.qFactor t).symm)
          rw [← DensePolynomial.natDegree_normalize m, hNorm, DensePolynomial.natDegree_normalize]
          exact charZero_natDegree_mul hGcdNz hQFacNz
        rw [hQ0, Nat.add_zero] at hMDeg
        have hLe := res.degreeLeLeft hPolyNz
        have hXDeg : (polyOfVec v).natDegree < d := by
          have hC := DensePolynomial.natDegree_add_one_eq_degreeCount hPolyNz
          have hLen : (polyOfVec v).degreeCount ≤ d :=
            Nat.le_trans (DensePolynomial.degreeCount_le_coeffs_length _)
              (Nat.le_of_eq OfFn.Basic.length_ofFn)
          omega0
        omega0
    let u := res.gcd.leadingCoeff
    have huNz : u ≠ 0 := DensePolynomial.leadingCoeff_ne_zero hGcdNz
    have hGcdConst : res.gcd = DensePolynomial.constant u :=
      res.normalized.symm.trans (DensePolynomial.normalize_eq_constant_leadingCoeff_of_degree_zero hGcdNz hGcdDeg0)
    have hInvEq : invFn v = red (DensePolynomial.scale u⁻¹ res.left) := by
      dsimp only [invFn]; rw [dite_eq_right hNe]
    rw [hInvEq]
    obtain ⟨q1, hq1⟩ := hRed_eval (DensePolynomial.scale u⁻¹ res.left)
    have hCong := hRed_congr (polyOfVec v * polyOfVec (red (DensePolynomial.scale u⁻¹ res.left)))
      (polyOfVec oneVec) ⟨polyOfVec v * q1 - DensePolynomial.scale u⁻¹ res.right, fun t => by
        rw [DensePolynomial.eval_mul, hPolyOne t, DensePolynomial.eval_sub, DensePolynomial.eval_mul,
          DensePolynomial.eval_scale]
        have hR := res.identity t
        rw [hGcdConst, DensePolynomial.eval_constant] at hR
        have h1 : (1 : K) = u⁻¹ * (res.left.eval t * (polyOfVec v).eval t +
            res.right.eval t * m.eval t) := by
          rw [← hR, mul_comm u⁻¹, ExplicitField.mul_inv_cancel u huNz]
        have hQ := hq1 t; rw [DensePolynomial.eval_scale] at hQ
        have hPolyRed : (polyOfVec (red (DensePolynomial.scale u⁻¹ res.left))).eval t =
            u⁻¹ * res.left.eval t + q1.eval t * m.eval t := by
          calc _ = ((polyOfVec (red (DensePolynomial.scale u⁻¹ res.left))).eval t - u⁻¹ * res.left.eval t) +
              u⁻¹ * res.left.eval t := by ring1
          _ = _ := by rw [hQ]; ring1
        rw [hPolyRed]
        calc (polyOfVec v).eval t * (u⁻¹ * res.left.eval t + q1.eval t * m.eval t) - 1
            = (polyOfVec v).eval t * (u⁻¹ * res.left.eval t + q1.eval t * m.eval t) -
              u⁻¹ * (res.left.eval t * (polyOfVec v).eval t + res.right.eval t * m.eval t) := by rw [← h1]
        _ = ((polyOfVec v).eval t * q1.eval t - u⁻¹ * res.right.eval t) * m.eval t := by ring1⟩
    exact hCong.trans (hRed_polyOfVec oneVec)
  have hOneNz : alg.one ≠ vecZero d := fun h0 => by
    have h := congrArg (fun v : Vec K d => v.get ⟨0, hDeg⟩) h0
    change (unitVec ⟨0, hDeg⟩).get ⟨0, hDeg⟩ = (vecZero d).get ⟨0, hDeg⟩ at h
    rw [unitVec_apply, ite_eq_left rfl, vecZero_apply] at h
    exact one_ne_zero_of_charZero hK h
  exact
    { toFinAlgebra := alg
      one_ne_zero := hOneNz
      inv := invFn
      inv_zero := by dsimp only [invFn]; rw [dite_eq_left rfl]
      mul_inv_cancel := hInvSpec }

/-- Unit vector of the monogenic field extension `K[X]/(m)`. -/
theorem monogenicFieldExt_one (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    (monogenicFieldExt hK m hNz hDeg hIrred).one = unitVec ⟨0, hDeg⟩ := by rfl

/-- Multiplication in the monogenic field extension `K[X]/(m)` reduces products modulo `m`. -/
theorem monogenicFieldExt_mul (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (u v : Vec K m.natDegree) :
    (monogenicFieldExt hK m hNz hDeg hIrred).mul u v =
      vecOfPoly m.natDegree (DensePolynomial.divMod (polyOfVec u * polyOfVec v) m).remainder := by rfl

/-- Canonical quotient projection `K[X] → K[X]/(m)` sending `p ↦ p mod m`. -/
@[expose] def monogenicProj (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (p : DensePolynomial K) : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra :=
  ⟨vecOfPoly m.natDegree (DensePolynomial.divMod p m).remainder⟩

/-- Canonical generator `X mod m` of the monogenic field extension `K[X]/(m)`. -/
def monogenicGen (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra :=
  monogenicProj hK m hNz hDeg hIrred (DensePolynomial.shift 1 (DensePolynomial.constant 1))

/-- Universal homomorphism `K[X]/(m) → A` sending `X mod m ↦ y` for any root `y` of `m` in `A`. -/
def monogenicHom (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {dA : Nat} {A : FinAlgebra K dA} (y : AlgElem A) (hy : evalPolyAlg m y = 0) :
    AlgHom (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra A := by
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : ∀ p : DensePolynomial K, (DensePolynomial.divMod p m).remainder.degreeCount ≤ d := fun p => by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p m hNz
    rw [hMCount] at hLt
    exact Nat.le_of_lt_succ hLt
  have hEvalEqOfEval : ∀ p q : DensePolynomial K, (∀ x : K, p.eval x = q.eval x) →
      evalPolyAlg p y = evalPolyAlg q y := fun p q hEq => by
    rw [← evalPolyAlg_normalize p y, ← evalPolyAlg_normalize q y, charZero_normalize_eq_of_eval_eq hK hEq]
  have hEvalRem : ∀ p : DensePolynomial K,
      evalPolyAlg (polyOfVec (vecOfPoly d (DensePolynomial.divMod p m).remainder)) y = evalPolyAlg p y := fun p => by
    have h1 : evalPolyAlg (polyOfVec (vecOfPoly d (DensePolynomial.divMod p m).remainder)) y =
        evalPolyAlg (DensePolynomial.divMod p m).remainder y :=
      hEvalEqOfEval _ _ (eval_polyOfVec_vecOfPoly d _ (hRemDeg p))
    rw [h1]
    have h2 := hEvalEqOfEval ((DensePolynomial.divMod p m).remainder +
        m * (DensePolynomial.divMod p m).quotient) p (fun x => by
      rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
      exact DensePolynomial.divMod_eval_equation p m x)
    rw [evalPolyAlg_add, evalPolyAlg_mul, hy, zero_mul, add_zero] at h2
    exact h2
  exact
    { toFun := fun x => evalPolyAlg (polyOfVec x.val) y
      map_one := by
        have h1 : ∀ x : K, (polyOfVec (1 : AlgElem E.toFinAlgebra).val).eval x =
            (DensePolynomial.constant 1).eval x := fun x => by
          rw [DensePolynomial.eval_constant]
          change (polyOfVec E.one).eval x = 1
          rw [monogenicFieldExt_one]
          unfold polyOfVec; rw [eval_polyOfAscCoeffs]
          calc sumFin (fun i : Fin d => (unitVec ⟨0, hDeg⟩).get i * x ^ i.val)
              = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
                apply sumFin_congr; intro i; rw [unitVec_apply]
                by_cases hi : i = ⟨0, hDeg⟩
                · subst hi; rw [ite_eq_left rfl]; change (1 : K) * x ^ 0 = 1; rw [pow_zero, mul_one]
                · rw [ite_eq_right hi, zero_mul]
            _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
        exact (hEvalEqOfEval _ _ h1).trans (by rw [evalPolyAlg_constant, AlgElem.scalar_one])
      map_add := fun u v => by
        have h1 : ∀ x : K, (polyOfVec (u + v).val).eval x = (polyOfVec u.val + polyOfVec v.val).eval x := fun x => by
          rw [DensePolynomial.eval_add]
          unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
          apply sumFin_congr; intro i; rw [AlgElem.add_val, vecAdd_apply]; ring1
        exact (hEvalEqOfEval _ _ h1).trans (evalPolyAlg_add _ _ y)
      map_mul := fun u v => by
        rw [AlgElem.mul_val, monogenicFieldExt_mul, hEvalRem, evalPolyAlg_mul]
      map_smul := fun c u => by
        have h1 : ∀ x : K, (polyOfVec (AlgElem.smul c u).val).eval x =
            (DensePolynomial.scale c (polyOfVec u.val)).eval x := fun x => by
          rw [DensePolynomial.eval_scale]
          unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_mul_left]
          apply sumFin_congr; intro i; rw [AlgElem.smul_val, vecSmul_apply]; ring1
        exact (hEvalEqOfEval _ _ h1).trans (evalPolyAlg_scale c _ y) }

theorem monogenicHom_proj (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {dA : Nat} {A : FinAlgebra K dA} (y : AlgElem A) (hy : evalPolyAlg m y = 0)
    (p : DensePolynomial K) :
    (monogenicHom hK m hNz hDeg hIrred y hy).toFun (monogenicProj hK m hNz hDeg hIrred p) =
      evalPolyAlg p y := by
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : (DensePolynomial.divMod p m).remainder.degreeCount ≤ d := by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt p m hNz
    rw [hMCount] at hLt
    exact Nat.le_of_lt_succ hLt
  have hEvalEqOfEval : ∀ f g : DensePolynomial K, (∀ x : K, f.eval x = g.eval x) →
      evalPolyAlg f y = evalPolyAlg g y := fun f g hEq => by
    rw [← evalPolyAlg_normalize f y, ← evalPolyAlg_normalize g y, charZero_normalize_eq_of_eval_eq hK hEq]
  change evalPolyAlg (polyOfVec (vecOfPoly d (DensePolynomial.divMod p m).remainder)) y = evalPolyAlg p y
  rw [hEvalEqOfEval _ _ (eval_polyOfVec_vecOfPoly d _ hRemDeg)]
  have h2 := hEvalEqOfEval ((DensePolynomial.divMod p m).remainder +
      m * (DensePolynomial.divMod p m).quotient) p (fun x => by
    rw [DensePolynomial.eval_add, DensePolynomial.eval_mul]
    exact DensePolynomial.divMod_eval_equation p m x)
  rw [evalPolyAlg_add, evalPolyAlg_mul, hy, zero_mul, add_zero] at h2
  exact h2

theorem monogenicHom_gen (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {dA : Nat} {A : FinAlgebra K dA} (y : AlgElem A) (hy : evalPolyAlg m y = 0) :
    (monogenicHom hK m hNz hDeg hIrred y hy).toFun (monogenicGen hK m hNz hDeg hIrred) = y := by
  unfold monogenicGen
  rw [monogenicHom_proj, evalPolyAlg_shift, evalPolyAlg_constant, AlgElem.scalar_one, one_mul, pow_one]

/-- Evaluating any polynomial `p` at `monogenicGen` yields `monogenicProj p`. -/
theorem evalPolyAlg_monogenicGen_eq_proj (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (p : DensePolynomial K) :
    evalPolyAlg p (monogenicGen hK m hNz hDeg hIrred) = monogenicProj hK m hNz hDeg hIrred p := by
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
  have hRemDeg : ∀ q : DensePolynomial K, (DensePolynomial.divMod q m).remainder.degreeCount ≤ d := fun q => by
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt q m hNz
    rw [hMCount] at hLt
    exact Nat.le_of_lt_succ hLt
  have hRemEq : ∀ a b : DensePolynomial K,
      (∃ u : DensePolynomial K, ∀ t : K, a.eval t - b.eval t = u.eval t * m.eval t) →
      monogenicProj hK m hNz hDeg hIrred a = monogenicProj hK m hNz hDeg hIrred b := by
    intro a b ⟨u, hu⟩
    apply AlgElem.ext_val
    let ra := (DensePolynomial.divMod a m).remainder
    let rb := (DensePolynomial.divMod b m).remainder
    have hDiff : ∀ t : K, (ra - rb).eval t =
        ((u - (DensePolynomial.divMod a m).quotient + (DensePolynomial.divMod b m).quotient) * m).eval t := fun t => by
      have ha := DensePolynomial.divMod_eval_equation a m t
      have hb := DensePolynomial.divMod_eval_equation b m t
      have hSub := hu t
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_add, DensePolynomial.eval_sub]
      calc ra.eval t - rb.eval t
          = (a.eval t - b.eval t) - m.eval t * (DensePolynomial.divMod a m).quotient.eval t +
              m.eval t * (DensePolynomial.divMod b m).quotient.eval t := by rw [← ha, ← hb]; ring1
      _ = _ := by rw [hSub]; ring1
    by_cases hZ : (ra - rb).isZero = true
    · have hEqN : ra = rb :=
        charZero_normalized_eq_of_eval_eq hK (DensePolynomial.divMod_remainder_normalize a m)
          (DensePolynomial.divMod_remainder_normalize b m) (fun t => by
            have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ t
            rw [DensePolynomial.eval_sub] at h0
            calc ra.eval t = (ra.eval t - rb.eval t) + rb.eval t := by ring1
            _ = rb.eval t := by rw [h0, zero_add])
      change vecOfPoly d ra = vecOfPoly d rb; rw [hEqN]
    · exfalso
      have hNzD : (ra - rb).isZero = false := by cases h : (ra - rb).isZero <;> [rfl; exact False.elim (hZ h)]
      have hNormE := charZero_normalize_eq_of_eval_eq hK hDiff
      have hQNz : (u - (DensePolynomial.divMod a m).quotient +
          (DensePolynomial.divMod b m).quotient).isZero = false := by
        cases h : (u - (DensePolynomial.divMod a m).quotient +
            (DensePolynomial.divMod b m).quotient).isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 : ∀ t, (ra - rb).eval t = 0 := fun t => by
              rw [hDiff t, DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero h t, zero_mul]
            have hZ0 := charZero_isZero_of_eval_zero hK h0
            rw [hZ0] at hNzD; exact Bool.noConfusion hNzD
      have hDegD : (ra - rb).natDegree =
          (u - (DensePolynomial.divMod a m).quotient + (DensePolynomial.divMod b m).quotient).natDegree +
            m.natDegree := by
        rw [← DensePolynomial.natDegree_normalize (ra - rb), hNormE, DensePolynomial.natDegree_normalize]
        exact charZero_natDegree_mul hQNz hNz
      have hSub := DensePolynomial.degreeCount_sub_le_of_normalized (q := rb)
        (DensePolynomial.divMod_remainder_normalize a m)
      have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hNzD
      have hRa := hRemDeg a; have hRb := hRemDeg b
      have hMax : max ra.degreeCount rb.degreeCount ≤ d := nat_max_le hRa hRb
      have hLeD : (ra - rb).degreeCount ≤ d := Nat.le_trans hSub hMax
      omega0
  have hProjPolyVec : ∀ v : Vec K d, monogenicProj hK m hNz hDeg hIrred (polyOfVec v) = ⟨v⟩ := by
    intro v
    have hMul1 : (1 : AlgElem E.toFinAlgebra) * ⟨v⟩ = ⟨v⟩ := one_mul _
    rw [← hMul1]
    have hMulEq : (1 : AlgElem E.toFinAlgebra) * ⟨v⟩ =
        monogenicProj hK m hNz hDeg hIrred (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec v) := by
      apply AlgElem.ext_val; rw [AlgElem.mul_val, monogenicFieldExt_mul]; rfl
    rw [hMulEq]
    apply hRemEq
    refine ⟨0, fun t => ?_⟩
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_zero, zero_mul]
    have h1 : (polyOfVec (1 : AlgElem E.toFinAlgebra).val).eval t = 1 := by
      change (polyOfVec E.one).eval t = 1
      rw [monogenicFieldExt_one]
      unfold polyOfVec; rw [eval_polyOfAscCoeffs]
      calc sumFin (fun i : Fin d => (unitVec ⟨0, hDeg⟩).get i * t ^ i.val)
          = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
            apply sumFin_congr; intro i; rw [unitVec_apply]
            by_cases hi : i = ⟨0, hDeg⟩
            · subst hi; rw [ite_eq_left rfl]; change (1 : K) * t ^ 0 = 1; rw [pow_zero, mul_one]
            · rw [ite_eq_right hi, zero_mul]
        _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
    rw [h1, one_mul, sub_self]
  have hProjAdd : ∀ f g : DensePolynomial K,
      monogenicProj hK m hNz hDeg hIrred (f + g) =
        monogenicProj hK m hNz hDeg hIrred f + monogenicProj hK m hNz hDeg hIrred g := fun f g => by
    have hSum : monogenicProj hK m hNz hDeg hIrred f + monogenicProj hK m hNz hDeg hIrred g =
        monogenicProj hK m hNz hDeg hIrred (polyOfVec (vecAdd (monogenicProj hK m hNz hDeg hIrred f).val
          (monogenicProj hK m hNz hDeg hIrred g).val)) :=
      (hProjPolyVec _).symm
    rw [hSum]
    apply hRemEq
    refine ⟨(DensePolynomial.divMod f m).quotient + (DensePolynomial.divMod g m).quotient, fun t => ?_⟩
    rw [DensePolynomial.eval_add, DensePolynomial.eval_add]
    have hVecAdd : (polyOfVec (vecAdd (monogenicProj hK m hNz hDeg hIrred f).val
        (monogenicProj hK m hNz hDeg hIrred g).val)).eval t =
        (DensePolynomial.divMod f m).remainder.eval t + (DensePolynomial.divMod g m).remainder.eval t := by
      have h1 : (polyOfVec (vecAdd (monogenicProj hK m hNz hDeg hIrred f).val
          (monogenicProj hK m hNz hDeg hIrred g).val)).eval t =
          (polyOfVec (monogenicProj hK m hNz hDeg hIrred f).val).eval t +
          (polyOfVec (monogenicProj hK m hNz hDeg hIrred g).val).eval t := by
        unfold polyOfVec; rw [eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, eval_polyOfAscCoeffs, ← sumFin_add]
        apply sumFin_congr; intro i; rw [vecAdd_apply]; ring1
      rw [h1]
      unfold monogenicProj
      rw [eval_polyOfVec_vecOfPoly d _ (hRemDeg f), eval_polyOfVec_vecOfPoly d _ (hRemDeg g)]
    rw [hVecAdd]
    have hf := DensePolynomial.divMod_eval_equation f m t
    have hg := DensePolynomial.divMod_eval_equation g m t
    rw [← hf, ← hg]; ring1
  have hProjMul : ∀ f g : DensePolynomial K,
      monogenicProj hK m hNz hDeg hIrred (f * g) =
        monogenicProj hK m hNz hDeg hIrred f * monogenicProj hK m hNz hDeg hIrred g := fun f g => by
    have hRhs : monogenicProj hK m hNz hDeg hIrred f * monogenicProj hK m hNz hDeg hIrred g =
        monogenicProj hK m hNz hDeg hIrred (polyOfVec (monogenicProj hK m hNz hDeg hIrred f).val *
          polyOfVec (monogenicProj hK m hNz hDeg hIrred g).val) := by
      apply AlgElem.ext_val; rw [AlgElem.mul_val, monogenicFieldExt_mul]; rfl
    rw [hRhs]
    apply hRemEq
    refine ⟨(DensePolynomial.divMod f m).quotient * g +
      (DensePolynomial.divMod f m).remainder * (DensePolynomial.divMod g m).quotient, fun t => ?_⟩
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_add,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    unfold monogenicProj
    rw [eval_polyOfVec_vecOfPoly d _ (hRemDeg f), eval_polyOfVec_vecOfPoly d _ (hRemDeg g)]
    have hf := DensePolynomial.divMod_eval_equation f m t
    have hg := DensePolynomial.divMod_eval_equation g m t
    rw [← hf, ← hg]; ring1
  have hProjConst : ∀ c : K, monogenicProj hK m hNz hDeg hIrred (DensePolynomial.constant c) =
      AlgElem.scalar c := fun c => by
    have hSc : (AlgElem.scalar c : AlgElem E.toFinAlgebra) = ⟨vecSmul c (unitVec ⟨0, hDeg⟩)⟩ := by
      apply AlgElem.ext_val; change vecSmul c E.one = _; rw [monogenicFieldExt_one]
    rw [hSc, ← hProjPolyVec]
    apply hRemEq
    refine ⟨0, fun t => ?_⟩
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_zero, zero_mul]
    unfold polyOfVec; rw [eval_polyOfAscCoeffs]
    have h1 : sumFin (fun i : Fin d => (vecSmul c (unitVec ⟨0, hDeg⟩)).get i * t ^ i.val) = c := by
      calc sumFin (fun i : Fin d => (vecSmul c (unitVec ⟨0, hDeg⟩)).get i * t ^ i.val)
          = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then c else 0) := by
            apply sumFin_congr; intro i; rw [vecSmul_apply, unitVec_apply]
            by_cases hi : i = ⟨0, hDeg⟩
            · subst hi; rw [ite_eq_left rfl]; change c * 1 * t ^ 0 = c; rw [pow_zero, mul_one, mul_one]
            · rw [ite_eq_right hi, ite_eq_right hi, mul_zero, zero_mul]
        _ = c := sumFin_ite_eq ⟨0, hDeg⟩ _
    rw [h1, sub_self]
  have hProjZero : monogenicProj hK m hNz hDeg hIrred 0 = 0 := by
    have hC0 := hProjConst 0
    rw [AlgElem.scalar_zero] at hC0
    have hEq := hRemEq 0 (DensePolynomial.constant 0) ⟨0, fun t => by
      rw [DensePolynomial.eval_zero, DensePolynomial.eval_constant, zero_mul, sub_self]⟩
    exact hEq.trans hC0
  have hPow : ∀ k : Nat, (monogenicGen hK m hNz hDeg hIrred) ^ k =
      monogenicProj hK m hNz hDeg hIrred (DensePolynomial.shift k (DensePolynomial.constant 1)) := by
    intro k
    induction k with
    | zero =>
        rw [pow_zero]
        have hEq := hRemEq (DensePolynomial.constant 1)
          (DensePolynomial.shift 0 (DensePolynomial.constant 1)) ⟨0, fun t => by
            rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_zero,
              pow_zero, mul_one, zero_mul, sub_self]⟩
        rw [← hEq, hProjConst, AlgElem.scalar_one]
    | succ k ihk =>
        rw [pow_succ, ihk]
        unfold monogenicGen
        rw [← hProjMul]
        apply hRemEq
        refine ⟨0, fun t => ?_⟩
        rw [DensePolynomial.eval_mul, DensePolynomial.eval_shift, DensePolynomial.eval_shift,
          DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_zero,
          pow_one, pow_succ, zero_mul]; ring1
  have hGo : ∀ (cs : List K),
      evalPolyAlgCoeffs cs (monogenicGen hK m hNz hDeg hIrred) =
        monogenicProj hK m hNz hDeg hIrred ⟨cs⟩ := by
    intro cs
    induction cs with
    | nil => exact hProjZero.symm
    | cons c rest ih =>
        rw [evalPolyAlgCoeffs_cons, ih, hPow rest.length, ← hProjConst c, ← hProjMul, ← hProjAdd]
        apply hRemEq
        refine ⟨0, fun t => ?_⟩
        rw [DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_constant,
          DensePolynomial.eval_shift, DensePolynomial.eval_constant, DensePolynomial.eval_zero, zero_mul]
        change c * (1 * t ^ rest.length) + DensePolynomial.evalCoeffs t rest -
          DensePolynomial.evalCoeffs t (c :: rest) = 0
        rw [DensePolynomial.evalCoeffs_cons_expansion]; ring1
  exact hGo p.coeffs

/-- Every element of `K[X]/(m)` equals `evalPolyAlg (polyOfVec x.val) monogenicGen`. -/
theorem monogenic_eq_evalPolyAlg (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    (x : AlgElem (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra) :
    evalPolyAlg (polyOfVec x.val) (monogenicGen hK m hNz hDeg hIrred) = x := by
  let E := monogenicFieldExt hK m hNz hDeg hIrred
  let d := m.natDegree
  rw [evalPolyAlg_monogenicGen_eq_proj]
  have hMul1 : (1 : AlgElem E.toFinAlgebra) * x = x := one_mul x
  conv_rhs => rw [← hMul1]
  have hEq : ∀ t : K,
      (polyOfVec x.val).eval t =
        (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val).eval t :=
    fun t => by
      rw [DensePolynomial.eval_mul]
      have h1 : (polyOfVec (1 : AlgElem E.toFinAlgebra).val).eval t = 1 := by
        change (polyOfVec E.one).eval t = 1
        rw [monogenicFieldExt_one]
        unfold polyOfVec; rw [eval_polyOfAscCoeffs]
        calc sumFin (fun i : Fin d => (unitVec ⟨0, hDeg⟩).get i * t ^ i.val)
            = sumFin (fun i : Fin d => if i = ⟨0, hDeg⟩ then (1 : K) else 0) := by
              apply sumFin_congr; intro i; rw [unitVec_apply]
              by_cases hi : i = ⟨0, hDeg⟩
              · subst hi; rw [ite_eq_left rfl]; change (1 : K) * t ^ 0 = 1; rw [pow_zero, mul_one]
              · rw [ite_eq_right hi, zero_mul]
          _ = 1 := sumFin_ite_eq ⟨0, hDeg⟩ _
      rw [h1, one_mul]
  have hRem : (DensePolynomial.divMod (polyOfVec x.val) m).remainder =
      (DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).remainder := by
    have hMCount : m.degreeCount = d + 1 := (DensePolynomial.natDegree_add_one_eq_degreeCount hNz).symm
    let ra := (DensePolynomial.divMod (polyOfVec x.val) m).remainder
    let rb := (DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).remainder
    have hDiff : ∀ t : K, (ra - rb).eval t =
        (((DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient -
          (DensePolynomial.divMod (polyOfVec x.val) m).quotient) * m).eval t := fun t => by
      have ha := DensePolynomial.divMod_eval_equation (polyOfVec x.val) m t
      have hb := DensePolynomial.divMod_eval_equation (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m t
      rw [DensePolynomial.eval_sub, DensePolynomial.eval_mul, DensePolynomial.eval_sub]
      have hp := hEq t
      let qa := (DensePolynomial.divMod (polyOfVec x.val) m).quotient
      let qb := (DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient
      have hb' : rb.eval t + m.eval t * qb.eval t = (polyOfVec x.val).eval t := hb.trans hp.symm
      calc ra.eval t - rb.eval t
          = ((ra.eval t + m.eval t * qa.eval t) - m.eval t * qa.eval t) -
            ((rb.eval t + m.eval t * qb.eval t) - m.eval t * qb.eval t) := by
            ring1
      _ = ((polyOfVec x.val).eval t - m.eval t * qa.eval t) -
            ((polyOfVec x.val).eval t - m.eval t * qb.eval t) := by
            rw [ha, hb']
      _ = _ := by ring1
    by_cases hZ : (ra - rb).isZero = true
    · exact charZero_normalized_eq_of_eval_eq hK (DensePolynomial.divMod_remainder_normalize _ m)
        (DensePolynomial.divMod_remainder_normalize _ m) (fun t => by
          have h0 := DensePolynomial.eval_eq_zero_of_isZero hZ t
          rw [DensePolynomial.eval_sub] at h0
          calc ra.eval t = (ra.eval t - rb.eval t) + rb.eval t := by ring1
          _ = rb.eval t := by rw [h0, zero_add])
    · exfalso
      have hNzD : (ra - rb).isZero = false := by cases h : (ra - rb).isZero <;> [rfl; exact False.elim (hZ h)]
      have hNE := charZero_normalize_eq_of_eval_eq hK hDiff
      have hQNz : ((DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient -
          (DensePolynomial.divMod (polyOfVec x.val) m).quotient).isZero = false := by
        cases h : ((DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient -
            (DensePolynomial.divMod (polyOfVec x.val) m).quotient).isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 : ∀ t, (ra - rb).eval t = 0 := fun t => by
              rw [hDiff t, DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero h t, zero_mul]
            have hZ0 := charZero_isZero_of_eval_zero hK h0
            rw [hZ0] at hNzD; exact Bool.noConfusion hNzD
      have hDegD : (ra - rb).natDegree =
          ((DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).quotient -
            (DensePolynomial.divMod (polyOfVec x.val) m).quotient).natDegree + m.natDegree := by
        rw [← DensePolynomial.natDegree_normalize (ra - rb), hNE, DensePolynomial.natDegree_normalize]
        exact charZero_natDegree_mul hQNz hNz
      have hSub := DensePolynomial.degreeCount_sub_le_of_normalized (q := rb)
        (DensePolynomial.divMod_remainder_normalize (polyOfVec x.val) m)
      have hDC := DensePolynomial.natDegree_add_one_eq_degreeCount hNzD
      have hRa : ra.degreeCount ≤ d := by
        have hLt := DensePolynomial.divMod_remainder_degreeCount_lt (polyOfVec x.val) m hNz
        rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
      have hRb : rb.degreeCount ≤ d := by
        have hLt := DensePolynomial.divMod_remainder_degreeCount_lt
          (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m hNz
        rw [hMCount] at hLt; exact Nat.le_of_lt_succ hLt
      have hMax : max ra.degreeCount rb.degreeCount ≤ d := nat_max_le hRa hRb
      have hLeD : (ra - rb).degreeCount ≤ d := Nat.le_trans hSub hMax
      omega0
  apply AlgElem.ext_val
  rw [AlgElem.mul_val, monogenicFieldExt_mul]
  change vecOfPoly d (DensePolynomial.divMod (polyOfVec x.val) m).remainder =
    vecOfPoly d (DensePolynomial.divMod (polyOfVec (1 : AlgElem E.toFinAlgebra).val * polyOfVec x.val) m).remainder
  rw [hRem]

/-- Two `AlgHom`s out of a monogenic field extension `K[X]/(m)` agree everywhere once they
agree on the canonical generator `monogenicGen`. -/
theorem monogenicHom_ext (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m)
    {dA : Nat} {A : FinAlgebra K dA}
    (f g : AlgHom (monogenicFieldExt hK m hNz hDeg hIrred).toFinAlgebra A)
    (hGen : f.toFun (monogenicGen hK m hNz hDeg hIrred) = g.toFun (monogenicGen hK m hNz hDeg hIrred)) :
    ∀ x, f.toFun x = g.toFun x := by
  intro x
  rw [← monogenic_eq_evalPolyAlg hK m hNz hDeg hIrred x, evalPolyAlg_hom f, evalPolyAlg_hom g, hGen]

/-- The canonical generator `monogenicGen` is a root of `m`. -/
theorem evalPolyAlg_monogenicGen (hK : CharZeroField K) (m : DensePolynomial K)
    (hNz : m.isZero = false) (hDeg : 1 ≤ m.natDegree) (hIrred : PolyIrreducible m) :
    evalPolyAlg m (monogenicGen hK m hNz hDeg hIrred) = 0 := by
  rw [evalPolyAlg_monogenicGen_eq_proj]
  have hRemM : (DensePolynomial.divMod m m).remainder = 0 := by
    let r := (DensePolynomial.divMod m m).remainder
    let q := (DensePolynomial.divMod m m).quotient
    have hEq : ∀ t : K, r.eval t = ((DensePolynomial.constant 1 - q) * m).eval t := fun t => by
      have he := DensePolynomial.divMod_eval_equation m m t
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_sub, DensePolynomial.eval_constant]
      calc r.eval t = (r.eval t + m.eval t * q.eval t) - m.eval t * q.eval t := by ring1
      _ = m.eval t - m.eval t * q.eval t := by rw [he]
      _ = (1 - q.eval t) * m.eval t := by ring1
    by_cases hZ : r.isZero = true
    · exact (DensePolynomial.divMod_remainder_normalize m m).symm.trans (DensePolynomial.normalize_eq_zero_of_isZero hZ)
    · exfalso
      have hNzR : r.isZero = false := by cases h : r.isZero <;> [rfl; exact False.elim (hZ h)]
      have hNormE := charZero_normalize_eq_of_eval_eq hK hEq
      have hQNz : (DensePolynomial.constant 1 - q).isZero = false := by
        cases h : (DensePolynomial.constant 1 - q).isZero with
        | false => rfl
        | true =>
            exfalso
            have h0 : ∀ t, r.eval t = 0 := fun t => by
              rw [hEq t, DensePolynomial.eval_mul, DensePolynomial.eval_eq_zero_of_isZero h t, zero_mul]
            have hZ0 := charZero_isZero_of_eval_zero hK h0
            rw [hZ0] at hNzR; exact Bool.noConfusion hNzR
      have hDegR : r.natDegree = (DensePolynomial.constant 1 - q).natDegree + m.natDegree := by
        rw [← DensePolynomial.natDegree_normalize r, hNormE, DensePolynomial.natDegree_normalize]
        exact charZero_natDegree_mul hQNz hNz
      have hLt : r.degreeCount < m.degreeCount := DensePolynomial.divMod_remainder_degreeCount_lt m m hNz
      have hC1 := DensePolynomial.natDegree_add_one_eq_degreeCount hNzR
      have hC2 := DensePolynomial.natDegree_add_one_eq_degreeCount hNz
      omega0
  have hCoeff0 : ∀ k : Nat, coeffAsc (0 : DensePolynomial K) k = 0 := fun k => by
    unfold coeffAsc
    have hNotLt : ¬k < (0 : DensePolynomial K).normalize.coeffs.length := Nat.not_lt_zero k
    exact dite_eq_right hNotLt
  apply AlgElem.ext; intro i
  unfold monogenicProj vecOfPoly
  rw [hRemM, vectorOfFn_apply, hCoeff0, AlgElem.zero_val, vecZero_apply]

end Monogenic

end Purelib.Algebra.Galois
