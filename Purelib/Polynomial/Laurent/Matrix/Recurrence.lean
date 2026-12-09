module

public import Purelib.Polynomial.Laurent.Matrix.Diagonalize
public import Purelib.LinearAlgebra.Matrix.NormalForm.Coordinates
public import Purelib.LinearAlgebra.Matrix.NormalForm.Compute
public import Purelib.Polynomial.Clearance.Circle.LinearFactor
public import Purelib.Polynomial.Winding.Circle.Operations
import Purelib.RootIsolation.Multiplicity.Circle.Comparison
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.DropWhile.Basic
import Purelib.Data.List.GetD
import Purelib.Data.List.Reverse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Gaussian.Multiplication
import Purelib.Polynomial.Dense.Multiplication
import Purelib.Polynomial.Winding.Circle.Comparison
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Polynomial.Winding.Circle.Product

/-!
# Block Toeplitz recurrence, coupled startup boundary map, and normal form

Constructs the half-line block Toeplitz operator `T_F`, whole-circle diagonal
factor certificates from unimodular polynomial diagonalization `U P V = diag(d_i)`,
certified inside/outside polynomial splittings, and the finite coupled startup
boundary normal form retaining both kernel and cokernel spaces separately.
-/

public section

namespace Purelib.Polynomial.Laurent.Matrix

open Purelib.Data
open Purelib.Data.List
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Rat.Fraction.Order.Arithmetic
open Rat.Fraction.Order.Field
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_add sumFin_zero sumFin_succ
  sumFin_mul_left sumFin_mul_right)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular NormalForm)
open Purelib.LinearAlgebra.Matrix.Multiplication (identity mul matrixVector matrixVector_apply)
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian.LinearFactor (linearFactor)
open Purelib.Polynomial.Dense.Gaussian.Power (polynomialPower)
open Purelib.Polynomial.Laurent.Basic (LaurentTerm LaurentPolynomial)
open Purelib.Polynomial.Clearance.Circle (Certificate)
open Purelib.RationalFunctions.Curve.Canonical.Circle

/-! ## Half-line block Toeplitz operator -/

/-- Extract the summed coefficient at exact integer exponent `k` from a `LaurentTerm` list. -/
@[expose] def termCoeffAt : List LaurentTerm → Int → Canonical
  | [], _ => 0
  | t :: rest, k => (if t.exponent.value = k then t.coefficient else 0) + termCoeffAt rest k

/-- Matrix coefficient `A_k ∈ M_n(Canonical)` of `F : MatrixLaurent n` at integer exponent `k`. -/
@[expose] def MatrixLaurent.coeff {n : Nat} (F : MatrixLaurent n) (k : Int) : SquareMatrix Canonical n :=
  matrixOfFn fun r c => termCoeffAt (F.entries r c).terms k

/-- Maximum nonnegative exponent displayed in a `LaurentTerm` list. -/
@[expose] def maxPosExpList : List LaurentTerm → Nat
  | [] => 0
  | t :: rest =>
      let cur := match t.exponent with
        | .nonnegative m => m
        | .negative _ => 0
      Nat.max cur (maxPosExpList rest)

/-- Uniform upper bound on nonnegative exponents across all entries of `F : MatrixLaurent n`. -/
@[expose] def MatrixLaurent.maxPosDeg {n : Nat} (F : MatrixLaurent n) : Nat :=
  MatrixLaurent.maxFin fun r : Fin n => MatrixLaurent.maxFin fun c : Fin n =>
    maxPosExpList (F.entries r c).terms

/-- Sum of a `Fin k`-indexed family of `Data.Vector Canonical n` vectors. -/
@[expose] def sumFinVec {k n : Nat} (f : Fin k → Data.Vector Canonical n) : Data.Vector Canonical n :=
  Data.Vector.Basic.vectorOfFn fun r => sumFin fun i => f i r

/-- Half-line block Toeplitz operator `(T_F u)_m = ∑_{k = -p}^{q} A_k u_{m - k}` (`u_{<0} = 0`),
matching the scalar convention `index(T_z) = -1`, `index(T_{z⁻¹}) = +1`. -/
@[expose] def toeplitzApply {n : Nat} (F : MatrixLaurent n)
    (u : Nat → Data.Vector Canonical n) (m : Nat) : Data.Vector Canonical n :=
  let p := F.poleBound
  let q := F.maxPosDeg
  sumFinVec fun idx : Fin (p + q + 1) =>
    let k : Int := (idx.val : Int) - (p : Int)
    let shiftIdx : Int := (m : Int) - k
    if 0 ≤ shiftIdx then
      matrixVector (F.coeff k) (u shiftIdx.toNat)
    else
      Data.Vector.Basic.vectorOfFn fun _ => 0

/-- `toeplitzApply F` maps the zero sequence to the zero vector at every site `m`. -/
theorem toeplitzApply_zero {n : Nat} (F : MatrixLaurent n) (m : Nat) :
    toeplitzApply F (fun _ => Data.Vector.Basic.vectorOfFn fun _ => 0) m =
      Data.Vector.Basic.vectorOfFn fun _ => 0 := by
  apply Data.Vector.Basic.vector_ext; intro r
  unfold toeplitzApply sumFinVec
  rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]
  have hZ : sumFin (fun idx : Fin (F.poleBound + F.maxPosDeg + 1) =>
      (if 0 ≤ (m : Int) - ((idx.val : Int) - (F.poleBound : Int)) then
        matrixVector (F.coeff ((idx.val : Int) - (F.poleBound : Int)))
          (Data.Vector.Basic.vectorOfFn fun _ => 0)
      else Data.Vector.Basic.vectorOfFn fun _ => 0) r) =
      sumFin (fun _ : Fin (F.poleBound + F.maxPosDeg + 1) => (0 : Canonical)) := by
    apply sumFin_congr; intro idx
    by_cases h : (0 : Int) ≤ (m : Int) - ((idx.val : Int) - (F.poleBound : Int))
    · rw [ite_eq_left h, matrixVector_apply]
      exact (sumFin_congr fun c => by rw [Data.Vector.Basic.vectorOfFn_apply, mul_zero]).trans sumFin_zero
    · rw [ite_eq_right h, Data.Vector.Basic.vectorOfFn_apply]
  exact hZ.trans sumFin_zero

/-- `toeplitzApply F` is additive in the input sequence. -/
theorem toeplitzApply_add {n : Nat} (F : MatrixLaurent n)
    (u v : Nat → Data.Vector Canonical n) (m : Nat) :
    toeplitzApply F (fun t => Data.Vector.Basic.vectorOfFn fun r => u t r + v t r) m =
      Data.Vector.Basic.vectorOfFn fun r => toeplitzApply F u m r + toeplitzApply F v m r := by
  apply Data.Vector.Basic.vector_ext; intro r
  unfold toeplitzApply sumFinVec
  rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply,
    Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply, ← sumFin_add]
  apply sumFin_congr; intro idx; dsimp only
  by_cases h : (0 : Int) ≤ (m : Int) - ((idx.val : Int) - (F.poleBound : Int))
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h,
      matrixVector_apply, matrixVector_apply, matrixVector_apply, ← sumFin_add]
    apply sumFin_congr; intro c
    rw [Data.Vector.Basic.vectorOfFn_apply, mul_add]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h,
      Data.Vector.Basic.vectorOfFn_apply, add_zero]

/-- `toeplitzApply F` is homogeneous under scalar multiplication. -/
theorem toeplitzApply_scale {n : Nat} (F : MatrixLaurent n) (a : Canonical)
    (u : Nat → Data.Vector Canonical n) (m : Nat) :
    toeplitzApply F (fun t => Data.Vector.Basic.vectorOfFn fun r => a * u t r) m =
      Data.Vector.Basic.vectorOfFn fun r => a * toeplitzApply F u m r := by
  apply Data.Vector.Basic.vector_ext; intro r
  unfold toeplitzApply sumFinVec
  rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply,
    Data.Vector.Basic.vectorOfFn_apply, ← sumFin_mul_left]
  apply sumFin_congr; intro idx; dsimp only
  by_cases h : (0 : Int) ≤ (m : Int) - ((idx.val : Int) - (F.poleBound : Int))
  · rw [ite_eq_left h, ite_eq_left h, matrixVector_apply, matrixVector_apply, ← sumFin_mul_left]
    apply sumFin_congr; intro c
    rw [Data.Vector.Basic.vectorOfFn_apply]; ring1
  · rw [ite_eq_right h, ite_eq_right h, Data.Vector.Basic.vectorOfFn_apply, mul_zero]

/-! ## Whole-circle upper bounds and automatic diagonal factor certificates -/

/-- Exact rational sum-of-squares upper bound for `normSq (x + y) ≤ 2 * normSq x + 2 * normSq y`. -/
private theorem normSq_add_le_two (x y : Canonical) :
    normSq (x + y) ≤ 2 * normSq x + 2 * normSq y := by
  have hDiff : 0 ≤ normSq (x - y) := Gaussian.Norm.Basic.normSq_nonneg (x - y)
  have hId : normSq (x + y) + normSq (x - y) = 2 * normSq x + 2 * normSq y := by
    rw [Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical,
      Gaussian.Norm.Basic.normSq_eq_canonical, Gaussian.Norm.Basic.normSq_eq_canonical]
    change (x.re + y.re) * (x.re + y.re) + (x.im + y.im) * (x.im + y.im) +
        ((x.re - y.re) * (x.re - y.re) + (x.im - y.im) * (x.im - y.im)) =
      2 * (x.re * x.re + x.im * x.im) + 2 * (y.re * y.re + y.im * y.im)
    ring1
  have hLe := add_le_add_direct (Basic.le_refl (normSq (x + y))) hDiff
  rw [add_zero, hId] at hLe
  exact hLe

/-- Horner upper-bound fold matching `DensePolynomial.evalCoeffs` on the unit circle. -/
private def circleUpperBoundFold (cs : List Canonical) (acc : Rational) : Rational :=
  cs.foldl (fun b a => 2 * b + 2 * normSq a) acc

private theorem circleUpperBoundFold_nonneg (cs : List Canonical) (acc : Rational) (hAcc : 0 ≤ acc) :
    0 ≤ circleUpperBoundFold cs acc := by
  induction cs generalizing acc with
  | nil => exact hAcc
  | cons a rest ih =>
      apply ih
      have h1 := mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) hAcc
      have h2 := mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) (Gaussian.Norm.Basic.normSq_nonneg a)
      have hSum := add_le_add_direct h1 h2
      rwa [add_zero] at hSum

private theorem normSq_foldl_le_circleUpperBoundFold (z : Canonical) (hUnit : normSq z = 1)
    (cs : List Canonical) (accVal : Canonical) (accBound : Rational)
    (hAcc : normSq accVal ≤ accBound) :
    normSq (cs.foldl (fun acc a => acc * z + a) accVal) ≤ circleUpperBoundFold cs accBound := by
  induction cs generalizing accVal accBound with
  | nil => exact hAcc
  | cons a rest ih =>
      apply ih
      have hStep := normSq_add_le_two (accVal * z) a
      rw [Gaussian.Norm.Basic.normSq_mul, hUnit, mul_one] at hStep
      have hMon := add_le_add_direct
        (mul_le_mul_of_nonneg_left_direct hAcc (by decide : (0 : Rational) ≤ 2))
        (Basic.le_refl (2 * normSq a))
      exact hStep.trans hMon

/-- Explicit positive rational upper bound `1 + circleUpperBoundFold p.coeffs 0` for `normSq (p.eval z)` on `S¹`. -/
def polyCircleUpperBound (p : DensePolynomial Canonical) : Rational :=
  1 + circleUpperBoundFold p.coeffs 0

/-- `polyCircleUpperBound p` is strictly positive for every `p`. -/
theorem polyCircleUpperBound_pos (p : DensePolynomial Canonical) : 0 < polyCircleUpperBound p := by
  unfold polyCircleUpperBound
  have hNn := circleUpperBoundFold_nonneg p.coeffs 0 (Basic.le_refl 0)
  have h1 := add_le_add_direct (Basic.le_refl (1 : Rational)) hNn
  rw [add_zero] at h1
  exact (by decide : (0 : Rational) < 1).trans_le h1

/-- On the unit circle (`z.normSq = 1`), `normSq (p.eval z) ≤ polyCircleUpperBound p`. -/
theorem normSq_eval_le_polyCircleUpperBound (p : DensePolynomial Canonical)
    {z : Canonical} (hUnit : z.normSq = 1) :
    normSq (p.eval z) ≤ polyCircleUpperBound p := by
  unfold polyCircleUpperBound DensePolynomial.eval DensePolynomial.evalCoeffs
  have hU : normSq z = 1 := (Gaussian.Norm.Basic.normSq_eq_canonical z).trans hUnit
  have hB := normSq_foldl_le_circleUpperBoundFold z hU p.coeffs 0 0
    (by rw [Gaussian.Norm.Basic.normSq_zero])
  have hAdd := add_le_add_direct (by decide : (0 : Rational) ≤ 1) hB
  rw [zero_add] at hAdd
  exact hAdd

/-- Finite product of positive rationals over `Fin k`. -/
@[expose] def prodFinRat : {k : Nat} → (Fin k → Rational) → Rational
  | 0, _ => 1
  | _ + 1, f => f 0 * prodFinRat fun i => f i.succ

private theorem prodFinRat_pos : {k : Nat} → {f : Fin k → Rational} →
    (∀ i, 0 < f i) → 0 < prodFinRat f
  | 0, _, _ => (by decide : (0 : Rational) < 1)
  | _ + 1, f, h => mul_pos_direct (h 0) (prodFinRat_pos fun i => h i.succ)

private theorem normSq_prodFin : {k : Nat} → (f : Fin k → Canonical) →
    normSq (prodFin f) = prodFinRat fun i => normSq (f i)
  | 0, _ => Gaussian.Norm.Basic.normSq_one
  | _ + 1, f => by
      change normSq (f 0 * prodFin fun i => f i.succ) = _
      rw [Gaussian.Norm.Basic.normSq_mul, normSq_prodFin]
      rfl

private theorem prodFinRat_le_prodFinRat : {k : Nat} → {f g : Fin k → Rational} →
    (∀ i, 0 ≤ f i) → (∀ i, f i ≤ g i) → prodFinRat f ≤ prodFinRat g
  | 0, _, _, _, _ => Basic.le_refl 1
  | _ + 1, f, g, hNn, hLe => by
      have hTailNn : 0 ≤ prodFinRat (fun i => f i.succ) := by
        have aux : ∀ {m : Nat} (a : Fin m → Rational), (∀ j, 0 ≤ a j) → 0 ≤ prodFinRat a := by
          intro m a ha
          induction m with
          | zero => exact (by decide : (0 : Rational) ≤ 1)
          | succ r ih => exact mul_nonneg_direct (ha 0) (ih (fun j => a j.succ) (fun j => ha j.succ))
        exact aux _ (fun i => hNn i.succ)
      have hGNn : 0 ≤ g 0 := (hNn 0).trans (hLe 0)
      exact mul_le_mul_direct (hLe 0) (prodFinRat_le_prodFinRat (fun i => hNn i.succ) (fun i => hLe i.succ))
        hTailNn hGNn

/-- Axiom-free congruence for `prodFinRat`. -/
private theorem prodFinRat_congr : {k : Nat} → {a b : Fin k → Rational} →
    (∀ i, a i = b i) → prodFinRat a = prodFinRat b
  | 0, _, _, _ => rfl
  | _ + 1, a, b, h => by
      change a 0 * prodFinRat (fun i => a i.succ) = b 0 * prodFinRat (fun i => b i.succ)
      rw [h 0, prodFinRat_congr (fun i => h i.succ)]

/-- Axiom-free splitting of `prodFinRat` at a single index `idx`. -/
private theorem prodFinRat_extract : {k : Nat} → (f : Fin k → Rational) → (idx : Fin k) →
    prodFinRat f = f idx * prodFinRat (fun i : Fin k => if i = idx then 1 else f i)
  | 0, _, idx => Fin.elim0 idx
  | m + 1, f, idx => by
      refine Fin.cases_induction ?_ (fun j => ?_) idx
      · change f 0 * prodFinRat (fun i => f i.succ) =
            f 0 * ((if (0 : Fin (m + 1)) = 0 then (1 : Rational) else f 0) *
              prodFinRat (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then 1 else f i.succ))
        rw [ite_eq_left rfl, one_mul]
        exact congrArg (f 0 * ·) (prodFinRat_congr fun i =>
          (ite_eq_right (fun h => by have := congrArg Fin.val h; change i.val + 1 = 0 at this; omega0)).symm)
      · change f 0 * prodFinRat (fun i => f i.succ) =
            f j.succ * ((if (0 : Fin (m + 1)) = j.succ then (1 : Rational) else f 0) *
              prodFinRat (fun i : Fin m => if i.succ = j.succ then 1 else f i.succ))
        rw [ite_eq_right (fun h => by have := congrArg Fin.val h; change 0 = j.val + 1 at this; omega0)]
        have ih := prodFinRat_extract (fun i : Fin m => f i.succ) j
        have hTail : prodFinRat (fun i : Fin m => if i = j then (1 : Rational) else f i.succ) =
            prodFinRat (fun i : Fin m => if i.succ = j.succ then 1 else f i.succ) := by
          apply prodFinRat_congr; intro i
          by_cases h : i = j
          · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right h, ite_eq_right (fun heq => h (Fin.ext (by
              have := congrArg Fin.val heq; change i.val + 1 = j.val + 1 at this; omega0)))]
        rw [ih, hTail]; ring1

/-- Construct a whole-circle `Certificate` for any polynomial `p` whose inverse polynomial `q`
satisfies `p(z) * q(z) = 1` on `S¹`. -/
def certificateOfPolyInverse (p q : DensePolynomial Canonical)
    (hInv : ∀ z : Canonical, z.normSq = 1 → p.eval z * q.eval z = 1) :
    Certificate p where
  bound := (polyCircleUpperBound q)⁻¹
  positive := inv_pos_direct (polyCircleUpperBound_pos q)
  lower := by
    intro z hUnit
    have hProd : normSq (p.eval z) * normSq (q.eval z) = 1 := by
      rw [← Gaussian.Norm.Basic.normSq_mul, hInv z hUnit, Gaussian.Norm.Basic.normSq_one]
    have hU := normSq_eval_le_polyCircleUpperBound q hUnit
    have hPos := polyCircleUpperBound_pos q
    have hLe := mul_le_mul_of_nonneg_left_direct hU (Gaussian.Norm.Basic.normSq_nonneg (p.eval z))
    rw [hProd] at hLe
    have hMul := mul_le_mul_of_nonneg_right_direct hLe (inv_pos_direct hPos).le
    rw [one_mul, mul_assoc, Rat.Fraction.Field.mul_inv_cancel _ hPos.ne.symm, mul_one] at hMul
    exact hMul

/-- If two normalized polynomials satisfy `p(z) * q(z) = 1` on `S¹`, both have raw circle winding `0`. -/
theorem raw_zero_of_polyInverse (p q : DensePolynomial Canonical)
    (hpNorm : p.normalize = p) (hqNorm : q.normalize = q)
    (hInv : ∀ z : Canonical, z.normSq = 1 → p.eval z * q.eval z = 1) :
    Winding.Circle.raw (Boundary.Substitutions.prepare p) = 0 := by
  have hInvSym : ∀ z : Canonical, z.normSq = 1 → q.eval z * p.eval z = 1 := fun z hu => by
    rw [mul_comm]; exact hInv z hu
  let certP := certificateOfPolyInverse p q hInv
  let certQ := certificateOfPolyInverse q p hInvSym
  let pathsP := Boundary.Substitutions.prepare p
  let pathsQ := Boundary.Substitutions.prepare q
  let compP := RootIsolation.Multiplicity.Circle.Comparison.prepare pathsP (certP.onBoundary pathsP) hpNorm
  let compQ := RootIsolation.Multiplicity.Circle.Comparison.prepare pathsQ (certQ.onBoundary pathsQ) hqNorm
  let prodPaths := Boundary.Substitutions.prepare (p * q)
  let onePaths := Boundary.Substitutions.prepare (DensePolynomial.constant 1)
  have hMul := Winding.Circle.raw_mul certP certQ pathsP pathsQ prodPaths
  have hEqOne := Winding.Circle.Comparison.raw_eq_of_eval_eq (certP.product certQ) prodPaths onePaths
    (fun z hu => by rw [DensePolynomial.eval_mul, DensePolynomial.eval_constant]; exact (hInv z hu).symm)
  have hOneZero := Winding.Circle.raw_constant 1 onePaths
  have hSumZero : Winding.Circle.raw pathsP + Winding.Circle.raw pathsQ = 0 := by
    rw [← hMul, ← hEqOne, hOneZero]
  rw [compP.raw_eq, compQ.raw_eq] at hSumZero
  have hCountZero : compP.inventory.insideCount = 0 := by omega0
  rw [compP.raw_eq, hCountZero]; rfl

/-- Finite polynomial product `∏_i d_i` over `Fin k`. -/
@[expose] def polyProdFin : {k : Nat} → (Fin k → DensePolynomial Canonical) → DensePolynomial Canonical
  | 0, _ => DensePolynomial.constant 1
  | _ + 1, f => f 0 * polyProdFin fun i => f i.succ

/-- Evaluating `polyProdFin f` at `z` equals `prodFin (fun i => (f i).eval z)`. -/
theorem eval_polyProdFin : {k : Nat} → (f : Fin k → DensePolynomial Canonical) → (z : Canonical) →
    (polyProdFin f).eval z = prodFin fun i => (f i).eval z
  | 0, _, z => DensePolynomial.eval_constant 1 z
  | _ + 1, f, z => by
      change (f 0 * polyProdFin fun i => f i.succ).eval z = _
      rw [DensePolynomial.eval_mul, eval_polyProdFin]
      rfl

/-- Finite sum of `Int` values over `Fin k`. -/
@[expose] def sumFinInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinInt fun i => f i.succ

/-- Finite sum of `Nat` values over `Fin k`. -/
@[expose] def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFinNat fun i => f i.succ

/-- Cast of `sumFinNat` to `Int` equals `sumFinInt` of casts. -/
theorem intCast_sumFinNat : {k : Nat} → (f : Fin k → Nat) →
    ((sumFinNat f : Nat) : Int) = sumFinInt fun i => (f i : Int)
  | 0, _ => rfl
  | _ + 1, f => by
      change ((f 0 + sumFinNat (fun i => f i.succ) : Nat) : Int) =
        (f 0 : Int) + sumFinInt (fun i => (f i.succ : Int))
      rw [← intCast_sumFinNat (fun i => f i.succ)]
      omega0

/-- Congruence for `sumFinInt`. -/
theorem sumFinInt_congr : {k : Nat} → {f g : Fin k → Int} →
    (∀ i, f i = g i) → sumFinInt f = sumFinInt g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      change f 0 + sumFinInt (fun i => f i.succ) = g 0 + sumFinInt (fun i => g i.succ)
      rw [h 0, sumFinInt_congr (fun i => h i.succ)]

/-- Factor a constant out of `sumFinInt`. -/
theorem sumFinInt_mul_left : {k : Nat} → (c : Int) → (f : Fin k → Int) →
    c * sumFinInt f = sumFinInt fun i => c * f i
  | 0, c, _ => by change c * 0 = 0; ring1
  | _ + 1, c, f => by
      change c * (f 0 + sumFinInt fun i => f i.succ) = c * f 0 + sumFinInt fun i => c * f i.succ
      rw [← sumFinInt_mul_left c (fun i => f i.succ)]; ring1

/-- Whole-circle certificate for `polyProdFin f` from per-factor certificates. -/
@[expose] def certificatePolyProdFin : {k : Nat} → (f : Fin k → DensePolynomial Canonical) →
    (∀ i, Certificate (f i)) → Certificate (polyProdFin f)
  | 0, _, _ => Certificate.constant 1 (by decide)
  | _ + 1, f, certs => (certs 0).product (certificatePolyProdFin (fun i => f i.succ) (fun i => certs i.succ))

/-- Raw circle winding of `polyProdFin f` equals the sum of the factor raw windings. -/
theorem raw_polyProdFin : {k : Nat} → (f : Fin k → DensePolynomial Canonical) →
    (certs : ∀ i, Certificate (f i)) →
    Winding.Circle.raw (Boundary.Substitutions.prepare (polyProdFin f)) =
      sumFinInt fun i => Winding.Circle.raw (Boundary.Substitutions.prepare (f i))
  | 0, _, _ => Winding.Circle.raw_constant 1 (Boundary.Substitutions.prepare (DensePolynomial.constant 1))
  | _ + 1, f, certs => by
      let headPaths := Boundary.Substitutions.prepare (f 0)
      let tailPaths := Boundary.Substitutions.prepare (polyProdFin fun i => f i.succ)
      let prodPaths := Boundary.Substitutions.prepare (f 0 * polyProdFin fun i => f i.succ)
      have hMul := Winding.Circle.raw_mul (certs 0)
        (certificatePolyProdFin (fun i => f i.succ) (fun i => certs i.succ)) headPaths tailPaths prodPaths
      have hTail := raw_polyProdFin (fun i => f i.succ) (fun i => certs i.succ)
      exact hMul.trans (congrArg (Winding.Circle.raw headPaths + ·) hTail)

namespace PolyDiag

/-- Automatic whole-circle `Certificate` for every diagonal factor `d.diag i` from a `Certificate F.detPoly`. -/
def diagCertificate {n : Nat} {F : MatrixLaurent n} (d : PolyDiag F.polyMatrix)
    (hDet : Certificate F.detPoly) (i : Fin n) : Certificate (d.diag i) :=
  let detU := (Determinant.determinant n d.u).normalize
  let detUInv := (Determinant.determinant n d.uInv).normalize
  let detV := (Determinant.determinant n d.v).normalize
  let detVInv := (Determinant.determinant n d.vInv).normalize
  let certU : Certificate detU := certificateOfPolyInverse detU detUInv (fun z _ => by
    unfold detU detUInv
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant]
    exact d.det_u_mul_uInv z)
  let certV : Certificate detV := certificateOfPolyInverse detV detVInv (fun z _ => by
    unfold detV detVInv
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant]
    exact d.det_v_mul_vInv z)
  let prodBound := certU.bound * hDet.bound * certV.bound
  let otherUpper := prodFinRat fun j : Fin n => if j = i then 1 else polyCircleUpperBound (d.diag j)
  { bound := prodBound / otherUpper
    positive := div_pos_direct
      (mul_pos_direct (mul_pos_direct certU.positive hDet.positive) certV.positive)
      (prodFinRat_pos fun j => by
        by_cases hj : j = i
        · rw [ite_eq_left hj]; exact (by decide : (0 : Rational) < 1)
        · rw [ite_eq_right hj]; exact polyCircleUpperBound_pos _)
    lower := by
      intro z hUnit
      have hProdLower : prodBound ≤ prodFinRat fun j => normSq ((d.diag j).eval z) := by
        have hEq : normSq (detU.eval z) * normSq (F.detPoly.eval z) * normSq (detV.eval z) =
            prodFinRat fun j => normSq ((d.diag j).eval z) := by
          rw [← normSq_prodFin, ← d.det_factor_eq z, Gaussian.Norm.Basic.normSq_mul,
            Gaussian.Norm.Basic.normSq_mul]
          unfold detU detV MatrixLaurent.detPoly
          rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
            Determinant.eval_determinant, Determinant.eval_determinant, Determinant.eval_determinant]
          rfl
        rw [← hEq]
        have h12 := mul_le_mul_direct (certU.lower z hUnit) (hDet.lower z hUnit)
          hDet.positive.le (Gaussian.Norm.Basic.normSq_nonneg _)
        exact mul_le_mul_direct h12 (certV.lower z hUnit) certV.positive.le
          (mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg _) (Gaussian.Norm.Basic.normSq_nonneg _))
      have hSplit := prodFinRat_extract (fun j => normSq ((d.diag j).eval z)) i
      rw [hSplit] at hProdLower
      have hOtherLe : prodFinRat (fun j => if j = i then (1 : Rational) else normSq ((d.diag j).eval z)) ≤
          otherUpper := by
        apply prodFinRat_le_prodFinRat
        · intro j
          by_cases hj : j = i
          · rw [ite_eq_left hj]; exact (by decide : (0 : Rational) ≤ 1)
          · rw [ite_eq_right hj]; exact Gaussian.Norm.Basic.normSq_nonneg _
        · intro j
          by_cases hj : j = i
          · rw [ite_eq_left hj, ite_eq_left hj]
          · rw [ite_eq_right hj, ite_eq_right hj]; exact normSq_eval_le_polyCircleUpperBound _ hUnit
      have hStep := hProdLower.trans
        (mul_le_mul_of_nonneg_left_direct hOtherLe (Gaussian.Norm.Basic.normSq_nonneg _))
      have hOtherPos : 0 < otherUpper := prodFinRat_pos fun j => by
        by_cases hj : j = i
        · rw [ite_eq_left hj]; exact (by decide : (0 : Rational) < 1)
        · rw [ite_eq_right hj]; exact polyCircleUpperBound_pos _
      rw [Rat.Fraction.Field.div_eq_mul_inv_direct]
      have hDiv := mul_le_mul_of_nonneg_right_direct hStep (inv_pos_direct hOtherPos).le
      have hCancel : normSq ((d.diag i).eval z) * otherUpper * otherUpper⁻¹ = normSq ((d.diag i).eval z) := by
        rw [mul_assoc, Rat.Fraction.Field.mul_inv_cancel _ hOtherPos.ne.symm, mul_one]
      exact hDiv.trans_eq hCancel }

/-- The raw circle winding of `F.detPoly` equals the sum of the raw circle windings of the
diagonalized polynomial factors `d.diag i`. -/
theorem detPoly_raw_eq_sum_diag {n : Nat} {F : MatrixLaurent n} (d : PolyDiag F.polyMatrix)
    (hDet : Certificate F.detPoly) :
    Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) =
      sumFinInt fun i : Fin n => Winding.Circle.raw (Boundary.Substitutions.prepare (d.diag i)) := by
  let detU := (Determinant.determinant n d.u).normalize
  let detUInv := (Determinant.determinant n d.uInv).normalize
  let detV := (Determinant.determinant n d.v).normalize
  let detVInv := (Determinant.determinant n d.vInv).normalize
  have hUInv : ∀ z : Canonical, z.normSq = 1 → detU.eval z * detUInv.eval z = 1 := fun z _ => by
    unfold detU detUInv
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant]
    exact d.det_u_mul_uInv z
  have hVInv : ∀ z : Canonical, z.normSq = 1 → detV.eval z * detVInv.eval z = 1 := fun z _ => by
    unfold detV detVInv
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant]
    exact d.det_v_mul_vInv z
  let certU := certificateOfPolyInverse detU detUInv hUInv
  let certV := certificateOfPolyInverse detV detVInv hVInv
  have hRawU : Winding.Circle.raw (Boundary.Substitutions.prepare detU) = 0 :=
    raw_zero_of_polyInverse detU detUInv (DensePolynomial.normalize_normalize _)
      (DensePolynomial.normalize_normalize _) hUInv
  have hRawV : Winding.Circle.raw (Boundary.Substitutions.prepare detV) = 0 :=
    raw_zero_of_polyInverse detV detVInv (DensePolynomial.normalize_normalize _)
      (DensePolynomial.normalize_normalize _) hVInv
  let lhsPoly := (detU * F.detPoly) * detV
  let rhsPoly := polyProdFin d.diag
  have hEvalEq : ∀ z : Canonical, z.normSq = 1 → rhsPoly.eval z = lhsPoly.eval z := fun z _ => by
    unfold lhsPoly rhsPoly detU detV MatrixLaurent.detPoly
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant, Determinant.eval_determinant,
      eval_polyProdFin]
    exact (d.det_factor_eq z).symm
  let pathsL := Boundary.Substitutions.prepare lhsPoly
  let pathsR := Boundary.Substitutions.prepare rhsPoly
  let pathsUP := Boundary.Substitutions.prepare (detU * F.detPoly)
  let pathsU := Boundary.Substitutions.prepare detU
  let pathsP := Boundary.Substitutions.prepare F.detPoly
  let pathsV := Boundary.Substitutions.prepare detV
  have hEq := Winding.Circle.Comparison.raw_eq_of_eval_eq ((certU.product hDet).product certV)
    pathsL pathsR hEvalEq
  have hMul1 := Winding.Circle.raw_mul (certU.product hDet) certV pathsUP pathsV pathsL
  have hMul2 := Winding.Circle.raw_mul certU hDet pathsU pathsP pathsUP
  have hProdR := raw_polyProdFin d.diag (d.diagCertificate hDet)
  calc
    Winding.Circle.raw pathsP = 0 + Winding.Circle.raw pathsP + 0 := by ring1
    _ = Winding.Circle.raw pathsU + Winding.Circle.raw pathsP + Winding.Circle.raw pathsV := by
      rw [hRawU, hRawV]
    _ = Winding.Circle.raw pathsL := by rw [hMul1, hMul2]
    _ = Winding.Circle.raw pathsR := hEq.symm
    _ = sumFinInt fun i => Winding.Circle.raw (Boundary.Substitutions.prepare (d.diag i)) := hProdR

end PolyDiag

/-! ## Certified inside/outside polynomial splitting `InsideFactorization` -/

set_option genInjectivity false in
/-- Certified inside/outside splitting `d(z) = inside(z) * outside(z)` of a boundary-clear
dense polynomial `d : DensePolynomial Canonical`, retaining whole-circle clearances and
exact raw winding proofs (`raw inside = 4 * inside.natDegree`, `raw outside = 0`). -/
structure InsideFactorization (d : DensePolynomial Canonical) where
  /-- Normalized polynomial collecting all roots strictly inside `|z| < 1`. -/
  inside : DensePolynomial Canonical
  /-- Normalized polynomial collecting all roots strictly outside `|z| > 1`. -/
  outside : DensePolynomial Canonical
  /-- `inside` is normalized. -/
  inside_norm : inside.normalize = inside
  /-- `inside` is nonzero. -/
  inside_ne_zero : inside.isZero = false
  /-- `outside` is normalized. -/
  outside_norm : outside.normalize = outside
  /-- Whole-circle clearance for `inside`. -/
  insideClearance : Certificate inside
  /-- Whole-circle clearance for `outside`. -/
  outsideClearance : Certificate outside
  /-- Independent raw circle winding of `inside` equals `4 * inside.natDegree`. -/
  inside_raw : Winding.Circle.raw (Boundary.Substitutions.prepare inside) = 4 * (inside.natDegree : Int)
  /-- Independent raw circle winding of `outside` equals `0`. -/
  outside_raw : Winding.Circle.raw (Boundary.Substitutions.prepare outside) = 0
  /-- Exact pointwise factorization `d(z) = inside(z) * outside(z)`. -/
  factor_eq : ∀ z : Canonical, d.eval z = inside.eval z * outside.eval z

constructive_injectivity InsideFactorization

namespace InsideFactorization

/-- Whole-circle `Certificate` for `d` inherited from its `InsideFactorization`. -/
@[expose] def toCertificate {d : DensePolynomial Canonical} (f : InsideFactorization d) : Certificate d :=
  (f.insideClearance.product f.outsideClearance).transport fun z _ =>
    (f.factor_eq z).trans (DensePolynomial.eval_mul f.inside f.outside z).symm

/-- The independent raw circle winding of `d` equals `4 * f.inside.natDegree`. -/
theorem raw_eq {d : DensePolynomial Canonical} (f : InsideFactorization d) :
    Winding.Circle.raw (Boundary.Substitutions.prepare d) = 4 * (f.inside.natDegree : Int) := by
  let prodPaths := Boundary.Substitutions.prepare (f.inside * f.outside)
  let dPaths := Boundary.Substitutions.prepare d
  have hEq := Winding.Circle.Comparison.raw_eq_of_eval_eq (f.insideClearance.product f.outsideClearance)
    prodPaths dPaths (fun z _ => (f.factor_eq z).trans (DensePolynomial.eval_mul f.inside f.outside z).symm)
  have hMul := Winding.Circle.raw_mul f.insideClearance f.outsideClearance
    (Boundary.Substitutions.prepare f.inside) (Boundary.Substitutions.prepare f.outside) prodPaths
  rw [hEq, hMul, f.inside_raw, f.outside_raw, add_zero]

/-- Transport an `InsideFactorization` across pointwise evaluation equality. -/
@[expose] def ofEvalEq {d1 d2 : DensePolynomial Canonical} (f : InsideFactorization d1)
    (hEq : ∀ z : Canonical, d2.eval z = d1.eval z) : InsideFactorization d2 where
  inside := f.inside
  outside := f.outside
  inside_norm := f.inside_norm
  inside_ne_zero := f.inside_ne_zero
  outside_norm := f.outside_norm
  insideClearance := f.insideClearance
  outsideClearance := f.outsideClearance
  inside_raw := f.inside_raw
  outside_raw := f.outside_raw
  factor_eq := fun z => (hEq z).trans (f.factor_eq z)

/-- `InsideFactorization` for any nonzero constant polynomial `c` (`inside = 1`, deg `0`). -/
@[expose] def const (c : Canonical) (hc : c ≠ 0) : InsideFactorization (DensePolynomial.constant c) where
  inside := DensePolynomial.constant 1
  outside := DensePolynomial.constant c
  inside_norm := DensePolynomial.normalize_constant_of_ne (by decide)
  inside_ne_zero := by decide +kernel
  outside_norm := DensePolynomial.normalize_constant_of_ne hc
  insideClearance := Certificate.constant 1 (by decide)
  outsideClearance := Certificate.constant c hc
  inside_raw := Winding.Circle.raw_constant 1 _
  outside_raw := Winding.Circle.raw_constant c _
  factor_eq := fun z => by
    rw [DensePolynomial.eval_constant, DensePolynomial.eval_constant, one_mul]

/-- `InsideFactorization` for a single linear inside factor `z - a` (`a.normSq < 1`). -/
@[expose] def linearInsideFactor (a : Canonical) (ha : a.normSq < 1) :
    InsideFactorization (linearFactor a) where
  inside := linearFactor a
  outside := DensePolynomial.constant 1
  inside_norm := by
    unfold linearFactor
    exact DensePolynomial.normalize_linear_of_leading_ne_zero (by decide)
  inside_ne_zero := by
    unfold DensePolynomial.isZero linearFactor
    rw [DensePolynomial.normalize_linear_of_leading_ne_zero (by decide)]
    rfl
  outside_norm := DensePolynomial.normalize_constant_of_ne (by decide)
  insideClearance := Certificate.linearInside a ha
  outsideClearance := Certificate.constant 1 (by decide)
  inside_raw := by
    have hDeg : (linearFactor a).natDegree = 1 := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount linearFactor
      rw [DensePolynomial.normalize_linear_of_leading_ne_zero (by decide)]
      rfl
    rw [hDeg]
    exact Winding.Circle.raw_linearInside a ha _
  outside_raw := Winding.Circle.raw_constant 1 _
  factor_eq := fun z => by rw [DensePolynomial.eval_constant, mul_one]

/-- `InsideFactorization` for a single linear outside factor `z - a` (`1 < a.normSq`). -/
@[expose] def linearOutsideFactor (a : Canonical) (ha : 1 < a.normSq) :
    InsideFactorization (linearFactor a) where
  inside := DensePolynomial.constant 1
  outside := linearFactor a
  inside_norm := DensePolynomial.normalize_constant_of_ne (by decide)
  inside_ne_zero := by decide +kernel
  outside_norm := by
    unfold linearFactor
    exact DensePolynomial.normalize_linear_of_leading_ne_zero (by decide)
  insideClearance := Certificate.constant 1 (by decide)
  outsideClearance := Certificate.linearOutside a ha
  inside_raw := Winding.Circle.raw_constant 1 _
  outside_raw := Winding.Circle.raw_linearOutside a ha _
  factor_eq := fun z => by rw [DensePolynomial.eval_constant, one_mul]

/-- `InsideFactorization` for any nonzero scaled monomial `c * z^k`. -/
@[expose] def monomialPower (c : Canonical) (hc : c ≠ 0) (k : Nat) :
    InsideFactorization (DensePolynomial.shift k (DensePolynomial.constant c)) where
  inside := DensePolynomial.shift k (DensePolynomial.constant 1)
  outside := DensePolynomial.constant c
  inside_norm := by
    have hCoeffs : (DensePolynomial.shift k (DensePolynomial.constant (1 : Canonical))).coeffs =
        (1 : Canonical) :: List.replicate k 0 := by
      unfold DensePolynomial.shift
      rw [ite_eq_right (by decide : ¬(DensePolynomial.constant (1 : Canonical)).isZero = true)]
      rfl
    apply DensePolynomial.ext
    rw [DensePolynomial.normalize_coeffs, hCoeffs]
    exact DropWhile.cons_of_false (fun v : Canonical => decide (v = 0)) 1 _
      (decide_eq_false (by decide))
  inside_ne_zero := by
    have hCoeffs : (DensePolynomial.shift k (DensePolynomial.constant (1 : Canonical))).coeffs =
        (1 : Canonical) :: List.replicate k 0 := by
      unfold DensePolynomial.shift
      rw [ite_eq_right (by decide : ¬(DensePolynomial.constant (1 : Canonical)).isZero = true)]
      rfl
    unfold DensePolynomial.isZero
    rw [DensePolynomial.normalize_coeffs, hCoeffs,
      DropWhile.cons_of_false (fun v : Canonical => decide (v = 0)) 1 _
        (decide_eq_false (by decide))]
    rfl
  outside_norm := DensePolynomial.normalize_constant_of_ne hc
  insideClearance := (Certificate.constant 1 (by decide)).shift k
  outsideClearance := Certificate.constant c hc
  inside_raw := by
    have hShift := Winding.Circle.raw_shift (Certificate.constant 1 (by decide))
      (Boundary.Substitutions.prepare (DensePolynomial.constant 1)) k
      (Boundary.Substitutions.prepare (DensePolynomial.shift k (DensePolynomial.constant 1)))
    rw [Winding.Circle.raw_constant 1, zero_add] at hShift
    have hCoeffs : (DensePolynomial.shift k (DensePolynomial.constant (1 : Canonical))).coeffs =
        (1 : Canonical) :: List.replicate k 0 := by
      unfold DensePolynomial.shift
      rw [ite_eq_right (by decide : ¬(DensePolynomial.constant (1 : Canonical)).isZero = true)]
      rfl
    have hDeg : (DensePolynomial.shift k (DensePolynomial.constant (1 : Canonical))).natDegree = k := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount
      rw [DensePolynomial.normalize_coeffs, hCoeffs,
        DropWhile.cons_of_false (fun v : Canonical => decide (v = 0)) 1 _
          (decide_eq_false (by decide))]
      rw [List.length_cons, List.length_replicate]; omega0
    rw [hDeg]; exact hShift
  outside_raw := Winding.Circle.raw_constant c _
  factor_eq := fun z => by
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_constant,
      DensePolynomial.eval_constant]
    ring1

/-- `InsideFactorization` for an arbitrary normalized polynomial whose roots all lie inside `S¹`. -/
@[expose] def ofAllInside {d : DensePolynomial Canonical} (hNorm : d.normalize = d)
    (hNz : d.isZero = false) (hCert : Certificate d)
    (hRaw : Winding.Circle.raw (Boundary.Substitutions.prepare d) = 4 * (d.natDegree : Int)) :
    InsideFactorization d where
  inside := d
  outside := DensePolynomial.constant 1
  inside_norm := hNorm
  inside_ne_zero := hNz
  outside_norm := DensePolynomial.normalize_constant_of_ne (by decide)
  insideClearance := hCert
  outsideClearance := Certificate.constant 1 (by decide)
  inside_raw := hRaw
  outside_raw := Winding.Circle.raw_constant 1 _
  factor_eq := fun z => by rw [DensePolynomial.eval_constant, mul_one]

/-- `InsideFactorization` for an arbitrary normalized polynomial whose roots all lie outside `S¹`. -/
@[expose] def ofAllOutside {d : DensePolynomial Canonical} (hNorm : d.normalize = d)
    (hCert : Certificate d)
    (hRaw : Winding.Circle.raw (Boundary.Substitutions.prepare d) = 0) :
    InsideFactorization d where
  inside := DensePolynomial.constant 1
  outside := d
  inside_norm := DensePolynomial.normalize_constant_of_ne (by decide)
  inside_ne_zero := by decide +kernel
  outside_norm := hNorm
  insideClearance := Certificate.constant 1 (by decide)
  outsideClearance := hCert
  inside_raw := Winding.Circle.raw_constant 1 _
  outside_raw := hRaw
  factor_eq := fun z => by rw [DensePolynomial.eval_constant, one_mul]

/-- Exact product of two `InsideFactorization`s (handles arbitrary repeated roots and mixed factors). -/
@[expose] def mul {d1 d2 : DensePolynomial Canonical}
    (f1 : InsideFactorization d1) (f2 : InsideFactorization d2) :
    InsideFactorization (d1 * d2) :=
  let ins := (f1.inside * f2.inside).normalize
  let out := (f1.outside * f2.outside).normalize
  have hInsCert : Certificate ins :=
    (f1.insideClearance.product f2.insideClearance).transport fun z _ =>
      DensePolynomial.eval_normalize (f1.inside * f2.inside) z
  have hOutCert : Certificate out :=
    (f1.outsideClearance.product f2.outsideClearance).transport fun z _ =>
      DensePolynomial.eval_normalize (f1.outside * f2.outside) z
  have hInsNz : ins.isZero = false := by
    cases hz : ins.isZero
    · rfl
    · exfalso
      have h0 : ins.eval 1 = 0 := DensePolynomial.eval_eq_zero_of_isZero hz 1
      have hUnit : (1 : Canonical).normSq = 1 := Gaussian.Basic.Canonical.normSq_one
      exact hInsCert.eval_ne hUnit h0
  have hInsDeg : ins.natDegree = f1.inside.natDegree + f2.inside.natDegree := by
    have hD1 := DensePolynomial.natDegree_mul f1.inside_ne_zero f2.inside_ne_zero
    unfold ins DensePolynomial.natDegree DensePolynomial.degreeCount at hD1 ⊢
    rw [DensePolynomial.normalize_normalize]
    exact hD1
  { inside := ins
    outside := out
    inside_norm := DensePolynomial.normalize_normalize _
    inside_ne_zero := hInsNz
    outside_norm := DensePolynomial.normalize_normalize _
    insideClearance := hInsCert
    outsideClearance := hOutCert
    inside_raw := by
      have hEq := Winding.Circle.Comparison.raw_eq_of_eval_eq (f1.insideClearance.product f2.insideClearance)
        (Boundary.Substitutions.prepare (f1.inside * f2.inside)) (Boundary.Substitutions.prepare ins)
        (fun z _ => DensePolynomial.eval_normalize (f1.inside * f2.inside) z)
      have hMul := Winding.Circle.raw_mul f1.insideClearance f2.insideClearance
        (Boundary.Substitutions.prepare f1.inside) (Boundary.Substitutions.prepare f2.inside)
        (Boundary.Substitutions.prepare (f1.inside * f2.inside))
      rw [hEq, hMul, f1.inside_raw, f2.inside_raw, hInsDeg]
      omega0
    outside_raw := by
      have hEq := Winding.Circle.Comparison.raw_eq_of_eval_eq (f1.outsideClearance.product f2.outsideClearance)
        (Boundary.Substitutions.prepare (f1.outside * f2.outside)) (Boundary.Substitutions.prepare out)
        (fun z _ => DensePolynomial.eval_normalize (f1.outside * f2.outside) z)
      have hMul := Winding.Circle.raw_mul f1.outsideClearance f2.outsideClearance
        (Boundary.Substitutions.prepare f1.outside) (Boundary.Substitutions.prepare f2.outside)
        (Boundary.Substitutions.prepare (f1.outside * f2.outside))
      rw [hEq, hMul, f1.outside_raw, f2.outside_raw, add_zero]
    factor_eq := fun z => by
      unfold ins out
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
        DensePolynomial.eval_mul, DensePolynomial.eval_mul, f1.factor_eq z, f2.factor_eq z]
      ring1 }

/-- Scale an `InsideFactorization` by a nonzero constant `c`. -/
@[expose] def scale {d : DensePolynomial Canonical} (c : Canonical) (hc : c ≠ 0)
    (f : InsideFactorization d) : InsideFactorization (DensePolynomial.scale c d) :=
  (mul (const c hc) f).ofEvalEq fun z => by
    rw [DensePolynomial.eval_scale, DensePolynomial.eval_mul, DensePolynomial.eval_constant]

end InsideFactorization

/-! ## Coupled startup boundary map and retained normal form `BlockRecurrence` -/

/-- Read the coefficient of `z^r` in `p : DensePolynomial Canonical` (`0` past the degree). -/
@[expose] def polyCoeffAt (p : DensePolynomial Canonical) (r : Nat) : Canonical :=
  Purelib.Data.List.getD p.coeffs.reverse r 0

/-- Any polynomial `p` with `p.coeffs.length ≤ m` evaluates to `∑_{r < m} polyCoeffAt p r * z^r`. -/
theorem eval_eq_sumFin_polyCoeffAt (p : DensePolynomial Canonical) (m : Nat)
    (hLen : p.coeffs.length ≤ m) (z : Canonical) :
    p.eval z = sumFin fun r : Fin m => polyCoeffAt p r.val * z ^ r.val := by
  have hRev := DensePolynomial.evalCoeffs_reverse_sum z p.coeffs.reverse
  rw [Purelib.Data.List.Reverse.reverse_reverse] at hRev
  have hP : p.eval z = sumFin fun r : Fin p.coeffs.reverse.length =>
      Purelib.Data.List.getD p.coeffs.reverse r.val 0 * z ^ r.val := hRev
  rw [hP]
  have hRevLen : p.coeffs.reverse.length = p.coeffs.length := by
    have auxLen : ∀ (a b : List Canonical), (List.reverseAux a b).length = a.length + b.length := by
      intro a
      induction a with
      | nil => intro b; change b.length = 0 + b.length; omega0
      | cons head rest ih =>
          intro b
          change (List.reverseAux rest (head :: b)).length = rest.length + 1 + b.length
          rw [ih]; change rest.length + (b.length + 1) = _; omega0
    exact (auxLen p.coeffs []).trans (by change p.coeffs.length + 0 = p.coeffs.length; omega0)
  have aux : ∀ (l : List Canonical) (k : Nat), l.length ≤ k →
      sumFin (fun r : Fin l.length => Purelib.Data.List.getD l r.val 0 * z ^ r.val) =
      sumFin (fun r : Fin k => Purelib.Data.List.getD l r.val 0 * z ^ r.val) := by
    intro l k hlk
    induction k generalizing l with
    | zero =>
        cases l with
        | nil => rfl
        | cons _ _ => change _ + 1 ≤ 0 at hlk; omega0
    | succ k ih =>
        cases l with
        | nil =>
            change (0 : Canonical) = sumFin fun r : Fin (k + 1) =>
              Purelib.Data.List.getD ([] : List Canonical) r.val 0 * z ^ r.val
            symm
            exact (sumFin_congr fun r => by
              change (0 : Canonical) * z ^ r.val = 0; exact zero_mul _).trans sumFin_zero
        | cons a rest =>
            rw [sumFin_succ, sumFin_succ]
            congr 1
            have hTail := ih rest (by change rest.length + 1 ≤ k + 1 at hlk; omega0)
            have hScale := congrArg (· * z) hTail
            rw [← sumFin_mul_right, ← sumFin_mul_right] at hScale
            calc
              sumFin (fun i : Fin rest.length =>
                  Purelib.Data.List.getD rest i.val 0 * z ^ (i.val + 1)) =
                sumFin (fun i : Fin rest.length =>
                  (Purelib.Data.List.getD rest i.val 0 * z ^ i.val) * z) := by
                apply sumFin_congr; intro i; rw [pow_succ]; ring1
              _ = sumFin (fun i : Fin k =>
                  (Purelib.Data.List.getD rest i.val 0 * z ^ i.val) * z) := hScale
              _ = sumFin (fun i : Fin k =>
                  Purelib.Data.List.getD rest i.val 0 * z ^ (i.val + 1)) := by
                apply sumFin_congr; intro i; rw [pow_succ]; ring1
  exact aux p.coeffs.reverse m (by rw [hRevLen]; exact hLen)

/-- Ascending coefficient list `[c 0, c 1, ..., c (m - 1)]` of a `Fin m`-indexed vector. -/
private def coeffsOfFin : {m : Nat} → (Fin m → Canonical) → List Canonical
  | 0, _ => []
  | _ + 1, c => c 0 :: coeffsOfFin (fun i => c i.succ)

private theorem coeffsOfFin_length : {m : Nat} → (c : Fin m → Canonical) → (coeffsOfFin c).length = m
  | 0, _ => rfl
  | _ + 1, c => congrArg Nat.succ (coeffsOfFin_length fun i => c i.succ)

private theorem coeffsOfFin_getD : {m : Nat} → (c : Fin m → Canonical) → (r : Fin m) →
    Purelib.Data.List.getD (coeffsOfFin c) r.val 0 = c r
  | 0, _, r => Fin.elim0 r
  | _ + 1, c, r => Fin.cases rfl (fun i => coeffsOfFin_getD (fun j => c j.succ) i) r

private theorem coeffsOfFin_mem : {m : Nat} → (c : Fin m → Canonical) → (r : Fin m) →
    c r ∈ coeffsOfFin c
  | 0, _, r => Fin.elim0 r
  | _ + 1, c, r =>
      Fin.cases (List.Mem.head _) (fun i => List.Mem.tail _ (coeffsOfFin_mem (fun j => c j.succ) i)) r

private theorem dropWhile_zero_eq_nil_mem (l : List Canonical)
    (hNil : l.dropWhile (· == 0) = []) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
      intro x hx
      cases hEq : (a == 0) with
      | false =>
          rw [DropWhile.cons_of_false _ a rest hEq] at hNil
          cases hNil
      | true =>
          have ha0 : a = 0 := of_decide_eq_true hEq
          rw [DropWhile.cons_of_true _ a rest hEq] at hNil
          cases hx with
          | head => exact ha0
          | tail _ hIn => exact ih hNil x hIn

private theorem mem_reverse_of_mem {α : Type*} {x : α} :
    ∀ {l : List α}, x ∈ l → x ∈ l.reverse := by
  have aux : ∀ (a b : List α), (x ∈ a ∨ x ∈ b) → x ∈ List.reverseAux a b := by
    intro a
    induction a with
    | nil =>
        intro b h
        cases h with
        | inl h0 => cases h0
        | inr hb => exact hb
    | cons head rest ih =>
        intro b h
        apply ih (head :: b)
        cases h with
        | inl ha =>
            cases ha with
            | head => exact Or.inr (List.Mem.head _)
            | tail _ hRest => exact Or.inl hRest
        | inr hb => exact Or.inr (List.Mem.tail _ hb)
  intro l hl
  exact aux l [] (Or.inl hl)

private theorem reverse_length_eq {α : Type*} (l : List α) : l.reverse.length = l.length := by
  have auxLen : ∀ (a b : List α), (List.reverseAux a b).length = a.length + b.length := by
    intro a
    induction a with
    | nil => intro b; change b.length = 0 + b.length; omega0
    | cons head rest ih =>
        intro b
        change (List.reverseAux rest (head :: b)).length = rest.length + 1 + b.length
        rw [ih]; change rest.length + (b.length + 1) = _; omega0
  exact (auxLen l []).trans (by change l.length + 0 = l.length; omega0)

private theorem eval_polyOfFin {m : Nat} (c : Fin m → Canonical) (z : Canonical) :
    (DensePolynomial.mk (coeffsOfFin c).reverse).eval z = sumFin fun r : Fin m => c r * z ^ r.val := by
  have hRev := DensePolynomial.evalCoeffs_reverse_sum z (coeffsOfFin c)
  have hLen := coeffsOfFin_length c
  have hSumEq : ∀ {k : Nat} (hEq : k = m) (f : Fin k → Canonical) (g : Fin m → Canonical),
      (∀ (i : Fin k) (j : Fin m), i.val = j.val → f i = g j) → sumFin f = sumFin g := by
    intro k hEq f g hfg
    cases hEq
    exact sumFin_congr fun i => hfg i i rfl
  exact hRev.trans (hSumEq hLen _ _ fun i j hij => by
    have hVal : Purelib.Data.List.getD (coeffsOfFin c) i.val 0 = c j := by
      rw [hij]; exact coeffsOfFin_getD c j
    rw [hVal, hij])

/-- **Polynomial coefficient vanishing:** if `∑_{r < m} c_r z^r = 0` for all `z : Canonical`,
then every coefficient `c_r` is `0`. -/
theorem sumFin_pow_coeffs_eq_zero {m : Nat} (c : Fin m → Canonical)
    (hZero : ∀ z : Canonical, (sumFin fun r : Fin m => c r * z ^ r.val) = 0) (r : Fin m) :
    c r = 0 := by
  let p : DensePolynomial Canonical := ⟨(coeffsOfFin c).reverse⟩
  have hNormEq : p.normalize = (0 : DensePolynomial Canonical).normalize :=
    Purelib.Polynomial.Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_normalize p) (DensePolynomial.normalize_normalize 0)
      (fun z => by
        rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_zero]
        exact (eval_polyOfFin c z).trans (hZero z))
  have hNil : p.coeffs.dropWhile (· == 0) = [] := by
    have hC := congrArg DensePolynomial.coeffs hNormEq
    exact hC
  have hAllZero := dropWhile_zero_eq_nil_mem p.coeffs hNil
  exact hAllZero (c r) (mem_reverse_of_mem (coeffsOfFin_mem c r))

/-- **Polynomial coefficient uniqueness:** if `∑_{r < m} c₁ r z^r = ∑_{r < m} c₂ r z^r` for all
`z : Canonical`, then `c₁ r = c₂ r` for every `r : Fin m`. -/
theorem sumFin_pow_coeffs_eq {m : Nat} (c₁ c₂ : Fin m → Canonical)
    (hEq : ∀ z : Canonical, (sumFin fun r : Fin m => c₁ r * z ^ r.val) =
      sumFin fun r : Fin m => c₂ r * z ^ r.val) (r : Fin m) :
    c₁ r = c₂ r := by
  have hDiff : ∀ z : Canonical, (sumFin fun j : Fin m => (c₁ j - c₂ j) * z ^ j.val) = 0 := by
    intro z
    have hSplit : sumFin (fun j : Fin m => (c₁ j - c₂ j) * z ^ j.val) =
        sumFin (fun j : Fin m => c₁ j * z ^ j.val + (-1 : Canonical) * (c₂ j * z ^ j.val)) :=
      sumFin_congr fun j => by ring1
    rw [hSplit, sumFin_add, sumFin_mul_left, hEq z]; ring1
  have hZ := sumFin_pow_coeffs_eq_zero (fun j => c₁ j - c₂ j) hDiff r
  calc c₁ r = (c₁ r - c₂ r) + c₂ r := by ring1
    _ = 0 + c₂ r := by rw [hZ]
    _ = c₂ r := by ring1

/-- **Degree-strict divisibility vanishing:** if a polynomial of degree `< p.natDegree`
(`p` nonzero) equals `q(z) * p(z)` for every `z : Canonical`, all of its coefficients vanish. -/
theorem sumFin_pow_eq_zero_of_div {p : DensePolynomial Canonical} (hpNz : p.isZero = false)
    (c : Fin p.natDegree → Canonical) (q : DensePolynomial Canonical)
    (hDiv : ∀ z : Canonical, (sumFin fun r : Fin p.natDegree => c r * z ^ r.val) = q.eval z * p.eval z)
    (r : Fin p.natDegree) : c r = 0 := by
  let rem : DensePolynomial Canonical := ⟨(coeffsOfFin c).reverse⟩
  have hNormEq : rem.normalize = (q * p).normalize :=
    Purelib.Polynomial.Dense.Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
      (DensePolynomial.normalize_normalize rem) (DensePolynomial.normalize_normalize (q * p))
      (fun z => by
        rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_mul]
        exact (eval_polyOfFin c z).trans (hDiv z))
  have hQZero : q.isZero = true := by
    cases hQ : q.isZero with
    | true => rfl
    | false =>
        exfalso
        have hProdNz : (q * p).isZero = false :=
          Purelib.Polynomial.Dense.Gaussian.Multiplication.product_isZero_false hQ hpNz
        have hDegAdd := DensePolynomial.natDegree_mul hQ hpNz
        have hProdLen : (q * p).normalize.coeffs.length = (q * p).natDegree + 1 := by
          unfold DensePolynomial.natDegree DensePolynomial.degreeCount
          cases hCs : (q * p).normalize.coeffs with
          | nil =>
              have hZ : (q * p).isZero = true := by unfold DensePolynomial.isZero; rw [hCs]; rfl
              rw [hZ] at hProdNz; cases hProdNz
          | cons _ _ => change _ + 1 = (_ + 1 - 1) + 1; omega0
        have hRemLen : rem.normalize.coeffs.length ≤ p.natDegree := by
          calc
            rem.normalize.coeffs.length ≤ rem.coeffs.length :=
              DropWhile.length_le _ _
            _ = (coeffsOfFin c).length := reverse_length_eq _
            _ = p.natDegree := coeffsOfFin_length c
        rw [hNormEq, hProdLen, hDegAdd] at hRemLen
        omega0
  apply sumFin_pow_coeffs_eq_zero c (fun z => by
    rw [hDiv z, DensePolynomial.eval_eq_zero_of_isZero hQZero z, zero_mul]) r

/-- Cumulative row offset `∑_{a < i} dims a` for a `Fin n`-indexed family of block heights. -/
@[expose] def blockOffset : {n : Nat} → (Fin n → Nat) → Fin n → Nat
  | 0, _, i => Fin.elim0 i
  | _ + 1, dims, i =>
      Fin.cases 0 (fun j => dims 0 + blockOffset (fun a => dims a.succ) j) i

/-- Every block `[blockOffset dims i, blockOffset dims i + dims i)` fits inside `sumFinNat dims`. -/
theorem blockOffset_add_le : {n : Nat} → (dims : Fin n → Nat) → (i : Fin n) →
    blockOffset dims i + dims i ≤ sumFinNat dims
  | 0, _, i => Fin.elim0 i
  | _ + 1, dims, i => by
      refine Fin.cases_induction ?_ (fun j => ?_) i
      · change 0 + dims 0 ≤ dims 0 + sumFinNat (fun a => dims a.succ); omega0
      · change dims 0 + blockOffset (fun a => dims a.succ) j + dims j.succ ≤
            dims 0 + sumFinNat (fun a => dims a.succ)
        have ih := blockOffset_add_le (fun a => dims a.succ) j
        omega0

/-- Decode a flat row index `row : Fin (sumFinNat dims)` into its block `(i, r)` (`r < dims i`). -/
@[expose] def decodeBlockRow : {n : Nat} → (dims : Fin n → Nat) → Fin (sumFinNat dims) →
    Σ i : Fin n, Fin (dims i)
  | 0, _, row => (Nat.not_lt_zero _ row.isLt).elim
  | _ + 1, dims, row =>
      if h : row.val < dims 0 then
        ⟨0, ⟨row.val, h⟩⟩
      else
        let sub := decodeBlockRow (fun a => dims a.succ)
          ⟨row.val - dims 0, by
            have hLt : row.val < dims 0 + sumFinNat (fun a => dims a.succ) := row.isLt
            omega0⟩
        ⟨sub.1.succ, sub.2⟩

/-- Encode `(i, r)` (`r < dims i`) into its flat row index `blockOffset dims i + r`. -/
@[expose] def encodeBlockRow {n : Nat} (dims : Fin n → Nat) (i : Fin n) (r : Fin (dims i)) :
    Fin (sumFinNat dims) :=
  ⟨blockOffset dims i + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt _) (blockOffset_add_le dims i)⟩

private theorem decodeBlockRow_succ {m : Nat} (dims : Fin (m + 1) → Nat) (row : Fin (sumFinNat dims)) :
    decodeBlockRow dims row =
      if h : row.val < dims 0 then
        ⟨0, ⟨row.val, h⟩⟩
      else
        let sub := decodeBlockRow (fun a => dims a.succ)
          ⟨row.val - dims 0, by
            have hLt : row.val < dims 0 + sumFinNat (fun a => dims a.succ) := row.isLt
            omega0⟩
        ⟨sub.1.succ, sub.2⟩ := rfl

/-- Decoding `encodeBlockRow dims i r` recovers `⟨i, r⟩`. -/
theorem decodeBlockRow_encode : {n : Nat} → (dims : Fin n → Nat) → (i : Fin n) → (r : Fin (dims i)) →
    decodeBlockRow dims (encodeBlockRow dims i r) = ⟨i, r⟩
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, dims, i, r => by
      refine Fin.cases_induction ?_ (fun j => ?_) i r
      · intro r0
        rw [decodeBlockRow_succ]
        have hLt : (encodeBlockRow dims ⟨0, Nat.zero_lt_succ _⟩ r0).val < dims 0 := by
          change 0 + r0.val < dims 0; have := r0.isLt; change r0.val < dims 0 at this; omega0
        rw [dite_eq_left hLt]
        have hVal : (encodeBlockRow dims ⟨0, Nat.zero_lt_succ _⟩ r0).val = r0.val := by
          change 0 + r0.val = r0.val; omega0
        have hFin : (⟨(encodeBlockRow dims ⟨0, Nat.zero_lt_succ _⟩ r0).val, hLt⟩ : Fin (dims 0)) = r0 :=
          Fin.ext hVal
        exact congrArg (Sigma.mk (0 : Fin (_ + 1))) hFin
      · intro rj
        rw [decodeBlockRow_succ]
        have hNotLt : ¬((encodeBlockRow dims j.succ rj).val < dims 0) := by
          change ¬(dims 0 + blockOffset (fun a => dims a.succ) j + rj.val < dims 0); omega0
        rw [dite_eq_right hNotLt]
        have hSub : (⟨(encodeBlockRow dims j.succ rj).val - dims 0, by
              have hB := blockOffset_add_le (fun a => dims a.succ) j
              have := rj.isLt
              change dims 0 + blockOffset (fun a => dims a.succ) j + rj.val - dims 0 < _
              omega0⟩ : Fin (sumFinNat fun a => dims a.succ)) =
            encodeBlockRow (fun a => dims a.succ) j rj :=
          Fin.ext (by
            change dims 0 + blockOffset (fun a => dims a.succ) j + rj.val - dims 0 =
              blockOffset (fun a => dims a.succ) j + rj.val; omega0)
        dsimp only
        rw [hSub, decodeBlockRow_encode (fun a => dims a.succ) j rj]

/-- Encode a startup column `(j : Fin n, k : Fin p)` into `Fin (n * p)`. -/
@[expose] def encodeCol {n p : Nat} (j : Fin n) (k : Fin p) : Fin (n * p) :=
  ⟨j.val * p + k.val, by
    have hj : j.val + 1 ≤ n := j.isLt
    have hMul : j.val * p + p ≤ n * p := by
      have aux : ∀ {a b : Nat}, a + 1 ≤ b → ∀ c, a * c + c ≤ b * c := by
        intro a b hab c
        induction c with
        | zero => omega0
        | succ c ih => change a * c + a + (c + 1) ≤ b * c + b; omega0
      exact aux hj p
    have hk : k.val < p := k.isLt
    omega0⟩

/-- Double sum over `j : Fin n, k : Fin p` equals flat sum over `Fin (n * p)`. -/
theorem sumFin_mul_eq : {n : Nat} → (p : Nat) → (f : Fin (n * p) → Canonical) →
    sumFin f = sumFin fun j : Fin n => sumFin fun k : Fin p => f (encodeCol j k)
  | 0, p, f => by
      have h0 : 0 * p = 0 := Nat.zero_mul p
      have hCast : ∀ {x y : Nat} (he : x = y) (h : Fin x → Canonical),
          sumFin h = sumFin (fun t : Fin y => h ⟨t.val, he.symm ▸ t.isLt⟩) := by
        intro x y he h; subst he; rfl
      rw [hCast h0 f]; rfl
  | m + 1, p, f => by
      have aux : ∀ (a b : Nat) (g : Fin (a + b) → Canonical),
          sumFin g =
            sumFin (fun i : Fin a => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
            sumFin (fun j : Fin b => g ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
        intro a b g
        induction a with
        | zero =>
            change sumFin g = (0 : Canonical) + sumFin fun j : Fin b => g ⟨0 + j.val, _⟩
            rw [Gaussian.Basic.zero_add]
            have hCast : ∀ {x y : Nat} (he : x = y) (h : Fin x → Canonical),
                sumFin h = sumFin (fun t : Fin y => h ⟨t.val, he.symm ▸ t.isLt⟩) := by
              intro x y he h; subst he; rfl
            rw [hCast (Nat.zero_add b) g]
            apply sumFin_congr; intro j; exact congrArg g (Fin.ext (Nat.zero_add j.val).symm)
        | succ a ih =>
            have hAdd : a + 1 + b = (a + b) + 1 := by omega0
            let g' : Fin ((a + b) + 1) → Canonical := fun t => g ⟨t.val, by omega0⟩
            have hEq : sumFin g = sumFin g' := by
              have hCast : ∀ {x y : Nat} (he : x = y) (h : Fin x → Canonical),
                  sumFin h = sumFin (fun t : Fin y => h ⟨t.val, he.symm ▸ t.isLt⟩) := by
                intro x y he h; subst he; rfl
              rw [hCast hAdd g]
            rw [hEq, sumFin_succ, sumFin_succ]
            have ihTail := ih (fun t : Fin (a + b) => g' t.succ)
            rw [ihTail]
            have h1 : g' 0 = g ⟨(0 : Fin (a + 1)).val,
                Nat.lt_of_lt_of_le (Nat.zero_lt_succ a) (Nat.le_add_right _ b)⟩ :=
              congrArg g (Fin.ext rfl)
            have h2 : sumFin (fun i : Fin a =>
                g' (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)).succ) =
                sumFin (fun i : Fin a =>
                  g ⟨i.succ.val, Nat.lt_of_lt_of_le i.succ.isLt (Nat.le_add_right (a + 1) b)⟩) := by
              apply sumFin_congr; intro i; exact congrArg g (Fin.ext rfl)
            have h3 : sumFin (fun j : Fin b => g' (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)).succ) =
                sumFin (fun j : Fin b => g ⟨a + 1 + j.val, Nat.add_lt_add_left j.isLt (a + 1)⟩) := by
              apply sumFin_congr; intro j
              exact congrArg g (Fin.ext (by change a + j.val + 1 = a + 1 + j.val; omega0))
            rw [h1, h2, h3]; ring1
      have hMulSucc : (m + 1) * p = p + m * p := by
        have h1 : ∀ k, (m + 1) * k = k + m * k := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => change (m + 1) * k + (m + 1) = (k + 1) + (m * k + m); omega0
        exact h1 p
      have hCast : ∀ {x y : Nat} (he : x = y) (h : Fin x → Canonical),
          sumFin h = sumFin (fun t : Fin y => h ⟨t.val, he.symm ▸ t.isLt⟩) := by
        intro x y he h; subst he; rfl
      rw [hCast hMulSucc f, aux p (m * p), sumFin_succ]
      congr 1
      · apply sumFin_congr; intro k; congr 1; exact Fin.ext (by change k.val = 0 * p + k.val; omega0)
      · rw [sumFin_mul_eq p]
        apply sumFin_congr; intro j; apply sumFin_congr; intro k
        congr 1; exact Fin.ext (by
          change p + (j.val * p + k.val) = (j.val + 1) * p + k.val
          have hStep : (j.val + 1) * p = p + j.val * p := by
            have h1 : ∀ c, (j.val + 1) * c = c + j.val * c := by
              intro c; induction c with
              | zero => rfl
              | succ c ih => change (j.val + 1) * c + (j.val + 1) = (c + 1) + (j.val * c + j.val); omega0
            exact h1 p
          omega0)

/-- Axiom-free identity `(m + 1) * p = p + m * p`. -/
theorem succ_mul_eq (m : Nat) : ∀ p : Nat, (m + 1) * p = p + m * p
  | 0 => rfl
  | p + 1 => by
      have ih := succ_mul_eq m p
      change (m + 1) * p + (m + 1) = (p + 1) + (m * p + m)
      omega0

/-- Decode a flat column index `col : Fin (n * p)` into `(j : Fin n, k : Fin p)`. -/
@[expose] def decodeCol : {n : Nat} → (p : Nat) → Fin (n * p) → Fin n × Fin p
  | 0, p, col =>
      (Nat.not_lt_zero col.val (Nat.lt_of_lt_of_eq col.isLt (Nat.zero_mul p))).elim
  | m + 1, p, col =>
      if h : col.val < p then
        (0, ⟨col.val, h⟩)
      else
        let sub := decodeCol p ⟨col.val - p, by
          have hLt : col.val < p + m * p := Nat.lt_of_lt_of_eq col.isLt (succ_mul_eq m p)
          omega0⟩
        (sub.1.succ, sub.2)

private theorem decodeCol_succ {m : Nat} (p : Nat) (col : Fin ((m + 1) * p)) :
    decodeCol p col =
      if h : col.val < p then
        (0, ⟨col.val, h⟩)
      else
        let sub := decodeCol p ⟨col.val - p, by
          have hLt : col.val < p + m * p := Nat.lt_of_lt_of_eq col.isLt (succ_mul_eq m p)
          omega0⟩
        (sub.1.succ, sub.2) := rfl

/-- Decoding `encodeCol j k` recovers `(j, k)`. -/
theorem decodeCol_encode : {n : Nat} → {p : Nat} → (j : Fin n) → (k : Fin p) →
    decodeCol p (encodeCol j k) = (j, k)
  | 0, _, j, _ => Fin.elim0 j
  | m + 1, p, j, k => by
      refine Fin.cases_induction ?_ (fun j' => ?_) j
      · rw [decodeCol_succ]
        have hLt : (encodeCol (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) k).val < p := by
          change 0 * p + k.val < p; rw [Nat.zero_mul]; have := k.isLt; omega0
        rw [dite_eq_left hLt]
        have hVal : (encodeCol (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) k).val = k.val := by
          change 0 * p + k.val = k.val; rw [Nat.zero_mul]; omega0
        exact Prod.ext rfl (Fin.ext hVal)
      · rw [decodeCol_succ]
        have hMul := succ_mul_eq j'.val p
        have hNotLt : ¬((encodeCol j'.succ k).val < p) := by
          change ¬((j'.val + 1) * p + k.val < p); rw [hMul]; omega0
        rw [dite_eq_right hNotLt]
        have hSub : (⟨(encodeCol j'.succ k).val - p, by
              have hLt : (encodeCol j'.succ k).val < p + m * p :=
                Nat.lt_of_lt_of_eq (encodeCol j'.succ k).isLt (succ_mul_eq m p)
              omega0⟩ : Fin (m * p)) = encodeCol j' k :=
          Fin.ext (by
            change (j'.val + 1) * p + k.val - p = j'.val * p + k.val
            rw [hMul]; omega0)
        dsimp only
        rw [hSub, decodeCol_encode j' k]

/-- The coupled startup remainder matrix `M_bdy : Rectangular Canonical (sumFinNat dims) (n * p)`
recording coefficients `0 .. m_i - 1` of `(U(z)_{i, j} * z^k) mod d_i^{in}(z)`. -/
@[expose] def coupledBoundaryMatrix {n : Nat} (F : MatrixLaurent n) (d : PolyDiag F.polyMatrix)
    (splits : ∀ i : Fin n, InsideFactorization (d.diag i)) :
    Rectangular Canonical (sumFinNat fun i => (splits i).inside.natDegree) (n * F.poleBound) :=
  Rectangular.ofFn fun row col =>
    let dec := decodeBlockRow (fun i => (splits i).inside.natDegree) row
    let i := dec.1
    let r := dec.2
    let colDec := decodeCol F.poleBound col
    let j := colDec.1
    let k := colDec.2.val
    let rem := ((DensePolynomial.shift k (d.u i j)).divMod (splits i).inside).remainder.normalize
    polyCoeffAt rem r.val

set_option genInjectivity false in
/-- Retained coupled block recurrence normal form for a matrix Laurent symbol `F : MatrixLaurent n`.

Constructs the actual finite startup-to-inside-mode compatibility matrix `boundaryMatrix`
from the unimodular polynomial diagonalization `U P V = diag(d_i)` and certified
inside/outside splittings `d_i = d_i^{in} d_i^{out}`, computes its rectangular normal form
over `Canonical`, and retains BOTH `kernelDim` and `cokerDim` separately along with explicit
coupled kernel startup vectors and cokernel functionals. -/
structure BlockRecurrence {n : Nat} (F : MatrixLaurent n) where
  /-- Retained unimodular polynomial diagonalization `U(z) P(z) V(z) = diag(d_i(z))`. -/
  diag : PolyDiag F.polyMatrix
  /-- Certified inside/outside splitting of every diagonal polynomial `d_i(z)`. -/
  splits : ∀ i : Fin n, InsideFactorization (diag.diag i)
  /-- Actual finite rectangular normal form of `coupledBoundaryMatrix F diag splits`. -/
  normal : NormalForm (coupledBoundaryMatrix F diag splits)
  /-- The retained normal form is the exact automatic `NormalForm.compute` output. -/
  normal_eq : normal = NormalForm.compute (coupledBoundaryMatrix F diag splits)

constructive_injectivity BlockRecurrence

namespace BlockRecurrence

/-- Compute the coupled block recurrence normal form from `F` and per-channel `InsideFactorization`s. -/
def prepare {n : Nat} (F : MatrixLaurent n) (diag : PolyDiag F.polyMatrix)
    (splits : ∀ i : Fin n, InsideFactorization (diag.diag i)) : BlockRecurrence F :=
  { diag, splits, normal := NormalForm.compute (coupledBoundaryMatrix F diag splits), normal_eq := rfl }

/-- Compute using the automatic `PolyDiag.compute F.polyMatrix`. -/
def prepareAuto {n : Nat} (F : MatrixLaurent n)
    (splits : ∀ i : Fin n, InsideFactorization ((PolyDiag.compute F.polyMatrix).diag i)) :
    BlockRecurrence F :=
  prepare F (PolyDiag.compute F.polyMatrix) splits

/-- Total inside-mode dimension `M_in = ∑_i deg(d_i^{in})`. -/
@[expose] def totalInside {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) : Nat :=
  sumFinNat fun i => (rec.splits i).inside.natDegree

/-- Exact coupled Toeplitz kernel dimension `dim ker T_F = n * p - rank(M_bdy)`. -/
@[expose] def kernelDim {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) : Nat :=
  n * F.poleBound - rec.normal.rank

/-- Exact coupled Toeplitz cokernel dimension `dim coker T_F = M_in - rank(M_bdy)`. -/
@[expose] def cokerDim {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) : Nat :=
  rec.totalInside - rec.normal.rank

/-- Signed Fredholm boundary index `dim ker T_F - dim coker T_F`. -/
@[expose] def index {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) : Int :=
  (rec.kernelDim : Int) - (rec.cokerDim : Int)

/-- Fundamental finite rank-nullity identity: `dim ker T_F - dim coker T_F = n * p - M_in`. -/
theorem index_eq {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) :
    rec.index = (n * F.poleBound : Int) - (rec.totalInside : Int) := by
  unfold index kernelDim cokerDim totalInside
  have hCol := rec.normal.rank_le_columns
  have hRow := rec.normal.rank_le_rows
  omega0

/-- Extract the explicit coupled startup polynomial vector `r̃(z) = ∑_{k < p} c_{j,k} z^k`
of degree `< F.poleBound` corresponding to a free kernel coordinate vector `coords`. -/
@[expose] def kernelStartup {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F)
    (coords : Data.Vector Canonical rec.kernelDim) (j : Fin n) : DensePolynomial Canonical :=
  let v := rec.normal.kernelVector coords
  polySumFin fun k : Fin F.poleBound => DensePolynomial.shift k.val (DensePolynomial.constant (v (encodeCol j k)))

/-- Explicit quotient polynomial `Q_i(z)` witnessing `d_i^{in}(z) ∣ (U(z) r̃(z))_i` for a kernel startup vector. -/
@[expose] def kernelQuotient {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F)
    (coords : Data.Vector Canonical rec.kernelDim) (i : Fin n) : DensePolynomial Canonical :=
  let v := rec.normal.kernelVector coords
  polySumFin fun j : Fin n =>
    polySumFin fun k : Fin F.poleBound =>
      DensePolynomial.scale (v (encodeCol j k))
        ((DensePolynomial.shift k.val (rec.diag.u i j)).divMod (rec.splits i).inside).quotient

/-- Every constructed coupled kernel startup vector `r̃(z)` satisfies exact divisibility
`(U(z) r̃(z))_i = Q_i(z) * d_i^{in}(z)` for every channel `i : Fin n` and every `z : Canonical`. -/
theorem kernelStartup_divisible {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F)
    (coords : Data.Vector Canonical rec.kernelDim) (i : Fin n) (z : Canonical) :
    sumFin (fun j : Fin n => (rec.diag.u i j).eval z * (rec.kernelStartup coords j).eval z) =
      (rec.kernelQuotient coords i).eval z * (rec.splits i).inside.eval z := by
  let v := rec.normal.kernelVector coords
  have hKer : Rectangular.apply (coupledBoundaryMatrix F rec.diag rec.splits) v =
      Data.Vector.Basic.vectorOfFn fun _ => 0 := rec.normal.matrix_kernelVector coords
  let remPoly (j : Fin n) (k : Fin F.poleBound) : DensePolynomial Canonical :=
    ((DensePolynomial.shift k.val (rec.diag.u i j)).divMod (rec.splits i).inside).remainder.normalize
  have hRemLen : ∀ j k, (remPoly j k).coeffs.length ≤ (rec.splits i).inside.natDegree := by
    intro j k
    have hLt := DensePolynomial.divMod_remainder_degreeCount_lt
      (DensePolynomial.shift k.val (rec.diag.u i j)) (rec.splits i).inside (rec.splits i).inside_ne_zero
    have hEq : (remPoly j k).coeffs.length =
        ((DensePolynomial.shift k.val (rec.diag.u i j)).divMod (rec.splits i).inside).remainder.degreeCount := by
      unfold remPoly DensePolynomial.degreeCount; rfl
    have hDeg : (rec.splits i).inside.degreeCount = (rec.splits i).inside.natDegree + 1 := by
      unfold DensePolynomial.natDegree DensePolynomial.degreeCount
      cases hC : (rec.splits i).inside.normalize.coeffs with
      | nil =>
          have hz : (rec.splits i).inside.isZero = true := by unfold DensePolynomial.isZero; rw [hC]; rfl
          have hNz := (rec.splits i).inside_ne_zero
          rw [hz] at hNz; cases hNz
      | cons _ _ => change _ + 1 = (_ + 1 - 1) + 1; omega0
    omega0
  have hRemZero : sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
      v (encodeCol j k) * (remPoly j k).eval z) = 0 := by
    have hExpand : sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
        v (encodeCol j k) * (remPoly j k).eval z) =
        sumFin fun r : Fin (rec.splits i).inside.natDegree =>
          (sumFin fun j : Fin n => sumFin fun k : Fin F.poleBound =>
            polyCoeffAt (remPoly j k) r.val * v (encodeCol j k)) * z ^ r.val := by
      have hSwap : ∀ {a b : Nat} (g : Fin a → Fin b → Canonical),
          sumFin (fun x => sumFin fun y => g x y) = sumFin (fun y => sumFin fun x => g x y) := by
        intro a b g
        induction a with
        | zero => exact sumFin_zero.symm
        | succ a ih =>
            rw [sumFin_succ]
            have h1 := ih (fun x y => g x.succ y)
            rw [h1, ← sumFin_add]
            apply sumFin_congr; intro y; rw [sumFin_succ]
      calc
        sumFin (fun j => sumFin fun k => v (encodeCol j k) * (remPoly j k).eval z) =
            sumFin (fun j => sumFin fun k => sumFin fun r : Fin (rec.splits i).inside.natDegree =>
              (polyCoeffAt (remPoly j k) r.val * v (encodeCol j k)) * z ^ r.val) := by
          apply sumFin_congr; intro j; apply sumFin_congr; intro k
          rw [eval_eq_sumFin_polyCoeffAt (remPoly j k) _ (hRemLen j k) z, ← sumFin_mul_left]
          apply sumFin_congr; intro r; ring1
        _ = sumFin (fun j => sumFin fun r : Fin (rec.splits i).inside.natDegree =>
              sumFin fun k : Fin F.poleBound => (polyCoeffAt (remPoly j k) r.val * v (encodeCol j k)) * z ^ r.val) := by
          apply sumFin_congr; intro j; exact hSwap _
        _ = sumFin (fun r : Fin (rec.splits i).inside.natDegree =>
              sumFin fun j : Fin n => sumFin fun k : Fin F.poleBound =>
                (polyCoeffAt (remPoly j k) r.val * v (encodeCol j k)) * z ^ r.val) := hSwap _
        _ = sumFin (fun r : Fin (rec.splits i).inside.natDegree =>
              (sumFin fun j : Fin n => sumFin fun k : Fin F.poleBound =>
                polyCoeffAt (remPoly j k) r.val * v (encodeCol j k)) * z ^ r.val) := by
          apply sumFin_congr; intro r
          rw [← sumFin_mul_right]
          apply sumFin_congr; intro j; rw [← sumFin_mul_right]
    rw [hExpand]
    refine (sumFin_congr fun r => ?_).trans sumFin_zero
    have hRowZero := congrArg (fun vec : Data.Vector Canonical (sumFinNat fun a => (rec.splits a).inside.natDegree) =>
      vec (encodeBlockRow (fun a => (rec.splits a).inside.natDegree) i r)) hKer
    rw [Rectangular.apply_at, Data.Vector.Basic.vectorOfFn_apply] at hRowZero
    rw [sumFin_mul_eq F.poleBound] at hRowZero
    have hEntry : sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
        coupledBoundaryMatrix F rec.diag rec.splits
          (encodeBlockRow (fun a => (rec.splits a).inside.natDegree) i r) (encodeCol j k) * v (encodeCol j k)) =
        sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
          polyCoeffAt (remPoly j k) r.val * v (encodeCol j k)) := by
      apply sumFin_congr; intro j; apply sumFin_congr; intro k
      unfold coupledBoundaryMatrix
      rw [Rectangular.ofFn_apply, decodeBlockRow_encode, decodeCol_encode]
    rw [← hEntry, hRowZero, zero_mul]
  unfold kernelStartup kernelQuotient; dsimp only
  rw [eval_polySumFin, ← sumFin_mul_right]
  have hLHS : sumFin (fun j : Fin n => (rec.diag.u i j).eval z *
      (polySumFin fun k : Fin F.poleBound =>
        DensePolynomial.shift k.val (DensePolynomial.constant (v (encodeCol j k)))).eval z) =
      sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
        v (encodeCol j k) * (DensePolynomial.shift k.val (rec.diag.u i j)).eval z) := by
    apply sumFin_congr; intro j
    rw [eval_polySumFin, ← sumFin_mul_left]
    apply sumFin_congr; intro k
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_shift, DensePolynomial.eval_constant]
    ring1
  have hRHS : sumFin (fun j : Fin n =>
      (polySumFin fun k : Fin F.poleBound =>
        DensePolynomial.scale (v (encodeCol j k))
          ((DensePolynomial.shift k.val (rec.diag.u i j)).divMod (rec.splits i).inside).quotient).eval z *
        (rec.splits i).inside.eval z) + 0 =
      sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
        v (encodeCol j k) * (DensePolynomial.shift k.val (rec.diag.u i j)).eval z) := by
    rw [← hRemZero, ← sumFin_add]
    apply sumFin_congr; intro j
    rw [eval_polySumFin, ← sumFin_mul_right, ← sumFin_add]
    apply sumFin_congr; intro k
    rw [DensePolynomial.eval_scale]
    unfold remPoly; rw [DensePolynomial.eval_normalize]
    have hDiv := DensePolynomial.divMod_eval_equation
      (DensePolynomial.shift k.val (rec.diag.u i j)) (rec.splits i).inside z
    rw [← hDiv]; ring1
  rw [hLHS, ← hRHS, add_zero]

/-- **Injectivity of coupled kernel startup vectors:** distinct free coordinates produce
distinct startup polynomial vectors (even up to pointwise evaluation). -/
theorem kernelStartup_injective {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F)
    (c₁ c₂ : Data.Vector Canonical rec.kernelDim)
    (hEq : ∀ (j : Fin n) (z : Canonical),
      (rec.kernelStartup c₁ j).eval z = (rec.kernelStartup c₂ j).eval z) :
    c₁ = c₂ := by
  apply rec.normal.kernelVector_injective
  apply Data.Vector.Basic.vector_ext
  intro col
  let jk := decodeCol F.poleBound col
  let rec hEnc : {m : Nat} → (c : Fin (m * F.poleBound)) →
      encodeCol (decodeCol F.poleBound c).1 (decodeCol F.poleBound c).2 = c
    | 0, c => False.elim (Nat.not_lt_zero c.val (Nat.lt_of_lt_of_eq c.isLt (Nat.zero_mul F.poleBound)))
    | m + 1, c => by
        rw [decodeCol_succ]
        by_cases hLt : c.val < F.poleBound
        · rw [dite_eq_left hLt]
          apply Fin.ext
          change 0 * F.poleBound + c.val = c.val
          omega0
        · rw [dite_eq_right hLt]
          let c' : Fin (m * F.poleBound) := ⟨c.val - F.poleBound, by
            have hC : c.val < F.poleBound + m * F.poleBound :=
              Nat.lt_of_lt_of_eq c.isLt (succ_mul_eq m F.poleBound)
            omega0⟩
          have hSubVal := congrArg Fin.val (hEnc c')
          apply Fin.ext
          change ((decodeCol F.poleBound c').1.val + 1) * F.poleBound +
            (decodeCol F.poleBound c').2.val = c.val
          change (decodeCol F.poleBound c').1.val * F.poleBound +
            (decodeCol F.poleBound c').2.val = c.val - F.poleBound at hSubVal
          have hS := succ_mul_eq (decodeCol F.poleBound c').1.val F.poleBound
          omega0
  rw [← hEnc col]
  apply sumFin_pow_coeffs_eq
    (fun k : Fin F.poleBound => rec.normal.kernelVector c₁ (encodeCol jk.1 k))
    (fun k : Fin F.poleBound => rec.normal.kernelVector c₂ (encodeCol jk.1 k))
  intro z
  have hJ := hEq jk.1 z
  unfold kernelStartup at hJ
  rw [eval_polySumFin, eval_polySumFin] at hJ
  have hSimp : ∀ (v : Data.Vector Canonical (n * F.poleBound)),
      sumFin (fun k : Fin F.poleBound =>
        (DensePolynomial.shift k.val (DensePolynomial.constant (v (encodeCol jk.1 k)))).eval z) =
      sumFin (fun k : Fin F.poleBound => v (encodeCol jk.1 k) * z ^ k.val) := fun v => by
    apply sumFin_congr; intro k
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant]
  rw [hSimp, hSimp] at hJ
  exact hJ

/-- **Completeness (exact characterization) of coupled kernel startup vectors:** every startup
polynomial vector `s : Fin n → DensePolynomial Canonical` of degree `< F.poleBound` satisfying
channelwise inside-factor divisibility `d_i^{in}(z) ∣ (U(z) s(z))_i` is uniquely realized by
`rec.kernelStartup coords`. -/
theorem kernelStartup_complete {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F)
    (s q : Fin n → DensePolynomial Canonical)
    (hLen : ∀ j : Fin n, (s j).coeffs.length ≤ F.poleBound)
    (hDiv : ∀ (i : Fin n) (z : Canonical),
      sumFin (fun j : Fin n => (rec.diag.u i j).eval z * (s j).eval z) =
        (q i).eval z * (rec.splits i).inside.eval z) :
    ∃ coords : Data.Vector Canonical rec.kernelDim,
      (∀ (j : Fin n) (z : Canonical), (s j).eval z = (rec.kernelStartup coords j).eval z) ∧
      (∀ other : Data.Vector Canonical rec.kernelDim,
        (∀ (j : Fin n) (z : Canonical), (s j).eval z = (rec.kernelStartup other j).eval z) →
        other = coords) := by
  let v : Data.Vector Canonical (n * F.poleBound) :=
    Data.Vector.Basic.vectorOfFn fun col =>
      let jk := decodeCol F.poleBound col
      polyCoeffAt (s jk.1) jk.2.val
  have hvAt : ∀ (j : Fin n) (k : Fin F.poleBound), v (encodeCol j k) = polyCoeffAt (s j) k.val := by
    intro j k
    unfold v
    rw [Data.Vector.Basic.vectorOfFn_apply, decodeCol_encode]
  have hSwap : ∀ {a b : Nat} (g : Fin a → Fin b → Canonical),
      sumFin (fun x => sumFin fun y => g x y) = sumFin (fun y => sumFin fun x => g x y) := by
    intro a b g
    induction a with
    | zero => exact sumFin_zero.symm
    | succ a ih =>
        rw [sumFin_succ]
        have h1 := ih (fun x y => g x.succ y)
        rw [h1, ← sumFin_add]
        apply sumFin_congr; intro y; rw [sumFin_succ]
  have hKer : Rectangular.apply (coupledBoundaryMatrix F rec.diag rec.splits) v =
      Data.Vector.Basic.vectorOfFn fun _ => 0 := by
    apply Data.Vector.Basic.vector_ext
    intro row
    rw [Data.Vector.Basic.vectorOfFn_apply]
    let ir := decodeBlockRow (fun a => (rec.splits a).inside.natDegree) row
    let i : Fin n := ir.1
    let r : Fin (rec.splits i).inside.natDegree := ir.2
    let remPoly (j : Fin n) (k : Fin F.poleBound) : DensePolynomial Canonical :=
      ((DensePolynomial.shift k.val (rec.diag.u i j)).divMod (rec.splits i).inside).remainder.normalize
    have hRemLen : ∀ j k, (remPoly j k).coeffs.length ≤ (rec.splits i).inside.natDegree := by
      intro j k
      have hLt := DensePolynomial.divMod_remainder_degreeCount_lt
        (DensePolynomial.shift k.val (rec.diag.u i j)) (rec.splits i).inside (rec.splits i).inside_ne_zero
      have hEq : (remPoly j k).coeffs.length =
          ((DensePolynomial.shift k.val (rec.diag.u i j)).divMod (rec.splits i).inside).remainder.degreeCount := by
        unfold remPoly DensePolynomial.degreeCount; rfl
      have hDeg : (rec.splits i).inside.degreeCount = (rec.splits i).inside.natDegree + 1 := by
        unfold DensePolynomial.natDegree DensePolynomial.degreeCount
        cases hC : (rec.splits i).inside.normalize.coeffs with
        | nil =>
            have hz : (rec.splits i).inside.isZero = true := by unfold DensePolynomial.isZero; rw [hC]; rfl
            have hNz := (rec.splits i).inside_ne_zero
            rw [hz] at hNz; cases hNz
        | cons _ _ => change _ + 1 = (_ + 1 - 1) + 1; omega0
      omega0
    let cRow (r' : Fin (rec.splits i).inside.natDegree) : Canonical :=
      sumFin fun j : Fin n => sumFin fun k : Fin F.poleBound =>
        polyCoeffAt (remPoly j k) r'.val * v (encodeCol j k)
    let quotSum : DensePolynomial Canonical :=
      polySumFin fun j : Fin n =>
        polySumFin fun k : Fin F.poleBound =>
          DensePolynomial.scale (v (encodeCol j k))
            ((DensePolynomial.shift k.val (rec.diag.u i j)).divMod (rec.splits i).inside).quotient
    have hRemDiv : ∀ z : Canonical,
        (sumFin fun r' : Fin (rec.splits i).inside.natDegree => cRow r' * z ^ r'.val) =
          (q i - quotSum).eval z * (rec.splits i).inside.eval z := by
      intro z
      have hRemEval : (sumFin fun r' : Fin (rec.splits i).inside.natDegree => cRow r' * z ^ r'.val) =
          sumFin fun j : Fin n => sumFin fun k : Fin F.poleBound =>
            v (encodeCol j k) * (remPoly j k).eval z := by
        calc
          sumFin (fun r' => cRow r' * z ^ r'.val) =
              sumFin (fun r' => sumFin fun j : Fin n => sumFin fun k : Fin F.poleBound =>
                (polyCoeffAt (remPoly j k) r'.val * v (encodeCol j k)) * z ^ r'.val) := by
            apply sumFin_congr; intro r'
            unfold cRow
            rw [← sumFin_mul_right]
            apply sumFin_congr; intro j; rw [← sumFin_mul_right]
          _ = sumFin (fun j : Fin n => sumFin fun r' => sumFin fun k : Fin F.poleBound =>
                (polyCoeffAt (remPoly j k) r'.val * v (encodeCol j k)) * z ^ r'.val) := hSwap _
          _ = sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound => sumFin fun r' =>
                (polyCoeffAt (remPoly j k) r'.val * v (encodeCol j k)) * z ^ r'.val) := by
            apply sumFin_congr; intro j; exact hSwap _
          _ = sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
                v (encodeCol j k) * (remPoly j k).eval z) := by
            apply sumFin_congr; intro j; apply sumFin_congr; intro k
            rw [eval_eq_sumFin_polyCoeffAt (remPoly j k) _ (hRemLen j k) z, ← sumFin_mul_left]
            apply sumFin_congr; intro r'; ring1
      have hTotal : sumFin (fun j : Fin n => (rec.diag.u i j).eval z * (s j).eval z) =
          quotSum.eval z * (rec.splits i).inside.eval z +
            sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
              v (encodeCol j k) * (remPoly j k).eval z) := by
        have hLHS : sumFin (fun j : Fin n => (rec.diag.u i j).eval z * (s j).eval z) =
            sumFin fun j : Fin n => sumFin fun k : Fin F.poleBound =>
              v (encodeCol j k) * (DensePolynomial.shift k.val (rec.diag.u i j)).eval z := by
          apply sumFin_congr; intro j
          rw [eval_eq_sumFin_polyCoeffAt (s j) F.poleBound (hLen j) z, ← sumFin_mul_left]
          apply sumFin_congr; intro k
          rw [hvAt j k, DensePolynomial.eval_shift]; ring1
        rw [hLHS]
        unfold quotSum
        rw [eval_polySumFin, ← sumFin_mul_right, ← sumFin_add]
        apply sumFin_congr; intro j
        rw [eval_polySumFin, ← sumFin_mul_right, ← sumFin_add]
        apply sumFin_congr; intro k
        rw [DensePolynomial.eval_scale]
        unfold remPoly; rw [DensePolynomial.eval_normalize]
        have hEqD := DensePolynomial.divMod_eval_equation
          (DensePolynomial.shift k.val (rec.diag.u i j)) (rec.splits i).inside z
        rw [← hEqD]; ring1
      rw [hRemEval, DensePolynomial.eval_sub]
      have hD := hDiv i z
      rw [hTotal] at hD
      calc
        sumFin (fun j => sumFin fun k => v (encodeCol j k) * (remPoly j k).eval z) =
            (quotSum.eval z * (rec.splits i).inside.eval z +
              sumFin (fun j => sumFin fun k => v (encodeCol j k) * (remPoly j k).eval z)) -
            quotSum.eval z * (rec.splits i).inside.eval z := by ring1
        _ = (q i).eval z * (rec.splits i).inside.eval z -
              quotSum.eval z * (rec.splits i).inside.eval z := by rw [hD]
        _ = ((q i).eval z - quotSum.eval z) * (rec.splits i).inside.eval z := by ring1
    have hCRowZero : cRow r = 0 :=
      sumFin_pow_eq_zero_of_div (rec.splits i).inside_ne_zero cRow (q i - quotSum) hRemDiv r
    rw [Rectangular.apply_at, sumFin_mul_eq F.poleBound]
    have hEntryEq : sumFin (fun j : Fin n => sumFin fun k : Fin F.poleBound =>
        coupledBoundaryMatrix F rec.diag rec.splits row (encodeCol j k) * v (encodeCol j k)) =
        cRow r := by
      apply sumFin_congr; intro j; apply sumFin_congr; intro k
      unfold coupledBoundaryMatrix
      rw [Rectangular.ofFn_apply, decodeCol_encode]
    exact hEntryEq.trans hCRowZero
  let coords := rec.normal.kernelCoordinates v
  have hRec : rec.normal.kernelVector coords = v := rec.normal.kernelVector_coordinates v hKer
  have hEvalEq : ∀ (j : Fin n) (z : Canonical), (s j).eval z = (rec.kernelStartup coords j).eval z := by
    intro j z
    unfold kernelStartup
    rw [hRec, eval_polySumFin, eval_eq_sumFin_polyCoeffAt (s j) F.poleBound (hLen j) z]
    apply sumFin_congr; intro k
    rw [DensePolynomial.eval_shift, DensePolynomial.eval_constant, hvAt j k]
  exact ⟨coords, hEvalEq, fun other hOther =>
    rec.kernelStartup_injective other coords fun j z => (hOther j z).symm.trans (hEvalEq j z)⟩

/-- Explicit cokernel (compatibility obstruction) coordinates of any inside-mode target vector. -/
@[expose] def cokernelFunctional {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F)
    (rhs : Data.Vector Canonical rec.totalInside) : Data.Vector Canonical rec.cokerDim :=
  rec.normal.cokernelCoordinates rhs

/-- Whole-circle `Certificate` for `F.detPoly` inherited from the channel `InsideFactorization`s. -/
def detPolyCertificate {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) :
    Certificate F.detPoly :=
  let detU := (Determinant.determinant n rec.diag.u).normalize
  let detUInv := (Determinant.determinant n rec.diag.uInv).normalize
  let detV := (Determinant.determinant n rec.diag.v).normalize
  let detVInv := (Determinant.determinant n rec.diag.vInv).normalize
  let certUInv := certificateOfPolyInverse detUInv detU (fun z _ => by
    unfold detU detUInv
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant, mul_comm]
    exact rec.diag.det_u_mul_uInv z)
  let certVInv := certificateOfPolyInverse detVInv detV (fun z _ => by
    unfold detV detVInv
    rw [DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant, mul_comm]
    exact rec.diag.det_v_mul_vInv z)
  let certProd := certificatePolyProdFin rec.diag.diag (fun i => (rec.splits i).toCertificate)
  ((certUInv.product certProd).product certVInv).transport fun z _ => by
    unfold detUInv detVInv MatrixLaurent.detPoly
    rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul,
      DensePolynomial.eval_normalize, DensePolynomial.eval_normalize, DensePolynomial.eval_normalize,
      Determinant.eval_determinant, Determinant.eval_determinant, Determinant.eval_determinant,
      eval_polyProdFin, ← rec.diag.det_factor_eq z]
    change scalarDeterminant n (Evaluation.evalMatrix z F.polyMatrix) =
      scalarDeterminant n (Evaluation.evalMatrix z rec.diag.uInv) *
        (scalarDeterminant n (Evaluation.evalMatrix z rec.diag.u) *
          scalarDeterminant n (Evaluation.evalMatrix z F.polyMatrix) *
          scalarDeterminant n (Evaluation.evalMatrix z rec.diag.v)) *
        scalarDeterminant n (Evaluation.evalMatrix z rec.diag.vInv)
    have hU := rec.diag.det_u_mul_uInv z
    have hV := rec.diag.det_v_mul_vInv z
    symm
    calc
      scalarDeterminant n (Evaluation.evalMatrix z rec.diag.uInv) *
          (scalarDeterminant n (Evaluation.evalMatrix z rec.diag.u) *
            scalarDeterminant n (Evaluation.evalMatrix z F.polyMatrix) *
            scalarDeterminant n (Evaluation.evalMatrix z rec.diag.v)) *
          scalarDeterminant n (Evaluation.evalMatrix z rec.diag.vInv) =
        (scalarDeterminant n (Evaluation.evalMatrix z rec.diag.u) *
          scalarDeterminant n (Evaluation.evalMatrix z rec.diag.uInv)) *
          scalarDeterminant n (Evaluation.evalMatrix z F.polyMatrix) *
          (scalarDeterminant n (Evaluation.evalMatrix z rec.diag.v) *
            scalarDeterminant n (Evaluation.evalMatrix z rec.diag.vInv)) := by ring1
      _ = 1 * scalarDeterminant n (Evaluation.evalMatrix z F.polyMatrix) * 1 := by rw [hU, hV]
      _ = scalarDeterminant n (Evaluation.evalMatrix z F.polyMatrix) := by ring1

/-- The raw circle winding of `F.detPoly` equals `4 * rec.totalInside`. -/
theorem detPoly_raw_eq {n : Nat} {F : MatrixLaurent n} (rec : BlockRecurrence F) :
    Winding.Circle.raw (Boundary.Substitutions.prepare F.detPoly) = 4 * (rec.totalInside : Int) := by
  rw [rec.diag.detPoly_raw_eq_sum_diag rec.detPolyCertificate]
  unfold totalInside
  rw [intCast_sumFinNat, sumFinInt_mul_left]
  apply sumFinInt_congr; intro i
  exact (rec.splits i).raw_eq

end BlockRecurrence

end Purelib.Polynomial.Laurent.Matrix

end
