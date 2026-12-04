module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.Embedding
public import Purelib.Algebra.Field.ExplicitField
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.Group.Negation
public import Purelib.Curves.Elliptic.Weierstrass
public import Purelib.Curves.Elliptic.GroupLaw
import Purelib.Curves.Elliptic.Associativity
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Nat.Division
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Split
public import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.LinearAlgebra.Matrix.Determinant.Inverse
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
import Purelib.LinearAlgebra.Matrix.Determinant.Rows
import Purelib.LinearAlgebra.Matrix.Determinant.Triangular
import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.LinearAlgebra.Matrix.NormalForm.Compute
import Purelib.LinearAlgebra.Matrix.NormalForm.Coordinates
import Purelib.LinearAlgebra.Matrix.Rectangular
import Purelib.LinearAlgebra.Vector.Unit
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Finite `mod t^{2n}` Hensel square-root polynomials and Cayley's Hankel determinant criterion

Constructs the finite Hensel square-root polynomial `s_N(t) = ∑_{k < N} c_k t^k` of
`f₀(t) = 1 + a₁ t + a₂ t² + a₃ t³` with `t^N ∣ (s_N(t)² - f₀(t))` (zero infinite power series),
defines Cayley's 1853 Hankel determinant `cayleyDet a₁ a₂ a₃ n` via
`Purelib.LinearAlgebra.Matrix.Determinant.Laplace.scalarDeterminant`, and proves the
**unconditional** purely finite polynomial-norm equivalence:
`Point.nsmul n P₀ = .zero ↔ cayleyDet a₁ a₂ a₃ n = 0` for all `n ≥ 3` on any smooth pencil
elliptic curve `Y² = X³ + a₂ X² + a₁ a₃ X + a₃²` over an arbitrary explicit field `K` (`2 ≠ 0`).
-/

namespace Purelib.Curves.Elliptic

open Purelib.Algebra.Field (ExplicitField Embedding)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_ite_eq sumFin_zero sumFin_succ)
open Purelib.Data renaming Vector → Vec
open Purelib.Data.List.Map (map_append)
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Data.Vector.Split (drop_apply)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Matrix (matrixOfFn matrixOfFn_apply Rectangular NormalForm)
open Purelib.LinearAlgebra.Matrix.Multiplication renaming mul → matrixMul
open Purelib.LinearAlgebra.Matrix.Determinant.Laplace
  (scalarDeterminant scalarDeterminant_congr scalarDeterminant_mul scalarDeterminant_zeroRow
   scalarDeterminant_unitUpper scalarDeterminant_ne_zero_of_scaledInverse)
open Purelib.LinearAlgebra.Vector.Unit (unitVector unitVector_apply)

open Purelib.Algebra.Group in
attribute [local instance high] Negation.subNegZeroMonoid

attribute [local instance high] SubNegMonoid.toNeg

public section

variable {K : Type*} [ExplicitField K]

/-! ## Finite low-to-high polynomials `List K` and quadratic-ring norm -/

/-- Extract the `k`-th coefficient of a low-to-high polynomial `p : List K` (zero past end). -/
@[expose] def polyCoeff : List K → Nat → K
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, k + 1 => polyCoeff p k

/-- Coefficientwise equality of low-to-high polynomials. -/
private def PolyEq (p q : List K) : Prop :=
  ∀ k : Nat, polyCoeff p k = polyCoeff q k

/-- Add two low-to-high polynomials. -/
@[expose] def polyAdd : List K → List K → List K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Negate a low-to-high polynomial. -/
@[expose] def polyNeg : List K → List K
  | [] => []
  | a :: p => (-a) :: polyNeg p

/-- Subtract two low-to-high polynomials. -/
@[expose] def polySub (p q : List K) : List K :=
  polyAdd p (polyNeg q)

/-- Scale a low-to-high polynomial by a scalar `c : K`. -/
@[expose] def polyScale (c : K) : List K → List K
  | [] => []
  | a :: p => (c * a) :: polyScale c p

/-- Multiply two low-to-high polynomials. -/
@[expose] def polyMul : List K → List K → List K
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

/-- Evaluate a low-to-high polynomial at `x : K` via Horner's rule. -/
private def polyEval : List K → K → K
  | [], _ => 0
  | a :: p, x => a + x * polyEval p x

/-- Finite sum `∑_{j=0}^{m-1} f j` by structural recursion on `m`. -/
@[expose] def finRangeSum (f : Nat → K) : Nat → K
  | 0 => 0
  | m + 1 => finRangeSum f m + f m

/-- `finRangeSum` congruence. -/
private theorem finRangeSum_congr {f g : Nat → K} :
    ∀ (m : Nat), (∀ j, j < m → f j = g j) → finRangeSum f m = finRangeSum g m
  | 0, _ => rfl
  | m + 1, h => by
      dsimp only [finRangeSum]
      rw [finRangeSum_congr m (fun j hj => h j (by omega0)), h m (by omega0)]

/-- `finRangeSum` of zero is zero. -/
private theorem finRangeSum_zero_fn : ∀ m : Nat, finRangeSum (fun _ => (0 : K)) m = 0
  | 0 => rfl
  | m + 1 => by dsimp only [finRangeSum]; rw [finRangeSum_zero_fn m]; ring1

/-- `finRangeSum` distributes over addition. -/
private theorem finRangeSum_add (f g : Nat → K) :
    ∀ m : Nat, finRangeSum (fun j => f j + g j) m = finRangeSum f m + finRangeSum g m
  | 0 => by dsimp only [finRangeSum]; ring1
  | m + 1 => by dsimp only [finRangeSum]; rw [finRangeSum_add f g m]; ring1

/-- `finRangeSum` scales on the left. -/
private theorem finRangeSum_mul_left (c : K) (f : Nat → K) :
    ∀ m : Nat, finRangeSum (fun j => c * f j) m = c * finRangeSum f m
  | 0 => by dsimp only [finRangeSum]; ring1
  | m + 1 => by dsimp only [finRangeSum]; rw [finRangeSum_mul_left c f m]; ring1

/-- `finRangeSum` scales on the right. -/
private theorem finRangeSum_mul_right (f : Nat → K) (c : K) :
    ∀ m : Nat, finRangeSum (fun j => f j * c) m = finRangeSum f m * c
  | 0 => by dsimp only [finRangeSum]; ring1
  | m + 1 => by dsimp only [finRangeSum]; rw [finRangeSum_mul_right f c m]; ring1

/-- `finRangeSum` peeling off index `0`. -/
private theorem finRangeSum_succ_shift (f : Nat → K) :
    ∀ m : Nat, finRangeSum f (m + 1) = f 0 + finRangeSum (fun j => f (j + 1)) m
  | 0 => by dsimp only [finRangeSum]; ring1
  | m + 1 => by
      change finRangeSum f (m + 1) + f (m + 1) = f 0 + (finRangeSum (fun j => f (j + 1)) m + f (m + 1))
      rw [finRangeSum_succ_shift f m]; ring1

/-- Coefficient of `polyAdd`. -/
private theorem polyCoeff_add : ∀ (p q : List K) (k : Nat),
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k
  | [], q, k => by dsimp only [polyAdd, polyCoeff]; ring1
  | a :: p, [], k => by dsimp only [polyAdd, polyCoeff]; ring1
  | a :: p, b :: q, 0 => rfl
  | a :: p, b :: q, k + 1 => by dsimp only [polyAdd, polyCoeff]; exact polyCoeff_add p q k

/-- Coefficient of `polyNeg`. -/
private theorem polyCoeff_neg : ∀ (p : List K) (k : Nat),
    polyCoeff (polyNeg p) k = -(polyCoeff p k)
  | [], _ => by dsimp only [polyNeg, polyCoeff]; ring1
  | _ :: _, 0 => rfl
  | _ :: p, k + 1 => by dsimp only [polyNeg, polyCoeff]; exact polyCoeff_neg p k

/-- Coefficient of `polySub`. -/
private theorem polyCoeff_sub (p q : List K) (k : Nat) :
    polyCoeff (polySub p q) k = polyCoeff p k - polyCoeff q k := by
  unfold polySub
  rw [polyCoeff_add, polyCoeff_neg]; ring1

/-- Coefficient of `polyScale`. -/
private theorem polyCoeff_scale (c : K) : ∀ (p : List K) (k : Nat),
    polyCoeff (polyScale c p) k = c * polyCoeff p k
  | [], _ => by dsimp only [polyScale, polyCoeff]; ring1
  | _ :: _, 0 => rfl
  | _ :: p, k + 1 => by dsimp only [polyScale, polyCoeff]; exact polyCoeff_scale c p k

/-- Cauchy product formula for `polyCoeff (polyMul p q) k`. -/
private theorem polyCoeff_mul : ∀ (p q : List K) (k : Nat),
    polyCoeff (polyMul p q) k = finRangeSum (fun j => polyCoeff p j * polyCoeff q (k - j)) (k + 1)
  | [], q, k => by
      dsimp only [polyMul, polyCoeff]
      symm
      calc finRangeSum (fun j => polyCoeff [] j * polyCoeff q (k - j)) (k + 1)
          = finRangeSum (fun _ => (0 : K)) (k + 1) :=
              finRangeSum_congr _ (fun _ _ => by dsimp only [polyCoeff]; ring1)
        _ = 0 := finRangeSum_zero_fn _
  | a :: p, q, 0 => by
      dsimp only [polyMul, polyCoeff, finRangeSum]
      rw [polyCoeff_add, polyCoeff_scale]
      dsimp only [polyCoeff]; ring1
  | a :: p, q, k + 1 => by
      dsimp only [polyMul]
      rw [polyCoeff_add, polyCoeff_scale]
      dsimp only [polyCoeff]
      rw [polyCoeff_mul p q k, finRangeSum_succ_shift (fun j => polyCoeff (a :: p) j * polyCoeff q (k + 1 - j))]
      have hSub0 : k + 1 - 0 = k + 1 := by omega0
      rw [hSub0]
      dsimp only [polyCoeff]
      congr 1
      apply finRangeSum_congr
      intro j _
      have hSub : k + 1 - (j + 1) = k - j := by omega0
      rw [hSub]

/-- Evaluation of `polyAdd`. -/
private theorem polyEval_add : ∀ (p q : List K) (x : K),
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x
  | [], q, x => by dsimp only [polyAdd, polyEval]; ring1
  | a :: p, [], x => by dsimp only [polyAdd, polyEval]; ring1
  | a :: p, b :: q, x => by
      dsimp only [polyAdd, polyEval]; rw [polyEval_add p q x]; ring1

/-- Evaluation of `polyNeg`. -/
private theorem polyEval_neg : ∀ (p : List K) (x : K),
    polyEval (polyNeg p) x = -(polyEval p x)
  | [], _ => by dsimp only [polyNeg, polyEval]; ring1
  | a :: p, x => by dsimp only [polyNeg, polyEval]; rw [polyEval_neg p x]; ring1

/-- Evaluation of `polySub`. -/
private theorem polyEval_sub (p q : List K) (x : K) :
    polyEval (polySub p q) x = polyEval p x - polyEval q x := by
  unfold polySub; rw [polyEval_add, polyEval_neg]; ring1

/-- Evaluation of `polyScale`. -/
private theorem polyEval_scale (c : K) : ∀ (p : List K) (x : K),
    polyEval (polyScale c p) x = c * polyEval p x
  | [], _ => by dsimp only [polyScale, polyEval]; ring1
  | a :: p, x => by dsimp only [polyScale, polyEval]; rw [polyEval_scale c p x]; ring1

/-- Evaluation of `polyMul`. -/
private theorem polyEval_mul : ∀ (p q : List K) (x : K),
    polyEval (polyMul p q) x = polyEval p x * polyEval q x
  | [], _, _ => by dsimp only [polyMul, polyEval]; ring1
  | a :: p, q, x => by
      dsimp only [polyMul]
      rw [polyEval_add, polyEval_scale]
      dsimp only [polyEval]
      rw [polyEval_mul p q x]; ring1

/-- A polynomial whose coefficients all vanish evaluates to `0`. -/
private theorem polyEval_eq_zero_of_coeff_zero :
    ∀ {p : List K}, (∀ k, polyCoeff p k = 0) → ∀ x : K, polyEval p x = 0
  | [], _, _ => rfl
  | a :: p, h, x => by
      have ha : a = 0 := h 0
      dsimp only [polyEval]
      rw [ha, polyEval_eq_zero_of_coeff_zero (fun k => h (k + 1)) x]; ring1

/-- Evaluation respects `PolyEq` (structural recursion on the first list). -/
private theorem polyEval_congr : ∀ {p q : List K}, PolyEq p q → ∀ x : K, polyEval p x = polyEval q x
  | [], q, h, x => (polyEval_eq_zero_of_coeff_zero (fun k => (h k).symm) x).symm
  | a :: p, [], h, x => polyEval_eq_zero_of_coeff_zero h x
  | a :: p, b :: q, h, x => by
      have h0 : a = b := h 0
      have hRest : PolyEq p q := fun k => h (k + 1)
      dsimp only [polyEval]; rw [h0, polyEval_congr hRest x]

/-- Commutativity of `polyMul` up to `PolyEq`. -/
private theorem polyMul_comm (p q : List K) : PolyEq (polyMul p q) (polyMul q p) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  -- Reverse index j ↦ k - j in finRangeSum!
  have hRev : ∀ (f : Nat → K) (m : Nat),
      finRangeSum f (m + 1) = finRangeSum (fun j => f (m - j)) (m + 1) := by
    intro f m
    induction m with
    | zero => dsimp only [finRangeSum]
    | succ m ih =>
        rw [finRangeSum_succ_shift (fun j => f (m + 1 - j)) (m + 1)]
        change finRangeSum f (m + 1) + f (m + 1) =
          f (m + 1 - 0) + finRangeSum (fun j => f (m + 1 - (j + 1))) (m + 1)
        have hSub0 : m + 1 - 0 = m + 1 := by omega0
        rw [hSub0]
        have hShift : finRangeSum (fun j => f (m + 1 - (j + 1))) (m + 1) =
            finRangeSum (fun j => f (m - j)) (m + 1) :=
          finRangeSum_congr _ (fun j _ => congrArg f (by omega0))
        rw [hShift, ← ih]; ring1
  rw [hRev _ k]
  apply finRangeSum_congr
  intro j hj
  have hSub : k - (k - j) = j := by omega0
  rw [hSub]; ring1

/-- Associativity of `polyMul` up to `PolyEq`. -/
private theorem polyMul_assoc : ∀ (p q r : List K),
    PolyEq (polyMul (polyMul p q) r) (polyMul p (polyMul q r))
  | [], _, _, k => by dsimp only [polyMul, polyCoeff]
  | a :: p, q, r, k => by
      -- Expand LHS: polyMul (polyAdd (polyScale a q) (0 :: polyMul p q)) r
      have hAddMul : ∀ (u v w : List K) (m : Nat),
          polyCoeff (polyMul (polyAdd u v) w) m =
            polyCoeff (polyMul u w) m + polyCoeff (polyMul v w) m := by
        intro u v w m
        rw [polyCoeff_mul, polyCoeff_mul, polyCoeff_mul, ← finRangeSum_add]
        apply finRangeSum_congr
        intro j _; rw [polyCoeff_add]; ring1
      have hScaleMul : ∀ (c : K) (u w : List K) (m : Nat),
          polyCoeff (polyMul (polyScale c u) w) m = c * polyCoeff (polyMul u w) m := by
        intro c u w m
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left]
        apply finRangeSum_congr
        intro j _; rw [polyCoeff_scale]; ring1
      have hShiftMul : ∀ (u w : List K) (m : Nat),
          polyCoeff (polyMul (0 :: u) w) m = polyCoeff (0 :: polyMul u w) m := by
        intro u w m
        dsimp only [polyMul]
        rw [polyCoeff_add, polyCoeff_scale]; ring1
      dsimp only [polyMul]
      rw [hAddMul, hScaleMul, hShiftMul, polyCoeff_add, polyCoeff_scale]
      cases k with
      | zero => dsimp only [polyCoeff]
      | succ k =>
          dsimp only [polyCoeff]
          rw [polyMul_assoc p q r k]

/-- Distributive law of `polyMul` over `polyAdd` up to `PolyEq`. -/
private theorem polyMul_add_right (p q r : List K) :
    PolyEq (polyMul (polyAdd p q) r) (polyAdd (polyMul p r) (polyMul q r)) := by
  intro k
  rw [polyCoeff_add, polyCoeff_mul, polyCoeff_mul, polyCoeff_mul, ← finRangeSum_add]
  apply finRangeSum_congr
  intro j _; rw [polyCoeff_add]; ring1

/-- Congruence of `polyMul` with respect to `PolyEq`. -/
private theorem polyMul_congr {p₁ p₂ q₁ q₂ : List K} (hp : PolyEq p₁ p₂) (hq : PolyEq q₁ q₂) :
    PolyEq (polyMul p₁ q₁) (polyMul p₂ q₂) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  apply finRangeSum_congr
  intro j _; rw [hp j, hq (k - j)]

/-- `polyMul` with `[1]` is the identity up to `PolyEq`. -/
private theorem polyMul_one_left (p : List K) : PolyEq (polyMul [1] p) p := by
  intro k
  dsimp only [polyMul]
  rw [polyCoeff_add, polyCoeff_scale]
  cases k with
  | zero => dsimp only [polyCoeff]; ring1
  | succ k => dsimp only [polyCoeff]; ring1

/-- Polynomial power `p^m` (structural recursion on `m`). -/
private def polyPow (p : List K) : Nat → List K
  | 0 => [1]
  | m + 1 => polyMul (polyPow p m) p

/-- Monomial `X^n` (`n` leading zeros followed by `1`). -/
private def polyXpow : Nat → List K
  | 0 => [1]
  | n + 1 => 0 :: polyXpow n

/-- Coefficient of `polyXpow n`. -/
private theorem polyCoeff_Xpow : ∀ (n k : Nat),
    polyCoeff (polyXpow (K := K) n) k = if k = n then 1 else 0
  | 0, 0 => by dsimp only [polyXpow, polyCoeff]; rw [ite_eq_left rfl]
  | 0, k + 1 => by
      dsimp only [polyXpow, polyCoeff]
      rw [ite_eq_right (by omega0)]
  | n + 1, 0 => by
      dsimp only [polyXpow, polyCoeff]
      rw [ite_eq_right (by omega0)]
  | n + 1, k + 1 => by
      dsimp only [polyXpow, polyCoeff]
      rw [polyCoeff_Xpow n k]
      by_cases h : k = n
      · rw [ite_eq_left h, ite_eq_left (by omega0)]
      · rw [ite_eq_right h, ite_eq_right (by omega0)]

/-- Exact shift multiplication `polyMul (polyXpow n) p` has coefficient `polyCoeff p (k - n)` for `k ≥ n`
and `0` for `k < n`. -/
private theorem polyCoeff_mul_Xpow : ∀ (n : Nat) (p : List K) (k : Nat),
    polyCoeff (polyMul (polyXpow n) p) k = if n ≤ k then polyCoeff p (k - n) else 0
  | 0, p, k => by
      change polyCoeff (polyMul [1] p) k = _
      rw [polyMul_one_left p k, ite_eq_left (Nat.zero_le k)]
      have : k - 0 = k := by omega0
      rw [this]
  | n + 1, p, 0 => by
      dsimp only [polyXpow, polyMul]
      rw [polyCoeff_add, polyCoeff_scale, ite_eq_right (by omega0)]
      dsimp only [polyCoeff]; ring1
  | n + 1, p, k + 1 => by
      dsimp only [polyXpow, polyMul]
      rw [polyCoeff_add, polyCoeff_scale]
      dsimp only [polyCoeff]
      rw [polyCoeff_mul_Xpow n p k]
      by_cases h : n ≤ k
      · rw [ite_eq_left h, ite_eq_left (by omega0)]
        have : k + 1 - (n + 1) = k - n := by omega0
        rw [this]; ring1
      · rw [ite_eq_right h, ite_eq_right (by omega0)]; ring1

/-- `polyXpow (m + n)` equals `polyMul (polyXpow m) (polyXpow n)` up to `PolyEq`. -/
private theorem polyXpow_add (m n : Nat) :
    PolyEq (polyMul (polyXpow (K := K) m) (polyXpow n)) (polyXpow (m + n)) := by
  intro k
  rw [polyCoeff_mul_Xpow, polyCoeff_Xpow, polyCoeff_Xpow]
  by_cases hle : m ≤ k
  · rw [ite_eq_left hle]
    by_cases hEq : k - m = n
    · rw [ite_eq_left hEq, ite_eq_left (by omega0)]
    · rw [ite_eq_right hEq, ite_eq_right (by omega0)]
  · rw [ite_eq_right hle, ite_eq_right (by omega0)]

/-- Vanishing modulo `t^n`: all coefficients of degree `< n` are zero. -/
@[expose] def PolyModZero (n : Nat) (p : List K) : Prop :=
  ∀ k : Nat, k < n → polyCoeff p k = 0

/-- Exact division by `t^n` (simply dropping the first `n` coefficients). -/
private def polyDrop : Nat → List K → List K
  | 0, p => p
  | _ + 1, [] => []
  | n + 1, _ :: p => polyDrop n p

/-- Coefficient of `polyDrop n p`. -/
private theorem polyCoeff_drop : ∀ (n : Nat) (p : List K) (k : Nat),
    polyCoeff (polyDrop n p) k = polyCoeff p (k + n)
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, _ :: p, k => by
      dsimp only [polyDrop]
      rw [polyCoeff_drop n p k]
      have : k + n + 1 = k + (n + 1) := by omega0
      rw [← this]; rfl

/-- If `PolyModZero n p`, then `p = X^n * polyDrop n p` up to `PolyEq`. -/
private theorem polyEq_Xpow_mul_drop {n : Nat} {p : List K} (hMod : PolyModZero n p) :
    PolyEq p (polyMul (polyXpow n) (polyDrop n p)) := by
  intro k
  rw [polyCoeff_mul_Xpow]
  by_cases hle : n ≤ k
  · rw [ite_eq_left hle, polyCoeff_drop]
    have : k - n + n = k := by omega0
    rw [this]
  · rw [ite_eq_right hle]
    exact hMod k (by omega0)

/-- `PolyModZero` is preserved by multiplication (`t^m | p` and `t^n | q` implies `t^{m+n} | p*q`). -/
private theorem polyModZero_mul {m n : Nat} {p q : List K}
    (hp : PolyModZero m p) (hq : PolyModZero n q) :
    PolyModZero (m + n) (polyMul p q) := by
  intro k hk
  rw [polyCoeff_mul]
  calc finRangeSum (fun j => polyCoeff p j * polyCoeff q (k - j)) (k + 1)
      = finRangeSum (fun _ => (0 : K)) (k + 1) := by
          apply finRangeSum_congr
          intro j _
          by_cases hjm : j < m
          · rw [hp j hjm]; ring1
          · rw [hq (k - j) (by omega0)]; ring1
    _ = 0 := finRangeSum_zero_fn _

/-- Cancellation of an invertible factor mod `t^n`: if `p(0) ≠ 0` and `t^n | (p * q)`, then `t^n | q`. -/
private theorem polyModZero_of_mul_unit {n : Nat} {p q : List K}
    (hu : polyCoeff p 0 ≠ 0) (hMul : PolyModZero n (polyMul p q)) :
    PolyModZero n q := by
  intro k hk
  -- Strong induction on k!
  have hStrong : ∀ m : Nat, ∀ j : Nat, j < m → j < n → polyCoeff q j = 0 := by
    intro m
    induction m with
    | zero => intro j hj; exact False.elim (by omega0)
    | succ m ih =>
        intro j hj hjn
        by_cases hlt : j < m
        · exact ih j hlt hjn
        · have hEq : j = m := by omega0
          subst hEq
          have hC := hMul j hjn
          rw [polyCoeff_mul, finRangeSum_succ_shift] at hC
          have hRest : finRangeSum (fun i => polyCoeff p (i + 1) * polyCoeff q (j - (i + 1))) j = 0 := by
            calc _ = finRangeSum (fun _ => (0 : K)) j := by
                  apply finRangeSum_congr
                  intro i hi
                  rw [ih (j - (i + 1)) (by omega0) (by omega0)]; ring1
              _ = 0 := finRangeSum_zero_fn _
          rw [hRest, add_zero, show j - 0 = j by omega0] at hC
          exact ExplicitField.eq_zero_of_mul_eq_zero_left hu hC
  exact hStrong (k + 1) k (by omega0) hk

/-- Exact linear division `(p(X) - p(x₀)) / (X - x₀)` via Horner recurrence. -/
private def polyDivLinear (x0 : K) : List K → List K
  | [] => []
  | _ :: p => polyEval p x0 :: polyDivLinear x0 p

/-- Remainder theorem: `p = [polyEval p x0] + (X - x0) * polyDivLinear x0 p` up to `PolyEq`. -/
private theorem polyDivLinear_spec (x0 : K) : ∀ (p : List K) (k : Nat),
    polyCoeff p k = polyCoeff (polyAdd [polyEval p x0] (polyMul [-x0, 1] (polyDivLinear x0 p))) k
  | [], k => by
      dsimp only [polyDivLinear, polyEval, polyMul, polyAdd, polyScale]
      cases k with
      | zero => dsimp only [polyCoeff]; ring1
      | succ k =>
        cases k with
        | zero => dsimp only [polyCoeff]
        | succ k => dsimp only [polyCoeff]
  | a :: p, 0 => by
      dsimp only [polyDivLinear, polyEval, polyMul, polyAdd, polyScale, polyCoeff]
      ring1
  | a :: p, k + 1 => by
      have ih := polyDivLinear_spec x0 p k
      dsimp only [polyDivLinear]
      have hMulStep : ∀ (q : List K) (m : Nat),
          polyCoeff (polyMul [-x0, 1] q) (m + 1) =
            -x0 * polyCoeff q (m + 1) + polyCoeff q m := by
        intro q m
        dsimp only [polyMul]
        rw [polyCoeff_add, polyCoeff_scale]
        dsimp only [polyCoeff]
        rw [polyCoeff_add, polyCoeff_scale]
        cases m with
        | zero => dsimp only [polyCoeff]; ring1
        | succ m => dsimp only [polyCoeff]; ring1
      rw [polyCoeff_add, hMulStep]
      dsimp only [polyCoeff]
      rw [ih, polyCoeff_add]
      cases k with
      | zero =>
          dsimp only [polyMul]
          rw [polyCoeff_add, polyCoeff_scale]
          dsimp only [polyCoeff]; ring1
      | succ k =>
          rw [hMulStep]
          dsimp only [polyCoeff]

/-- When `polyEval p x0 = 0`, `p = (X - x0) * polyDivLinear x0 p` up to `PolyEq`. -/
private theorem polyEq_linear_mul_div {x0 : K} {p : List K} (hRoot : polyEval p x0 = 0) :
    PolyEq p (polyMul [-x0, 1] (polyDivLinear x0 p)) := by
  intro k
  rw [polyDivLinear_spec x0 p k, polyCoeff_add, hRoot]
  cases k with
  | zero => dsimp only [polyCoeff]; ring1
  | succ k => dsimp only [polyCoeff]; ring1

/-- Highest nonzero coefficient index of `p : List K` (`none` iff all coefficients are zero). -/
private def polyTopIdx [DecidableEq K] : List K → Option Nat
  | [] => none
  | a :: p =>
      match polyTopIdx p with
      | some d => some (d + 1)
      | none => if a = 0 then none else some 0

/-- Specification of `polyTopIdx`: if `none`, all coefficients vanish. -/
private theorem polyTopIdx_none [DecidableEq K] : ∀ {p : List K},
    polyTopIdx p = none → ∀ k : Nat, polyCoeff p k = 0
  | [], _, _ => rfl
  | a :: p, h, k => by
      dsimp only [polyTopIdx] at h
      cases hP : polyTopIdx p with
      | some d => rw [hP] at h; cases h
      | none =>
          rw [hP] at h
          by_cases ha : a = 0
          · cases k with
            | zero => exact ha
            | succ k => exact polyTopIdx_none hP k
          · rw [ite_eq_right ha] at h; cases h

/-- Specification of `polyTopIdx`: if `some d`, `polyCoeff p d ≠ 0` and vanishes above `d`. -/
private theorem polyTopIdx_some [DecidableEq K] : ∀ {p : List K} {d : Nat},
    polyTopIdx p = some d → polyCoeff p d ≠ 0 ∧ ∀ k : Nat, d < k → polyCoeff p k = 0
  | [], _, h => by cases h
  | a :: p, d, h => by
      dsimp only [polyTopIdx] at h
      cases hP : polyTopIdx p with
      | some d' =>
          rw [hP] at h
          have hEq : d' + 1 = d := Option.some.inj h
          subst hEq
          have ih := polyTopIdx_some hP
          refine ⟨ih.1, ?_⟩
          intro k hk
          cases k with
          | zero => exact False.elim (by omega0)
          | succ k => exact ih.2 k (by omega0)
      | none =>
          rw [hP] at h
          by_cases ha : a = 0
          · rw [ite_eq_left ha] at h; cases h
          · rw [ite_eq_right ha] at h
            have hEq : 0 = d := Option.some.inj h
            subst hEq
            refine ⟨ha, ?_⟩
            intro k hk
            cases k with
            | zero => exact False.elim (by omega0)
            | succ k => exact polyTopIdx_none hP k

/-- Top coefficient of a product of two polynomials with top indices `d₁, d₂`. -/
private theorem polyCoeff_mul_top {p q : List K} {d1 d2 : Nat}
    (hpTop : ∀ k, d1 < k → polyCoeff p k = 0)
    (hqTop : ∀ k, d2 < k → polyCoeff q k = 0) :
    polyCoeff (polyMul p q) (d1 + d2) = polyCoeff p d1 * polyCoeff q d2 ∧
      ∀ k, d1 + d2 < k → polyCoeff (polyMul p q) k = 0 := by
  constructor
  · rw [polyCoeff_mul]
    -- Split sum at j = d1: only term j = d1 survives!
    have hOnly : ∀ (m : Nat) (f : Nat → K) (idx : Nat), idx < m →
        (∀ j, j < m → j ≠ idx → f j = 0) → finRangeSum f m = f idx := by
      intro m
      induction m with
      | zero => intro _ _ h; exact False.elim (by omega0)
      | succ m ih =>
          intro f idx hIdx hZero
          dsimp only [finRangeSum]
          by_cases hEq : idx = m
          · subst hEq
            have hPrev : finRangeSum f idx = 0 := by
              calc finRangeSum f idx = finRangeSum (fun _ => (0 : K)) idx :=
                    finRangeSum_congr _ (fun j hj => hZero j (by omega0) (by omega0))
                _ = 0 := finRangeSum_zero_fn _
            rw [hPrev]; ring1
          · rw [ih f idx (by omega0) (fun j hj hne => hZero j (by omega0) hne),
              hZero m (by omega0) (fun h => hEq h.symm)]; ring1
    rw [hOnly (d1 + d2 + 1) _ d1 (by omega0)]
    · have : d1 + d2 - d1 = d2 := by omega0
      rw [this]
    · intro j _ hne
      by_cases hgt : d1 < j
      · rw [hpTop j hgt]; ring1
      · rw [hqTop (d1 + d2 - j) (by omega0)]; ring1
  · intro k hk
    rw [polyCoeff_mul]
    calc _ = finRangeSum (fun _ => (0 : K)) (k + 1) := by
          apply finRangeSum_congr
          intro j _
          by_cases hgt : d1 < j
          · rw [hpTop j hgt]; ring1
          · rw [hqTop (k - j) (by omega0)]; ring1
      _ = 0 := finRangeSum_zero_fn _

/-- **Parity Degree-Obstruction Lemma** for any monic cubic `F = [b₆, b₄, b₂, 1]`:
for any `U, V : List K`,
1. if `V` is nonzero, then `U² - F · V²` is nonzero;
2. `U² - F · V²` can NEVER have degree `1` (i.e. `C · (X - x_r)` with `C ≠ 0`);
3. if `U² - F · V² = C · X^n` (`C ≠ 0`), then `deg U ≤ n / 2` and `deg V ≤ (n - 3) / 2`! -/
private theorem cubic_norm_degree_laws [DecidableEq K] (b2 b4 b6 : K)
    (U V : List K) :
    let F : List K := [b6, b4, b2, 1]
    let N := polySub (polyMul U U) (polyMul F (polyMul V V))
    (∀ dV, polyTopIdx V = some dV → ∃ dN, polyCoeff N dN ≠ 0 ∧ (∀ k, dN < k → polyCoeff N k = 0) ∧
      (2 * dV + 3 ≤ dN)) ∧
    (∀ C x0 : K, C ≠ 0 → ¬ PolyEq N (polyScale C [-x0, 1])) ∧
    (∀ (n : Nat) (C : K), C ≠ 0 → PolyEq N (polyScale C (polyXpow n)) →
      (∀ k, n / 2 < k → polyCoeff U k = 0) ∧
      (∀ k, n < 3 + 2 * k → polyCoeff V k = 0)) := by
  intro F N
  have hFTop : polyCoeff F 3 = 1 ∧ ∀ k, 3 < k → polyCoeff F k = 0 := by
    refine ⟨rfl, ?_⟩
    intro k hk
    cases k with
    | zero => exact False.elim (by omega0)
    | succ k =>
      cases k with
      | zero => exact False.elim (by omega0)
      | succ k =>
        cases k with
        | zero => exact False.elim (by omega0)
        | succ k =>
          cases k with
          | zero => exact False.elim (by omega0)
          | succ k => rfl
  have hEvenOdd : ∀ (a b : Nat), a + a ≠ 3 + (b + b) := by intro a b; omega0
  -- Helper: top degree of N from polyTopIdx U and polyTopIdx V!
  have hCases : ∀ dV, polyTopIdx V = some dV →
      ∃ dN, polyCoeff N dN ≠ 0 ∧ (∀ k, dN < k → polyCoeff N k = 0) ∧
        (2 * dV + 3 ≤ dN) ∧ (∀ dU, polyTopIdx U = some dU → 2 * dU ≤ dN) := by
    intro dV hV
    rcases polyTopIdx_some hV with ⟨hVNe, hVTop⟩
    have hV2 := polyCoeff_mul_top hVTop hVTop
    have hFV2 := polyCoeff_mul_top hFTop.2 hV2.2
    have hFV2Ne : polyCoeff (polyMul F (polyMul V V)) (3 + (dV + dV)) ≠ 0 := by
      rw [hFV2.1, hFTop.1, hV2.1, one_mul]
      exact ExplicitField.mul_ne_zero hVNe hVNe
    cases hU : polyTopIdx U with
    | none =>
        have hU0 : ∀ k, polyCoeff (polyMul U U) k = 0 := fun k => by
          rw [polyCoeff_mul]
          calc _ = finRangeSum (fun _ => (0 : K)) (k + 1) :=
                finRangeSum_congr _ (fun j _ => by rw [polyTopIdx_none hU j]; ring1)
            _ = 0 := finRangeSum_zero_fn _
        refine ⟨3 + (dV + dV), ?_, ?_, by omega0, fun _ h => by cases h⟩
        · dsimp only [N]; rw [polyCoeff_sub, hU0]
          intro h0; apply hFV2Ne
          calc _ = -(0 - polyCoeff (polyMul F (polyMul V V)) (3 + (dV + dV))) := by ring1
            _ = -0 := by rw [h0]
            _ = 0 := by ring1
        · intro k hk; dsimp only [N]; rw [polyCoeff_sub, hU0, hFV2.2 k hk]; ring1
    | some dU =>
        rcases polyTopIdx_some hU with ⟨hUNe, hUTop⟩
        have hU2 := polyCoeff_mul_top hUTop hUTop
        have hU2Ne : polyCoeff (polyMul U U) (dU + dU) ≠ 0 := by
          rw [hU2.1]; exact ExplicitField.mul_ne_zero hUNe hUNe
        by_cases hGt : 3 + (dV + dV) < dU + dU
        · refine ⟨dU + dU, ?_, ?_, by omega0, fun dU' h' => by
            have := Option.some.inj h'; omega0⟩
          · dsimp only [N]; rw [polyCoeff_sub, hFV2.2 (dU + dU) hGt]
            intro h0; apply hU2Ne
            calc _ = polyCoeff (polyMul U U) (dU + dU) - 0 := by ring1
              _ = 0 := h0
          · intro k hk; dsimp only [N]; rw [polyCoeff_sub, hU2.2 k hk, hFV2.2 k (by omega0)]; ring1
        · have hLt : dU + dU < 3 + (dV + dV) := by
            have := hEvenOdd dU dV; omega0
          refine ⟨3 + (dV + dV), ?_, ?_, by omega0, fun dU' h' => by
            have := Option.some.inj h'; omega0⟩
          · dsimp only [N]; rw [polyCoeff_sub, hU2.2 (3 + (dV + dV)) hLt]
            intro h0; apply hFV2Ne
            calc _ = -(0 - polyCoeff (polyMul F (polyMul V V)) (3 + (dV + dV))) := by ring1
              _ = -0 := by rw [h0]
              _ = 0 := by ring1
          · intro k hk; dsimp only [N]; rw [polyCoeff_sub, hU2.2 k (by omega0), hFV2.2 k hk]; ring1
  refine ⟨fun dV hV => let ⟨dN, h1, h2, h3, _⟩ := hCases dV hV; ⟨dN, h1, h2, h3⟩, ?_, ?_⟩
  · -- Never degree 1:
    intro C x0 hC hEq
    have hN1 : polyCoeff N 1 = C := by
      rw [hEq 1, polyCoeff_scale]; dsimp only [polyCoeff]; ring1
    have hNTop : ∀ k, 1 < k → polyCoeff N k = 0 := fun k hk => by
      rw [hEq k, polyCoeff_scale]
      cases k with
      | zero => exact False.elim (by omega0)
      | succ k =>
        cases k with
        | zero => exact False.elim (by omega0)
        | succ k => dsimp only [polyCoeff]; ring1
    cases hV : polyTopIdx V with
    | some dV =>
        rcases hCases dV hV with ⟨dN, hNe, _, hGe, _⟩
        exact hNe (hNTop dN (by omega0))
    | none =>
        have hV0 : ∀ k, polyCoeff (polyMul F (polyMul V V)) k = 0 := fun k => by
          rw [polyCoeff_mul]
          calc _ = finRangeSum (fun _ => (0 : K)) (k + 1) := by
                apply finRangeSum_congr; intro j _
                have hVV : polyCoeff (polyMul V V) (k - j) = 0 := by
                  rw [polyCoeff_mul]
                  calc _ = finRangeSum (fun _ => (0 : K)) (k - j + 1) :=
                        finRangeSum_congr _ (fun i _ => by rw [polyTopIdx_none hV i]; ring1)
                    _ = 0 := finRangeSum_zero_fn _
                rw [hVV]; ring1
            _ = 0 := finRangeSum_zero_fn _
        cases hU : polyTopIdx U with
        | none =>
            have hU0 : polyCoeff (polyMul U U) 1 = 0 := by
              rw [polyCoeff_mul]
              calc _ = finRangeSum (fun _ => (0 : K)) 2 :=
                    finRangeSum_congr _ (fun i _ => by rw [polyTopIdx_none hU i]; ring1)
                _ = 0 := finRangeSum_zero_fn _
            apply hC; rw [← hN1]; dsimp only [N]; rw [polyCoeff_sub, hU0, hV0]; ring1
        | some dU =>
            rcases polyTopIdx_some hU with ⟨hUNe, hUTop⟩
            have hU2 := polyCoeff_mul_top hUTop hUTop
            have hU2Ne : polyCoeff N (dU + dU) ≠ 0 := by
              dsimp only [N]; rw [polyCoeff_sub, hV0, hU2.1]
              intro h0; apply ExplicitField.mul_ne_zero hUNe hUNe
              calc _ = polyCoeff U dU * polyCoeff U dU - 0 := by ring1
                _ = 0 := h0
            cases dU with
            | zero =>
                -- dU = 0 => polyCoeff N 1 = 0, contradicting hN1 = C ≠ 0!
                apply hC; rw [← hN1]; dsimp only [N]
                rw [polyCoeff_sub, hU2.2 1 (by omega0), hV0]; ring1
            | succ dU' =>
                -- dU ≥ 1 => dU + dU ≥ 2 > 1, contradicting hNTop!
                exact hU2Ne (hNTop (dU' + 1 + (dU' + 1)) (by omega0))
  · -- Degree bounds when N = C * X^n:
    intro n C hC hEq
    have hNTop : ∀ k, n < k → polyCoeff N k = 0 := fun k hk => by
      rw [hEq k, polyCoeff_scale, polyCoeff_Xpow, ite_eq_right (by omega0)]; ring1
    constructor
    · intro k hk
      cases hU : polyTopIdx U with
      | none => exact polyTopIdx_none hU k
      | some dU =>
          have hLe : 2 * dU ≤ n := by
            cases hV : polyTopIdx V with
            | some dV =>
                rcases hCases dV hV with ⟨dN, hNe, _, _, hULe⟩
                have hdNLe : dN ≤ n := by
                  by_cases h : dN ≤ n
                  · exact h
                  · exact False.elim (hNe (hNTop dN (by omega0)))
                have := hULe dU hU; omega0
            | none =>
                rcases polyTopIdx_some hU with ⟨hUNe, hUTop⟩
                have hU2 := polyCoeff_mul_top hUTop hUTop
                have hV0 : polyCoeff (polyMul F (polyMul V V)) (dU + dU) = 0 := by
                  rw [polyCoeff_mul]
                  calc _ = finRangeSum (fun _ => (0 : K)) (dU + dU + 1) := by
                        apply finRangeSum_congr; intro j _
                        have hVV : polyCoeff (polyMul V V) (dU + dU - j) = 0 := by
                          rw [polyCoeff_mul]
                          calc _ = finRangeSum (fun _ => (0 : K)) (dU + dU - j + 1) :=
                                finRangeSum_congr _ (fun i _ => by rw [polyTopIdx_none hV i]; ring1)
                            _ = 0 := finRangeSum_zero_fn _
                        rw [hVV]; ring1
                    _ = 0 := finRangeSum_zero_fn _
                have hNe : polyCoeff N (dU + dU) ≠ 0 := by
                  dsimp only [N]; rw [polyCoeff_sub, hV0, hU2.1]
                  intro h0; apply ExplicitField.mul_ne_zero hUNe hUNe
                  calc _ = polyCoeff U dU * polyCoeff U dU - 0 := by ring1
                    _ = 0 := h0
                by_cases h : 2 * dU ≤ n
                · exact h
                · exact False.elim (hNe (hNTop (dU + dU) (by omega0)))
          exact (polyTopIdx_some hU).2 k (by omega0)
    · intro k hk
      cases hV : polyTopIdx V with
      | none => exact polyTopIdx_none hV k
      | some dV =>
          rcases hCases dV hV with ⟨dN, hNe, _, hVLe, _⟩
          have hdNLe : dN ≤ n := by
            by_cases h : dN ≤ n
            · exact h
            · exact False.elim (hNe (hNTop dN (by omega0)))
          exact (polyTopIdx_some hV).2 k (by omega0)

/-! ## Finite Hensel square-root polynomial `s_N(t)` and Cayley Hankel matrix -/

/-- Coefficient of `f₀(t) = 1 + a₁ t + a₂ t² + a₃ t³` at degree `k`. -/
@[expose] def cubicCoeff (a1 a2 a3 : K) : Nat → K
  | 0 => 1
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ + 4 => 0

/-- Next Hensel coefficient `c_k = (f_k - ∑_{j=1}^{k-1} c_j c_{k-j}) / 2` from the retained prefix
`cs` of length `k` (`cs = [c₀, ..., c_{k-1}]`). -/
@[expose] def henselNextCoeff (a1 a2 a3 : K) (cs : List K) (k : Nat) : K :=
  let mid := finRangeSum (fun j => polyCoeff cs (j + 1) * polyCoeff cs (k - (j + 1))) (k - 1)
  (cubicCoeff a1 a2 a3 k - mid) / 2

/-- Construct the finite Hensel square-root polynomial `[c₀, c₁, ..., c_{N-1}]` of length `N`
by structural recursion on `N` (zero infinite series!). -/
@[expose] def henselSqrtPoly (a1 a2 a3 : K) : Nat → List K
  | 0 => []
  | 1 => [1]
  | k + 2 =>
      let prev := henselSqrtPoly a1 a2 a3 (k + 1)
      prev ++ [henselNextCoeff a1 a2 a3 prev (k + 1)]

/-- `k`-th Hensel square-root coefficient `c_k` (computed from the finite prefix of length `k + 1`). -/
@[expose] def henselCoeff (a1 a2 a3 : K) (k : Nat) : K :=
  polyCoeff (henselSqrtPoly a1 a2 a3 (k + 1)) k

/-- Length of `henselSqrtPoly a1 a2 a3 N` equals `N`. -/
private theorem henselSqrtPoly_length (a1 a2 a3 : K) :
    ∀ N : Nat, (henselSqrtPoly a1 a2 a3 N).length = N
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      dsimp only [henselSqrtPoly]
      rw [List.length_append, henselSqrtPoly_length a1 a2 a3 (k + 1)]; rfl

/-- Coefficient of `p ++ q` at index `k < p.length` equals `polyCoeff p k`, and at `p.length` equals
`polyCoeff q 0`. -/
private theorem polyCoeff_append : ∀ (p q : List K) (k : Nat),
    polyCoeff (p ++ q) k = if k < p.length then polyCoeff p k else polyCoeff q (k - p.length)
  | [], q, k => by
      dsimp only [List.nil_append, List.length]
      rw [ite_eq_right (by omega0)]
      have : k - 0 = k := by omega0
      rw [this]
  | a :: p, q, 0 => by
      dsimp only [List.cons_append, List.length, polyCoeff]
      rw [ite_eq_left (by omega0)]
  | a :: p, q, k + 1 => by
      dsimp only [List.cons_append, List.length, polyCoeff]
      rw [polyCoeff_append p q k]
      by_cases h : k < p.length
      · rw [ite_eq_left h, ite_eq_left (by omega0)]
      · rw [ite_eq_right h, ite_eq_right (by omega0)]
        have : k + 1 - (p.length + 1) = k - p.length := by omega0
        rw [this]

/-- Stability: `polyCoeff (henselSqrtPoly a1 a2 a3 N) k = henselCoeff a1 a2 a3 k` for all `k < N`. -/
theorem polyCoeff_henselSqrtPoly (a1 a2 a3 : K) :
    ∀ (N k : Nat), k < N → polyCoeff (henselSqrtPoly a1 a2 a3 N) k = henselCoeff a1 a2 a3 k := by
  intro N
  induction N with
  | zero => intro k hk; exact False.elim (by omega0)
  | succ N ih =>
      intro k hk
      by_cases hEq : k = N
      · subst hEq; rfl
      · have hlt : k < N := by omega0
        cases N with
        | zero => exact False.elim (by omega0)
        | succ m =>
            dsimp only [henselSqrtPoly]
            rw [polyCoeff_append, henselSqrtPoly_length, ite_eq_left hlt]
            exact ih k hlt

/-- **Finite `mod t^N` Hensel Square-Root Theorem**: for any `N : Nat` and `(2 : K) ≠ 0`,
`t^N ∣ (s_N(t)² - (1 + a₁ t + a₂ t² + a₃ t³))` in `K[t]`. -/
theorem henselSqrtPoly_sq_mod (hTwo : (2 : K) ≠ 0) (a1 a2 a3 : K) (N : Nat) :
    PolyModZero N (polySub (polyMul (henselSqrtPoly a1 a2 a3 N) (henselSqrtPoly a1 a2 a3 N))
      [1, a1, a2, a3]) := by
  intro k hk
  rw [polyCoeff_sub, polyCoeff_mul]
  have hfEq : polyCoeff [1, a1, a2, a3] k = cubicCoeff a1 a2 a3 k := by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ k => rfl
  rw [hfEq]
  have hSumEq : finRangeSum
        (fun j => polyCoeff (henselSqrtPoly a1 a2 a3 N) j *
          polyCoeff (henselSqrtPoly a1 a2 a3 N) (k - j)) (k + 1) =
      cubicCoeff a1 a2 a3 k := by
    cases k with
    | zero =>
        dsimp only [finRangeSum, cubicCoeff]
        rw [polyCoeff_henselSqrtPoly a1 a2 a3 N 0 hk]
        change 0 + (1 : K) * 1 = 1; ring1
    | succ m =>
        -- Peel off j = 0 and j = m + 1!
        rw [finRangeSum_succ_shift]
        dsimp only [finRangeSum]
        have hSub0 : m + 1 - 0 = m + 1 := by omega0
        have hSubEnd : m + 1 - (m + 1) = 0 := by omega0
        rw [hSub0, hSubEnd]
        have hC0 : polyCoeff (henselSqrtPoly a1 a2 a3 N) 0 = 1 := by
          rw [polyCoeff_henselSqrtPoly a1 a2 a3 N 0 (by omega0)]; rfl
        have hCm : polyCoeff (henselSqrtPoly a1 a2 a3 N) (m + 1) =
            henselNextCoeff a1 a2 a3 (henselSqrtPoly a1 a2 a3 (m + 1)) (m + 1) := by
          rw [polyCoeff_henselSqrtPoly a1 a2 a3 N (m + 1) hk]
          change polyCoeff (henselSqrtPoly a1 a2 a3 (m + 1) ++
            [henselNextCoeff a1 a2 a3 (henselSqrtPoly a1 a2 a3 (m + 1)) (m + 1)]) (m + 1) = _
          rw [polyCoeff_append, henselSqrtPoly_length, ite_eq_right (by omega0)]
          have : m + 1 - (m + 1) = 0 := by omega0
          rw [this]; rfl
        have hMidEq : finRangeSum (fun j => polyCoeff (henselSqrtPoly a1 a2 a3 N) (j + 1) *
              polyCoeff (henselSqrtPoly a1 a2 a3 N) (m + 1 - (j + 1))) m =
            finRangeSum (fun j => polyCoeff (henselSqrtPoly a1 a2 a3 (m + 1)) (j + 1) *
              polyCoeff (henselSqrtPoly a1 a2 a3 (m + 1)) (m + 1 - (j + 1))) m := by
          apply finRangeSum_congr
          intro j hj
          rw [polyCoeff_henselSqrtPoly a1 a2 a3 N (j + 1) (by omega0),
            polyCoeff_henselSqrtPoly a1 a2 a3 N (m + 1 - (j + 1)) (by omega0),
            polyCoeff_henselSqrtPoly a1 a2 a3 (m + 1) (j + 1) (by omega0),
            polyCoeff_henselSqrtPoly a1 a2 a3 (m + 1) (m + 1 - (j + 1)) (by omega0)]
        rw [hC0, hCm, hMidEq]
        unfold henselNextCoeff
        have hSub1 : m + 1 - 1 = m := by omega0
        rw [hSub1]
        set mid := finRangeSum (fun j => polyCoeff (henselSqrtPoly a1 a2 a3 (m + 1)) (j + 1) *
          polyCoeff (henselSqrtPoly a1 a2 a3 (m + 1)) (m + 1 - (j + 1))) m
        calc 1 * ((cubicCoeff a1 a2 a3 (m + 1) - mid) / 2) +
              (mid + (cubicCoeff a1 a2 a3 (m + 1) - mid) / 2 * 1)
            = (cubicCoeff a1 a2 a3 (m + 1) - mid) / 2 * 2 + mid := by ring1
          _ = (cubicCoeff a1 a2 a3 (m + 1) - mid) + mid := by
                rw [ExplicitField.div_mul_cancel _ hTwo]
          _ = cubicCoeff a1 a2 a3 (m + 1) := by ring1
  rw [hSumEq]; ring1

/-- Unified dimension of Cayley's Hankel matrix for `n ≥ 3`: `(n - 3) / 2 + 1`
(equals `(n - 1) / 2` for odd `n` and `n / 2 - 1` for even `n`). -/
@[expose] def cayleyDim (n : Nat) : Nat :=
  (n - 3) / 2 + 1

/-- Starting index of Cayley's Hankel matrix (`2` for odd `n`, `3` for even `n`). -/
@[expose] def cayleyOffset (n : Nat) : Nat :=
  n / 2 + 1 - (n - 3) / 2

/-- Cayley's 1853 Hankel matrix `H_n(a₁, a₂, a₃)` with entries `c_{offset + i + j}`. -/
@[expose] def cayleyHankelMatrix (a1 a2 a3 : K) (n : Nat) : SquareMatrix K (cayleyDim n) :=
  let coeffs := henselSqrtPoly a1 a2 a3 n
  matrixOfFn fun i j => polyCoeff coeffs (cayleyOffset n + i.val + j.val)

/-- Cayley's 1853 Hankel determinant `det H_n(a₁, a₂, a₃)` computed via
`Determinant.Laplace.scalarDeterminant`. -/
@[expose] def cayleyDet (a1 a2 a3 : K) (n : Nat) : K :=
  scalarDeterminant (cayleyDim n) (cayleyHankelMatrix a1 a2 a3 n)

/-- Explicit closed form for `n = 3`: `cayleyDet a₁ a₂ a₃ 3 = (4 a₂ - a₁²) / 8`. -/
theorem cayleyDet_three (hTwo : (2 : K) ≠ 0) (a1 a2 a3 : K) :
    cayleyDet a1 a2 a3 3 = (4 * a2 - a1 ^ 2) / 8 := by
  have h4 : (4 : K) ≠ 0 := by
    have := ExplicitField.mul_ne_zero hTwo hTwo; rwa [show (2 : K) * 2 = 4 by ring1] at this
  have h8 : (8 : K) ≠ 0 := by
    have := ExplicitField.mul_ne_zero h4 hTwo; rwa [show (4 : K) * 2 = 8 by ring1] at this
  have hEntry : (matrixOfFn (K := K) (n := 1) (fun i j =>
      polyCoeff (henselSqrtPoly a1 a2 a3 3)
        (3 / 2 + 1 - (3 - 3) / 2 + i.val + j.val))) ⟨0, by omega0⟩ ⟨0, by omega0⟩ =
      polyCoeff (henselSqrtPoly a1 a2 a3 3) 2 :=
    matrixOfFn_apply _ ⟨0, by omega0⟩ ⟨0, by omega0⟩
  change (0 + (-1 : K) ^ 0 * ((matrixOfFn (K := K) (n := 1) (fun i j =>
      polyCoeff (henselSqrtPoly a1 a2 a3 3)
        (3 / 2 + 1 - (3 - 3) / 2 + i.val + j.val))) ⟨0, by omega0⟩ ⟨0, by omega0⟩) * 1) = _
  rw [hEntry]
  change (0 + (-1 : K) ^ 0 * ((a2 - (0 + (a1 - 0) / 2 * ((a1 - 0) / 2))) / 2) * 1) = _
  apply ExplicitField.eq_of_mul_eq_mul_right h8
  rw [ExplicitField.div_mul_cancel _ h8]
  have h1 : (a1 - 0) / 2 * 2 = a1 - 0 := ExplicitField.div_mul_cancel _ hTwo
  have h2 : (a2 - (0 + (a1 - 0) / 2 * ((a1 - 0) / 2))) / 2 * 2 =
      a2 - (0 + (a1 - 0) / 2 * ((a1 - 0) / 2)) := ExplicitField.div_mul_cancel _ hTwo
  calc (0 + (-1 : K) ^ 0 * ((a2 - (0 + (a1 - 0) / 2 * ((a1 - 0) / 2))) / 2) * 1) * 8
      = 4 * ((a2 - (0 + (a1 - 0) / 2 * ((a1 - 0) / 2))) / 2 * 2) := by ring1
    _ = 4 * (a2 - (0 + (a1 - 0) / 2 * ((a1 - 0) / 2))) := by rw [h2]
    _ = 4 * a2 - ((a1 - 0) / 2 * 2) ^ 2 := by ring1
    _ = 4 * a2 - (a1 - 0) ^ 2 := by rw [h1]
    _ = 4 * a2 - a1 ^ 2 := by ring1

/-- Explicit closed form for `n = 4`: `cayleyDet a₁ a₂ a₃ 4 = (8 a₃ - 4 a₁ a₂ + a₁³) / 16`. -/
theorem cayleyDet_four (hTwo : (2 : K) ≠ 0) (a1 a2 a3 : K) :
    cayleyDet a1 a2 a3 4 = (8 * a3 - 4 * a1 * a2 + a1 ^ 3) / 16 := by
  have h4 : (4 : K) ≠ 0 := by
    have := ExplicitField.mul_ne_zero hTwo hTwo; rwa [show (2 : K) * 2 = 4 by ring1] at this
  have h8 : (8 : K) ≠ 0 := by
    have := ExplicitField.mul_ne_zero h4 hTwo; rwa [show (4 : K) * 2 = 8 by ring1] at this
  have h16 : (16 : K) ≠ 0 := by
    have := ExplicitField.mul_ne_zero h8 hTwo; rwa [show (8 : K) * 2 = 16 by ring1] at this
  have hEntry : (matrixOfFn (K := K) (n := 1) (fun i j =>
      polyCoeff (henselSqrtPoly a1 a2 a3 4)
        (4 / 2 + 1 - (4 - 3) / 2 + i.val + j.val))) ⟨0, by omega0⟩ ⟨0, by omega0⟩ =
      polyCoeff (henselSqrtPoly a1 a2 a3 4) 3 :=
    matrixOfFn_apply _ ⟨0, by omega0⟩ ⟨0, by omega0⟩
  change (0 + (-1 : K) ^ 0 * ((matrixOfFn (K := K) (n := 1) (fun i j =>
      polyCoeff (henselSqrtPoly a1 a2 a3 4)
        (4 / 2 + 1 - (4 - 3) / 2 + i.val + j.val))) ⟨0, by omega0⟩ ⟨0, by omega0⟩) * 1) = _
  rw [hEntry]
  set c1 := (a1 - 0) / 2
  set c2 := (a2 - (0 + c1 * c1)) / 2
  set c3 := (a3 - (0 + c1 * c2 + c2 * c1)) / 2
  change (0 + (-1 : K) ^ 0 * c3 * 1) = _
  apply ExplicitField.eq_of_mul_eq_mul_right h16
  rw [ExplicitField.div_mul_cancel _ h16]
  have hc1 : 2 * c1 = a1 := by
    dsimp only [c1]; calc 2 * ((a1 - 0) / 2) = (a1 - 0) / 2 * 2 := by ring1
      _ = a1 - 0 := ExplicitField.div_mul_cancel _ hTwo
      _ = a1 := by ring1
  have hc2 : 2 * c2 = a2 - c1 ^ 2 := by
    dsimp only [c2]; calc 2 * ((a2 - (0 + c1 * c1)) / 2) = (a2 - (0 + c1 * c1)) / 2 * 2 := by ring1
      _ = a2 - (0 + c1 * c1) := ExplicitField.div_mul_cancel _ hTwo
      _ = a2 - c1 ^ 2 := by ring1
  have hc3 : 2 * c3 = a3 - 2 * c1 * c2 := by
    dsimp only [c3]; calc 2 * ((a3 - (0 + c1 * c2 + c2 * c1)) / 2) =
          (a3 - (0 + c1 * c2 + c2 * c1)) / 2 * 2 := by ring1
      _ = a3 - (0 + c1 * c2 + c2 * c1) := ExplicitField.div_mul_cancel _ hTwo
      _ = a3 - 2 * c1 * c2 := by ring1
  calc (0 + (-1 : K) ^ 0 * c3 * 1) * 16 = 8 * (2 * c3) := by ring1
    _ = 8 * (a3 - 2 * c1 * c2) := by rw [hc3]
    _ = 8 * a3 - 4 * (2 * c1) * (2 * c2) := by ring1
    _ = 8 * a3 - 4 * a1 * (a2 - c1 ^ 2) := by rw [hc1, hc2]
    _ = 8 * a3 - 4 * a1 * a2 + a1 * (2 * c1) ^ 2 := by ring1
    _ = 8 * a3 - 4 * a1 * a2 + a1 * a1 ^ 2 := by rw [hc1]
    _ = 8 * a3 - 4 * a1 * a2 + a1 ^ 3 := by ring1

/-! ## Finite linear-algebra bridge: `det M = 0 ↔ ∃ nonzero kernel vector` -/

/-- Check whether any coordinate of `v : Vec K m` is nonzero by scanning `m`. -/
private theorem exists_ne_zero_of_vec_ne_zero [DecidableEq K] :
    ∀ {m : Nat} {v : Vec K m}, v ≠ vectorOfFn (fun _ => (0 : K)) → ∃ j : Fin m, v j ≠ 0 := by
  intro m v hNe
  -- Structural scan on k ≤ m!
  have hScan : ∀ k : Nat, k ≤ m →
      (∃ j : Fin m, j.val < k ∧ v j ≠ 0) ∨ (∀ j : Fin m, j.val < k → v j = 0) := by
    intro k
    induction k with
    | zero => intro _; exact Or.inr (fun j hj => False.elim (by omega0))
    | succ k ih =>
        intro hk
        rcases ih (by omega0) with ⟨j, hj, hv⟩ | hAll
        · exact Or.inl ⟨j, by omega0, hv⟩
        · by_cases hv : v ⟨k, by omega0⟩ = 0
          · right; intro j hj
            by_cases hlt : j.val < k
            · exact hAll j hlt
            · have hEq : j = ⟨k, by omega0⟩ := Fin.ext (show j.val = k by omega0)
              rw [hEq]; exact hv
          · exact Or.inl ⟨⟨k, by omega0⟩, show k < k + 1 by omega0, hv⟩
  rcases hScan m (Nat.le_refl m) with ⟨j, _, hv⟩ | hAll
  · exact ⟨j, hv⟩
  · exact False.elim (hNe (vector_ext (fun j => by rw [vectorOfFn_apply]; exact hAll j j.isLt)))

/-- Exact kernel characterization of `scalarDeterminant` via `NormalForm.compute`. -/
private theorem scalarDeterminant_eq_zero_iff_kernel [DecidableEq K] (hOne : (1 : K) ≠ 0)
    {m : Nat} (M : SquareMatrix K m) :
    scalarDeterminant m M = 0 ↔
      ∃ v : Vec K m, (∃ j : Fin m, v j ≠ 0) ∧
        ∀ i : Fin m, sumFin (fun j : Fin m => M i j * v j) = 0 := by
  set nf := NormalForm.compute M
  have hDetTarget : scalarDeterminant m nf.target ≠ 0 :=
    scalarDeterminant_ne_zero_of_scaledInverse nf.targetInverse (by rw [nf.target_scalar]; exact hOne)
  have hDetSource : scalarDeterminant m nf.source ≠ 0 :=
    scalarDeterminant_ne_zero_of_scaledInverse nf.sourceInverse (by rw [nf.source_scalar]; exact hOne)
  have hDetRed : scalarDeterminant m nf.reduced =
      scalarDeterminant m nf.target * scalarDeterminant m M * scalarDeterminant m nf.source := by
    have hEq := congrArg (scalarDeterminant m) nf.reduced_eq
    change scalarDeterminant m nf.reduced =
      scalarDeterminant m (matrixMul (matrixMul nf.target M) nf.source) at hEq
    rw [hEq, scalarDeterminant_mul, scalarDeterminant_mul]
  by_cases hFull : nf.rank = m
  · -- Full rank: reduced = identity, det = 1 ≠ 0, kernel is trivial!
    have hRedDet : scalarDeterminant m nf.reduced = 1 := by
      apply scalarDeterminant_unitUpper
      · intro row col hlt
        rw [nf.reduced_apply, ite_eq_right (fun h => by omega0)]
      · intro idx
        rw [nf.reduced_apply, ite_eq_left ⟨rfl, by omega0⟩]
    have hMNe : scalarDeterminant m M ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hDetRed
      exact hOne (hRedDet.symm.trans hDetRed)
    constructor
    · intro h0; exact False.elim (hMNe h0)
    · rintro ⟨v, ⟨j0, hj0⟩, hMv⟩
      -- Show nf.sourceCoordinates v = 0, hence v = 0!
      have hApp0 : Rectangular.apply M v = vectorOfFn (fun _ => 0) :=
        vector_ext (fun i => by rw [Rectangular.apply_at, vectorOfFn_apply]; exact hMv i)
      have hRedApp : Rectangular.apply nf.reduced (nf.sourceCoordinates v) = vectorOfFn (fun _ => 0) := by
        rw [nf.reduced_eq, Rectangular.apply_mul, Rectangular.apply_mul,
          nf.source_sourceCoordinates, hApp0, Rectangular.apply_zero]
      have hSC0 : nf.sourceCoordinates v = vectorOfFn (fun _ => 0) := by
        apply vector_ext; intro i
        have hi := congrArg (fun u : Vec K m => u i) hRedApp
        rw [vectorOfFn_apply] at hi ⊢
        have hRow : Rectangular.apply nf.reduced (nf.sourceCoordinates v) i =
            nf.sourceCoordinates v i := by
          rw [Rectangular.apply_at]
          have hStep : sumFin (fun j : Fin m => nf.reduced i j * nf.sourceCoordinates v j) =
              sumFin (fun j : Fin m => if j = i then nf.sourceCoordinates v i else 0) := by
            apply sumFin_congr; intro j
            rw [nf.reduced_apply]
            by_cases hji : j = i
            · subst hji; rw [ite_eq_left ⟨rfl, by omega0⟩, ite_eq_left rfl, one_mul]
            · have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
              rw [ite_eq_right (fun h => hne h.1), ite_eq_right hji, zero_mul]
          rw [hStep]
          exact sumFin_ite_eq i (fun _ => nf.sourceCoordinates v i)
        rw [← hRow]; exact hi
      have hv0 : v = vectorOfFn (fun _ => 0) := by
        calc v = Rectangular.apply nf.source (nf.sourceCoordinates v) := (nf.source_sourceCoordinates v).symm
          _ = Rectangular.apply nf.source (vectorOfFn fun _ => 0) := by rw [hSC0]
          _ = vectorOfFn (fun _ => 0) := Rectangular.apply_zero _
      have hjZero : v j0 = 0 := by rw [hv0, vectorOfFn_apply]
      exact False.elim (hj0 hjZero)
  · -- Rank deficient: nf.rank < m, row nf.rank of nf.reduced is zero, and kernelVector is nonzero!
    have hLt : nf.rank < m := by have := nf.rank_le_rows; omega0
    have hRedZero : scalarDeterminant m nf.reduced = 0 := by
      apply scalarDeterminant_zeroRow nf.reduced ⟨nf.rank, hLt⟩
      intro col
      rw [nf.reduced_apply, ite_eq_right (fun h => by
        have h2 : nf.rank < nf.rank := h.2
        omega0)]
    have hMZero : scalarDeterminant m M = 0 := by
      rw [hRedZero] at hDetRed
      have h1 := ExplicitField.eq_zero_of_mul_eq_zero_right hDetSource hDetRed.symm
      exact ExplicitField.eq_zero_of_mul_eq_zero_left hDetTarget h1
    constructor
    · intro _
      let freeIdx : Fin (m - nf.rank) := ⟨0, by omega0⟩
      let v : Vec K m := nf.kernelVector (unitVector freeIdx)
      have hvNe : v ≠ vectorOfFn (fun _ => 0) := by
        intro h0
        have hRead := nf.kernelCoordinates_kernelVector (unitVector (K := K) freeIdx)
        change nf.kernelCoordinates v = unitVector freeIdx at hRead
        rw [h0] at hRead
        have hZero : nf.kernelCoordinates (vectorOfFn fun _ => 0) = vectorOfFn (fun _ => 0) := by
          unfold NormalForm.kernelCoordinates NormalForm.sourceCoordinates
          rw [Rectangular.apply_zero]
          apply vector_ext; intro idx
          rw [drop_apply, vectorOfFn_apply, vectorOfFn_apply]
        rw [hZero] at hRead
        have hCoord := congrArg (fun u : Vec K (m - nf.rank) => u freeIdx) hRead
        rw [vectorOfFn_apply, unitVector_apply, ite_eq_left rfl] at hCoord
        exact hOne hCoord.symm
      refine ⟨v, exists_ne_zero_of_vec_ne_zero hvNe, ?_⟩
      intro i
      have hMv := congrArg (fun u : Vec K m => u i) (nf.matrix_kernelVector (unitVector freeIdx))
      rw [Rectangular.apply_at, vectorOfFn_apply] at hMv
      exact hMv
    · intro _; exact hMZero

/-! ## Step 1: `cayleyDet a₁ a₂ a₃ n = 0 ↔` existence of a polynomial-norm witness -/

/-- Helper: relate `sumFin` over `Fin m` to `finRangeSum` over `m`. -/
private theorem sumFin_eq_finRangeSum : ∀ (m : Nat) (f : Nat → K),
    sumFin (fun j : Fin m => f j.val) = finRangeSum f m
  | 0, _ => rfl
  | m + 1, f => by
      rw [sumFin_succ, finRangeSum_succ_shift]
      congr 1
      exact sumFin_eq_finRangeSum m (fun j => f (j + 1))

/-- Polynomial-norm witness for `n ≥ 3` on `f₀(t) = 1 + a₁ t + a₂ t² + a₃ t³`:
there exist polynomials `P, Q` with `Q(0) ≠ 0`, `P(0) = Q(0)`, `deg P ≤ n / 2`, `deg Q ≤ (n - 3) / 2`,
and `P(t)² - f₀(t) Q(t)² = C · t^n` for some `C ≠ 0`. -/
private def HasPolyNorm (a1 a2 a3 : K) (n : Nat) : Prop :=
  ∃ (P Q : List K) (C : K),
    C ≠ 0 ∧ polyCoeff Q 0 ≠ 0 ∧ polyCoeff P 0 = polyCoeff Q 0 ∧
    (∀ k, n / 2 < k → polyCoeff P k = 0) ∧
    (∀ k, (n - 3) / 2 < k → polyCoeff Q k = 0) ∧
    PolyEq (polySub (polyMul P P) (polyMul [1, a1, a2, a3] (polyMul Q Q)))
      (polyScale C (polyXpow n))

/-- Take the first `m` coefficients of a list as a new list (padding with `0` if shorter). -/
private def polyTrunc (p : List K) : Nat → List K
  | 0 => []
  | m + 1 => polyCoeff p 0 :: polyTrunc (polyDrop 1 p) m

/-- Coefficient of `polyTrunc p m`. -/
private theorem polyCoeff_trunc : ∀ (m : Nat) (p : List K) (k : Nat),
    polyCoeff (polyTrunc p m) k = if k < m then polyCoeff p k else 0
  | 0, _, k => by dsimp only [polyTrunc, polyCoeff]; rw [ite_eq_right (by omega0)]
  | m + 1, p, 0 => by dsimp only [polyTrunc, polyCoeff]; rw [ite_eq_left (by omega0)]
  | m + 1, p, k + 1 => by
      dsimp only [polyTrunc, polyCoeff]
      rw [polyCoeff_trunc m (polyDrop 1 p) k, polyCoeff_drop]
      by_cases h : k < m
      · rw [ite_eq_left h, ite_eq_left (by omega0)]
      · rw [ite_eq_right h, ite_eq_right (by omega0)]

/-- Convert a vector `v : Vec K m` in reverse order into a polynomial of length `m`:
`polyCoeff (polyOfVecRev v) l = v ⟨m - 1 - l, _⟩` for `l < m`. -/
private def polyOfVecRev {m : Nat} (v : Vec K m) : Nat → List K
  | 0 => []
  | k + 1 =>
      let prev := polyOfVecRev v k
      if h : k < m then prev ++ [v ⟨m - 1 - k, by omega0⟩] else prev

omit [ExplicitField K] in
/-- Length of `polyOfVecRev v k` for `k ≤ m`. -/
private theorem polyOfVecRev_length {m : Nat} (v : Vec K m) :
    ∀ k : Nat, k ≤ m → (polyOfVecRev v k).length = k
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [polyOfVecRev]
      rw [dite_eq_left (by omega0), List.length_append, polyOfVecRev_length v k (by omega0)]; rfl

/-- Coefficient of `polyOfVecRev v m`. -/
private theorem polyCoeff_polyOfVecRev {m : Nat} (v : Vec K m) :
    ∀ (k l : Nat) (hk : k ≤ m),
      polyCoeff (polyOfVecRev v k) l = if h : l < k then v ⟨m - 1 - l, by omega0⟩ else 0
  | 0, l, _ => by dsimp only [polyOfVecRev, polyCoeff]; rw [dite_eq_right (by omega0)]
  | k + 1, l, hk => by
      dsimp only [polyOfVecRev]
      rw [dite_eq_left (by omega0), polyCoeff_append, polyOfVecRev_length v k (by omega0)]
      by_cases hlt : l < k
      · rw [ite_eq_left hlt, dite_eq_left (by omega0), polyCoeff_polyOfVecRev v k l (by omega0),
          dite_eq_left hlt]
      · rw [ite_eq_right hlt]
        by_cases hEq : l = k
        · subst hEq
          rw [dite_eq_left (by omega0), show l - l = 0 by omega0]; rfl
        · rw [dite_eq_right (by omega0)]
          cases hSub : l - k with
          | zero => exact False.elim (by omega0)
          | succ r => rfl

/-- Exact equivalence `cayleyDet a₁ a₂ a₃ n = 0 ↔ HasPolyNorm a₁ a₂ a₃ n` for `a₃ ≠ 0`, `2 ≠ 0`, `n ≥ 3`. -/
private theorem cayleyDet_eq_zero_iff_hasPolyNorm [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {a1 a2 a3 : K} (ha3 : a3 ≠ 0) {n : Nat} (hn : 3 ≤ n) :
    cayleyDet a1 a2 a3 n = 0 ↔ HasPolyNorm a1 a2 a3 n := by
  have hOne : (1 : K) ≠ 0 := fun h => hTwo (by calc (2 : K) = 1 + 1 := by ring1
    _ = 0 + 0 := by rw [h]
    _ = 0 := by ring1)
  set m := cayleyDim n
  set off := cayleyOffset n
  set s := henselSqrtPoly a1 a2 a3 n
  have hOffM : off + (m - 1) = n / 2 + 1 := by
    dsimp only [off, m, cayleyOffset, cayleyDim]; omega0
  have hOffEnd : off + (m - 1) + (m - 1) = n - 1 := by
    dsimp only [off, m, cayleyOffset, cayleyDim]; omega0
  have hModS : PolyModZero n (polySub (polyMul s s) [1, a1, a2, a3]) :=
    henselSqrtPoly_sq_mod hTwo a1 a2 a3 n
  have hs0 : polyCoeff s 0 = 1 := by
    rw [polyCoeff_henselSqrtPoly a1 a2 a3 n 0 (by omega0)]; rfl
  -- Also note F₀ = [1, a1, a2, a3] has top coeff a3 ≠ 0 at degree 3!
  have hF0Top : polyCoeff [1, a1, a2, a3] 3 = a3 ∧ ∀ k, 3 < k → polyCoeff [1, a1, a2, a3] k = 0 := by
    refine ⟨rfl, ?_⟩
    intro k hk
    cases k with
    | zero => exact False.elim (by omega0)
    | succ k =>
      cases k with
      | zero => exact False.elim (by omega0)
      | succ k =>
        cases k with
        | zero => exact False.elim (by omega0)
        | succ k =>
          cases k with
          | zero => exact False.elim (by omega0)
          | succ k => rfl
  -- Helper: P² - f₀ Q² cannot vanish identically when Q ≠ 0 (degree parity 2 dP ≠ 3 + 2 dQ)!
  have hNormNeZero : ∀ (P Q : List K), (∃ k, polyCoeff Q k ≠ 0) →
      ∃ dN, polyCoeff (polySub (polyMul P P) (polyMul [1, a1, a2, a3] (polyMul Q Q))) dN ≠ 0 := by
    intro P Q ⟨k0, hk0⟩
    cases hQ : polyTopIdx Q with
    | none => exact False.elim (hk0 (polyTopIdx_none hQ k0))
    | some dQ =>
        rcases polyTopIdx_some hQ with ⟨hQNe, hQTop⟩
        have hQ2 := polyCoeff_mul_top hQTop hQTop
        have hFQ2 := polyCoeff_mul_top hF0Top.2 hQ2.2
        have hFQ2Ne : polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) (3 + (dQ + dQ)) ≠ 0 := by
          rw [hFQ2.1, hF0Top.1, hQ2.1]
          exact ExplicitField.mul_ne_zero ha3 (ExplicitField.mul_ne_zero hQNe hQNe)
        cases hP : polyTopIdx P with
        | none =>
            refine ⟨3 + (dQ + dQ), ?_⟩
            rw [polyCoeff_sub]
            have hP0 : polyCoeff (polyMul P P) (3 + (dQ + dQ)) = 0 := by
              rw [polyCoeff_mul]
              calc _ = finRangeSum (fun _ => (0 : K)) _ :=
                    finRangeSum_congr _ (fun j _ => by rw [polyTopIdx_none hP j]; ring1)
                _ = 0 := finRangeSum_zero_fn _
            rw [hP0]; intro h0; apply hFQ2Ne
            calc _ = -(0 - polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) (3 + (dQ + dQ))) := by ring1
              _ = -0 := by rw [h0]
              _ = 0 := by ring1
        | some dP =>
            rcases polyTopIdx_some hP with ⟨hPNe, hPTop⟩
            have hP2 := polyCoeff_mul_top hPTop hPTop
            have hP2Ne : polyCoeff (polyMul P P) (dP + dP) ≠ 0 := by
              rw [hP2.1]; exact ExplicitField.mul_ne_zero hPNe hPNe
            by_cases hGt : 3 + (dQ + dQ) < dP + dP
            · refine ⟨dP + dP, ?_⟩
              rw [polyCoeff_sub, hFQ2.2 (dP + dP) hGt]
              intro h0; apply hP2Ne
              calc _ = polyCoeff (polyMul P P) (dP + dP) - 0 := by ring1
                _ = 0 := h0
            · have hLt : dP + dP < 3 + (dQ + dQ) := by omega0
              refine ⟨3 + (dQ + dQ), ?_⟩
              rw [polyCoeff_sub, hP2.2 (3 + (dQ + dQ)) hLt]
              intro h0; apply hFQ2Ne
              calc _ = -(0 - polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) (3 + (dQ + dQ))) := by ring1
                _ = -0 := by rw [h0]
                _ = 0 := by ring1
  refine Iff.trans (scalarDeterminant_eq_zero_iff_kernel hOne (cayleyHankelMatrix a1 a2 a3 n)) ?_
  constructor
  · -- (→) Nonzero kernel vector v of H_n yields (P, Q, C) witness!
    rintro ⟨v, ⟨j0, hj0⟩, hKer⟩
    set Q := polyOfVecRev v m
    set P := polyTrunc (polyMul s Q) (n / 2 + 1)
    have hQTop : ∀ k, (n - 3) / 2 < k → polyCoeff Q k = 0 := fun k hk => by
      dsimp only [Q]; rw [polyCoeff_polyOfVecRev v m k (Nat.le_refl m), dite_eq_right]
      dsimp only [m, cayleyDim]; omega0
    have hPTop : ∀ k, n / 2 < k → polyCoeff P k = 0 := fun k hk => by
      dsimp only [P]; rw [polyCoeff_trunc, ite_eq_right (by omega0)]
    have hQNZ : ∃ k, polyCoeff Q k ≠ 0 := by
      refine ⟨m - 1 - j0.val, ?_⟩
      dsimp only [Q]; rw [polyCoeff_polyOfVecRev v m (m - 1 - j0.val) (Nat.le_refl m),
        dite_eq_left (by omega0)]
      have hIdx : (⟨m - 1 - (m - 1 - j0.val), by omega0⟩ : Fin m) = j0 :=
        Fin.ext (show m - 1 - (m - 1 - j0.val) = j0.val by omega0)
      rw [hIdx]; exact hj0
    -- Key: P - s * Q vanishes mod t^n!
    have hDiffMod : PolyModZero n (polySub P (polyMul s Q)) := by
      intro k hk
      rw [polyCoeff_sub]
      dsimp only [P]; rw [polyCoeff_trunc]
      by_cases hlt : k < n / 2 + 1
      · rw [ite_eq_left hlt]; ring1
      · rw [ite_eq_right hlt]
        -- Here n/2 + 1 ≤ k < n, so let i := k - (n/2 + 1) < m!
        have hiLt : k - (n / 2 + 1) < m := by dsimp only [m, cayleyDim]; omega0
        have hRow := hKer ⟨k - (n / 2 + 1), hiLt⟩
        have hSQ : polyCoeff (polyMul s Q) k =
            sumFin (fun j : Fin m => cayleyHankelMatrix a1 a2 a3 n ⟨k - (n / 2 + 1), hiLt⟩ j * v j) := by
          rw [polyCoeff_mul]
          -- Reverse sum: terms with l ≥ m vanish since polyCoeff Q l = 0!
          have hTruncSum : finRangeSum (fun j => polyCoeff s j * polyCoeff Q (k - j)) (k + 1) =
              finRangeSum (fun l => if h : l < m then polyCoeff s (k - (m - 1 - l)) * v ⟨l, h⟩ else 0) m := by
            have hRevK : finRangeSum (fun j => polyCoeff s j * polyCoeff Q (k - j)) (k + 1) =
                finRangeSum (fun l => polyCoeff s (k - l) * polyCoeff Q l) (k + 1) := by
              have := polyMul_comm s Q k
              rw [polyCoeff_mul, polyCoeff_mul] at this
              rw [this]
              exact finRangeSum_congr _ (fun l _ => by ring1)
            rw [hRevK]
            have hmLe : m ≤ k + 1 := by dsimp only [m, cayleyDim]; omega0
            have hDropTail : ∀ (a b : Nat) (f : Nat → K), a ≤ b → (∀ i, a ≤ i → i < b → f i = 0) →
                finRangeSum f b = finRangeSum f a := by
              intro a b f hab hZ
              induction b with
              | zero =>
                  have h0 : a = 0 := by omega0
                  rw [h0]
              | succ b ih =>
                  by_cases hEq : a = b + 1
                  · subst hEq; rfl
                  · dsimp only [finRangeSum]
                    rw [hZ b (by omega0) (by omega0), add_zero, ih (by omega0) (fun i h1 h2 => hZ i h1 (by omega0))]
            rw [hDropTail m (k + 1) _ hmLe (fun l hl _ => by
              dsimp only [Q]; rw [polyCoeff_polyOfVecRev v m l (Nat.le_refl m), dite_eq_right (by omega0)]; ring1)]
            have hRevM : ∀ (r : Nat) (g : Nat → K),
                finRangeSum g r = finRangeSum (fun i => g (r - 1 - i)) r := by
              intro r g
              cases r with
              | zero => rfl
              | succ r =>
                  have hInd : ∀ t : Nat, ∀ f : Nat → K,
                      finRangeSum f (t + 1) = finRangeSum (fun j => f (t - j)) (t + 1) := by
                    intro t
                    induction t with
                    | zero => intro f; dsimp only [finRangeSum]
                    | succ t iht =>
                        intro f
                        rw [finRangeSum_succ_shift (fun j => f (t + 1 - j)) (t + 1)]
                        change finRangeSum f (t + 1) + f (t + 1) =
                          f (t + 1 - 0) + finRangeSum (fun j => f (t + 1 - (j + 1))) (t + 1)
                        rw [show t + 1 - 0 = t + 1 by omega0]
                        have hSh : finRangeSum (fun j => f (t + 1 - (j + 1))) (t + 1) =
                            finRangeSum (fun j => f (t - j)) (t + 1) :=
                          finRangeSum_congr _ (fun j _ => by rw [show t + 1 - (j + 1) = t - j by omega0])
                        rw [hSh, ← iht f]; ring1
                  exact hInd r g
            rw [hRevM m]
            apply finRangeSum_congr
            intro l hl
            rw [dite_eq_left hl]
            dsimp only [Q]
            rw [polyCoeff_polyOfVecRev v m (m - 1 - l) (Nat.le_refl m), dite_eq_left (by omega0)]
            have hIdx : (⟨m - 1 - (m - 1 - l), by omega0⟩ : Fin m) = ⟨l, hl⟩ :=
              Fin.ext (show m - 1 - (m - 1 - l) = l by omega0)
            rw [hIdx]
          rw [hTruncSum]
          have hSumF : sumFin (fun j : Fin m => cayleyHankelMatrix a1 a2 a3 n ⟨k - (n / 2 + 1), hiLt⟩ j * v j) =
              finRangeSum (fun l => if h : l < m then
                cayleyHankelMatrix a1 a2 a3 n ⟨k - (n / 2 + 1), hiLt⟩ ⟨l, h⟩ * v ⟨l, h⟩ else 0) m := by
            rw [← sumFin_eq_finRangeSum]
            apply sumFin_congr; intro j; rw [dite_eq_left j.isLt]
          rw [hSumF]
          apply finRangeSum_congr
          intro l hl
          rw [dite_eq_left hl, dite_eq_left hl]
          unfold cayleyHankelMatrix; rw [matrixOfFn_apply]
          have hArg : k - (m - 1 - l) = off + (k - (n / 2 + 1)) + l := by
            dsimp only [off, m, cayleyOffset, cayleyDim]; omega0
          rw [hArg]
        rw [hSQ, hRow]; ring1
    -- Multiply (P - s Q) by (P + s Q) and use s² ≡ f₀ (mod t^n) to get P² - f₀ Q² ≡ 0 (mod t^n)!
    have hNormMod : PolyModZero n (polySub (polyMul P P) (polyMul [1, a1, a2, a3] (polyMul Q Q))) := by
      have hId : PolyEq (polySub (polyMul P P) (polyMul [1, a1, a2, a3] (polyMul Q Q)))
          (polyAdd (polyMul (polySub P (polyMul s Q)) (polyAdd P (polyMul s Q)))
            (polyMul (polySub (polyMul s s) [1, a1, a2, a3]) (polyMul Q Q))) := by
        intro k
        -- Expand both sides via polyCoeff_add/sub/mul!
        -- Better: prove via polyMul_assoc + polyMul_comm + polyMul_add_right!
        have hDiffSq : PolyEq (polyMul (polySub P (polyMul s Q)) (polyAdd P (polyMul s Q)))
            (polySub (polyMul P P) (polyMul (polyMul s Q) (polyMul s Q))) := by
          intro r
          unfold polySub
          rw [polyMul_add_right P (polyNeg (polyMul s Q)) (polyAdd P (polyMul s Q)) r,
            polyCoeff_add, polyCoeff_add, polyCoeff_neg]
          have hL : polyCoeff (polyMul P (polyAdd P (polyMul s Q))) r =
              polyCoeff (polyMul P P) r + polyCoeff (polyMul P (polyMul s Q)) r := by
            rw [polyMul_comm, polyMul_add_right, polyCoeff_add, polyMul_comm P P, polyMul_comm (polyMul s Q) P]
          have hR : polyCoeff (polyMul (polyNeg (polyMul s Q)) (polyAdd P (polyMul s Q))) r =
              -(polyCoeff (polyMul P (polyMul s Q)) r + polyCoeff (polyMul (polyMul s Q) (polyMul s Q)) r) := by
            have hNegMul : ∀ (u w : List K) (idx : Nat),
                polyCoeff (polyMul (polyNeg u) w) idx = -(polyCoeff (polyMul u w) idx) := by
              intro u w idx
              rw [polyCoeff_mul, polyCoeff_mul]
              calc finRangeSum (fun j => polyCoeff (polyNeg u) j * polyCoeff w (idx - j)) (idx + 1)
                  = finRangeSum (fun j => (-1 : K) * (polyCoeff u j * polyCoeff w (idx - j))) (idx + 1) :=
                      finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
                _ = (-1 : K) * finRangeSum (fun j => polyCoeff u j * polyCoeff w (idx - j)) (idx + 1) :=
                      finRangeSum_mul_left _ _ _
                _ = _ := by ring1
            rw [hNegMul, polyMul_comm, polyMul_add_right, polyCoeff_add, polyMul_comm P (polyMul s Q)]
          rw [hL, hR]; ring1
        have hSQ2 : PolyEq (polyMul (polyMul s Q) (polyMul s Q)) (polyMul (polyMul s s) (polyMul Q Q)) := by
          intro r
          rw [polyMul_assoc s Q (polyMul s Q) r]
          have hMid : PolyEq (polyMul Q (polyMul s Q)) (polyMul s (polyMul Q Q)) := fun i => by
            rw [← polyMul_assoc Q s Q i, polyMul_congr (polyMul_comm Q s) (fun _ => rfl) i, polyMul_assoc s Q Q i]
          rw [polyMul_congr (fun _ => rfl) hMid r, ← polyMul_assoc s s (polyMul Q Q) r]
        have hDist : PolyEq (polyMul (polySub (polyMul s s) [1, a1, a2, a3]) (polyMul Q Q))
            (polySub (polyMul (polyMul s s) (polyMul Q Q)) (polyMul [1, a1, a2, a3] (polyMul Q Q))) := by
          intro r
          unfold polySub
          rw [polyMul_add_right, polyCoeff_add, polyCoeff_add, polyCoeff_neg]
          have hNegMul : ∀ (u w : List K) (idx : Nat),
              polyCoeff (polyMul (polyNeg u) w) idx = -(polyCoeff (polyMul u w) idx) := by
            intro u w idx
            rw [polyCoeff_mul, polyCoeff_mul]
            calc finRangeSum (fun j => polyCoeff (polyNeg u) j * polyCoeff w (idx - j)) (idx + 1)
                = finRangeSum (fun j => (-1 : K) * (polyCoeff u j * polyCoeff w (idx - j))) (idx + 1) :=
                    finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
              _ = (-1 : K) * finRangeSum (fun j => polyCoeff u j * polyCoeff w (idx - j)) (idx + 1) :=
                    finRangeSum_mul_left _ _ _
              _ = _ := by ring1
          rw [hNegMul]
        rw [polyCoeff_add, hDiffSq k, hDist k, polyCoeff_sub, polyCoeff_sub, polyCoeff_sub, hSQ2 k]; ring1
      intro k hk
      rw [hId k, polyCoeff_add]
      have h1 : polyCoeff (polyMul (polySub P (polyMul s Q)) (polyAdd P (polyMul s Q))) k = 0 := by
        have := polyModZero_mul (m := n) (n := 0) (q := polyAdd P (polyMul s Q)) hDiffMod
          (fun _ h => False.elim (by omega0))
        exact this k (by omega0)
      have h2 : polyCoeff (polyMul (polySub (polyMul s s) [1, a1, a2, a3]) (polyMul Q Q)) k = 0 := by
        have := polyModZero_mul (m := n) (n := 0) (q := polyMul Q Q) hModS
          (fun _ h => False.elim (by omega0))
        exact this k (by omega0)
      rw [h1, h2]; ring1
    -- Degree of P² - f₀ Q² is ≤ n, so it equals C * X^n!
    set C := polyCoeff (polySub (polyMul P P) (polyMul [1, a1, a2, a3] (polyMul Q Q))) n
    have hEqCXn : PolyEq (polySub (polyMul P P) (polyMul [1, a1, a2, a3] (polyMul Q Q)))
        (polyScale C (polyXpow n)) := by
      intro k
      rw [polyCoeff_scale, polyCoeff_Xpow]
      by_cases hlt : k < n
      · rw [ite_eq_right (by omega0), hNormMod k hlt]; ring1
      · by_cases hEq : k = n
        · subst hEq; rw [ite_eq_left rfl]; ring1
        · rw [ite_eq_right hEq, mul_zero, polyCoeff_sub]
          have hP2 : polyCoeff (polyMul P P) k = 0 :=
            (polyCoeff_mul_top hPTop hPTop).2 k (by omega0)
          have hQ2 := polyCoeff_mul_top hQTop hQTop
          have hFQ2 : polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) k = 0 :=
            (polyCoeff_mul_top hF0Top.2 hQ2.2).2 k (by omega0)
          rw [hP2, hFQ2]; ring1
    have hCNe : C ≠ 0 := by
      intro hC0
      rcases hNormNeZero P Q hQNZ with ⟨dN, hdN⟩
      apply hdN
      rw [hEqCXn dN, polyCoeff_scale, hC0]; ring1
    -- Check P(0) = Q(0) and Q(0) ≠ 0!
    have hP0Q0 : polyCoeff P 0 = polyCoeff Q 0 := by
      have h0 := hDiffMod 0 (by omega0)
      rw [polyCoeff_sub, polyCoeff_mul] at h0
      dsimp only [finRangeSum] at h0
      rw [hs0] at h0
      calc polyCoeff P 0 = (polyCoeff P 0 - (0 + 1 * polyCoeff Q 0)) + polyCoeff Q 0 := by ring1
        _ = 0 + polyCoeff Q 0 := by rw [h0]
        _ = polyCoeff Q 0 := by ring1
    have hQ0Ne : polyCoeff Q 0 ≠ 0 := by
      intro hQ0
      -- If Q(0) = 0 then P(0) = 0, so P = X P', Q = X Q' satisfy P'² - f₀ Q'² ≡ 0 (mod t^{n-1})
      -- with degree ≤ n - 2, hence P'² - f₀ Q'² = 0 identically, contradicting hNormNeZero!
      have hP0 : polyCoeff P 0 = 0 := by rw [hP0Q0, hQ0]
      set P' := polyDrop 1 P
      set Q' := polyDrop 1 Q
      have hQ'NZ : ∃ k, polyCoeff Q' k ≠ 0 := by
        rcases hQNZ with ⟨k, hk⟩
        cases k with
        | zero => exact False.elim (hk hQ0)
        | succ k => exact ⟨k, by dsimp only [Q']; rw [polyCoeff_drop]; exact hk⟩
      have hDiff' : PolyModZero (n - 1) (polySub P' (polyMul s Q')) := by
        intro k hk
        have hStep := hDiffMod (k + 1) (by omega0)
        rw [polyCoeff_sub] at hStep ⊢
        have hP'Eq : polyCoeff P' k = polyCoeff P (k + 1) := polyCoeff_drop 1 P k
        have hSQ'Eq : polyCoeff (polyMul s Q') k = polyCoeff (polyMul s Q) (k + 1) := by
          rw [polyCoeff_mul, polyCoeff_mul]
          change finRangeSum (fun j => polyCoeff s j * polyCoeff Q' (k - j)) (k + 1) =
            finRangeSum (fun j => polyCoeff s j * polyCoeff Q (k + 1 - j)) (k + 1) +
              polyCoeff s (k + 1) * polyCoeff Q (k + 1 - (k + 1))
          have hLast : polyCoeff s (k + 1) * polyCoeff Q (k + 1 - (k + 1)) = 0 := by
            rw [show k + 1 - (k + 1) = 0 by omega0, hQ0]; ring1
          rw [hLast, add_zero]
          apply finRangeSum_congr; intro j hj
          dsimp only [Q']; rw [polyCoeff_drop]
          rw [show k - j + 1 = k + 1 - j by omega0]
        rw [hP'Eq, hSQ'Eq]; exact hStep
      have hModS' : PolyModZero (n - 1) (polySub (polyMul s s) [1, a1, a2, a3]) :=
        fun k hk => hModS k (by omega0)
      have hNorm'0 : PolyEq (polySub (polyMul P' P') (polyMul [1, a1, a2, a3] (polyMul Q' Q'))) [] := by
        intro k
        dsimp only [polyCoeff]
        by_cases hlt : k < n - 1
        · -- Same factorization P'² - f₀ Q'² = (P' - s Q')(P' + s Q') + (s² - f₀) Q'² ≡ 0 (mod t^{n-1})!
          have hNegMul : ∀ (u w : List K) (idx : Nat),
              polyCoeff (polyMul (polyNeg u) w) idx = -(polyCoeff (polyMul u w) idx) := by
            intro u w idx
            rw [polyCoeff_mul, polyCoeff_mul]
            calc finRangeSum (fun j => polyCoeff (polyNeg u) j * polyCoeff w (idx - j)) (idx + 1)
                = finRangeSum (fun j => (-1 : K) * (polyCoeff u j * polyCoeff w (idx - j))) (idx + 1) :=
                    finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
              _ = (-1 : K) * finRangeSum (fun j => polyCoeff u j * polyCoeff w (idx - j)) (idx + 1) :=
                    finRangeSum_mul_left _ _ _
              _ = _ := by ring1
          have h1 : polyCoeff (polyMul (polySub P' (polyMul s Q')) (polyAdd P' (polyMul s Q'))) k = 0 := by
            have := polyModZero_mul (m := n - 1) (n := 0) (q := polyAdd P' (polyMul s Q')) hDiff'
              (fun _ h => False.elim (by omega0))
            exact this k (by omega0)
          have h2 : polyCoeff (polyMul (polySub (polyMul s s) [1, a1, a2, a3]) (polyMul Q' Q')) k = 0 := by
            have := polyModZero_mul (m := n - 1) (n := 0) (q := polyMul Q' Q') hModS'
              (fun _ h => False.elim (by omega0))
            exact this k (by omega0)
          have hSQ2 : polyCoeff (polyMul (polyMul s Q') (polyMul s Q')) k =
              polyCoeff (polyMul (polyMul s s) (polyMul Q' Q')) k := by
            rw [polyMul_assoc s Q' (polyMul s Q') k]
            have hMid : PolyEq (polyMul Q' (polyMul s Q')) (polyMul s (polyMul Q' Q')) := fun i => by
              rw [← polyMul_assoc Q' s Q' i, polyMul_congr (polyMul_comm Q' s) (fun _ => rfl) i,
                polyMul_assoc s Q' Q' i]
            rw [polyMul_congr (fun _ => rfl) hMid k, ← polyMul_assoc s s (polyMul Q' Q') k]
          unfold polySub at h1 h2
          have h1' : polyCoeff (polyMul P' P') k - polyCoeff (polyMul (polyMul s Q') (polyMul s Q')) k = 0 := by
            rw [polyMul_add_right, polyCoeff_add, hNegMul, polyMul_comm P', polyMul_add_right,
              polyCoeff_add, polyMul_comm P' P', polyMul_comm (polyMul s Q') P',
              polyMul_comm (polyMul s Q') (polyAdd P' (polyMul s Q')), polyMul_add_right,
              polyCoeff_add, polyMul_comm P' (polyMul s Q')] at h1
            calc polyCoeff (polyMul P' P') k - polyCoeff (polyMul (polyMul s Q') (polyMul s Q')) k
                = polyCoeff (polyMul P' P') k + polyCoeff (polyMul (polyMul s Q') P') k +
                    -(polyCoeff (polyMul (polyMul s Q') P') k +
                      polyCoeff (polyMul (polyMul s Q') (polyMul s Q')) k) := by ring1
              _ = 0 := h1
          rw [polyMul_add_right, polyCoeff_add, hNegMul] at h2
          rw [polyCoeff_sub]
          calc polyCoeff (polyMul P' P') k - polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q' Q')) k
              = (polyCoeff (polyMul P' P') k - polyCoeff (polyMul (polyMul s Q') (polyMul s Q')) k) +
                (polyCoeff (polyMul (polyMul s s) (polyMul Q' Q')) k +
                  -(polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q' Q')) k)) := by rw [hSQ2]; ring1
            _ = 0 + 0 := by rw [h1', h2]
            _ = 0 := by ring1
        · rw [polyCoeff_sub]
          have hP'Top : ∀ j, n / 2 - 1 < j → polyCoeff P' j = 0 := fun j hj => by
            dsimp only [P']; rw [polyCoeff_drop]; exact hPTop (j + 1) (by omega0)
          have hQ'Top : ∀ j, (n - 3) / 2 - 1 < j → polyCoeff Q' j = 0 := fun j hj => by
            dsimp only [Q']; rw [polyCoeff_drop]; exact hQTop (j + 1) (by omega0)
          have hP'2 : polyCoeff (polyMul P' P') k = 0 :=
            (polyCoeff_mul_top hP'Top hP'Top).2 k (by omega0)
          have hQ'2 := polyCoeff_mul_top hQ'Top hQ'Top
          have hFQ'2 : polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q' Q')) k = 0 := by
            by_cases hN5 : n < 5
            · -- For n = 3, 4: (n - 3)/2 = 0, so Q' = 0 identically!
              have hQ'0 : ∀ i, polyCoeff Q' i = 0 := fun i => by
                dsimp only [Q']; rw [polyCoeff_drop]; exact hQTop (i + 1) (by omega0)
              rw [polyCoeff_mul]
              calc _ = finRangeSum (fun _ => (0 : K)) (k + 1) := by
                    apply finRangeSum_congr; intro j _
                    have hVV : polyCoeff (polyMul Q' Q') (k - j) = 0 := by
                      rw [polyCoeff_mul]
                      calc _ = finRangeSum (fun _ => (0 : K)) (k - j + 1) :=
                            finRangeSum_congr _ (fun i _ => by rw [hQ'0 i]; ring1)
                        _ = 0 := finRangeSum_zero_fn _
                    rw [hVV]; ring1
                _ = 0 := finRangeSum_zero_fn _
            · exact (polyCoeff_mul_top hF0Top.2 hQ'2.2).2 k (by omega0)
          rw [hP'2, hFQ'2]; ring1
      rcases hNormNeZero P' Q' hQ'NZ with ⟨dN, hdN⟩
      exact hdN (hNorm'0 dN)
    exact ⟨P, Q, C, hCNe, hQ0Ne, hP0Q0, hPTop, hQTop, hEqCXn⟩
  · -- (←) Witness (P, Q, C) yields a nonzero kernel vector of H_n!
    rintro ⟨P, Q, C, _, hQ0Ne, hP0Q0, hPTop, hQTop, hEqCXn⟩
    -- First show (P - s Q)(P + s Q) ≡ 0 (mod t^n), and (P + s Q)(0) = 2 Q(0) ≠ 0, so P - s Q ≡ 0 (mod t^n)!
    have hProdMod : PolyModZero n (polyMul (polyAdd P (polyMul s Q)) (polySub P (polyMul s Q))) := by
      intro k hk
      have hNegMul : ∀ (u w : List K) (idx : Nat),
          polyCoeff (polyMul (polyNeg u) w) idx = -(polyCoeff (polyMul u w) idx) := by
        intro u w idx
        rw [polyCoeff_mul, polyCoeff_mul]
        calc finRangeSum (fun j => polyCoeff (polyNeg u) j * polyCoeff w (idx - j)) (idx + 1)
            = finRangeSum (fun j => (-1 : K) * (polyCoeff u j * polyCoeff w (idx - j))) (idx + 1) :=
                finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
          _ = (-1 : K) * finRangeSum (fun j => polyCoeff u j * polyCoeff w (idx - j)) (idx + 1) :=
                finRangeSum_mul_left _ _ _
          _ = _ := by ring1
      have hSQ2 : polyCoeff (polyMul (polyMul s Q) (polyMul s Q)) k =
          polyCoeff (polyMul (polyMul s s) (polyMul Q Q)) k := by
        rw [polyMul_assoc s Q (polyMul s Q) k]
        have hMid : PolyEq (polyMul Q (polyMul s Q)) (polyMul s (polyMul Q Q)) := fun i => by
          rw [← polyMul_assoc Q s Q i, polyMul_congr (polyMul_comm Q s) (fun _ => rfl) i,
            polyMul_assoc s Q Q i]
        rw [polyMul_congr (fun _ => rfl) hMid k, ← polyMul_assoc s s (polyMul Q Q) k]
      have hN0 : polyCoeff (polySub (polyMul P P) (polyMul [1, a1, a2, a3] (polyMul Q Q))) k = 0 := by
        rw [hEqCXn k, polyCoeff_scale, polyCoeff_Xpow, ite_eq_right (by omega0)]; ring1
      have hS0 : polyCoeff (polyMul (polySub (polyMul s s) [1, a1, a2, a3]) (polyMul Q Q)) k = 0 := by
        have := polyModZero_mul (m := n) (n := 0) (q := polyMul Q Q) hModS (fun _ h => False.elim (by omega0))
        exact this k (by omega0)
      unfold polySub at hN0 hS0 ⊢
      rw [polyMul_add_right, polyCoeff_add, hNegMul] at hS0
      rw [polyCoeff_add, polyCoeff_neg] at hN0
      rw [polyMul_comm, polyMul_add_right, polyCoeff_add, hNegMul,
        polyMul_comm P, polyMul_add_right, polyCoeff_add, polyMul_comm P P, polyMul_comm (polyMul s Q) P,
        polyMul_comm (polyMul s Q) (polyAdd P (polyMul s Q)), polyMul_add_right,
        polyCoeff_add, polyMul_comm P (polyMul s Q)]
      have hExpand : polyCoeff (polyMul P P) k + polyCoeff (polyMul (polyMul s Q) P) k +
            -(polyCoeff (polyMul (polyMul s Q) P) k + polyCoeff (polyMul (polyMul s Q) (polyMul s Q)) k) =
          (polyCoeff (polyMul P P) k + -(polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) k)) -
            (polyCoeff (polyMul (polyMul s s) (polyMul Q Q)) k +
              -(polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) k)) := by rw [hSQ2]; ring1
      rw [hExpand, hN0, hS0]; ring1
    have hUnit : polyCoeff (polyAdd P (polyMul s Q)) 0 ≠ 0 := by
      rw [polyCoeff_add, polyCoeff_mul]
      dsimp only [finRangeSum]
      rw [hs0, hP0Q0]
      have : polyCoeff Q 0 + (0 + 1 * polyCoeff Q 0) = 2 * polyCoeff Q 0 := by ring1
      rw [this]; exact ExplicitField.mul_ne_zero hTwo hQ0Ne
    have hDiffMod : PolyModZero n (polySub P (polyMul s Q)) :=
      polyModZero_of_mul_unit hUnit hProdMod
    -- Define kernel vector v j := polyCoeff Q (m - 1 - j)!
    let v : Vec K m := vectorOfFn fun j : Fin m => polyCoeff Q (m - 1 - j.val)
    refine ⟨v, ⟨⟨m - 1, by dsimp only [m, cayleyDim]; omega0⟩, ?_⟩, ?_⟩
    · dsimp only [v]; rw [vectorOfFn_apply, show m - 1 - (m - 1) = 0 by omega0]; exact hQ0Ne
    · intro i
      set k := n / 2 + 1 + i.val
      have hkLt : k < n := by dsimp only [k, m, cayleyDim] at i ⊢; omega0
      have h0 := hDiffMod k hkLt
      rw [polyCoeff_sub, hPTop k (by dsimp only [k]; omega0)] at h0
      have hSQ0 : polyCoeff (polyMul s Q) k = 0 := by
        calc _ = -(0 - polyCoeff (polyMul s Q) k) := by ring1
          _ = -0 := by rw [h0]
          _ = 0 := by ring1
      -- Show sumFin (H_n i j * v j) = polyCoeff (polyMul s Q) k!
      rw [← hSQ0, polyCoeff_mul]
      have hRevK : finRangeSum (fun j => polyCoeff s j * polyCoeff Q (k - j)) (k + 1) =
          finRangeSum (fun l => polyCoeff s (k - l) * polyCoeff Q l) (k + 1) := by
        have := polyMul_comm s Q k
        rw [polyCoeff_mul, polyCoeff_mul] at this
        rw [this]; exact finRangeSum_congr _ (fun l _ => by ring1)
      rw [hRevK]
      have hmLe : m ≤ k + 1 := by dsimp only [k, m, cayleyDim]; omega0
      have hDropTail : ∀ (a b : Nat) (f : Nat → K), a ≤ b → (∀ r, a ≤ r → r < b → f r = 0) →
          finRangeSum f b = finRangeSum f a := by
        intro a b f hab hZ
        induction b with
        | zero =>
            have h0 : a = 0 := by omega0
            rw [h0]
        | succ b ih =>
            by_cases hEq : a = b + 1
            · subst hEq; rfl
            · dsimp only [finRangeSum]
              rw [hZ b (by omega0) (by omega0), add_zero, ih (by omega0) (fun r h1 h2 => hZ r h1 (by omega0))]
      rw [hDropTail m (k + 1) _ hmLe (fun l hl _ => by
        rw [hQTop l (by dsimp only [m, cayleyDim] at hl; omega0)]; ring1)]
      have hRevM : ∀ (r : Nat) (g : Nat → K),
          finRangeSum g r = finRangeSum (fun idx => g (r - 1 - idx)) r := by
        intro r g
        cases r with
        | zero => rfl
        | succ r =>
            have hInd : ∀ t : Nat, ∀ f : Nat → K,
                finRangeSum f (t + 1) = finRangeSum (fun j => f (t - j)) (t + 1) := by
              intro t
              induction t with
              | zero => intro f; dsimp only [finRangeSum]
              | succ t iht =>
                  intro f
                  rw [finRangeSum_succ_shift (fun j => f (t + 1 - j)) (t + 1)]
                  change finRangeSum f (t + 1) + f (t + 1) =
                    f (t + 1 - 0) + finRangeSum (fun j => f (t + 1 - (j + 1))) (t + 1)
                  rw [show t + 1 - 0 = t + 1 by omega0]
                  have hSh : finRangeSum (fun j => f (t + 1 - (j + 1))) (t + 1) =
                      finRangeSum (fun j => f (t - j)) (t + 1) :=
                    finRangeSum_congr _ (fun j _ => by rw [show t + 1 - (j + 1) = t - j by omega0])
                  rw [hSh, ← iht f]; ring1
            exact hInd r g
      rw [hRevM m]
      have hSumF : sumFin (fun j : Fin m => cayleyHankelMatrix a1 a2 a3 n i j * v j) =
          finRangeSum (fun l => if h : l < m then
            cayleyHankelMatrix a1 a2 a3 n i ⟨l, h⟩ * v ⟨l, h⟩ else 0) m := by
        rw [← sumFin_eq_finRangeSum]
        apply sumFin_congr; intro j; rw [dite_eq_left j.isLt]
      rw [hSumF]
      apply finRangeSum_congr
      intro l hl
      rw [dite_eq_left hl]
      unfold cayleyHankelMatrix; rw [matrixOfFn_apply]
      dsimp only [v]; rw [vectorOfFn_apply]
      have hArg : k - (m - 1 - l) = off + i.val + l := by
        dsimp only [k, off, m, cayleyOffset, cayleyDim]; omega0
      rw [hArg]

/-! ## Step 2: Coordinate-ring `(U, V)` construction and unconditional Cayley equivalence -/

/-- Multiply two elements `(U₁, V₁)` and `(U₂, V₂)` in `K[X, Y] / (Y² - F(X))`
(representing `U + Y V`). -/
private def qrMul (F : List K) (a b : List K × List K) : List K × List K :=
  (polyAdd (polyMul a.1 b.1) (polyMul F (polyMul a.2 b.2)),
   polyAdd (polyMul a.1 b.2) (polyMul a.2 b.1))

/-- Norm `N(U, V) = U² - F · V²` in `K[X]`. -/
private def qrNorm (F : List K) (a : List K × List K) : List K :=
  polySub (polyMul a.1 a.1) (polyMul F (polyMul a.2 a.2))

/-- Evaluate `(U, V)` at `Y = s(X)` (`U + s V`) in `K[X]`. -/
private def qrEvalY (s : List K) (a : List K × List K) : List K :=
  polyAdd a.1 (polyMul s a.2)

/-- Norm is multiplicative up to `PolyEq`: `N(a · b) = N(a) · N(b)`. -/
private theorem qrNorm_mul (F : List K) (a b : List K × List K) :
    PolyEq (qrNorm F (qrMul F a b)) (polyMul (qrNorm F a) (qrNorm F b)) := by
  -- Use polyEval? No, coefficientwise ring identity using polyMul_comm/assoc/add_right!
  -- Actually, expand via 4 auxiliary products:
  intro k
  -- Helper: polyMul (polyAdd p q) r, polyMul p (polyAdd q r), polyMul (polyNeg p) q:
  have hL : ∀ p q r : List K, PolyEq (polyMul (polyAdd p q) r) (polyAdd (polyMul p r) (polyMul q r)) :=
    polyMul_add_right
  have hR : ∀ p q r : List K,
      PolyEq (polyMul p (polyAdd q r)) (polyAdd (polyMul p q) (polyMul p r)) := fun p q r i => by
    rw [polyMul_comm, polyMul_add_right, polyCoeff_add, polyCoeff_add, polyMul_comm q p, polyMul_comm r p]
  have hNegL : ∀ (p q : List K) (i : Nat),
      polyCoeff (polyMul (polyNeg p) q) i = -(polyCoeff (polyMul p q) i) := fun p q i => by
    rw [polyCoeff_mul, polyCoeff_mul]
    calc finRangeSum (fun j => polyCoeff (polyNeg p) j * polyCoeff q (i - j)) (i + 1)
        = finRangeSum (fun j => (-1 : K) * (polyCoeff p j * polyCoeff q (i - j))) (i + 1) :=
            finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
      _ = (-1 : K) * finRangeSum (fun j => polyCoeff p j * polyCoeff q (i - j)) (i + 1) :=
            finRangeSum_mul_left _ _ _
      _ = _ := by ring1
  have hNegR : ∀ (p q : List K) (i : Nat),
      polyCoeff (polyMul p (polyNeg q)) i = -(polyCoeff (polyMul p q) i) := fun p q i => by
    rw [polyMul_comm, hNegL, polyMul_comm]
  -- Normalize the 6 monomials of degree (2, 2):
  have h11 : polyCoeff (polyMul (polyMul a.1 b.1) (polyMul a.1 b.1)) k =
      polyCoeff (polyMul (polyMul a.1 a.1) (polyMul b.1 b.1)) k := by
    rw [polyMul_assoc a.1 b.1 _ k]
    have hM : PolyEq (polyMul b.1 (polyMul a.1 b.1)) (polyMul a.1 (polyMul b.1 b.1)) := fun i => by
      rw [← polyMul_assoc b.1 a.1 b.1 i, polyMul_congr (polyMul_comm b.1 a.1) (fun _ => rfl) i,
        polyMul_assoc a.1 b.1 b.1 i]
    rw [polyMul_congr (fun _ => rfl) hM k, ← polyMul_assoc a.1 a.1 (polyMul b.1 b.1) k]
  have h22 : polyCoeff (polyMul (polyMul F (polyMul a.2 b.2)) (polyMul F (polyMul a.2 b.2))) k =
      polyCoeff (polyMul (polyMul F (polyMul a.2 a.2)) (polyMul F (polyMul b.2 b.2))) k := by
    -- Both equal F² * a.2² * b.2²
    have hB : PolyEq (polyMul (polyMul a.2 b.2) (polyMul a.2 b.2))
        (polyMul (polyMul a.2 a.2) (polyMul b.2 b.2)) := fun i => by
      rw [polyMul_assoc a.2 b.2 _ i]
      have hM : PolyEq (polyMul b.2 (polyMul a.2 b.2)) (polyMul a.2 (polyMul b.2 b.2)) := fun j => by
        rw [← polyMul_assoc b.2 a.2 b.2 j, polyMul_congr (polyMul_comm b.2 a.2) (fun _ => rfl) j,
          polyMul_assoc a.2 b.2 b.2 j]
      rw [polyMul_congr (fun _ => rfl) hM i, ← polyMul_assoc a.2 a.2 (polyMul b.2 b.2) i]
    have hPull : ∀ (u v : List K) (i : Nat),
        polyCoeff (polyMul (polyMul F u) (polyMul F v)) i =
          polyCoeff (polyMul (polyMul F F) (polyMul u v)) i := fun u v i => by
      rw [polyMul_assoc F u _ i]
      have hM : PolyEq (polyMul u (polyMul F v)) (polyMul F (polyMul u v)) := fun j => by
        rw [← polyMul_assoc u F v j, polyMul_congr (polyMul_comm u F) (fun _ => rfl) j,
          polyMul_assoc F u v j]
      rw [polyMul_congr (fun _ => rfl) hM i, ← polyMul_assoc F F (polyMul u v) i]
    rw [hPull, hPull, polyMul_congr (fun _ => rfl) hB k]
  have hCross1 : polyCoeff (polyMul (polyMul a.1 b.1) (polyMul F (polyMul a.2 b.2))) k =
      polyCoeff (polyMul F (polyMul (polyMul a.1 b.2) (polyMul a.2 b.1))) k := by
    have h4' : PolyEq (polyMul (polyMul a.1 b.1) (polyMul a.2 b.2))
        (polyMul (polyMul a.1 b.2) (polyMul a.2 b.1)) := by
      have hMid : ∀ x y z : List K, PolyEq (polyMul x (polyMul y z)) (polyMul y (polyMul x z)) := fun x y z i => by
        rw [← polyMul_assoc x y z i, polyMul_congr (polyMul_comm x y) (fun _ => rfl) i, polyMul_assoc y x z i]
      intro i
      rw [polyMul_assoc a.1 b.1 _ i, polyMul_assoc a.1 b.2 _ i]
      apply polyMul_congr (fun _ => rfl) _ i
      intro j
      rw [hMid b.1 a.2 b.2 j, hMid b.2 a.2 b.1 j,
        polyMul_congr (fun _ => rfl) (polyMul_comm b.1 b.2) j]
    have hMid : ∀ x y z : List K, PolyEq (polyMul x (polyMul y z)) (polyMul y (polyMul x z)) := fun x y z i => by
      rw [← polyMul_assoc x y z i, polyMul_congr (polyMul_comm x y) (fun _ => rfl) i, polyMul_assoc y x z i]
    rw [hMid (polyMul a.1 b.1) F (polyMul a.2 b.2) k, polyMul_congr (fun _ => rfl) h4' k]
  have hF12 : polyCoeff (polyMul F (polyMul (polyMul a.1 a.1) (polyMul b.2 b.2))) k =
      polyCoeff (polyMul (polyMul a.1 a.1) (polyMul F (polyMul b.2 b.2))) k := by
    rw [← polyMul_assoc F _ _, polyMul_congr (polyMul_comm F _) (fun _ => rfl) k, polyMul_assoc _ F _ k]
  have hF21 : polyCoeff (polyMul F (polyMul (polyMul a.2 a.2) (polyMul b.1 b.1))) k =
      polyCoeff (polyMul (polyMul F (polyMul a.2 a.2)) (polyMul b.1 b.1)) k := by
    rw [← polyMul_assoc F _ _ k]
  have h12All : PolyEq (polyMul (polyMul a.1 b.2) (polyMul a.1 b.2))
      (polyMul (polyMul a.1 a.1) (polyMul b.2 b.2)) := fun i => by
    rw [polyMul_assoc a.1 b.2 _ i]
    have hM : PolyEq (polyMul b.2 (polyMul a.1 b.2)) (polyMul a.1 (polyMul b.2 b.2)) := fun j => by
      rw [← polyMul_assoc b.2 a.1 b.2 j, polyMul_congr (polyMul_comm b.2 a.1) (fun _ => rfl) j,
        polyMul_assoc a.1 b.2 b.2 j]
    rw [polyMul_congr (fun _ => rfl) hM i, ← polyMul_assoc a.1 a.1 (polyMul b.2 b.2) i]
  have h21All : PolyEq (polyMul (polyMul a.2 b.1) (polyMul a.2 b.1))
      (polyMul (polyMul a.2 a.2) (polyMul b.1 b.1)) := fun i => by
    rw [polyMul_assoc a.2 b.1 _ i]
    have hM : PolyEq (polyMul b.1 (polyMul a.2 b.1)) (polyMul a.2 (polyMul b.1 b.1)) := fun j => by
      rw [← polyMul_assoc b.1 a.2 b.1 j, polyMul_congr (polyMul_comm b.1 a.2) (fun _ => rfl) j,
        polyMul_assoc a.2 b.1 b.1 j]
    rw [polyMul_congr (fun _ => rfl) hM i, ← polyMul_assoc a.2 a.2 (polyMul b.1 b.1) i]
  unfold qrNorm qrMul
  rw [polyCoeff_sub, hL, polyCoeff_add, hR, hR, polyCoeff_add, polyCoeff_add]
  have hSq2 : PolyEq (polyMul (polyAdd (polyMul a.1 b.2) (polyMul a.2 b.1))
        (polyAdd (polyMul a.1 b.2) (polyMul a.2 b.1)))
      (polyAdd (polyAdd (polyMul (polyMul a.1 b.2) (polyMul a.1 b.2))
          (polyMul (polyMul a.1 b.2) (polyMul a.2 b.1)))
        (polyAdd (polyMul (polyMul a.2 b.1) (polyMul a.1 b.2))
          (polyMul (polyMul a.2 b.1) (polyMul a.2 b.1)))) := fun i => by
    rw [hL, polyCoeff_add, hR, hR, polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add]
  rw [polyMul_congr (fun _ => rfl) hSq2 k, hR, polyCoeff_add, hR, hR, polyCoeff_add, polyCoeff_add]
  unfold polySub
  rw [hL, polyCoeff_add, hR, hR, polyCoeff_add, polyCoeff_add,
    hNegL, hNegR, hNegL, hNegR,
    polyMul_comm (polyMul F (polyMul a.2 b.2)) (polyMul a.1 b.1),
    polyMul_congr (fun _ => rfl) (polyMul_comm (polyMul a.2 b.1) (polyMul a.1 b.2)) k,
    h11, h22, hCross1,
    polyMul_congr (fun _ => rfl) h12All k,
    polyMul_congr (fun _ => rfl) h21All k,
    hF12, hF21]
  ring1

/-- `qrEvalY s` is multiplicative modulo `t^n` when `s² ≡ F (mod t^n)`. -/
private theorem qrEvalY_mul_mod {n : Nat} {F s : List K}
    (hS : PolyModZero n (polySub (polyMul s s) F)) (a b : List K × List K) :
    PolyModZero n (polySub (qrEvalY s (qrMul F a b)) (polyMul (qrEvalY s a) (qrEvalY s b))) := by
  have hL : ∀ p q r : List K, PolyEq (polyMul (polyAdd p q) r) (polyAdd (polyMul p r) (polyMul q r)) :=
    polyMul_add_right
  have hR : ∀ p q r : List K,
      PolyEq (polyMul p (polyAdd q r)) (polyAdd (polyMul p q) (polyMul p r)) := fun p q r i => by
    rw [polyMul_comm, polyMul_add_right, polyCoeff_add, polyCoeff_add, polyMul_comm q p, polyMul_comm r p]
  intro k hk
  have hS0 : polyCoeff (polyMul (polySub (polyMul s s) F) (polyMul a.2 b.2)) k = 0 := by
    have := polyModZero_mul (m := n) (n := 0) (q := polyMul a.2 b.2) hS (fun _ h => False.elim (by omega0))
    exact this k (by omega0)
  have hNegL : ∀ (p q : List K) (i : Nat),
      polyCoeff (polyMul (polyNeg p) q) i = -(polyCoeff (polyMul p q) i) := fun p q i => by
    rw [polyCoeff_mul, polyCoeff_mul]
    calc finRangeSum (fun j => polyCoeff (polyNeg p) j * polyCoeff q (i - j)) (i + 1)
        = finRangeSum (fun j => (-1 : K) * (polyCoeff p j * polyCoeff q (i - j))) (i + 1) :=
            finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
      _ = (-1 : K) * finRangeSum (fun j => polyCoeff p j * polyCoeff q (i - j)) (i + 1) :=
            finRangeSum_mul_left _ _ _
      _ = _ := by ring1
  unfold polySub at hS0
  rw [hL, polyCoeff_add, hNegL] at hS0
  have hSsa2b2 : polyCoeff (polyMul (polyMul s a.2) (polyMul s b.2)) k =
      polyCoeff (polyMul (polyMul s s) (polyMul a.2 b.2)) k := by
    rw [polyMul_assoc s a.2 _ k]
    have hM : PolyEq (polyMul a.2 (polyMul s b.2)) (polyMul s (polyMul a.2 b.2)) := fun i => by
      rw [← polyMul_assoc a.2 s b.2 i, polyMul_congr (polyMul_comm a.2 s) (fun _ => rfl) i,
        polyMul_assoc s a.2 b.2 i]
    rw [polyMul_congr (fun _ => rfl) hM k, ← polyMul_assoc s s (polyMul a.2 b.2) k]
  have hMid1 : polyCoeff (polyMul a.1 (polyMul s b.2)) k = polyCoeff (polyMul s (polyMul a.1 b.2)) k := by
    rw [← polyMul_assoc a.1 s b.2 k, polyMul_congr (polyMul_comm a.1 s) (fun _ => rfl) k,
      polyMul_assoc s a.1 b.2 k]
  have hMid2 : polyCoeff (polyMul (polyMul s a.2) b.1) k = polyCoeff (polyMul s (polyMul a.2 b.1)) k := by
    rw [polyMul_assoc s a.2 b.1 k]
  unfold qrEvalY qrMul
  rw [polyCoeff_sub, polyCoeff_add, polyCoeff_add, hR, polyCoeff_add,
    hL, polyCoeff_add, hR, hR, polyCoeff_add, polyCoeff_add, hMid1, hMid2, hSsa2b2]
  calc polyCoeff (polyMul a.1 b.1) k + polyCoeff (polyMul F (polyMul a.2 b.2)) k +
        (polyCoeff (polyMul s (polyMul a.1 b.2)) k + polyCoeff (polyMul s (polyMul a.2 b.1)) k) -
        (polyCoeff (polyMul a.1 b.1) k + polyCoeff (polyMul s (polyMul a.1 b.2)) k +
          (polyCoeff (polyMul s (polyMul a.2 b.1)) k + polyCoeff (polyMul (polyMul s s) (polyMul a.2 b.2)) k))
      = -(polyCoeff (polyMul (polyMul s s) (polyMul a.2 b.2)) k +
          -(polyCoeff (polyMul F (polyMul a.2 b.2)) k)) := by ring1
    _ = -0 := by rw [hS0]
    _ = 0 := by ring1

/-- Power `a^m` in `K[X, Y] / (Y² - F(X))` by structural recursion on `m`. -/
private def qrPow (F : List K) (a : List K × List K) : Nat → List K × List K
  | 0 => ([1], [])
  | m + 1 => qrMul F (qrPow F a m) a

/-- Norm of `qrPow F a m` equals `(qrNorm F a)^m` up to `PolyEq`. -/
private theorem qrNorm_pow (F : List K) (a : List K × List K) :
    ∀ m : Nat, PolyEq (qrNorm F (qrPow F a m)) (polyPow (qrNorm F a) m)
  | 0 => fun k => by
      dsimp only [qrPow, qrNorm, polyPow]
      rw [polyCoeff_sub, polyMul_one_left]
      have h0 : polyCoeff (polyMul F (polyMul [] [])) k = 0 := by
        dsimp only [polyMul]; rw [polyMul_comm]; dsimp only [polyMul, polyCoeff]
      rw [h0]; ring1
  | m + 1 => fun k => by
      dsimp only [qrPow, polyPow]
      rw [qrNorm_mul F (qrPow F a m) a k]
      exact polyMul_congr (qrNorm_pow F a m) (fun _ => rfl) k

/-- Scaled Hensel square-root `s_E(X) = a₃ · s_N(X / a₃)` satisfying `s_E(X)² ≡ F(X) (mod X^N)`
and `s_E(0) = a₃`. -/
private def curveHenselPoly (a1 a2 a3 : K) (N : Nat) : List K :=
  let s := henselSqrtPoly a1 a2 a3 N
  -- coeff k is a3 * c_k / a3^k = c_k / a3^(k - 1) for k ≥ 1, and a3 for k = 0!
  let rec build : Nat → List K
    | 0 => []
    | k + 1 =>
        let prev := build k
        let ck := polyCoeff s k
        let val := if k = 0 then a3 else ck / a3 ^ (k - 1)
        prev ++ [val]
  build N

/-- Length of `curveHenselPoly.build`. -/
private theorem curveHenselPoly_build_length (a3 : K) (s : List K) :
    ∀ m : Nat, (curveHenselPoly.build a3 s m).length = m
  | 0 => rfl
  | m + 1 => by
      dsimp only [curveHenselPoly.build]
      rw [List.length_append, curveHenselPoly_build_length a3 s m]; rfl

/-- Coefficient of `curveHenselPoly a1 a2 a3 N` at `k < N`. -/
private theorem polyCoeff_curveHenselPoly (a1 a2 a3 : K) {a3Ne : a3 ≠ 0} (N : Nat) :
    ∀ {k : Nat}, k < N →
      polyCoeff (curveHenselPoly a1 a2 a3 N) k * a3 ^ k =
        a3 * polyCoeff (henselSqrtPoly a1 a2 a3 N) k := by
  have hBuild : ∀ (m k : Nat), k < m →
      polyCoeff (curveHenselPoly.build a3 (henselSqrtPoly a1 a2 a3 N) m) k =
        if k = 0 then a3 else polyCoeff (henselSqrtPoly a1 a2 a3 N) k / a3 ^ (k - 1) := by
    intro m
    induction m with
    | zero => intro k hk; exact False.elim (by omega0)
    | succ m ih =>
        intro k hk
        dsimp only [curveHenselPoly.build]
        rw [polyCoeff_append, curveHenselPoly_build_length]
        by_cases hlt : k < m
        · rw [ite_eq_left hlt]; exact ih k hlt
        · rw [ite_eq_right hlt]
          have hEq : k = m := by omega0
          subst hEq
          rw [show k - k = 0 by omega0]; rfl
  intro k hk
  unfold curveHenselPoly
  rw [hBuild N k hk]
  cases k with
  | zero =>
      rw [ite_eq_left rfl, polyCoeff_henselSqrtPoly a1 a2 a3 N 0 hk, pow_zero, mul_one]
      change a3 = a3 * 1; ring1
  | succ k =>
      rw [ite_eq_right (by omega0)]
      have hSub : k + 1 - 1 = k := by omega0
      rw [hSub]
      have hPow : a3 ^ (k + 1) = a3 ^ k * a3 := by ring1
      rw [hPow]
      calc polyCoeff (henselSqrtPoly a1 a2 a3 N) (k + 1) / a3 ^ k * (a3 ^ k * a3)
          = a3 * (polyCoeff (henselSqrtPoly a1 a2 a3 N) (k + 1) / a3 ^ k * a3 ^ k) := by ring1
        _ = a3 * polyCoeff (henselSqrtPoly a1 a2 a3 N) (k + 1) := by
              rw [ExplicitField.div_mul_cancel _ (ExplicitField.pow_ne_zero_of_ne_zero a3Ne k)]

/-- `curveHenselPoly` satisfies `s_E(X)² ≡ F(X) (mod X^N)` where `F(X) = a₃² + a₁ a₃ X + a₂ X² + X³`! -/
private theorem curveHenselPoly_sq_mod (hTwo : (2 : K) ≠ 0) {a1 a2 a3 : K} (ha3 : a3 ≠ 0) (N : Nat) :
    PolyModZero N (polySub (polyMul (curveHenselPoly a1 a2 a3 N) (curveHenselPoly a1 a2 a3 N))
      [a3 ^ 2, a1 * a3, a2, 1]) := by
  intro k hk
  have hMod := henselSqrtPoly_sq_mod hTwo a1 a2 a3 N k hk
  rw [polyCoeff_sub, polyCoeff_mul] at hMod ⊢
  apply ExplicitField.eq_zero_of_mul_eq_zero_right (ExplicitField.pow_ne_zero_of_ne_zero ha3 k)
  have hLHS : finRangeSum (fun j => polyCoeff (curveHenselPoly a1 a2 a3 N) j *
        polyCoeff (curveHenselPoly a1 a2 a3 N) (k - j)) (k + 1) * a3 ^ k =
      a3 ^ 2 * finRangeSum (fun j => polyCoeff (henselSqrtPoly a1 a2 a3 N) j *
        polyCoeff (henselSqrtPoly a1 a2 a3 N) (k - j)) (k + 1) := by
    rw [← finRangeSum_mul_right, ← finRangeSum_mul_left]
    apply finRangeSum_congr
    intro j hj
    have hSplit : a3 ^ k = a3 ^ j * a3 ^ (k - j) := by
      have hPowAdd : ∀ a b : Nat, a3 ^ (a + b) = a3 ^ a * a3 ^ b := by
        intro a b; induction b with
        | zero => rw [Nat.add_zero, pow_zero]; ring1
        | succ r ih => rw [show a + (r + 1) = (a + r) + 1 by omega0, pow_succ, pow_succ, ih]; ring1
      rw [← hPowAdd j (k - j), show j + (k - j) = k by omega0]
    rw [hSplit]
    calc polyCoeff (curveHenselPoly a1 a2 a3 N) j *
          polyCoeff (curveHenselPoly a1 a2 a3 N) (k - j) * (a3 ^ j * a3 ^ (k - j))
        = (polyCoeff (curveHenselPoly a1 a2 a3 N) j * a3 ^ j) *
          (polyCoeff (curveHenselPoly a1 a2 a3 N) (k - j) * a3 ^ (k - j)) := by ring1
      _ = (a3 * polyCoeff (henselSqrtPoly a1 a2 a3 N) j) *
          (a3 * polyCoeff (henselSqrtPoly a1 a2 a3 N) (k - j)) := by
            rw [polyCoeff_curveHenselPoly a1 a2 a3 (a3Ne := ha3) N (by omega0),
              polyCoeff_curveHenselPoly a1 a2 a3 (a3Ne := ha3) N (by omega0)]
      _ = a3 ^ 2 * (polyCoeff (henselSqrtPoly a1 a2 a3 N) j *
          polyCoeff (henselSqrtPoly a1 a2 a3 N) (k - j)) := by ring1
  have hRHS : polyCoeff [a3 ^ 2, a1 * a3, a2, 1] k * a3 ^ k =
      a3 ^ 2 * polyCoeff [1, a1, a2, a3] k := by
    cases k with
    | zero => dsimp only [polyCoeff]; ring1
    | succ k =>
      cases k with
      | zero => dsimp only [polyCoeff]; ring1
      | succ k =>
        cases k with
        | zero => dsimp only [polyCoeff]; ring1
        | succ k =>
          cases k with
          | zero => dsimp only [polyCoeff]; ring1
          | succ k => dsimp only [polyCoeff]; ring1
  calc (finRangeSum (fun j => polyCoeff (curveHenselPoly a1 a2 a3 N) j *
        polyCoeff (curveHenselPoly a1 a2 a3 N) (k - j)) (k + 1) -
        polyCoeff [a3 ^ 2, a1 * a3, a2, 1] k) * a3 ^ k
      = finRangeSum (fun j => polyCoeff (curveHenselPoly a1 a2 a3 N) j *
          polyCoeff (curveHenselPoly a1 a2 a3 N) (k - j)) (k + 1) * a3 ^ k -
        polyCoeff [a3 ^ 2, a1 * a3, a2, 1] k * a3 ^ k := by ring1
    _ = a3 ^ 2 * (finRangeSum (fun j => polyCoeff (henselSqrtPoly a1 a2 a3 N) j *
          polyCoeff (henselSqrtPoly a1 a2 a3 N) (k - j)) (k + 1) -
          polyCoeff [1, a1, a2, a3] k) := by rw [hLHS, hRHS]; ring1
    _ = a3 ^ 2 * 0 := by rw [hMod]
    _ = 0 := by ring1

/-- Scale a polynomial `p(t)` to `p(X / a₃)` by dividing `t^k` by `a₃^k`, truncated to length `L`. -/
private def polySubstDiv (a3 : K) (p : List K) : Nat → List K
  | 0 => []
  | k + 1 => polySubstDiv a3 p k ++ [polyCoeff p k / a3 ^ k]

/-- Length of `polySubstDiv`. -/
private theorem polySubstDiv_length (a3 : K) (p : List K) :
    ∀ L : Nat, (polySubstDiv a3 p L).length = L
  | 0 => rfl
  | L + 1 => by dsimp only [polySubstDiv]; rw [List.length_append, polySubstDiv_length a3 p L]; rfl

/-- Coefficient of `polySubstDiv a3 p L` at `k`. -/
private theorem polyCoeff_polySubstDiv (a3 : K) (p : List K) :
    ∀ (L k : Nat), polyCoeff (polySubstDiv a3 p L) k = if k < L then polyCoeff p k / a3 ^ k else 0
  | 0, k => by dsimp only [polySubstDiv, polyCoeff]; rw [ite_eq_right (by omega0)]
  | L + 1, k => by
      dsimp only [polySubstDiv]
      rw [polyCoeff_append, polySubstDiv_length]
      by_cases hlt : k < L
      · rw [ite_eq_left hlt, ite_eq_left (by omega0), polyCoeff_polySubstDiv a3 p L k, ite_eq_left hlt]
      · rw [ite_eq_right hlt]
        by_cases hEq : k = L
        · subst hEq; rw [ite_eq_left (by omega0), show k - k = 0 by omega0]; rfl
        · rw [ite_eq_right (by omega0)]
          cases hSub : k - L with
          | zero => exact False.elim (by omega0)
          | succ r => rfl

/-- Scale a polynomial `p(X)` to `p(a₃ t)` by multiplying `X^k` by `a₃^k`, truncated to length `L`. -/
private def polySubstMul (a3 : K) (p : List K) : Nat → List K
  | 0 => []
  | k + 1 => polySubstMul a3 p k ++ [polyCoeff p k * a3 ^ k]

/-- Length of `polySubstMul`. -/
private theorem polySubstMul_length (a3 : K) (p : List K) :
    ∀ L : Nat, (polySubstMul a3 p L).length = L
  | 0 => rfl
  | L + 1 => by dsimp only [polySubstMul]; rw [List.length_append, polySubstMul_length a3 p L]; rfl

/-- Coefficient of `polySubstMul a3 p L` at `k`. -/
private theorem polyCoeff_polySubstMul (a3 : K) (p : List K) :
    ∀ (L k : Nat), polyCoeff (polySubstMul a3 p L) k = if k < L then polyCoeff p k * a3 ^ k else 0
  | 0, k => by dsimp only [polySubstMul, polyCoeff]; rw [ite_eq_right (by omega0)]
  | L + 1, k => by
      dsimp only [polySubstMul]
      rw [polyCoeff_append, polySubstMul_length]
      by_cases hlt : k < L
      · rw [ite_eq_left hlt, ite_eq_left (by omega0), polyCoeff_polySubstMul a3 p L k, ite_eq_left hlt]
      · rw [ite_eq_right hlt]
        by_cases hEq : k = L
        · subst hEq; rw [ite_eq_left (by omega0), show k - k = 0 by omega0]; rfl
        · rw [ite_eq_right (by omega0)]
          cases hSub : k - L with
          | zero => exact False.elim (by omega0)
          | succ r => rfl

/-- Exact bridge between `HasPolyNorm a₁ a₂ a₃ n` on `f₀(t)` and the existence of an element
`h = (U, -V)` in `K[X, Y] / (Y² - F(X))` with `N(h) = C' X^n`, `C' ≠ 0`, `V(0) ≠ 0`, `U(0) = a₃ V(0)`! -/
private theorem hasPolyNorm_iff_curveNorm [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {a1 a2 a3 : K} (ha3 : a3 ≠ 0) {n : Nat} (hn : 3 ≤ n) :
    HasPolyNorm a1 a2 a3 n ↔
      ∃ (U V : List K) (C : K),
        C ≠ 0 ∧ polyCoeff V 0 ≠ 0 ∧ polyCoeff U 0 = a3 * polyCoeff V 0 ∧
        PolyEq (qrNorm [a3 ^ 2, a1 * a3, a2, 1] (U, polyNeg V)) (polyScale C (polyXpow n)) := by
  have hOne : (1 : K) ≠ 0 := fun h => hTwo (by calc (2 : K) = 1 + 1 := by ring1
    _ = 0 + 0 := by rw [h]
    _ = 0 := by ring1)
  have hPowAdd : ∀ (i j : Nat), a3 ^ (i + j) = a3 ^ i * a3 ^ j := by
    intro i j; induction j with
    | zero => rw [Nat.add_zero]; ring1
    | succ j ih => rw [show i + (j + 1) = (i + j) + 1 by omega0, pow_succ, pow_succ, ih]; ring1
  constructor
  · rintro ⟨P, Q, C, hC, hQ0, hP0Q0, hPTop, hQTop, hEq⟩
    set U := polyScale a3 (polySubstDiv a3 P (n / 2 + 1))
    set V := polySubstDiv a3 Q ((n - 3) / 2 + 1)
    refine ⟨U, V, a3 ^ 2 * C / a3 ^ n,
      ExplicitField.div_ne_zero (ExplicitField.mul_ne_zero (ExplicitField.square_nonzero_of_nonzero ha3) hC)
        (ExplicitField.pow_ne_zero_of_ne_zero ha3 n),
      ?_, ?_, ?_⟩
    · dsimp only [V]; rw [polyCoeff_polySubstDiv, ite_eq_left (by omega0), pow_zero]
      rw [show polyCoeff Q 0 / 1 = polyCoeff Q 0 by
        apply ExplicitField.eq_of_mul_eq_mul_right hOne; rw [ExplicitField.div_mul_cancel _ hOne]; ring1]
      exact hQ0
    · dsimp only [U, V]
      rw [polyCoeff_scale, polyCoeff_polySubstDiv, polyCoeff_polySubstDiv,
        ite_eq_left (by omega0), ite_eq_left (by omega0), hP0Q0]
    · intro k
      have hNegSq : ∀ (W : List K) (idx : Nat),
          polyCoeff (polyMul (polyNeg W) (polyNeg W)) idx = polyCoeff (polyMul W W) idx := fun W idx => by
        rw [polyCoeff_mul, polyCoeff_mul]
        exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg, polyCoeff_neg]; ring1)
      have hScaleU : ∀ j, polyCoeff U j * a3 ^ j = a3 * polyCoeff P j := fun j => by
        dsimp only [U]; rw [polyCoeff_scale, polyCoeff_polySubstDiv]
        by_cases hj : j < n / 2 + 1
        · rw [ite_eq_left hj]
          calc a3 * (polyCoeff P j / a3 ^ j) * a3 ^ j = a3 * (polyCoeff P j / a3 ^ j * a3 ^ j) := by ring1
            _ = a3 * polyCoeff P j := by
                  rw [ExplicitField.div_mul_cancel _ (ExplicitField.pow_ne_zero_of_ne_zero ha3 j)]
        · rw [ite_eq_right hj, hPTop j (by omega0)]; ring1
      have hScaleV : ∀ j, polyCoeff V j * a3 ^ j = polyCoeff Q j := fun j => by
        dsimp only [V]; rw [polyCoeff_polySubstDiv]
        by_cases hj : j < (n - 3) / 2 + 1
        · rw [ite_eq_left hj]
          exact ExplicitField.div_mul_cancel _ (ExplicitField.pow_ne_zero_of_ne_zero ha3 j)
        · rw [ite_eq_right hj, hQTop j (by omega0)]; ring1
      have hU2 : polyCoeff (polyMul U U) k * a3 ^ k = a3 ^ 2 * polyCoeff (polyMul P P) k := by
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_right, ← finRangeSum_mul_left]
        apply finRangeSum_congr; intro j hj
        rw [show a3 ^ k = a3 ^ j * a3 ^ (k - j) by rw [← hPowAdd, show j + (k - j) = k by omega0]]
        calc polyCoeff U j * polyCoeff U (k - j) * (a3 ^ j * a3 ^ (k - j))
            = (polyCoeff U j * a3 ^ j) * (polyCoeff U (k - j) * a3 ^ (k - j)) := by ring1
          _ = (a3 * polyCoeff P j) * (a3 * polyCoeff P (k - j)) := by rw [hScaleU, hScaleU]
          _ = a3 ^ 2 * (polyCoeff P j * polyCoeff P (k - j)) := by ring1
      have hV2 : ∀ r, polyCoeff (polyMul V V) r * a3 ^ r = polyCoeff (polyMul Q Q) r := fun r => by
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_right]
        apply finRangeSum_congr; intro j hj
        rw [show a3 ^ r = a3 ^ j * a3 ^ (r - j) by rw [← hPowAdd, show j + (r - j) = r by omega0]]
        calc polyCoeff V j * polyCoeff V (r - j) * (a3 ^ j * a3 ^ (r - j))
            = (polyCoeff V j * a3 ^ j) * (polyCoeff V (r - j) * a3 ^ (r - j)) := by ring1
          _ = polyCoeff Q j * polyCoeff Q (r - j) := by rw [hScaleV, hScaleV]
      have hF : ∀ j, polyCoeff [a3 ^ 2, a1 * a3, a2, 1] j * a3 ^ j = a3 ^ 2 * polyCoeff [1, a1, a2, a3] j := by
        intro j
        cases j with
        | zero => dsimp only [polyCoeff]; ring1
        | succ j =>
          cases j with
          | zero => dsimp only [polyCoeff]; ring1
          | succ j =>
            cases j with
            | zero => dsimp only [polyCoeff]; ring1
            | succ j =>
              cases j with
              | zero => dsimp only [polyCoeff]; ring1
              | succ j => dsimp only [polyCoeff]; ring1
      have hFV2 : polyCoeff (polyMul [a3 ^ 2, a1 * a3, a2, 1] (polyMul (polyNeg V) (polyNeg V))) k * a3 ^ k =
          a3 ^ 2 * polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) k := by
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_right, ← finRangeSum_mul_left]
        apply finRangeSum_congr; intro j hj
        rw [hNegSq, show a3 ^ k = a3 ^ j * a3 ^ (k - j) by rw [← hPowAdd, show j + (k - j) = k by omega0]]
        calc polyCoeff [a3 ^ 2, a1 * a3, a2, 1] j * polyCoeff (polyMul V V) (k - j) * (a3 ^ j * a3 ^ (k - j))
            = (polyCoeff [a3 ^ 2, a1 * a3, a2, 1] j * a3 ^ j) * (polyCoeff (polyMul V V) (k - j) * a3 ^ (k - j)) := by
                ring1
          _ = (a3 ^ 2 * polyCoeff [1, a1, a2, a3] j) * polyCoeff (polyMul Q Q) (k - j) := by rw [hF, hV2]
          _ = a3 ^ 2 * (polyCoeff [1, a1, a2, a3] j * polyCoeff (polyMul Q Q) (k - j)) := by ring1
      apply ExplicitField.eq_of_mul_eq_mul_right (ExplicitField.pow_ne_zero_of_ne_zero ha3 k)
      unfold qrNorm; rw [polyCoeff_sub, polyCoeff_scale, polyCoeff_Xpow]
      calc (polyCoeff (polyMul U U) k -
              polyCoeff (polyMul [a3 ^ 2, a1 * a3, a2, 1] (polyMul (polyNeg V) (polyNeg V))) k) * a3 ^ k
          = polyCoeff (polyMul U U) k * a3 ^ k -
              polyCoeff (polyMul [a3 ^ 2, a1 * a3, a2, 1] (polyMul (polyNeg V) (polyNeg V))) k * a3 ^ k := by ring1
        _ = a3 ^ 2 * (polyCoeff (polyMul P P) k - polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) k) := by
              rw [hU2, hFV2]; ring1
        _ = a3 ^ 2 * (C * (if k = n then 1 else 0)) := by
              have hk := hEq k; rw [polyCoeff_sub, polyCoeff_scale, polyCoeff_Xpow] at hk; rw [hk]
        _ = a3 ^ 2 * C / a3 ^ n * (if k = n then 1 else 0) * a3 ^ k := by
              by_cases hkn : k = n
              · subst hkn; rw [ite_eq_left rfl, mul_one, mul_one,
                  ExplicitField.div_mul_cancel _ (ExplicitField.pow_ne_zero_of_ne_zero ha3 k)]
              · rw [ite_eq_right hkn]; ring1
  · rintro ⟨U, V, C, hC, hV0, hU0V0, hEq⟩
    -- First obtain deg U ≤ n/2 and deg V ≤ (n-3)/2 from cubic_norm_degree_laws!
    have hNegSq : ∀ (W : List K) (idx : Nat),
        polyCoeff (polyMul (polyNeg W) (polyNeg W)) idx = polyCoeff (polyMul W W) idx := fun W idx => by
      rw [polyCoeff_mul, polyCoeff_mul]
      exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg, polyCoeff_neg]; ring1)
    have hEqV : PolyEq (polySub (polyMul U U) (polyMul [a3 ^ 2, a1 * a3, a2, 1] (polyMul V V)))
        (polyScale C (polyXpow n)) := fun k => by
      have hk := hEq k; unfold qrNorm at hk
      rw [polyCoeff_sub] at hk ⊢
      have hM : polyCoeff (polyMul [a3 ^ 2, a1 * a3, a2, 1] (polyMul (polyNeg V) (polyNeg V))) k =
          polyCoeff (polyMul [a3 ^ 2, a1 * a3, a2, 1] (polyMul V V)) k :=
        polyMul_congr (fun _ => rfl) (fun i => hNegSq V i) k
      rw [← hM]; exact hk
    have hDeg := (cubic_norm_degree_laws a2 (a1 * a3) (a3 ^ 2) U V).2.2 n C hC hEqV
    set P := polyScale a3⁻¹ (polySubstMul a3 U (n / 2 + 1))
    set Q := polySubstMul a3 V ((n - 3) / 2 + 1)
    refine ⟨P, Q, C * a3 ^ n / a3 ^ 2,
      ExplicitField.div_ne_zero (ExplicitField.mul_ne_zero hC (ExplicitField.pow_ne_zero_of_ne_zero ha3 n))
        (ExplicitField.square_nonzero_of_nonzero ha3),
      ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Q]; rw [polyCoeff_polySubstMul, ite_eq_left (by omega0), pow_zero, mul_one]; exact hV0
    · dsimp only [P, Q]
      rw [polyCoeff_scale, polyCoeff_polySubstMul, polyCoeff_polySubstMul,
        ite_eq_left (by omega0), ite_eq_left (by omega0), pow_zero, mul_one, mul_one, hU0V0]
      calc a3⁻¹ * (a3 * polyCoeff V 0) = (a3 * a3⁻¹) * polyCoeff V 0 := by ring1
        _ = 1 * polyCoeff V 0 := by rw [ExplicitField.mul_inv_cancel _ ha3]
        _ = polyCoeff V 0 := by ring1
    · intro k hk; dsimp only [P]; rw [polyCoeff_scale, polyCoeff_polySubstMul, ite_eq_right (by omega0)]; ring1
    · intro k hk; dsimp only [Q]; rw [polyCoeff_polySubstMul, ite_eq_right (by omega0)]
    · intro k
      have hScaleP : ∀ j, a3 * polyCoeff P j = polyCoeff U j * a3 ^ j := fun j => by
        dsimp only [P]; rw [polyCoeff_scale, polyCoeff_polySubstMul]
        by_cases hj : j < n / 2 + 1
        · rw [ite_eq_left hj]
          calc a3 * (a3⁻¹ * (polyCoeff U j * a3 ^ j)) = (a3 * a3⁻¹) * (polyCoeff U j * a3 ^ j) := by ring1
            _ = 1 * (polyCoeff U j * a3 ^ j) := by rw [ExplicitField.mul_inv_cancel _ ha3]
            _ = polyCoeff U j * a3 ^ j := by ring1
        · rw [ite_eq_right hj, hDeg.1 j (by omega0)]; ring1
      have hScaleQ : ∀ j, polyCoeff Q j = polyCoeff V j * a3 ^ j := fun j => by
        dsimp only [Q]; rw [polyCoeff_polySubstMul]
        by_cases hj : j < (n - 3) / 2 + 1
        · rw [ite_eq_left hj]
        · rw [ite_eq_right hj, hDeg.2 j (by omega0)]; ring1
      have hP2 : a3 ^ 2 * polyCoeff (polyMul P P) k = polyCoeff (polyMul U U) k * a3 ^ k := by
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left, ← finRangeSum_mul_right]
        apply finRangeSum_congr; intro j hj
        rw [show a3 ^ k = a3 ^ j * a3 ^ (k - j) by rw [← hPowAdd, show j + (k - j) = k by omega0]]
        calc a3 ^ 2 * (polyCoeff P j * polyCoeff P (k - j))
            = (a3 * polyCoeff P j) * (a3 * polyCoeff P (k - j)) := by ring1
          _ = (polyCoeff U j * a3 ^ j) * (polyCoeff U (k - j) * a3 ^ (k - j)) := by rw [hScaleP, hScaleP]
          _ = polyCoeff U j * polyCoeff U (k - j) * (a3 ^ j * a3 ^ (k - j)) := by ring1
      have hQ2 : ∀ r, polyCoeff (polyMul Q Q) r = polyCoeff (polyMul V V) r * a3 ^ r := fun r => by
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_right]
        apply finRangeSum_congr; intro j hj
        rw [show a3 ^ r = a3 ^ j * a3 ^ (r - j) by rw [← hPowAdd, show j + (r - j) = r by omega0]]
        calc polyCoeff Q j * polyCoeff Q (r - j)
            = (polyCoeff V j * a3 ^ j) * (polyCoeff V (r - j) * a3 ^ (r - j)) := by rw [hScaleQ, hScaleQ]
          _ = polyCoeff V j * polyCoeff V (r - j) * (a3 ^ j * a3 ^ (r - j)) := by ring1
      have hF : ∀ j, a3 ^ 2 * polyCoeff [1, a1, a2, a3] j = polyCoeff [a3 ^ 2, a1 * a3, a2, 1] j * a3 ^ j := by
        intro j
        cases j with
        | zero => dsimp only [polyCoeff]; ring1
        | succ j =>
          cases j with
          | zero => dsimp only [polyCoeff]; ring1
          | succ j =>
            cases j with
            | zero => dsimp only [polyCoeff]; ring1
            | succ j =>
              cases j with
              | zero => dsimp only [polyCoeff]; ring1
              | succ j => dsimp only [polyCoeff]; ring1
      have hFQ2 : a3 ^ 2 * polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) k =
          polyCoeff (polyMul [a3 ^ 2, a1 * a3, a2, 1] (polyMul V V)) k * a3 ^ k := by
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left, ← finRangeSum_mul_right]
        apply finRangeSum_congr; intro j hj
        rw [show a3 ^ k = a3 ^ j * a3 ^ (k - j) by rw [← hPowAdd, show j + (k - j) = k by omega0]]
        calc a3 ^ 2 * (polyCoeff [1, a1, a2, a3] j * polyCoeff (polyMul Q Q) (k - j))
            = (a3 ^ 2 * polyCoeff [1, a1, a2, a3] j) * polyCoeff (polyMul Q Q) (k - j) := by ring1
          _ = (polyCoeff [a3 ^ 2, a1 * a3, a2, 1] j * a3 ^ j) *
                (polyCoeff (polyMul V V) (k - j) * a3 ^ (k - j)) := by rw [hF, hQ2]
          _ = polyCoeff [a3 ^ 2, a1 * a3, a2, 1] j * polyCoeff (polyMul V V) (k - j) *
                (a3 ^ j * a3 ^ (k - j)) := by ring1
      apply ExplicitField.eq_of_mul_eq_mul_left (ExplicitField.square_nonzero_of_nonzero ha3)
      rw [polyCoeff_sub, polyCoeff_scale, polyCoeff_Xpow]
      calc a3 ^ 2 * (polyCoeff (polyMul P P) k - polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) k)
          = a3 ^ 2 * polyCoeff (polyMul P P) k - a3 ^ 2 * polyCoeff (polyMul [1, a1, a2, a3] (polyMul Q Q)) k := by
              ring1
        _ = (polyCoeff (polyMul U U) k - polyCoeff (polyMul [a3 ^ 2, a1 * a3, a2, 1] (polyMul V V)) k) * a3 ^ k := by
              rw [hP2, hFQ2]; ring1
        _ = C * (if k = n then 1 else 0) * a3 ^ k := by
              have hk := hEqV k; rw [polyCoeff_sub, polyCoeff_scale, polyCoeff_Xpow] at hk; rw [hk]
        _ = a3 ^ 2 * (C * a3 ^ n / a3 ^ 2 * (if k = n then 1 else 0)) := by
              by_cases hkn : k = n
              · subst hkn; rw [ite_eq_left rfl, mul_one, mul_one]
                calc C * a3 ^ k = C * a3 ^ k / a3 ^ 2 * a3 ^ 2 :=
                      (ExplicitField.div_mul_cancel _ (ExplicitField.square_nonzero_of_nonzero ha3)).symm
                  _ = a3 ^ 2 * (C * a3 ^ k / a3 ^ 2) := by ring1
              · rw [ite_eq_right hkn]; ring1

/-- Constant coefficient of a product: `polyCoeff (polyMul p q) 0 = polyCoeff p 0 * polyCoeff q 0`. -/
private theorem polyCoeff_mul_zero (p q : List K) :
    polyCoeff (polyMul p q) 0 = polyCoeff p 0 * polyCoeff q 0 := by
  rw [polyCoeff_mul]; dsimp only [finRangeSum]; ring1

/-- Cancellation of a monic linear factor `X - x₀` under `PolyEq`. -/
private theorem polyMul_linear_cancel [DecidableEq K] (x0 : K) {p q : List K}
    (hEq : PolyEq (polyMul [-x0, 1] p) (polyMul [-x0, 1] q)) : PolyEq p q := by
  have hDiff : PolyEq (polyMul [-x0, 1] (polySub p q)) [] := by
    intro k
    have hDist : polyCoeff (polyMul [-x0, 1] (polySub p q)) k =
        polyCoeff (polyMul [-x0, 1] p) k - polyCoeff (polyMul [-x0, 1] q) k := by
      unfold polySub
      rw [polyMul_comm, polyMul_add_right, polyCoeff_add, polyMul_comm p, polyMul_comm (polyNeg q)]
      have hNeg : polyCoeff (polyMul [-x0, 1] (polyNeg q)) k = -(polyCoeff (polyMul [-x0, 1] q) k) := by
        rw [polyCoeff_mul, polyCoeff_mul]
        calc finRangeSum (fun j => polyCoeff [-x0, 1] j * polyCoeff (polyNeg q) (k - j)) (k + 1)
            = finRangeSum (fun j => (-1 : K) * (polyCoeff [-x0, 1] j * polyCoeff q (k - j))) (k + 1) :=
                finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
          _ = (-1 : K) * finRangeSum (fun j => polyCoeff [-x0, 1] j * polyCoeff q (k - j)) (k + 1) :=
                finRangeSum_mul_left _ _ _
          _ = _ := by ring1
      rw [hNeg]; ring1
    rw [hDist, hEq k]; dsimp only [polyCoeff]; ring1
  cases hTop : polyTopIdx (polySub p q) with
  | none =>
      intro k
      have h0 := polyTopIdx_none hTop k
      rw [polyCoeff_sub] at h0
      calc polyCoeff p k = (polyCoeff p k - polyCoeff q k) + polyCoeff q k := by ring1
        _ = 0 + polyCoeff q k := by rw [h0]
        _ = polyCoeff q k := by ring1
  | some d =>
      rcases polyTopIdx_some hTop with ⟨hNe, hZero⟩
      have hLinTop : ∀ k, 1 < k → polyCoeff [-x0, 1] k = 0 := fun k hk => by
        cases k with
        | zero => exact False.elim (by omega0)
        | succ k =>
          cases k with
          | zero => exact False.elim (by omega0)
          | succ k => rfl
      have hProdTop := polyCoeff_mul_top hLinTop hZero
      have h0 := hDiff (1 + d)
      rw [hProdTop.1] at h0
      dsimp only [polyCoeff] at h0
      rw [one_mul] at h0
      exact False.elim (hNe h0)

/-- `qrNorm` respects `PolyEq` in both components. -/
private theorem qrNorm_congr {F : List K} {a b : List K × List K}
    (h1 : PolyEq a.1 b.1) (h2 : PolyEq a.2 b.2) :
    PolyEq (qrNorm F a) (qrNorm F b) := fun k => by
  unfold qrNorm
  rw [polyCoeff_sub, polyCoeff_sub, polyMul_congr h1 h1 k,
    polyMul_congr (fun _ => rfl) (polyMul_congr h2 h2) k]

/-- Scaling both components of `(U, V)` by a polynomial `r` scales `qrNorm` by `r²`. -/
private theorem qrNorm_mul_scalar (F r : List K) (a : List K × List K) :
    PolyEq (qrNorm F (polyMul r a.1, polyMul r a.2)) (polyMul (polyMul r r) (qrNorm F a)) := by
  have hEq : PolyEq (qrNorm F (qrMul F (r, []) a)) (polyMul (qrNorm F (r, [])) (qrNorm F a)) :=
    qrNorm_mul F (r, []) a
  intro k
  have hA : PolyEq (qrMul F (r, []) a).1 (polyMul r a.1) := fun i => by
    dsimp only [qrMul]; rw [polyCoeff_add]
    have h0 : polyCoeff (polyMul F (polyMul [] a.2)) i = 0 := by
      dsimp only [polyMul]; rw [polyMul_comm]; dsimp only [polyMul, polyCoeff]
    rw [h0]; ring1
  have hB : PolyEq (qrMul F (r, []) a).2 (polyMul r a.2) := fun i => by
    dsimp only [qrMul]; rw [polyCoeff_add]; dsimp only [polyMul, polyCoeff]; ring1
  have hN : PolyEq (qrNorm F (r, [])) (polyMul r r) := fun i => by
    dsimp only [qrNorm]; rw [polyCoeff_sub]
    have h0 : polyCoeff (polyMul F (polyMul [] [])) i = 0 := by
      dsimp only [polyMul]; rw [polyMul_comm]; dsimp only [polyMul, polyCoeff]
    rw [h0]; ring1
  rw [← qrNorm_congr hA hB k, hEq k, polyMul_congr hN (fun _ => rfl) k]

/-- `qrEvalY s` respects `PolyEq`. -/
private theorem qrEvalY_congr {s : List K} {a b : List K × List K}
    (h1 : PolyEq a.1 b.1) (h2 : PolyEq a.2 b.2) :
    PolyEq (qrEvalY s a) (qrEvalY s b) := fun k => by
  unfold qrEvalY; rw [polyCoeff_add, polyCoeff_add, h1 k, polyMul_congr (fun _ => rfl) h2 k]

/-- `qrEvalY s a * qrEvalY (-s) a ≡ qrNorm F a (mod X^n)` whenever `s² ≡ F (mod X^n)`. -/
private theorem qrEvalY_mul_conj_mod {n : Nat} {F s : List K}
    (hS : PolyModZero n (polySub (polyMul s s) F)) (a : List K × List K) :
    PolyModZero n (polySub (polyMul (qrEvalY s a) (qrEvalY (polyNeg s) a)) (qrNorm F a)) := by
  have hL : ∀ p q r : List K, PolyEq (polyMul (polyAdd p q) r) (polyAdd (polyMul p r) (polyMul q r)) :=
    polyMul_add_right
  have hR : ∀ p q r : List K,
      PolyEq (polyMul p (polyAdd q r)) (polyAdd (polyMul p q) (polyMul p r)) := fun p q r i => by
    rw [polyMul_comm, polyMul_add_right, polyCoeff_add, polyCoeff_add, polyMul_comm q p, polyMul_comm r p]
  have hNegL : ∀ (p q : List K) (i : Nat),
      polyCoeff (polyMul (polyNeg p) q) i = -(polyCoeff (polyMul p q) i) := fun p q i => by
    rw [polyCoeff_mul, polyCoeff_mul]
    calc finRangeSum (fun j => polyCoeff (polyNeg p) j * polyCoeff q (i - j)) (i + 1)
        = finRangeSum (fun j => (-1 : K) * (polyCoeff p j * polyCoeff q (i - j))) (i + 1) :=
            finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
      _ = (-1 : K) * finRangeSum (fun j => polyCoeff p j * polyCoeff q (i - j)) (i + 1) :=
            finRangeSum_mul_left _ _ _
      _ = _ := by ring1
  have hNegR : ∀ (p q : List K) (i : Nat),
      polyCoeff (polyMul p (polyNeg q)) i = -(polyCoeff (polyMul p q) i) := fun p q i => by
    rw [polyMul_comm, hNegL, polyMul_comm]
  intro k hk
  have hS0 : polyCoeff (polyMul (polySub (polyMul s s) F) (polyMul a.2 a.2)) k = 0 := by
    have := polyModZero_mul (m := n) (n := 0) (q := polyMul a.2 a.2) hS (fun _ h => False.elim (by omega0))
    exact this k (by omega0)
  unfold polySub at hS0; rw [hL, polyCoeff_add, hNegL] at hS0
  have hSa2 : polyCoeff (polyMul (polyMul s a.2) (polyMul (polyNeg s) a.2)) k =
      -(polyCoeff (polyMul (polyMul s s) (polyMul a.2 a.2)) k) := by
    have hNegMid : PolyEq (polyMul (polyNeg s) a.2) (polyNeg (polyMul s a.2)) := fun i => by
      rw [hNegL, polyCoeff_neg]
    rw [polyMul_congr (fun _ => rfl) hNegMid k, hNegR, polyMul_assoc s a.2 _ k]
    have hM : PolyEq (polyMul a.2 (polyMul s a.2)) (polyMul s (polyMul a.2 a.2)) := fun i => by
      rw [← polyMul_assoc a.2 s a.2 i, polyMul_congr (polyMul_comm a.2 s) (fun _ => rfl) i,
        polyMul_assoc s a.2 a.2 i]
    rw [polyMul_congr (fun _ => rfl) hM k, ← polyMul_assoc s s (polyMul a.2 a.2) k]
  have hCross : polyCoeff (polyMul a.1 (polyMul (polyNeg s) a.2)) k =
      -(polyCoeff (polyMul (polyMul s a.2) a.1) k) := by
    have hNegMid : PolyEq (polyMul (polyNeg s) a.2) (polyNeg (polyMul s a.2)) := fun i => by
      rw [hNegL, polyCoeff_neg]
    rw [polyMul_congr (fun _ => rfl) hNegMid k, hNegR, polyMul_comm a.1 (polyMul s a.2)]
  unfold qrEvalY qrNorm
  rw [polyCoeff_sub, polyCoeff_sub, hL, polyCoeff_add, hR, hR, polyCoeff_add, polyCoeff_add,
    hSa2, hCross]
  calc polyCoeff (polyMul a.1 a.1) k + -(polyCoeff (polyMul (polyMul s a.2) a.1) k) +
        (polyCoeff (polyMul (polyMul s a.2) a.1) k + -(polyCoeff (polyMul (polyMul s s) (polyMul a.2 a.2)) k)) -
        (polyCoeff (polyMul a.1 a.1) k - polyCoeff (polyMul F (polyMul a.2 a.2)) k)
      = -(polyCoeff (polyMul (polyMul s s) (polyMul a.2 a.2)) k +
          -(polyCoeff (polyMul F (polyMul a.2 a.2)) k)) := by ring1
    _ = -0 := by rw [hS0]
    _ = 0 := by ring1

/-- `PolyModZero` propagates across `qrMul` when `s² ≡ F (mod X^N)`. -/
private theorem qrEvalY_mul_polyModZero {N m1 m2 : Nat} {F s : List K}
    (hLe : m1 + m2 ≤ N) (hS : PolyModZero N (polySub (polyMul s s) F))
    {a b : List K × List K}
    (ha : PolyModZero m1 (qrEvalY s a)) (hb : PolyModZero m2 (qrEvalY s b)) :
    PolyModZero (m1 + m2) (qrEvalY s (qrMul F a b)) := by
  intro k hk
  have hMul := qrEvalY_mul_mod (n := N) hS a b k (by omega0)
  rw [polyCoeff_sub] at hMul
  have hProd := polyModZero_mul ha hb k hk
  calc polyCoeff (qrEvalY s (qrMul F a b)) k
      = (polyCoeff (qrEvalY s (qrMul F a b)) k -
          polyCoeff (polyMul (qrEvalY s a) (qrEvalY s b)) k) +
        polyCoeff (polyMul (qrEvalY s a) (qrEvalY s b)) k := by ring1
    _ = 0 + 0 := by rw [hMul, hProd]
    _ = 0 := by ring1

/-- `PolyModZero` propagates across `qrPow` when `s² ≡ F (mod X^N)`. -/
private theorem qrEvalY_pow_polyModZero {N d : Nat} {F s : List K}
    (hS : PolyModZero N (polySub (polyMul s s) F))
    {a : List K × List K} (ha : PolyModZero d (qrEvalY s a)) :
    ∀ q : Nat, q * d ≤ N → PolyModZero (q * d) (qrEvalY s (qrPow F a q))
  | 0, _ => fun k hk => False.elim (by omega0)
  | q + 1, hLe => by
      have hMul : (q + 1) * d = q * d + d := by rw [Nat.succ_mul]
      rw [hMul]
      dsimp only [qrPow]
      exact qrEvalY_mul_polyModZero (by omega0) hS
        (qrEvalY_pow_polyModZero hS ha q (by omega0)) ha

/-- `polyPow (polyScale C (polyXpow d)) q = polyScale (C^q) (polyXpow (q * d))` up to `PolyEq`. -/
private theorem polyPow_scale_Xpow (C : K) (d : Nat) :
    ∀ q : Nat, PolyEq (polyPow (polyScale C (polyXpow d)) q) (polyScale (C ^ q) (polyXpow (q * d)))
  | 0 => fun k => by
      dsimp only [polyPow]
      rw [polyCoeff_scale, pow_zero, one_mul, Nat.zero_mul]; rfl
  | q + 1 => fun k => by
      dsimp only [polyPow]
      rw [polyMul_congr (polyPow_scale_Xpow C d q) (fun _ => rfl) k]
      have hScaleL : ∀ (c : K) (u v : List K) (i : Nat),
          polyCoeff (polyMul (polyScale c u) v) i = c * polyCoeff (polyMul u v) i := fun c u v i => by
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left]
        exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_scale]; ring1)
      have hScaleR : ∀ (c : K) (u v : List K) (i : Nat),
          polyCoeff (polyMul u (polyScale c v)) i = c * polyCoeff (polyMul u v) i := fun c u v i => by
        rw [polyMul_comm, hScaleL, polyMul_comm]
      rw [hScaleL, hScaleR, polyXpow_add (q * d) d k, polyCoeff_scale,
        Nat.succ_mul, pow_succ]
      ring1

/-- Inductive chord-and-tangent witness construction for `k • P₀` (`1 ≤ k`, assuming
`1 • P₀, ..., k • P₀` are all affine): constructs `g_k` in `K[X, Y] / (Y² - F(X))`
with norm `C_k X^k (X - x_k)`, vanishing at `P₀` mod `X^k` (and at `-Q_k`), and when `k ≥ 2`
satisfying `g_k(0, -a₃) ≠ 0`! -/
private theorem exists_chord_witness [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {a1 a2 a3 : K} (hDisc : cubicDisc a2 (a1 * a3) (a3 ^ 2) ≠ 0) (N : Nat) :
    let E : WeierstrassCurve K := ⟨a2, a1 * a3, a3 ^ 2, hDisc⟩
    let P0 : Point E := .affine 0 a3 (by unfold WeierstrassCurve.evalCubic; ring1)
    let F : List K := [a3 ^ 2, a1 * a3, a2, 1]
    let sE : List K := curveHenselPoly a1 a2 a3 N
    ∀ (k : Nat), 1 ≤ k → k ≤ N →
      (∀ j, 1 ≤ j → j ≤ k → Point.nsmul j P0 ≠ .zero) →
      ∃ (xk yk : K) (hOn : yk ^ 2 = E.evalCubic xk) (g : List K × List K) (C : K),
        Point.nsmul k P0 = .affine xk yk hOn ∧
        C ≠ 0 ∧
        PolyEq (qrNorm F g) (polyScale C (polyMul (polyXpow k) [-xk, 1])) ∧
        PolyModZero k (qrEvalY sE g) ∧
        polyEval g.1 xk - yk * polyEval g.2 xk = 0 ∧
        (2 ≤ k → polyCoeff g.1 0 - a3 * polyCoeff g.2 0 ≠ 0) := by
  intro E P0 F sE
  have hOne : (1 : K) ≠ 0 := fun h => hTwo (by calc (2 : K) = 1 + 1 := by ring1
    _ = 0 + 0 := by rw [h]
    _ = 0 := by ring1)
  have ha3 : a3 ≠ 0 := by
    intro h0; apply hDisc; rw [h0]; unfold cubicDisc; ring1
  have h2a3 : 2 * a3 ≠ 0 := ExplicitField.mul_ne_zero hTwo ha3
  have hModSE : PolyModZero N (polySub (polyMul sE sE) F) :=
    curveHenselPoly_sq_mod hTwo ha3 N
  intro k
  induction k with
  | zero => intro h1; exact False.elim (by omega0)
  | succ k ih =>
      intro hk1 hkN hNonZero
      cases k with
      | zero =>
          -- k + 1 = 1: Q₁ = P₀ = (0, a₃), g₁ = ([0, 1], []), C₁ = 1!
          refine ⟨0, a3, (by unfold WeierstrassCurve.evalCubic; ring1), ([0, 1], []), 1,
            rfl, hOne, ?_, ?_, ?_, fun h2 => False.elim (by omega0)⟩
          · intro idx
            unfold qrNorm
            rw [polyCoeff_sub, polyCoeff_scale, polyCoeff_mul_Xpow]
            have h0 : polyCoeff (polyMul F (polyMul [] [])) idx = 0 := by
              dsimp only [polyMul]; rw [polyMul_comm]; dsimp only [polyMul, polyCoeff]
            rw [h0]
            cases idx with
            | zero => rw [ite_eq_right (by omega0)]; dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
            | succ idx =>
              rw [ite_eq_left (by omega0), show idx + 1 - 1 = idx by omega0]
              cases idx with
              | zero => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
              | succ idx =>
                cases idx with
                | zero => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
                | succ idx => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
          · intro idx hlt
            have h0 : idx = 0 := by omega0
            subst h0
            unfold qrEvalY; rw [polyCoeff_add, polyMul_comm]; dsimp only [polyMul, polyCoeff]; ring1
          · dsimp only [polyEval]; ring1
      | succ k =>
          cases k with
          | zero =>
              -- k + 1 = 2: Q₂ = P₀ + P₀ (tangent at P₀)!
              have hP2Eq : Point.nsmul 2 P0 = Point.add P0 P0 := rfl
              have hy20 : a3 + a3 ≠ 0 := by
                intro h0; apply h2a3; calc 2 * a3 = a3 + a3 := by ring1
                  _ = 0 := h0
              set lam1 : K := a1 / 2
              have h2lam1 : 2 * lam1 = a1 := by
                dsimp only [lam1]; calc 2 * (a1 / 2) = a1 / 2 * 2 := by ring1
                  _ = a1 := ExplicitField.div_mul_cancel _ hTwo
              have hLamEq : E.evalDeriv 0 / (2 * a3) = lam1 := by
                apply ExplicitField.eq_of_mul_eq_mul_right h2a3
                rw [ExplicitField.div_mul_cancel _ h2a3]
                unfold WeierstrassCurve.evalDeriv
                calc 3 * 0 ^ 2 + 2 * E.b2 * 0 + E.b4 = a1 * a3 := by dsimp only [E]; ring1
                  _ = (2 * lam1) * a3 := by rw [h2lam1]
                  _ = lam1 * (2 * a3) := by ring1
              set x2 : K := lam1 ^ 2 - a2
              set y2 : K := -(lam1 * x2 + a3)
              have hOn2 : y2 ^ 2 = E.evalCubic x2 := by
                have hT := Point.tangent_onCurve E 0 a3 lam1
                  (by unfold WeierstrassCurve.evalCubic; ring1)
                  (by unfold WeierstrassCurve.evalDeriv; dsimp only [E]
                      calc lam1 * (2 * a3) = (2 * lam1) * a3 := by ring1
                        _ = a1 * a3 := by rw [h2lam1]
                        _ = _ := by ring1)
                have hX : lam1 ^ 2 - E.b2 - 2 * 0 = x2 := by dsimp only [x2, E]; ring1
                have hY : lam1 * (0 - x2) - a3 = y2 := by dsimp only [y2]; ring1
                rw [hX, hY] at hT; exact hT
              have h2Affine : Point.nsmul 2 P0 = .affine x2 y2 hOn2 := by
                rw [hP2Eq]
                dsimp only [P0, Point.add]
                rw [dite_eq_left rfl, dite_eq_right hy20]
                apply Point.affine_ext
                · rw [hLamEq]; dsimp only [x2, E]; ring1
                · rw [hLamEq]; dsimp only [y2, x2, E]; ring1
              have hsE0 : polyCoeff sE 0 = a3 := by
                have h := polyCoeff_curveHenselPoly a1 a2 a3 (a3Ne := ha3) N (k := 0) (by omega0)
                rw [polyCoeff_henselSqrtPoly a1 a2 a3 N 0 (by omega0), pow_zero, mul_one] at h
                exact h.trans (by change a3 * 1 = a3; ring1)
              have hsE1 : polyCoeff sE 1 = lam1 := by
                have h := polyCoeff_curveHenselPoly a1 a2 a3 (a3Ne := ha3) N (k := 1) (by omega0)
                rw [polyCoeff_henselSqrtPoly a1 a2 a3 N 1 (by omega0), pow_one] at h
                have h1 : henselCoeff a1 a2 a3 1 = lam1 := by
                  change (a1 - 0) / 2 = a1 / 2
                  rw [show a1 - 0 = a1 by ring1]
                rw [h1] at h
                apply ExplicitField.eq_of_mul_eq_mul_right ha3
                calc polyCoeff sE 1 * a3 = a3 * lam1 := h
                  _ = lam1 * a3 := by ring1
              refine ⟨x2, y2, hOn2, ([a3, lam1], [-1]), -1, h2Affine,
                (fun h0 => hOne (by calc (1 : K) = -(-1) := by ring1
                  _ = -0 := by rw [h0]
                  _ = 0 := by ring1)), ?_, ?_, ?_, ?_⟩
              · intro idx
                unfold qrNorm
                rw [polyCoeff_sub, polyCoeff_scale, polyCoeff_mul_Xpow]
                cases idx with
                | zero => rw [ite_eq_right (by omega0)]; dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff]; ring1
                | succ idx =>
                  cases idx with
                  | zero =>
                      rw [ite_eq_right (by omega0)]
                      dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff]
                      calc a3 * lam1 + (lam1 * a3 + 0) - (a1 * a3 * (-1 * -1 + 0) + 0)
                          = (2 * lam1 - a1) * a3 := by ring1
                        _ = (a1 - a1) * a3 := by rw [h2lam1]
                        _ = -1 * 0 := by ring1
                  | succ idx =>
                    rw [ite_eq_left (by omega0), show idx + 1 + 1 - 2 = idx by omega0]
                    cases idx with
                    | zero =>
                        dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff, x2]; ring1
                    | succ idx =>
                      cases idx with
                      | zero => dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff]; ring1
                      | succ idx => dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff]; ring1
              · intro idx hlt
                unfold qrEvalY; rw [polyCoeff_add]
                cases idx with
                | zero =>
                    rw [polyCoeff_mul_zero, hsE0]; dsimp only [polyCoeff]; ring1
                | succ idx =>
                  cases idx with
                  | zero =>
                      rw [polyCoeff_mul]; dsimp only [finRangeSum]; rw [hsE0, hsE1]
                      change lam1 + (0 + a3 * polyCoeff [-1] 1 + lam1 * polyCoeff [-1] 0) = 0
                      dsimp only [polyCoeff]; ring1
                  | succ idx => exact False.elim (by omega0)
              · dsimp only [polyEval, y2]; ring1
              · intro _
                dsimp only [polyCoeff]
                have : a3 - a3 * -1 = 2 * a3 := by ring1
                rw [this]; exact h2a3
          | succ m =>
              -- Inductive step: m + 3 = (m + 2) + 1, with k' := m + 2 ≥ 2!
              set k' := m + 2
              have hk'Ge2 : 2 ≤ k' := by dsimp only [k']; omega0
              rcases ih (by omega0) (by omega0) (fun j h1 h2 => hNonZero j h1 (by omega0)) with
                ⟨xk, yk, hOnK, gk, Ck, hQkEq, hCkNe, hNormK, hModK, hEvalK, hNegP0K⟩
              have hNegP0K' : polyCoeff gk.1 0 - a3 * polyCoeff gk.2 0 ≠ 0 := hNegP0K hk'Ge2
              -- Prove xk ≠ 0!
              have hxkNe : xk ≠ 0 := by
                intro hx0
                have hOn0 : yk ^ 2 = a3 ^ 2 := by
                  rw [hOnK, hx0]; unfold WeierstrassCurve.evalCubic; dsimp only [E]; ring1
                have hFact : (yk - a3) * (yk + a3) = 0 := by
                  calc (yk - a3) * (yk + a3) = yk ^ 2 - a3 ^ 2 := by ring1
                    _ = a3 ^ 2 - a3 ^ 2 := by rw [hOn0]
                    _ = 0 := by ring1
                by_cases hyEq : yk = a3
                · -- Q_{k'} = P₀ ⇒ (k' - 1) • P₀ = 𝒪, contradicting hNonZero!
                  have hQP0 : Point.nsmul k' P0 = P0 := by
                    rw [hQkEq]; exact Point.affine_ext hx0 hyEq
                  have hSplit : Point.nsmul k' P0 = Point.add (Point.nsmul (k' - 1) P0) P0 := by
                    have : k' = (k' - 1) + 1 := by omega0
                    rw [this]; rfl
                  rw [hSplit, Point.add_comm] at hQP0
                  have hZero := (Point.add_eq_left_iff hTwo P0 (Point.nsmul (k' - 1) P0)).mp hQP0
                  exact hNonZero (k' - 1) (by omega0) (by omega0) hZero
                · -- yk = -a3 ⇒ Q_{k'} = -P₀ ⇒ (k' + 1) • P₀ = 𝒪, contradicting hNonZero!
                  have hSubNe : yk - a3 ≠ 0 := ExplicitField.sub_ne_zero_of_ne hyEq
                  have hyAdd0 : yk + a3 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_left hSubNe hFact
                  have hQNeg : Point.nsmul k' P0 = P0.neg := by
                    rw [hQkEq]; apply Point.affine_ext hx0
                    calc yk = (yk + a3) - a3 := by ring1
                      _ = 0 - a3 := by rw [hyAdd0]
                      _ = -a3 := by ring1
                  have hNextZero : Point.nsmul (k' + 1) P0 = .zero := by
                    change Point.add (Point.nsmul k' P0) P0 = .zero
                    rw [hQNeg, Point.neg_add_cancel]
                  exact hNonZero (k' + 1) (by omega0) (by omega0) hNextZero
              -- Secant line L = ([a3, lam], [-1]) through P₀ = (0, a₃) and Q_{k'} = (xk, yk)!
              set lam : K := (yk - a3) / xk
              have hLamMul : lam * xk = yk - a3 := ExplicitField.div_mul_cancel _ hxkNe
              have hLamAdd : lam * xk + a3 = yk := by rw [hLamMul]; ring1
              set xNext : K := lam ^ 2 - a2 - xk
              set yNext : K := -(lam * xNext + a3)
              have hLamSym : (a3 - yk) / (0 - xk) = lam := by
                have hNegX : 0 - xk ≠ 0 := by
                  intro h0; apply hxkNe; calc xk = -(0 - xk) := by ring1
                    _ = -0 := by rw [h0]
                    _ = 0 := by ring1
                apply ExplicitField.eq_of_mul_eq_mul_right hNegX
                rw [ExplicitField.div_mul_cancel _ hNegX]
                calc a3 - yk = -(yk - a3) := by ring1
                  _ = -(lam * xk) := by rw [← hLamMul]
                  _ = lam * (0 - xk) := by ring1
              have hOnNext : yNext ^ 2 = E.evalCubic xNext := by
                have hNegX : 0 - xk ≠ 0 := by
                  intro h0; apply hxkNe; calc xk = -(0 - xk) := by ring1
                    _ = -0 := by rw [h0]
                    _ = 0 := by ring1
                have hS := Point.secant_onCurve E xk yk 0 a3 lam hOnK
                  (by unfold WeierstrassCurve.evalCubic; ring1)
                  (by calc lam * (0 - xk) = -(lam * xk) := by ring1
                        _ = -(yk - a3) := by rw [hLamMul]
                        _ = a3 - yk := by ring1) hNegX
                have hX : lam ^ 2 - E.b2 - xk - 0 = xNext := by dsimp only [xNext, E]; ring1
                have hY : lam * (xk - xNext) - yk = yNext := by
                  dsimp only [yNext]
                  calc lam * (xk - xNext) - yk = (lam * xk - yk) - lam * xNext := by ring1
                    _ = ((yk - a3) - yk) - lam * xNext := by rw [hLamMul]
                    _ = -(lam * xNext + a3) := by ring1
                rw [hX, hY] at hS; exact hS
              have hNextAffine : Point.nsmul (k' + 1) P0 = .affine xNext yNext hOnNext := by
                change Point.add (Point.nsmul k' P0) P0 = _
                rw [hQkEq]
                dsimp only [P0, Point.add]
                rw [dite_eq_right hxkNe]
                apply Point.affine_ext
                · rw [hLamSym]; dsimp only [xNext, E]; ring1
                · rw [hLamSym]; dsimp only [yNext, xNext, E]
                  calc lam * (xk - (lam ^ 2 - a2 - xk - 0)) - yk
                      = (lam * xk - yk) - lam * (lam ^ 2 - a2 - xk) := by ring1
                    _ = ((yk - a3) - yk) - lam * (lam ^ 2 - a2 - xk) := by rw [hLamMul]
                    _ = -(lam * (lam ^ 2 - a2 - xk) + a3) := by ring1
              -- Exact norm of L = ([a3, lam], [-1]): -X (X - xk) (X - xNext)!
              set L : List K × List K := ([a3, lam], [-1])
              have hNormL : PolyEq (qrNorm F L)
                  (polyScale (-1) (polyMul (polyXpow 1) (polyMul [-xk, 1] [-xNext, 1]))) := by
                have hLinRel : 2 * lam * a3 - a1 * a3 = -(xk * xNext) := by
                  have hOnK' : yk ^ 2 = xk ^ 3 + a2 * xk ^ 2 + a1 * a3 * xk + a3 ^ 2 := hOnK
                  apply ExplicitField.eq_of_mul_eq_mul_left hxkNe
                  calc xk * (2 * lam * a3 - a1 * a3)
                      = (lam * xk + a3) ^ 2 - (xk ^ 3 + a2 * xk ^ 2 + a1 * a3 * xk + a3 ^ 2) +
                          (xk ^ 3 + a2 * xk ^ 2 - lam ^ 2 * xk ^ 2) := by ring1
                    _ = yk ^ 2 - yk ^ 2 + (xk ^ 3 + a2 * xk ^ 2 - lam ^ 2 * xk ^ 2) := by
                          rw [hLamAdd, ← hOnK']
                    _ = xk * -(xk * xNext) := by dsimp only [xNext]; ring1
                intro idx
                unfold qrNorm L
                rw [polyCoeff_sub, polyCoeff_scale, polyCoeff_mul_Xpow]
                cases idx with
                | zero => rw [ite_eq_right (by omega0)]; dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff]; ring1
                | succ idx =>
                  rw [ite_eq_left (by omega0), show idx + 1 - 1 = idx by omega0]
                  cases idx with
                  | zero =>
                      dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff]
                      calc a3 * lam + (lam * a3 + 0) - (a1 * a3 * (-1 * -1 + 0) + 0)
                          = 2 * lam * a3 - a1 * a3 := by ring1
                        _ = -(xk * xNext) := hLinRel
                        _ = -1 * (-xk * -xNext + 0) := by ring1
                  | succ idx =>
                    cases idx with
                    | zero =>
                        dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff, xNext]; ring1
                    | succ idx =>
                      cases idx with
                      | zero => dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff]; ring1
                      | succ idx => dsimp only [F, polyMul, polyAdd, polyScale, polyCoeff]; ring1
              -- Product M = qrMul F gk L vanishes in both components at xk!
              set M := qrMul F gk L
              have hFAtXk : polyEval F xk = yk ^ 2 := by
                dsimp only [F, polyEval]; rw [hOnK]; unfold WeierstrassCurve.evalCubic; dsimp only [E]; ring1
              have hM1Root : polyEval M.1 xk = 0 := by
                dsimp only [M, qrMul, L]
                rw [polyEval_add, polyEval_mul, polyEval_mul, polyEval_mul, hFAtXk]
                dsimp only [polyEval]
                have hG1 : polyEval gk.1 xk = yk * polyEval gk.2 xk := by
                  calc polyEval gk.1 xk = (polyEval gk.1 xk - yk * polyEval gk.2 xk) + yk * polyEval gk.2 xk := by ring1
                    _ = 0 + yk * polyEval gk.2 xk := by rw [hEvalK]
                    _ = yk * polyEval gk.2 xk := by ring1
                rw [hG1]
                calc yk * polyEval gk.2 xk * (a3 + xk * (lam + xk * 0)) +
                      yk ^ 2 * (polyEval gk.2 xk * (-1 + xk * 0))
                    = yk * polyEval gk.2 xk * ((lam * xk + a3) - yk) := by ring1
                  _ = yk * polyEval gk.2 xk * (yk - yk) := by rw [hLamAdd]
                  _ = 0 := by ring1
              have hM2Root : polyEval M.2 xk = 0 := by
                dsimp only [M, qrMul, L]
                rw [polyEval_add, polyEval_mul, polyEval_mul]
                dsimp only [polyEval]
                have hG1 : polyEval gk.1 xk = yk * polyEval gk.2 xk := by
                  calc polyEval gk.1 xk = (polyEval gk.1 xk - yk * polyEval gk.2 xk) + yk * polyEval gk.2 xk := by ring1
                    _ = 0 + yk * polyEval gk.2 xk := by rw [hEvalK]
                    _ = yk * polyEval gk.2 xk := by ring1
                rw [hG1]
                calc yk * polyEval gk.2 xk * (-1 + xk * 0) +
                      polyEval gk.2 xk * (a3 + xk * (lam + xk * 0))
                    = polyEval gk.2 xk * ((lam * xk + a3) - yk) := by ring1
                  _ = polyEval gk.2 xk * (yk - yk) := by rw [hLamAdd]
                  _ = 0 := by ring1
              set gNext : List K × List K := (polyDivLinear xk M.1, polyDivLinear xk M.2)
              have hM1Fac : PolyEq M.1 (polyMul [-xk, 1] gNext.1) := polyEq_linear_mul_div hM1Root
              have hM2Fac : PolyEq M.2 (polyMul [-xk, 1] gNext.2) := polyEq_linear_mul_div hM2Root
              have hCNextNe : -Ck ≠ 0 := fun h0 => hCkNe (by calc Ck = -(-Ck) := by ring1
                _ = -0 := by rw [h0]
                _ = 0 := by ring1)
              have hsE0 : polyCoeff sE 0 = a3 := by
                have h := polyCoeff_curveHenselPoly a1 a2 a3 (a3Ne := ha3) N (k := 0) (by omega0)
                rw [polyCoeff_henselSqrtPoly a1 a2 a3 N 0 (by omega0), pow_zero, mul_one] at h
                exact h.trans (by change a3 * 1 = a3; ring1)
              refine ⟨xNext, yNext, hOnNext, gNext, -Ck, hNextAffine, hCNextNe, ?_, ?_, ?_, ?_⟩
              · -- 1. qrNorm F gNext = (-Ck) * X^{k'+1} * (X - xNext) by cancelling (X - xk)²!
                have hScaleL : ∀ (c : K) (u v : List K),
                    PolyEq (polyMul (polyScale c u) v) (polyScale c (polyMul u v)) := fun c u v i => by
                  rw [polyCoeff_scale, polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left]
                  exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_scale]; ring1)
                have hScaleR : ∀ (c : K) (u v : List K),
                    PolyEq (polyMul u (polyScale c v)) (polyScale c (polyMul u v)) := fun c u v i => by
                  rw [polyMul_comm, hScaleL, polyCoeff_scale, polyCoeff_scale, polyMul_comm]
                have hMid : ∀ (u v w : List K), PolyEq (polyMul u (polyMul v w)) (polyMul v (polyMul u w)) :=
                  fun u v w i => by
                    rw [← polyMul_assoc u v w i, polyMul_congr (polyMul_comm u v) (fun _ => rfl) i,
                      polyMul_assoc v u w i]
                have hSqEq : PolyEq (polyMul [-xk, 1] (polyMul [-xk, 1] (qrNorm F gNext)))
                    (polyMul [-xk, 1] (polyMul [-xk, 1]
                      (polyScale (-Ck) (polyMul (polyXpow (k' + 1)) [-xNext, 1])))) := by
                  intro idx
                  rw [← polyMul_assoc [-xk, 1] [-xk, 1] (qrNorm F gNext) idx,
                    ← qrNorm_mul_scalar F [-xk, 1] gNext idx,
                    ← qrNorm_congr hM1Fac hM2Fac idx,
                    qrNorm_mul F gk L idx,
                    polyMul_congr hNormK hNormL idx,
                    hScaleL Ck _ _ idx, polyCoeff_scale, hScaleR (-1) _ _ idx, polyCoeff_scale]
                  -- Rearrange (X^{k'} (X - xk)) * (X^1 ((X - xk) (X - xNext)))
                  -- to (X - xk) * ((X - xk) * (X^{k'+1} (X - xNext)))!
                  have hRearr : PolyEq (polyMul (polyMul (polyXpow k') [-xk, 1])
                        (polyMul (polyXpow 1) (polyMul [-xk, 1] [-xNext, 1])))
                      (polyMul [-xk, 1] (polyMul [-xk, 1] (polyMul (polyXpow (k' + 1)) [-xNext, 1]))) := by
                    intro i
                    rw [polyMul_assoc (polyXpow k') [-xk, 1] _ i,
                      polyMul_congr (fun _ => rfl) (hMid [-xk, 1] (polyXpow 1) _) i,
                      ← polyMul_assoc (polyXpow k') (polyXpow 1) _ i,
                      polyMul_congr (polyXpow_add k' 1) (fun _ => rfl) i,
                      hMid (polyXpow (k' + 1)) [-xk, 1] _ i,
                      polyMul_congr (fun _ => rfl) (hMid (polyXpow (k' + 1)) [-xk, 1] [-xNext, 1]) i]
                  rw [hRearr idx]
                  rw [polyMul_congr (fun _ => rfl) (hScaleR (-Ck) [-xk, 1] _) idx,
                    hScaleR (-Ck) [-xk, 1] _ idx, polyCoeff_scale]
                  ring1
                exact polyMul_linear_cancel xk (polyMul_linear_cancel xk hSqEq)
              · -- 2. PolyModZero (k' + 1) (qrEvalY sE gNext)!
                have hModL : PolyModZero 1 (qrEvalY sE L) := by
                  intro idx hlt
                  have h0 : idx = 0 := by omega0
                  subst h0
                  unfold qrEvalY L; rw [polyCoeff_add, polyCoeff_mul_zero, hsE0]
                  dsimp only [polyCoeff]; ring1
                have hModM : PolyModZero (k' + 1) (qrEvalY sE M) :=
                  qrEvalY_mul_polyModZero (by omega0) hModSE hModK hModL
                have hEvalFac : PolyEq (qrEvalY sE M) (polyMul [-xk, 1] (qrEvalY sE gNext)) := by
                  intro idx
                  rw [qrEvalY_congr (b := (polyMul [-xk, 1] gNext.1, polyMul [-xk, 1] gNext.2)) hM1Fac hM2Fac idx]
                  unfold qrEvalY
                  rw [polyMul_comm [-xk, 1], polyMul_add_right, polyCoeff_add, polyCoeff_add,
                    polyMul_comm gNext.1, polyMul_comm (polyMul sE gNext.2),
                    ← polyMul_assoc [-xk, 1] sE gNext.2 idx,
                    polyMul_congr (polyMul_comm [-xk, 1] sE) (fun _ => rfl) idx,
                    polyMul_assoc sE [-xk, 1] gNext.2 idx]
                have hUnit : polyCoeff [-xk, 1] 0 ≠ 0 := by
                  dsimp only [polyCoeff]
                  intro h0; apply hxkNe; calc xk = -(-xk) := by ring1
                    _ = -0 := by rw [h0]
                    _ = 0 := by ring1
                exact polyModZero_of_mul_unit hUnit (fun idx hlt => by rw [← hEvalFac idx]; exact hModM idx hlt)
              · -- 3. polyEval gNext.1 xNext - yNext * polyEval gNext.2 xNext = 0!
                by_cases hxEq : xNext = xk
                · -- Tangent/double-x case: xNext = xk, so yNext = -yk!
                  have hyNeg : yNext = -yk := by
                    have hSq : (yNext - yk) * (yNext + yk) = 0 := by
                      calc (yNext - yk) * (yNext + yk) = yNext ^ 2 - yk ^ 2 := by ring1
                        _ = E.evalCubic xNext - E.evalCubic xk := by rw [hOnNext, hOnK]
                        _ = 0 := by rw [hxEq]; ring1
                    by_cases hSub0 : yNext = yk
                    · have hSame : (Point.affine xNext yNext hOnNext) = (.affine xk yk hOnK) :=
                        Point.affine_ext hxEq hSub0
                      have hAdd := hNextAffine.trans (hSame.trans hQkEq.symm)
                      change Point.add (Point.nsmul k' P0) P0 = Point.nsmul k' P0 at hAdd
                      have hP0Zero := (Point.add_eq_left_iff hTwo (Point.nsmul k' P0) P0).mp hAdd
                      exact False.elim (hNonZero 1 (by omega0) (by omega0) hP0Zero)
                    · have hAdd0 := ExplicitField.eq_zero_of_mul_eq_zero_left
                        (ExplicitField.sub_ne_zero_of_ne hSub0) hSq
                      calc yNext = (yNext + yk) - yk := by ring1
                        _ = 0 - yk := by rw [hAdd0]
                        _ = -yk := by ring1
                  rw [hxEq, hyNeg]
                  -- Exact algebraic identity: M.1 + yk M.2 = (X - xk) * R where R(xk) = 0!
                  set R1 := polyScale lam gk.1
                  set R2 := polyMul (polySub (polyScale (-lam) [a3, lam]) [0, -xk, 1]) gk.2
                  have hIdent : PolyEq (polyMul [-xk, 1] (polyAdd gNext.1 (polyScale yk gNext.2)))
                      (polyMul [-xk, 1] (polyAdd R1 R2)) := by
                    have hLHS : PolyEq (polyMul [-xk, 1] (polyAdd gNext.1 (polyScale yk gNext.2)))
                        (polyAdd M.1 (polyScale yk M.2)) := by
                      intro idx
                      rw [polyMul_comm, polyMul_add_right, polyCoeff_add, polyCoeff_add,
                        polyMul_comm gNext.1, ← hM1Fac idx, polyCoeff_scale]
                      have hSc : polyCoeff (polyMul (polyScale yk gNext.2) [-xk, 1]) idx =
                          yk * polyCoeff (polyMul [-xk, 1] gNext.2) idx := by
                        rw [polyMul_comm (polyScale yk gNext.2), polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left]
                        exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_scale]; ring1)
                      rw [hSc, ← hM2Fac idx]
                    have hCoef1 : PolyEq (polyMul [-xk, 1] (polyScale lam gk.1))
                        (polyMul gk.1 (polyAdd [a3, lam] [-yk])) := by
                      intro idx
                      have hLin : PolyEq (polyScale lam [-xk, 1]) (polyAdd [a3, lam] [-yk]) := by
                        intro j; rw [polyCoeff_scale, polyCoeff_add]
                        cases j with
                        | zero => dsimp only [polyCoeff]; calc lam * -xk = -(lam * xk) := by ring1
                            _ = -(yk - a3) := by rw [hLamMul]
                            _ = a3 + -yk := by ring1
                        | succ j =>
                          cases j with
                          | zero => dsimp only [polyCoeff]; ring1
                          | succ j => dsimp only [polyCoeff]; ring1
                      rw [polyMul_comm [-xk, 1], polyCoeff_mul, polyCoeff_mul]
                      have hSc : polyCoeff (polyMul (polyScale lam gk.1) [-xk, 1]) idx =
                          polyCoeff (polyMul gk.1 (polyScale lam [-xk, 1])) idx := by
                        rw [polyCoeff_mul, polyCoeff_mul]
                        exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_scale, polyCoeff_scale]; ring1)
                      rw [← polyCoeff_mul, hSc, polyMul_congr (fun _ => rfl) hLin idx, polyCoeff_mul]
                    have hCoef2 : PolyEq (polyMul [-xk, 1] (polySub (polyScale (-lam) [a3, lam]) [0, -xk, 1]))
                        (polySub (polyScale yk [a3, lam]) F) := by
                      have hNormL' : PolyEq (polySub (polyMul [a3, lam] [a3, lam]) F)
                          (polyMul [-xk, 1] ([0, xk, -1] : List K)) := by
                        intro j
                        have hL' := hNormL j
                        unfold qrNorm L at hL'
                        have hF1 : polyCoeff (polyMul F (polyMul ([(-1 : K)]) [(-1 : K)])) j = polyCoeff F j := by
                          have hSq1 : PolyEq (polyMul ([(-1 : K)]) [(-1 : K)]) ([1] : List K) := fun i => by
                            cases i with
                            | zero => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
                            | succ i => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]
                          rw [polyMul_congr (fun _ => rfl) hSq1 j, polyMul_comm, polyMul_one_left]
                        rw [polyCoeff_sub] at hL' ⊢
                        rw [hF1, polyCoeff_scale, polyCoeff_mul_Xpow, hxEq] at hL'
                        rw [hL']
                        cases j with
                        | zero =>
                            rw [ite_eq_right (by omega0)]
                            dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
                        | succ j =>
                          rw [ite_eq_left (by omega0), show j + 1 - 1 = j by omega0]
                          cases j with
                          | zero => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
                          | succ j =>
                            cases j with
                            | zero => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
                            | succ j =>
                              cases j with
                              | zero => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
                              | succ j => dsimp only [polyMul, polyAdd, polyScale, polyCoeff]; ring1
                      intro j
                      have hN := hNormL' j
                      rw [polyCoeff_sub] at hN ⊢
                      have hSubF : polyCoeff F j = polyCoeff (polyMul [a3, lam] [a3, lam]) j -
                          polyCoeff (polyMul [-xk, 1] ([0, xk, -1] : List K)) j := by
                        calc polyCoeff F j = polyCoeff (polyMul [a3, lam] [a3, lam]) j -
                              (polyCoeff (polyMul [a3, lam] [a3, lam]) j - polyCoeff F j) := by ring1
                          _ = _ := by rw [hN]
                      rw [hSubF]
                      cases j with
                      | zero =>
                          dsimp only [polySub, polyNeg, polyMul, polyAdd, polyScale, polyCoeff]
                          calc -xk * (-lam * a3 + -0) + 0 = (lam * xk) * a3 := by ring1
                            _ = (yk - a3) * a3 := by rw [hLamMul]
                            _ = yk * a3 - (a3 * a3 + 0 - (-xk * 0 + 0)) := by ring1
                      | succ j =>
                        cases j with
                        | zero =>
                            dsimp only [polySub, polyNeg, polyMul, polyAdd, polyScale, polyCoeff]
                            calc -xk * (-lam * lam + -(-xk)) + (1 * (-lam * a3 + -0) + 0)
                                = lam * (lam * xk) - xk * xk - lam * a3 := by ring1
                              _ = lam * (yk - a3) - xk * xk - lam * a3 := by rw [hLamMul]
                              _ = yk * lam - (a3 * lam + (lam * a3 + 0) - (-xk * xk + (1 * 0 + 0))) := by ring1
                        | succ j =>
                          cases j with
                          | zero => dsimp only [polySub, polyNeg, polyMul, polyAdd, polyScale, polyCoeff]; ring1
                          | succ j =>
                            cases j with
                            | zero => dsimp only [polySub, polyNeg, polyMul, polyAdd, polyScale, polyCoeff]; ring1
                            | succ j => dsimp only [polySub, polyNeg, polyMul, polyAdd, polyScale, polyCoeff]; ring1
                    intro idx
                    rw [hLHS idx]
                    rw [polyMul_comm [-xk, 1] (polyAdd R1 R2), polyMul_add_right, polyCoeff_add, polyCoeff_add,
                      polyMul_comm R1, polyMul_comm R2]
                    dsimp only [R1, R2]
                    rw [hCoef1 idx, ← polyMul_assoc [-xk, 1] _ gk.2 idx,
                      polyMul_congr hCoef2 (fun _ => rfl) idx]
                    dsimp only [M, qrMul, L]
                    rw [polyCoeff_add, polyCoeff_scale, polyCoeff_add]
                    have hNeg1 : ∀ (u : List K) (i : Nat), polyCoeff (polyMul u [-1]) i = -(polyCoeff u i) := by
                      intro u i; rw [polyMul_comm, polyCoeff_mul]
                      cases i with
                      | zero => dsimp only [finRangeSum, polyCoeff]; ring1
                      | succ i =>
                          rw [finRangeSum_succ_shift]; dsimp only [polyCoeff]
                          have hRest : finRangeSum (fun j => (0 : K) * polyCoeff u (i + 1 - (j + 1))) (i + 1) = 0 := by
                            calc _ = finRangeSum (fun _ => (0 : K)) (i + 1) :=
                                  finRangeSum_congr _ (fun j _ => by ring1)
                              _ = 0 := finRangeSum_zero_fn _
                          rw [hRest, show i + 1 - 0 = i + 1 by omega0]; ring1
                    have hG1R : polyCoeff (polyMul gk.1 (polyAdd [a3, lam] [-yk])) idx =
                        polyCoeff (polyMul gk.1 [a3, lam]) idx - yk * polyCoeff gk.1 idx := by
                      rw [polyMul_comm, polyMul_add_right, polyCoeff_add, polyMul_comm [a3, lam], polyMul_comm [-yk]]
                      have hC : polyCoeff (polyMul [-yk] gk.1) idx = -yk * polyCoeff gk.1 idx := by
                        dsimp only [polyMul]; rw [polyCoeff_add, polyCoeff_scale]
                        cases idx with
                        | zero => dsimp only [polyCoeff]; ring1
                        | succ idx => dsimp only [polyCoeff]; ring1
                      rw [polyMul_comm gk.1 [-yk], hC]; ring1
                    have hG2R : polyCoeff (polyMul (polySub (polyScale yk [a3, lam]) F) gk.2) idx =
                        yk * polyCoeff (polyMul gk.2 [a3, lam]) idx - polyCoeff (polyMul F gk.2) idx := by
                      unfold polySub
                      rw [polyMul_add_right, polyCoeff_add]
                      have hSc : polyCoeff (polyMul (polyScale yk [a3, lam]) gk.2) idx =
                          yk * polyCoeff (polyMul gk.2 [a3, lam]) idx := by
                        rw [polyMul_comm (polyScale yk [a3, lam]), polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left]
                        exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_scale]; ring1)
                      have hNg : polyCoeff (polyMul (polyNeg F) gk.2) idx = -(polyCoeff (polyMul F gk.2) idx) := by
                        rw [polyCoeff_mul, polyCoeff_mul]
                        calc finRangeSum (fun j => polyCoeff (polyNeg F) j * polyCoeff gk.2 (idx - j)) (idx + 1)
                            = finRangeSum (fun j => (-1 : K) * (polyCoeff F j * polyCoeff gk.2 (idx - j))) (idx + 1) :=
                                finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
                          _ = (-1 : K) * finRangeSum (fun j => polyCoeff F j * polyCoeff gk.2 (idx - j)) (idx + 1) :=
                                finRangeSum_mul_left _ _ _
                          _ = _ := by ring1
                      rw [hSc, hNg]; ring1
                    have hFG2 : polyCoeff (polyMul F (polyMul gk.2 [-1])) idx = -(polyCoeff (polyMul F gk.2) idx) := by
                      have hEq : PolyEq (polyMul gk.2 [-1]) (polyNeg gk.2) := fun i => by
                        rw [hNeg1, polyCoeff_neg]
                      rw [polyMul_congr (fun _ => rfl) hEq idx, polyMul_comm, polyCoeff_mul, polyCoeff_mul]
                      calc finRangeSum (fun j => polyCoeff (polyNeg gk.2) j * polyCoeff F (idx - j)) (idx + 1)
                          = finRangeSum (fun j => (-1 : K) * (polyCoeff gk.2 j * polyCoeff F (idx - j))) (idx + 1) :=
                              finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
                        _ = (-1 : K) * finRangeSum (fun j => polyCoeff gk.2 j * polyCoeff F (idx - j)) (idx + 1) :=
                              finRangeSum_mul_left _ _ _
                        _ = -(polyCoeff (polyMul gk.2 F) idx) := by rw [polyCoeff_mul]; ring1
                        _ = -(polyCoeff (polyMul F gk.2) idx) := by rw [polyMul_comm]
                        _ = -finRangeSum (fun j => polyCoeff F j * polyCoeff gk.2 (idx - j)) (idx + 1) := by
                              rw [polyCoeff_mul]
                    rw [hFG2, hNeg1 gk.1 idx, hG1R, hG2R]; ring1
                  have hCancel := polyMul_linear_cancel xk hIdent
                  have hEv := polyEval_congr hCancel xk
                  rw [polyEval_add, polyEval_scale, polyEval_add] at hEv
                  dsimp only [R1, R2] at hEv
                  rw [polyEval_scale, polyEval_mul, polyEval_sub, polyEval_scale] at hEv
                  dsimp only [polyEval] at hEv
                  calc polyEval gNext.1 xk - (-yk) * polyEval gNext.2 xk
                      = polyEval gNext.1 xk + yk * polyEval gNext.2 xk := by ring1
                    _ = lam * polyEval gk.1 xk +
                          (-lam * (a3 + xk * (lam + xk * 0)) - (0 + xk * (-xk + xk * (1 + xk * 0)))) *
                            polyEval gk.2 xk := hEv
                    _ = lam * polyEval gk.1 xk - lam * (lam * xk + a3) * polyEval gk.2 xk := by ring1
                    _ = lam * polyEval gk.1 xk - lam * yk * polyEval gk.2 xk := by rw [hLamAdd]
                    _ = lam * (polyEval gk.1 xk - yk * polyEval gk.2 xk) := by ring1
                    _ = lam * 0 := by rw [hEvalK]
                    _ = 0 := by ring1
                · -- Distinct xNext ≠ xk: evaluate M.1 - yNext * M.2 at xNext!
                  have hDiffNe : xNext - xk ≠ 0 := ExplicitField.sub_ne_zero_of_ne hxEq
                  have hFAtNext : polyEval F xNext = yNext ^ 2 := by
                    dsimp only [F, polyEval]; rw [hOnNext]; unfold WeierstrassCurve.evalCubic; dsimp only [E]; ring1
                  have hLamNext : a3 + xNext * (lam + xNext * 0) = -yNext := by
                    dsimp only [yNext]; ring1
                  have hMEval : polyEval M.1 xNext - yNext * polyEval M.2 xNext = 0 := by
                    dsimp only [M, qrMul, L]
                    rw [polyEval_add, polyEval_add, polyEval_mul, polyEval_mul, polyEval_mul, polyEval_mul,
                      polyEval_mul, hFAtNext]
                    dsimp only [polyEval]
                    rw [hLamNext]; ring1
                  have hFacEval : (xNext - xk) * (polyEval gNext.1 xNext - yNext * polyEval gNext.2 xNext) = 0 := by
                    have h1 := polyEval_congr hM1Fac xNext
                    have h2 := polyEval_congr hM2Fac xNext
                    rw [polyEval_mul] at h1 h2
                    dsimp only [polyEval] at h1 h2
                    calc (xNext - xk) * (polyEval gNext.1 xNext - yNext * polyEval gNext.2 xNext)
                        = (-xk + xNext * (1 + xNext * 0)) * polyEval gNext.1 xNext -
                            yNext * ((-xk + xNext * (1 + xNext * 0)) * polyEval gNext.2 xNext) := by ring1
                      _ = polyEval M.1 xNext - yNext * polyEval M.2 xNext := by rw [← h1, ← h2]
                      _ = 0 := hMEval
                  exact ExplicitField.eq_zero_of_mul_eq_zero_left hDiffNe hFacEval
              · -- 4. gNext(0, -a₃) ≠ 0!
                intro _
                have hM0 : polyCoeff M.1 0 - a3 * polyCoeff M.2 0 =
                    2 * a3 * (polyCoeff gk.1 0 - a3 * polyCoeff gk.2 0) := by
                  dsimp only [M, qrMul, L, F]
                  rw [polyCoeff_add, polyCoeff_add, polyCoeff_mul_zero, polyCoeff_mul_zero,
                    polyCoeff_mul_zero, polyCoeff_mul_zero, polyCoeff_mul_zero]
                  dsimp only [polyCoeff]; ring1
                have hFac0 : -xk * (polyCoeff gNext.1 0 - a3 * polyCoeff gNext.2 0) =
                    2 * a3 * (polyCoeff gk.1 0 - a3 * polyCoeff gk.2 0) := by
                  have h1 := hM1Fac 0
                  have h2 := hM2Fac 0
                  rw [polyCoeff_mul] at h1 h2
                  dsimp only [finRangeSum, polyCoeff] at h1 h2
                  calc -xk * (polyCoeff gNext.1 0 - a3 * polyCoeff gNext.2 0)
                      = (0 + -xk * polyCoeff gNext.1 0) - a3 * (0 + -xk * polyCoeff gNext.2 0) := by ring1
                    _ = polyCoeff M.1 0 - a3 * polyCoeff M.2 0 := by rw [← h1, ← h2]
                    _ = _ := hM0
                intro h0
                rw [h0, mul_zero] at hFac0
                exact ExplicitField.mul_ne_zero h2a3 hNegP0K' hFac0.symm

/-- **Unconditional Cayley 1853 Determinant Equivalence**:
for ANY smooth pencil elliptic curve `E : Y² = X³ + a₂ X² + a₁ a₃ X + a₃²` over an arbitrary
explicit field `K` with `(2 : K) ≠ 0`, `P₀ = (0, a₃)`, and ANY `n ≥ 3`:
`Point.nsmul n P₀ = .zero ↔ cayleyDet a₁ a₂ a₃ n = 0`! -/
theorem nsmul_eq_zero_iff_cayleyDet_eq_zero [DecidableEq K] (hTwo : (2 : K) ≠ 0)
    {a1 a2 a3 : K} (hDisc : cubicDisc a2 (a1 * a3) (a3 ^ 2) ≠ 0) {n : Nat} (hn : 3 ≤ n) :
    let E : WeierstrassCurve K := ⟨a2, a1 * a3, a3 ^ 2, hDisc⟩
    let P0 : Point E := .affine 0 a3 (by unfold WeierstrassCurve.evalCubic; ring1)
    Point.nsmul n P0 = .zero ↔ cayleyDet a1 a2 a3 n = 0 := by
  intro E P0
  have hOne : (1 : K) ≠ 0 := fun h => hTwo (by calc (2 : K) = 1 + 1 := by ring1
    _ = 0 + 0 := by rw [h]
    _ = 0 := by ring1)
  have ha3 : a3 ≠ 0 := by
    intro h0; apply hDisc; rw [h0]; unfold cubicDisc; ring1
  have h2a3 : 2 * a3 ≠ 0 := ExplicitField.mul_ne_zero hTwo ha3
  -- P₀ never has order 1 or 2!
  have h1Ne : Point.nsmul 1 P0 ≠ .zero := by
    intro h; change P0 = .zero at h; dsimp only [P0] at h; cases h
  have h2Ne : Point.nsmul 2 P0 ≠ .zero := by
    intro h
    change Point.add P0 P0 = .zero at h
    dsimp only [P0, Point.add] at h
    rw [dite_eq_left rfl] at h
    have hy20 : a3 + a3 ≠ 0 := fun h0 => h2a3 (by calc 2 * a3 = a3 + a3 := by ring1
      _ = 0 := h0)
    rw [dite_eq_right hy20] at h; cases h
  set F : List K := [a3 ^ 2, a1 * a3, a2, 1]
  set sE : List K := curveHenselPoly a1 a2 a3 n
  have hModSE : PolyModZero n (polySub (polyMul sE sE) F) :=
    curveHenselPoly_sq_mod hTwo ha3 n
  have hsE0 : polyCoeff sE 0 = a3 := by
    have h := polyCoeff_curveHenselPoly a1 a2 a3 (a3Ne := ha3) n (k := 0) (by omega0)
    rw [polyCoeff_henselSqrtPoly a1 a2 a3 n 0 (by omega0), pow_zero, mul_one] at h
    exact h.trans (by change a3 * 1 = a3; ring1)
  -- Helper: from a chord witness b with N(b) = C_b X^n (X - x_r) and PolyModZero n (qrEvalY sE b),
  -- cayleyDet a1 a2 a3 n = 0 is impossible (degree-1 norm obstruction)!
  have hObstruct : ∀ (b : List K × List K) (Cb xr : K), Cb ≠ 0 →
      PolyEq (qrNorm F b) (polyScale Cb (polyMul (polyXpow n) [-xr, 1])) →
      PolyModZero n (qrEvalY sE b) →
      cayleyDet a1 a2 a3 n ≠ 0 := by
    intro b Cb xr hCbNe hNormB hModB hDet0
    have hPoly := (cayleyDet_eq_zero_iff_hasPolyNorm hTwo ha3 hn).mp hDet0
    rcases (hasPolyNorm_iff_curveNorm hTwo ha3 hn).mp hPoly with ⟨U, V, C, hCNe, hV0Ne, hU0V0, hNormH⟩
    set h : List K × List K := (U, polyNeg V)
    -- Boost qrEvalY sE h to vanish mod X^n via qrEvalY sE h * qrEvalY (-sE) h ≡ qrNorm F h = C X^n!
    have hProdMod : PolyModZero n (polyMul (qrEvalY (polyNeg sE) h) (qrEvalY sE h)) := by
      intro k hk
      have hRel := qrEvalY_mul_conj_mod hModSE h k hk
      rw [polyCoeff_sub, hNormH k, polyCoeff_scale, polyCoeff_Xpow, ite_eq_right (by omega0), mul_zero] at hRel
      rw [polyMul_comm]
      calc polyCoeff (polyMul (qrEvalY sE h) (qrEvalY (polyNeg sE) h)) k
          = polyCoeff (polyMul (qrEvalY sE h) (qrEvalY (polyNeg sE) h)) k - 0 := by ring1
        _ = 0 := hRel
    have hUnitH : polyCoeff (qrEvalY (polyNeg sE) h) 0 ≠ 0 := by
      unfold qrEvalY h
      rw [polyCoeff_add, polyCoeff_mul]
      dsimp only [finRangeSum]
      rw [polyCoeff_neg, polyCoeff_neg, hsE0, hU0V0]
      have : a3 * polyCoeff V 0 + (0 + -a3 * -polyCoeff V 0) = 2 * a3 * polyCoeff V 0 := by ring1
      rw [this]; exact ExplicitField.mul_ne_zero h2a3 hV0Ne
    have hModH : PolyModZero n (qrEvalY sE h) := polyModZero_of_mul_unit hUnitH hProdMod
    -- Form W := qrMul F h (conj b)!
    set bConj : List K × List K := (b.1, polyNeg b.2)
    set W := qrMul F h bConj
    have hModWPlus : PolyModZero n (qrEvalY sE W) := by
      have := qrEvalY_mul_polyModZero (m1 := n) (m2 := 0) (a := h) (b := bConj) (by omega0) hModSE hModH
        (fun _ h0 => False.elim (by omega0))
      intro k hk; exact this k (by omega0)
    have hModSEneg : PolyModZero n (polySub (polyMul (polyNeg sE) (polyNeg sE)) F) := by
      intro k hk
      have hSq : polyCoeff (polyMul (polyNeg sE) (polyNeg sE)) k = polyCoeff (polyMul sE sE) k := by
        rw [polyCoeff_mul, polyCoeff_mul]
        exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg, polyCoeff_neg]; ring1)
      rw [polyCoeff_sub, hSq]
      have h0 := hModSE k hk; rw [polyCoeff_sub] at h0; exact h0
    have hModBConj : PolyModZero n (qrEvalY (polyNeg sE) bConj) := by
      intro k hk
      have hEq : polyCoeff (qrEvalY (polyNeg sE) bConj) k = polyCoeff (qrEvalY sE b) k := by
        unfold qrEvalY bConj
        rw [polyCoeff_add, polyCoeff_add, polyCoeff_mul, polyCoeff_mul]
        congr 1
        exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg, polyCoeff_neg]; ring1)
      rw [hEq]; exact hModB k hk
    have hModWMinus : PolyModZero n (qrEvalY (polyNeg sE) W) := by
      have := qrEvalY_mul_polyModZero (m1 := 0) (m2 := n) (a := h) (b := bConj) (by omega0) hModSEneg
        (fun _ h0 => False.elim (by omega0)) hModBConj
      intro k hk; exact this k (by omega0)
    -- Add & subtract to get PolyModZero n W.1 and PolyModZero n W.2!
    have hModW1 : PolyModZero n W.1 := by
      intro k hk
      have hp := hModWPlus k hk
      have hm := hModWMinus k hk
      unfold qrEvalY at hp hm
      rw [polyCoeff_add] at hp hm
      have hNegMul : polyCoeff (polyMul (polyNeg sE) W.2) k = -(polyCoeff (polyMul sE W.2) k) := by
        rw [polyCoeff_mul, polyCoeff_mul]
        calc finRangeSum (fun j => polyCoeff (polyNeg sE) j * polyCoeff W.2 (k - j)) (k + 1)
            = finRangeSum (fun j => (-1 : K) * (polyCoeff sE j * polyCoeff W.2 (k - j))) (k + 1) :=
                finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg]; ring1)
          _ = (-1 : K) * finRangeSum (fun j => polyCoeff sE j * polyCoeff W.2 (k - j)) (k + 1) :=
                finRangeSum_mul_left _ _ _
          _ = _ := by ring1
      rw [hNegMul] at hm
      apply ExplicitField.eq_zero_of_mul_eq_zero_left hTwo
      calc 2 * polyCoeff W.1 k = (polyCoeff W.1 k + polyCoeff (polyMul sE W.2) k) +
            (polyCoeff W.1 k + -(polyCoeff (polyMul sE W.2) k)) := by ring1
        _ = 0 + 0 := by rw [hp, hm]
        _ = 0 := by ring1
    have hModW2 : PolyModZero n W.2 := by
      have hMulSE : PolyModZero n (polyMul sE W.2) := by
        intro k hk
        have hp := hModWPlus k hk
        unfold qrEvalY at hp; rw [polyCoeff_add, hModW1 k hk] at hp
        calc polyCoeff (polyMul sE W.2) k = 0 + polyCoeff (polyMul sE W.2) k := by ring1
          _ = 0 := hp
      exact polyModZero_of_mul_unit (by rw [hsE0]; exact ha3) hMulSE
    -- Divide W by X^n to get w with qrNorm F w = (C * Cb) (X - xr), contradicting cubic_norm_degree_laws!
    set w : List K × List K := (polyDrop n W.1, polyDrop n W.2)
    have hW1Fac : PolyEq W.1 (polyMul (polyXpow n) w.1) := polyEq_Xpow_mul_drop hModW1
    have hW2Fac : PolyEq W.2 (polyMul (polyXpow n) w.2) := polyEq_Xpow_mul_drop hModW2
    have hNormW : PolyEq (qrNorm F W) (polyMul (polyXpow (n + n)) (qrNorm F w)) := by
      intro k
      rw [qrNorm_congr (b := (polyMul (polyXpow n) w.1, polyMul (polyXpow n) w.2)) hW1Fac hW2Fac k,
        qrNorm_mul_scalar F (polyXpow n) w k,
        polyMul_congr (polyXpow_add n n) (fun _ => rfl) k]
    have hNormBConj : PolyEq (qrNorm F bConj) (qrNorm F b) := fun k => by
      unfold qrNorm bConj
      rw [polyCoeff_sub, polyCoeff_sub]
      congr 1
      apply polyMul_congr (fun _ => rfl) _ k
      intro i; rw [polyCoeff_mul, polyCoeff_mul]
      exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_neg, polyCoeff_neg]; ring1)
    have hNormWRHS : PolyEq (qrNorm F W) (polyMul (polyXpow (n + n)) (polyScale (C * Cb) [-xr, 1])) := by
      intro k
      have hScaleL : ∀ (c : K) (u v : List K) (i : Nat),
          polyCoeff (polyMul (polyScale c u) v) i = c * polyCoeff (polyMul u v) i := fun c u v i => by
        rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left]
        exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_scale]; ring1)
      have hScaleR : ∀ (c : K) (u v : List K) (i : Nat),
          polyCoeff (polyMul u (polyScale c v)) i = c * polyCoeff (polyMul u v) i := fun c u v i => by
        rw [polyMul_comm, hScaleL, polyMul_comm]
      rw [qrNorm_mul F h bConj k, polyMul_congr hNormH (fun i => (hNormBConj i).trans (hNormB i)) k,
        hScaleL, hScaleR, ← polyMul_assoc (polyXpow n) (polyXpow n) [-xr, 1] k,
        polyMul_congr (polyXpow_add n n) (fun _ => rfl) k, hScaleR]; ring1
    have hNormWFinal : PolyEq (qrNorm F w) (polyScale (C * Cb) [-xr, 1]) := fun k => by
      have hEq := (hNormW (k + (n + n))).symm.trans (hNormWRHS (k + (n + n)))
      rw [polyCoeff_mul_Xpow, polyCoeff_mul_Xpow, ite_eq_left (by omega0), ite_eq_left (by omega0),
        show k + (n + n) - (n + n) = k by omega0] at hEq
      exact hEq
    exact (cubic_norm_degree_laws a2 (a1 * a3) (a3 ^ 2) w.1 w.2).2.1
      (C * Cb) xr (ExplicitField.mul_ne_zero hCNe hCbNe) hNormWFinal
  -- Structural scan for the smallest d ∈ [1, n] with d • P₀ = .zero!
  have hScan : ∀ m : Nat,
      (∃ d, 1 ≤ d ∧ d ≤ m ∧ Point.nsmul d P0 = .zero ∧
        ∀ j, 1 ≤ j → j < d → Point.nsmul j P0 ≠ .zero) ∨
      (∀ j, 1 ≤ j → j ≤ m → Point.nsmul j P0 ≠ .zero) := by
    intro m
    induction m with
    | zero => exact Or.inr (fun j h1 h2 => False.elim (by omega0))
    | succ m ih =>
        rcases ih with ⟨d, h1, h2, hZ, hMin⟩ | hAll
        · exact Or.inl ⟨d, h1, by omega0, hZ, hMin⟩
        · by_cases hZ : Point.nsmul (m + 1) P0 = .zero
          · exact Or.inl ⟨m + 1, by omega0, Nat.le_refl _, hZ, fun j hj1 hj2 => hAll j hj1 (by omega0)⟩
          · refine Or.inr (fun j hj1 hj2 => ?_)
            by_cases hEq : j = m + 1
            · subst hEq; exact hZ
            · exact hAll j hj1 (by omega0)
  rcases hScan n with ⟨d, hd1, hdn, hdZero, hdMin⟩ | hNoZero
  · -- Case 1: smallest period d satisfies 3 ≤ d ≤ n!
    have hd3 : 3 ≤ d := by
      by_cases h1 : d = 1
      · subst h1; exact False.elim (h1Ne hdZero)
      · by_cases h2 : d = 2
        · subst h2; exact False.elim (h2Ne hdZero)
        · omega0
    -- Get chord witness g_d := g_{d-1} at k = d - 1 ≥ 2!
    rcases exists_chord_witness hTwo hDisc n (d - 1) (by omega0) (by omega0)
        (fun j hj1 hj2 => hdMin j hj1 (by omega0)) with
      ⟨xd1, yd1, hOnD1, gd, Cd, hQd1Eq, hCdNe, hNormGd, hModGd1, _, hNegP0Gd⟩
    -- Since d • P₀ = 𝒪, (d - 1) • P₀ = -P₀ = (0, -a₃), so xd1 = 0!
    have hxd1Zero : xd1 = 0 := by
      have hStep : Point.add (Point.nsmul (d - 1) P0) P0 = .zero := by
        have : (d - 1) + 1 = d := by omega0
        change Point.nsmul ((d - 1) + 1) P0 = .zero
        rw [this]; exact hdZero
      have hEqNeg : Point.nsmul (d - 1) P0 = P0.neg :=
        Point.eq_neg_of_add_eq_zero hTwo hStep
      rw [hQd1Eq] at hEqNeg
      exact (Point.affine.inj hEqNeg).1
    -- Simplify qrNorm F gd = Cd * X^d!
    have hNormGdD : PolyEq (qrNorm F gd) (polyScale Cd (polyXpow d)) := by
      intro k
      rw [hNormGd k, hxd1Zero, polyCoeff_scale, polyCoeff_scale]
      congr 1
      have hX1 : PolyEq (polyMul (polyXpow (K := K) (d - 1)) ([(-0 : K), 1])) (polyXpow d) := by
        intro j
        have hEq1 : PolyEq ([(-0 : K), 1]) (polyXpow (K := K) 1) := fun i => by
          cases i with
          | zero => dsimp only [polyXpow, polyCoeff]; ring1
          | succ i =>
            cases i with
            | zero => rfl
            | succ i => rfl
        rw [polyMul_congr (fun _ => rfl) hEq1 j, polyXpow_add (d - 1) 1 j, show d - 1 + 1 = d by omega0]
      exact hX1 k
    -- Boost PolyModZero (d - 1) (qrEvalY sE gd) to PolyModZero d (qrEvalY sE gd)!
    have hModGdD : PolyModZero d (qrEvalY sE gd) := by
      have hUnit : polyCoeff (qrEvalY (polyNeg sE) gd) 0 ≠ 0 := by
        unfold qrEvalY; rw [polyCoeff_add, polyCoeff_mul]
        dsimp only [finRangeSum]; rw [polyCoeff_neg, hsE0]
        have : polyCoeff gd.1 0 + (0 + -a3 * polyCoeff gd.2 0) =
            polyCoeff gd.1 0 - a3 * polyCoeff gd.2 0 := by ring1
        rw [this]; exact hNegP0Gd (by omega0)
      apply polyModZero_of_mul_unit hUnit
      intro k hk
      have hRel := qrEvalY_mul_conj_mod hModSE gd k (by omega0)
      rw [polyCoeff_sub, hNormGdD k, polyCoeff_scale, polyCoeff_Xpow, ite_eq_right (by omega0), mul_zero] at hRel
      rw [polyMul_comm]
      calc polyCoeff (polyMul (qrEvalY sE gd) (qrEvalY (polyNeg sE) gd)) k
          = polyCoeff (polyMul (qrEvalY sE gd) (qrEvalY (polyNeg sE) gd)) k - 0 := by ring1
        _ = 0 := hRel
    -- Divide n = q * d + r (0 ≤ r < d)!
    set q := n / d
    set r := n % d
    have hqrEq : q * d + r = n := by
      have hDM := Purelib.Data.Nat.Division.mod_add_div n d
      rw [Nat.add_comm, Nat.mul_comm] at hDM
      exact hDM
    have hrLt : r < d := Nat.mod_lt n (by omega0 : 0 < d)
    have hNsmulEq : Point.nsmul n P0 = Point.nsmul r P0 := by
      rw [← hqrEq, Point.nsmul_add hTwo, Point.nsmul_mul hTwo, hdZero, Point.nsmul_zero, Point.zero_add]
    cases hrCase : r with
    | zero =>
        rw [hrCase] at hqrEq hrLt hNsmulEq
        have hqdEq : q * d = n := by omega0
        constructor
        · intro _
          set h := qrPow F gd q
          have hNormH : PolyEq (qrNorm F h) (polyScale (Cd ^ q) (polyXpow n)) := by
            intro k
            rw [qrNorm_pow F gd q k]
            have hPowCongr : ∀ m : Nat, PolyEq (polyPow (qrNorm F gd) m) (polyPow (polyScale Cd (polyXpow d)) m) := by
              intro m; induction m with
              | zero => exact fun _ => rfl
              | succ m ihm => exact polyMul_congr ihm hNormGdD
            rw [hPowCongr q k, polyPow_scale_Xpow Cd d q k, hqdEq]
          have hModH : PolyModZero n (qrEvalY sE h) := by
            have := qrEvalY_pow_polyModZero hModSE hModGdD q (by omega0)
            rw [hqdEq] at this; exact this
          have hAtPos : polyCoeff h.1 0 + a3 * polyCoeff h.2 0 = 0 := by
            have h0 := hModH 0 (by omega0)
            unfold qrEvalY at h0; rw [polyCoeff_add, polyCoeff_mul_zero, hsE0] at h0
            exact h0
          have hAtNeg : ∀ m : Nat,
              polyCoeff (qrPow F gd m).1 0 - a3 * polyCoeff (qrPow F gd m).2 0 =
                (polyCoeff gd.1 0 - a3 * polyCoeff gd.2 0) ^ m := by
            intro m; induction m with
            | zero => dsimp only [qrPow, polyCoeff]; ring1
            | succ m ihm =>
                have hF0 : polyCoeff F 0 = a3 ^ 2 := rfl
                dsimp only [qrPow, qrMul]
                rw [polyCoeff_add, polyCoeff_add, polyCoeff_mul_zero, polyCoeff_mul_zero,
                  polyCoeff_mul_zero, polyCoeff_mul_zero, polyCoeff_mul_zero, hF0]
                rw [pow_succ (polyCoeff gd.1 0 - a3 * polyCoeff gd.2 0) m, ← ihm]; ring1
          have hAtNegNe : polyCoeff h.1 0 - a3 * polyCoeff h.2 0 ≠ 0 := by
            rw [hAtNeg q]
            exact ExplicitField.pow_ne_zero_of_ne_zero (hNegP0Gd (by omega0)) q
          set U := h.1
          set V := polyNeg h.2
          have hU0V0 : polyCoeff U 0 = a3 * polyCoeff V 0 := by
            dsimp only [U, V]; rw [polyCoeff_neg]
            calc polyCoeff h.1 0 = (polyCoeff h.1 0 + a3 * polyCoeff h.2 0) + a3 * -(polyCoeff h.2 0) := by ring1
              _ = 0 + a3 * -(polyCoeff h.2 0) := by rw [hAtPos]
              _ = a3 * -(polyCoeff h.2 0) := by ring1
          have hV0Ne : polyCoeff V 0 ≠ 0 := by
            intro hV0
            apply hAtNegNe
            dsimp only [V] at hV0; rw [polyCoeff_neg] at hV0
            have hh2 : polyCoeff h.2 0 = 0 := by
              calc polyCoeff h.2 0 = -(-(polyCoeff h.2 0)) := by ring1
                _ = -0 := by rw [hV0]
                _ = 0 := by ring1
            have hh1 : polyCoeff h.1 0 = 0 := by
              calc polyCoeff h.1 0 = (polyCoeff h.1 0 + a3 * polyCoeff h.2 0) - a3 * polyCoeff h.2 0 := by ring1
                _ = 0 - a3 * 0 := by rw [hAtPos, hh2]
                _ = 0 := by ring1
            rw [hh1, hh2]; ring1
          have hNormUV : PolyEq (qrNorm F (U, polyNeg V)) (polyScale (Cd ^ q) (polyXpow n)) := by
            intro k
            have hNegNeg : PolyEq (polyNeg V) h.2 := fun i => by
              dsimp only [V]; rw [polyCoeff_neg, polyCoeff_neg]; ring1
            rw [qrNorm_congr (a := (U, polyNeg V)) (b := h) (fun _ => rfl) hNegNeg k, hNormH k]
          have hCurve := (hasPolyNorm_iff_curveNorm hTwo ha3 hn).mpr
            ⟨U, V, Cd ^ q, ExplicitField.pow_ne_zero_of_ne_zero hCdNe q, hV0Ne, hU0V0, hNormUV⟩
          exact (cayleyDet_eq_zero_iff_hasPolyNorm hTwo ha3 hn).mpr hCurve
        · intro _; exact hNsmulEq
    | succ r' =>
        rw [hrCase] at hqrEq hrLt hNsmulEq
        have hrNe : Point.nsmul n P0 ≠ .zero := by
          rw [hNsmulEq]; exact hdMin (r' + 1) (by omega0) hrLt
        rcases exists_chord_witness hTwo hDisc n (r' + 1) (by omega0) (by omega0)
            (fun j hj1 hj2 => hdMin j hj1 (by omega0)) with
          ⟨xr, yr, _, gr, Cr, _, hCrNe, hNormGr, hModGr, _, _⟩
        set gdq := qrPow F gd q
        set b := qrMul F gdq gr
        have hNormGdq : PolyEq (qrNorm F gdq) (polyScale (Cd ^ q) (polyXpow (q * d))) := by
          intro k
          rw [qrNorm_pow F gd q k]
          have hPowCongr : ∀ m : Nat, PolyEq (polyPow (qrNorm F gd) m) (polyPow (polyScale Cd (polyXpow d)) m) := by
            intro m; induction m with
            | zero => exact fun _ => rfl
            | succ m ihm => exact polyMul_congr ihm hNormGdD
          rw [hPowCongr q k, polyPow_scale_Xpow Cd d q k]
        have hNormB : PolyEq (qrNorm F b) (polyScale (Cd ^ q * Cr) (polyMul (polyXpow n) [-xr, 1])) := by
          intro k
          have hScaleL : ∀ (c : K) (u v : List K) (i : Nat),
              polyCoeff (polyMul (polyScale c u) v) i = c * polyCoeff (polyMul u v) i := fun c u v i => by
            rw [polyCoeff_mul, polyCoeff_mul, ← finRangeSum_mul_left]
            exact finRangeSum_congr _ (fun j _ => by rw [polyCoeff_scale]; ring1)
          have hScaleR : ∀ (c : K) (u v : List K) (i : Nat),
              polyCoeff (polyMul u (polyScale c v)) i = c * polyCoeff (polyMul u v) i := fun c u v i => by
            rw [polyMul_comm, hScaleL, polyMul_comm]
          rw [qrNorm_mul F gdq gr k, polyMul_congr hNormGdq hNormGr k, hScaleL, hScaleR,
            ← polyMul_assoc (polyXpow (q * d)) (polyXpow (r' + 1)) [-xr, 1] k,
            polyMul_congr (polyXpow_add (q * d) (r' + 1)) (fun _ => rfl) k,
            hqrEq, polyCoeff_scale]; ring1
        have hModB : PolyModZero n (qrEvalY sE b) := by
          have := qrEvalY_mul_polyModZero (by omega0) hModSE
            (qrEvalY_pow_polyModZero hModSE hModGdD q (by omega0)) hModGr
          rw [hqrEq] at this; exact this
        have hDetNe := hObstruct b (Cd ^ q * Cr) xr
          (ExplicitField.mul_ne_zero (ExplicitField.pow_ne_zero_of_ne_zero hCdNe q) hCrNe) hNormB hModB
        exact ⟨fun h => False.elim (hrNe h), fun h => False.elim (hDetNe h)⟩
  · -- Case 2: no k ∈ [1, n] has k • P₀ = .zero!
    have hnNe : Point.nsmul n P0 ≠ .zero := hNoZero n (by omega0) (Nat.le_refl n)
    rcases exists_chord_witness hTwo hDisc n n (by omega0) (Nat.le_refl n) hNoZero with
      ⟨xn, yn, _, gn, Cn, _, hCnNe, hNormGn, hModGn, _, _⟩
    have hDetNe := hObstruct gn Cn xn hCnNe hNormGn hModGn
    exact ⟨fun h => False.elim (hnNe h), fun h => False.elim (hDetNe h)⟩

/-! ## Field-embedding invariance of `henselSqrtPoly` and `cayleyDet` -/

/-- Helper: `finRangeSum` commutes with any field embedding `φ : Embedding K L`. -/
private theorem finRangeSum_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (f : Nat → K) :
    ∀ n : Nat, finRangeSum (fun j => φ.toFun (f j)) n = φ.toFun (finRangeSum f n)
  | 0 => φ.map_zero.symm
  | n + 1 => by
      dsimp only [finRangeSum]
      rw [finRangeSum_map φ f n, ← φ.map_add]

/-- Helper: `polyCoeff (p.map φ.toFun) k = φ.toFun (polyCoeff p k)`. -/
private theorem polyCoeff_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) : ∀ (p : List K) (k : Nat),
    polyCoeff (p.map φ.toFun) k = φ.toFun (polyCoeff p k)
  | [], _ => φ.map_zero.symm
  | _ :: _, 0 => rfl
  | _ :: ps, k + 1 => polyCoeff_map φ ps k

/-- `henselSqrtPoly` commutes with any field embedding `φ : Embedding K L`. -/
theorem henselSqrtPoly_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (a1 a2 a3 : K) :
    ∀ N : Nat, henselSqrtPoly (φ.toFun a1) (φ.toFun a2) (φ.toFun a3) N =
      (henselSqrtPoly a1 a2 a3 N).map φ.toFun
  | 0 => rfl
  | 1 => by dsimp only [henselSqrtPoly, List.map]; rw [φ.map_one]
  | m + 2 => by
      have ih := henselSqrtPoly_map φ a1 a2 a3 (m + 1)
      change henselSqrtPoly (φ.toFun a1) (φ.toFun a2) (φ.toFun a3) (m + 1) ++
          [henselNextCoeff (φ.toFun a1) (φ.toFun a2) (φ.toFun a3)
            (henselSqrtPoly (φ.toFun a1) (φ.toFun a2) (φ.toFun a3) (m + 1)) (m + 1)] =
        (henselSqrtPoly a1 a2 a3 (m + 1) ++
          [henselNextCoeff a1 a2 a3 (henselSqrtPoly a1 a2 a3 (m + 1)) (m + 1)]).map φ.toFun
      rw [map_append, ih]; congr 1
      dsimp only [List.map]; congr 1
      unfold henselNextCoeff; dsimp only
      have h2 : φ.toFun (2 : K) = (2 : L) := by
        rw [show (2 : K) = 1 + 1 by ring1, φ.map_add, φ.map_one]; ring1
      have hCub : cubicCoeff (φ.toFun a1) (φ.toFun a2) (φ.toFun a3) (m + 1) =
          φ.toFun (cubicCoeff a1 a2 a3 (m + 1)) := by
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => rfl
            | succ _ => exact φ.map_zero.symm
      have hSum : finRangeSum (fun j =>
            polyCoeff ((henselSqrtPoly a1 a2 a3 (m + 1)).map φ.toFun) (j + 1) *
            polyCoeff ((henselSqrtPoly a1 a2 a3 (m + 1)).map φ.toFun) (m + 1 - (j + 1))) (m + 1 - 1) =
          φ.toFun (finRangeSum (fun j =>
            polyCoeff (henselSqrtPoly a1 a2 a3 (m + 1)) (j + 1) *
            polyCoeff (henselSqrtPoly a1 a2 a3 (m + 1)) (m + 1 - (j + 1))) (m + 1 - 1)) := by
        rw [← finRangeSum_map φ]
        exact finRangeSum_congr _ fun j _ => by
          rw [polyCoeff_map, polyCoeff_map, φ.map_mul]
      rw [hCub, hSum, ← φ.map_sub, ← h2, ← φ.map_div]

/-- Helper: `List.foldl (· + ·)` commutes with `φ.toFun`. -/
private theorem foldl_add_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) : ∀ (xs : List K) (acc : K),
    (xs.map φ.toFun).foldl (· + ·) (φ.toFun acc) = φ.toFun (xs.foldl (· + ·) acc)
  | [], _ => rfl
  | x :: xs, acc => by
      dsimp only [List.map, List.foldl]
      rw [← φ.map_add]
      exact foldl_add_map φ xs (acc + x)

/-- Helper: `φ.toFun ((-1 : K) ^ k) = (-1 : L) ^ k`. -/
private theorem map_neg_one_pow {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) : ∀ k : Nat, φ.toFun ((-1 : K) ^ k) = (-1 : L) ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact φ.map_one
  | k + 1 => by
      rw [pow_succ, pow_succ, φ.map_mul, map_neg_one_pow φ k, φ.map_neg, φ.map_one]

/-- Helper: `scalarDeterminant` commutes with any field embedding `φ : Embedding K L`. -/
private theorem scalarDeterminant_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) : ∀ (m : Nat) (A : SquareMatrix K m) (B : SquareMatrix L m),
    (∀ i j, B i j = φ.toFun (A i j)) →
    scalarDeterminant m B = φ.toFun (scalarDeterminant m A)
  | 0, _, _, _ => φ.map_one.symm
  | m + 1, A, B, hAB => by
      unfold scalarDeterminant
      have hList : (List.ofFn fun row : Fin (m + 1) =>
            (-1 : L) ^ (row : Nat) * B row 0 *
              scalarDeterminant m (SquareMatrix.Minor.scalarFirstColumnMinor B row)) =
          (List.ofFn fun row : Fin (m + 1) =>
            (-1 : K) ^ (row : Nat) * A row 0 *
              scalarDeterminant m (SquareMatrix.Minor.scalarFirstColumnMinor A row)).map
            φ.toFun := by
        rw [map_ofFn]
        apply ofFn_congr
        intro row
        dsimp only [Function.comp_apply]
        have hMin : scalarDeterminant m (SquareMatrix.Minor.scalarFirstColumnMinor B row) =
            φ.toFun (scalarDeterminant m (SquareMatrix.Minor.scalarFirstColumnMinor A row)) :=
          scalarDeterminant_map φ m _ _ fun i j => by
            unfold SquareMatrix.Minor.scalarFirstColumnMinor
            rw [matrixOfFn_apply, matrixOfFn_apply]
            exact hAB _ _
        rw [hAB row 0, hMin, ← map_neg_one_pow φ, ← φ.map_mul, ← φ.map_mul]
      rw [hList, ← φ.map_zero]
      exact foldl_add_map φ _ 0

/-- **Field-Embedding Invariance of Cayley's Hankel Determinant**:
`cayleyDet (φ a₁) (φ a₂) (φ a₃) n = φ (cayleyDet a₁ a₂ a₃ n)` for any `φ : Embedding K L`. -/
theorem cayleyDet_map {L : Type*} [DecidableEq K] [ExplicitField L] [DecidableEq L]
    (φ : Embedding K L) (a1 a2 a3 : K) (n : Nat) :
    cayleyDet (φ.toFun a1) (φ.toFun a2) (φ.toFun a3) n = φ.toFun (cayleyDet a1 a2 a3 n) := by
  unfold cayleyDet
  apply scalarDeterminant_map φ (cayleyDim n)
  intro i j
  unfold cayleyHankelMatrix
  rw [matrixOfFn_apply, matrixOfFn_apply, henselSqrtPoly_map, polyCoeff_map]

end

end Purelib.Curves.Elliptic
