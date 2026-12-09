module

public import Mathlib.Algebra.Ring.Defs
public import Purelib.Algebra.Field.ExplicitField
public import Purelib.Algebra.Galois.ExplicitAlgebra
public import Purelib.Algebra.Galois.OrderedExtension
public import Purelib.Data.Rat.Fraction
public import Purelib.Polynomial.Dense.Basic
import Purelib.Algebra.Galois.PolyNorm
import Purelib.Algebra.Galois.RealRadical
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Arithmetic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Purely algebraic period-3 saddle-node window opening at `r = 1 + 2√2`

Constructs the period-3 saddle-node orbit of the logistic map `f_r(x) = r x (1 - x)` at
`r = 1 + √8 = 1 + 2√2` purely algebraically inside a finite-dimensional Archimedean ordered
extension `E / ℚ` (zero `CoherentNamed`, zero `BallValue`, zero `Approximation.*`), proving:

1. Exact divisibility `windowCubicScaled s (f_r(x)) = windowQuotientEval s x · windowCubicScaled s x`
   over any commutative ring containing `s` with `s^2 = 2`.
2. Exact ordered period-3 orbit `x0 < x1 < x2` in `E` with `f_r(x0) = x1`, `f_r(x1) = x2`,
   `f_r(x2) = x0`, and rational brackets `5/32 < x0 < 11/64`, `1/2 < x1 < 5/8`, `7/8 < x2 < 1`.
3. Exact tangent-bifurcation multiplier identity `f_r'(x0) · f_r'(x1) · f_r'(x2) = 1` in `E`.
4. Exact minimal period-`n` algebraic orbit in a finite-dimensional Archimedean ordered field
   extension over `ℚ` for every `n ≥ 1`.
-/

public section

namespace Purelib.Dynamics.Rational.QuadraticWindow

open Purelib.Algebra.Field (ExplicitField)
open Purelib.Algebra.Galois
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-! ### Logistic map, derivative, and cleared-denominator window polynomials -/

/-- Logistic map `f_r(x) = r · x · (1 - x)` in any commutative ring. -/
@[expose] def logisticMap {R : Type*} [CommRing R] (r x : R) : R :=
  r * x * (1 - x)

/-- Formal derivative `f_r'(x) = r · (1 - 2x)` of `logisticMap r` in any commutative ring. -/
@[expose] def logisticDeriv {R : Type*} [CommRing R] (r x : R) : R :=
  r * (1 - 2 * x)

/-- Iterated logistic map `f_r^[n](x)`. -/
@[expose] def iterLogistic {R : Type*} [CommRing R] (r : R) : Nat → R → R
  | 0, x => x
  | k + 1, x => logisticMap r (iterLogistic r k x)

/-- Shifting one application of `logisticMap r` inside `iterLogistic r`. -/
theorem iterLogistic_succ_right {R : Type*} [CommRing R] (r : R) (k : Nat) (x : R) :
    iterLogistic r (k + 1) x = iterLogistic r k (logisticMap r x) := by
  induction k with
  | zero => rfl
  | succ m ih =>
      change logisticMap r (iterLogistic r (m + 1) x) = logisticMap r (iterLogistic r m (logisticMap r x))
      rw [ih]

/-- Cleared-denominator window cubic `343 · windowCubic(x)` in any commutative ring with `s^2 = 2`:
`343 x^3 - (490 + 49 s) x^2 + (91 + 112 s) x + (31 - 41 s)`. -/
@[expose] def windowCubicScaled {R : Type*} [CommRing R] (s x : R) : R :=
  343 * x ^ 3 - (490 + 49 * s) * x ^ 2 + (91 + 112 * s) * x + (31 - 41 * s)

/-- Exact cofactor `windowQuotient(x)` satisfying
`windowCubicScaled s (f_r(x)) = windowQuotientEval s x · windowCubicScaled s x`. -/
@[expose] def windowQuotientEval {R : Type*} [CommRing R] (s x : R) : R :=
  (-25 - 22 * s) * x ^ 3 + (33 + 31 * s) * x ^ 2 + (-12 - 10 * s) * x + 1

/-- Exact algebraic divisibility over any commutative ring containing `s` with `s^2 = 2`:
`windowCubicScaled s (f_{1+2s}(x)) = windowQuotientEval s x * windowCubicScaled s x`. -/
theorem windowCubicScaled_logisticMap {R : Type*} [CommRing R] {s : R} (hs2 : s * s = 2) (x : R) :
    windowCubicScaled s (logisticMap (1 + 2 * s) x) =
      windowQuotientEval s x * windowCubicScaled s x := by
  have hDiff :
      windowCubicScaled s (logisticMap (1 + 2 * s) x) -
        windowQuotientEval s x * windowCubicScaled s x =
      (s * s - 2) *
        (-(4116 + 2744 * s) * x ^ 6 + (11270 + 8232 * s) * x ^ 5 -
          (10521 + 8428 * s) * x ^ 4 + (3564 + 3136 * s) * x ^ 3 +
          (11 - 196 * s) * x ^ 2 - 186 * x) := by
    unfold windowCubicScaled windowQuotientEval logisticMap
    ring1
  have hZero : s * s - 2 = 0 := by rw [hs2]; ring1
  rw [hZero, zero_mul] at hDiff
  calc windowCubicScaled s (logisticMap (1 + 2 * s) x)
      = (windowCubicScaled s (logisticMap (1 + 2 * s) x) -
          windowQuotientEval s x * windowCubicScaled s x) +
          windowQuotientEval s x * windowCubicScaled s x := by ring1
    _ = 0 + windowQuotientEval s x * windowCubicScaled s x := by rw [hDiff]
    _ = windowQuotientEval s x * windowCubicScaled s x := by ring1

/-- Exact scaled multiplier identity at `x = 1/2`:
`(1 + 2s)^3 * (8 * windowCubicScaled s (1/2)) = 343` in any commutative ring with `s^2 = 2`. -/
theorem windowMultiplier_scaled_half {R : Type*} [CommRing R] {s : R} (hs2 : s * s = 2) :
    (1 + 2 * s) ^ 3 * (343 - 2 * (490 + 49 * s) + 4 * (91 + 112 * s) + 8 * (31 - 41 * s)) = 343 := by
  have hDiff :
      (1 + 2 * s) ^ 3 * (343 - 2 * (490 + 49 * s) + 4 * (91 + 112 * s) + 8 * (31 - 41 * s)) - 343 =
      (s * s - 2) * (176 * s * s + 64 * s + 184) := by
    ring1
  have hZero : s * s - 2 = 0 := by rw [hs2]; ring1
  rw [hZero, zero_mul] at hDiff
  calc (1 + 2 * s) ^ 3 * (343 - 2 * (490 + 49 * s) + 4 * (91 + 112 * s) + 8 * (31 - 41 * s))
      = ((1 + 2 * s) ^ 3 * (343 - 2 * (490 + 49 * s) + 4 * (91 + 112 * s) + 8 * (31 - 41 * s)) - 343) +
          343 := by ring1
    _ = 0 + 343 := by rw [hDiff]
    _ = 343 := by ring1

/-! ### Private algebraic and order helpers -/

private theorem algHom_neg_qw {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (x : AlgElem A) : φ.toFun (-x) = -(φ.toFun x) := by
  have hz : φ.toFun (-x) + φ.toFun x = 0 := by
    rw [← φ.map_add, neg_add_cancel, φ.map_zero]
  calc φ.toFun (-x) = (φ.toFun (-x) + φ.toFun x) - φ.toFun x := by ring1
    _ = 0 - φ.toFun x := by rw [hz]
    _ = -(φ.toFun x) := by ring1

private theorem algHom_sub_qw {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (x y : AlgElem A) : φ.toFun x - φ.toFun y = φ.toFun (x - y) := by
  have hS : x - y = x + (-y) := by ring1
  rw [hS, φ.map_add, algHom_neg_qw]; ring1

private theorem algHom_scalar_qw {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (c : K) : φ.toFun (AlgElem.scalar c) = AlgElem.scalar c := by
  change φ.toFun (AlgElem.smul c 1) = AlgElem.smul c 1
  rw [φ.map_smul, φ.map_one]

private theorem algHom_natCast_qw {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) : (n : Nat) → φ.toFun ((n : Nat) : AlgElem A) = ((n : Nat) : AlgElem B)
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero, φ.map_zero]
  | k + 1 => by rw [Nat.cast_succ, Nat.cast_succ, φ.map_add, algHom_natCast_qw φ k, φ.map_one]

private theorem algHom_ofNat_qw {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (n : Nat) [Nat.AtLeastTwo n] :
    φ.toFun (OfNat.ofNat n : AlgElem A) = (OfNat.ofNat n : AlgElem B) := by
  rw [← Nat.cast_ofNat (R := AlgElem A) (n := n), ← Nat.cast_ofNat (R := AlgElem B) (n := n)]
  exact algHom_natCast_qw φ n

private theorem algHom_logisticMap {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (r x : AlgElem A) :
    φ.toFun (logisticMap r x) = logisticMap (φ.toFun r) (φ.toFun x) := by
  unfold logisticMap
  rw [φ.map_mul, φ.map_mul, ← algHom_sub_qw, φ.map_one]

private theorem algHom_iterLogistic {K : Type*} [ExplicitField K] [DecidableEq K]
    {d1 d2 : Nat} {A : FinAlgebra K d1} {B : FinAlgebra K d2}
    (φ : AlgHom A B) (r x : AlgElem A) :
    (k : Nat) → φ.toFun (iterLogistic r k x) = iterLogistic (φ.toFun r) k (φ.toFun x)
  | 0 => rfl
  | k + 1 => by
      change φ.toFun (logisticMap r (iterLogistic r k x)) =
        logisticMap (φ.toFun r) (iterLogistic (φ.toFun r) k (φ.toFun x))
      rw [algHom_logisticMap, algHom_iterLogistic φ r x k]

private theorem natCast_eq_scalar {d : Nat} {A : FinAlgebra Rational d} :
    (n : Nat) → ((n : Nat) : AlgElem A) = AlgElem.scalar (n : Rational)
  | 0 => by rw [Nat.cast_zero, Nat.cast_zero, AlgElem.scalar_zero]
  | k + 1 => by rw [Nat.cast_succ, Nat.cast_succ, natCast_eq_scalar k, AlgElem.scalar_add, AlgElem.scalar_one]

private theorem ofNat_eq_scalar {d : Nat} {A : FinAlgebra Rational d} (n : Nat) [Nat.AtLeastTwo n] :
    (OfNat.ofNat n : AlgElem A) = AlgElem.scalar (OfNat.ofNat n : Rational) := by
  rw [← Nat.cast_ofNat (R := AlgElem A) (n := n), ← Nat.cast_ofNat (R := Rational) (n := n)]
  exact natCast_eq_scalar n

private theorem scalar_sub_eq {d : Nat} {A : FinAlgebra Rational d} (p q : Rational) :
    AlgElem.scalar (A := A) p - AlgElem.scalar q = AlgElem.scalar (p - q) := by
  have h1 : p - q = p + (-q) := by ring1
  rw [h1, AlgElem.scalar_add, AlgElem.scalar_neg]; ring1

private theorem ord_pos_natCast {K : Type*} [ExplicitField K] [DecidableEq K]
    (ord : ArchimedeanOrderedField K) {n : Nat} (hn : 0 < n) : ord.Pos ((n : Nat) : K) := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact ord.pos_natCast_succ k

private theorem ord_pos_ofNat {K : Type*} [ExplicitField K] [DecidableEq K]
    (ord : ArchimedeanOrderedField K) (n : Nat) [Nat.AtLeastTwo n] :
    ord.Pos (OfNat.ofNat n : K) := by
  rw [← Nat.cast_ofNat (R := K) (n := n)]
  exact ord_pos_natCast ord (Nat.lt_trans Nat.zero_lt_one (Nat.AtLeastTwo.prop (n := n)))

private theorem mul_scalar_div_nat {d : Nat} {A : FinAlgebra Rational d}
    (a : Rational) (b : Nat) [Nat.AtLeastTwo b] :
    (OfNat.ofNat b : AlgElem A) * AlgElem.scalar (a / (OfNat.ofNat b : Rational)) = AlgElem.scalar a := by
  have hbNz : (OfNat.ofNat b : Rational) ≠ 0 :=
    ArchimedeanOrderedField.rationalArchimedeanOrderedField.pos_ne_zero
      (ord_pos_ofNat ArchimedeanOrderedField.rationalArchimedeanOrderedField b)
  rw [ofNat_eq_scalar b, ← AlgElem.scalar_mul, mul_comm, ExplicitField.div_mul_cancel a hbNz]

private theorem pos_of_pos_add_nonneg {K : Type*} [ExplicitField K] [DecidableEq K]
    (ord : ArchimedeanOrderedField K) {a b c : K}
    (hab : ord.Pos (b - a)) (hbc : ord.Nonneg (c - b)) : ord.Pos (c - a) := by
  have hS := ord.pos_add_nonneg hab hbc
  have hEq : (b - a) + (c - b) = c - a := by ring1
  rwa [hEq] at hS

private theorem pos_of_nonneg_add_pos {K : Type*} [ExplicitField K] [DecidableEq K]
    (ord : ArchimedeanOrderedField K) {a b c : K}
    (hab : ord.Nonneg (b - a)) (hbc : ord.Pos (c - b)) : ord.Pos (c - a) := by
  have hS := ord.pos_add_nonneg hbc hab
  have hEq : (c - b) + (b - a) = c - a := by ring1
  rwa [hEq] at hS

private theorem incl_nonneg_qw {d1 d2 : Nat} {F1 : FinFieldExt Rational d1} {F2 : FinFieldExt Rational d2}
    {ord1 : ArchimedeanOrderedField (AlgElem F1.toFinAlgebra)}
    {ord2 : ArchimedeanOrderedField (AlgElem F2.toFinAlgebra)}
    {φ : AlgHom F1.toFinAlgebra F2.toFinAlgebra}
    (hPos : ∀ {x : AlgElem F1.toFinAlgebra}, ord1.Pos x → ord2.Pos (φ.toFun x))
    {x : AlgElem F1.toFinAlgebra} (hx : ord1.Nonneg x) : ord2.Nonneg (φ.toFun x) :=
  match hx with
  | Or.inl h0 => Or.inl (by rw [h0, φ.map_zero])
  | Or.inr hp => Or.inr (hPos hp)

private theorem logisticMap_strict_inc_left {K : Type*} [ExplicitField K] [DecidableEq K]
    (ord : ArchimedeanOrderedField K) {r u v : K} (hr : ord.Pos r)
    (huv : ord.Pos (v - u)) (hSum : ord.Pos (1 - (u + v))) :
    ord.Pos (logisticMap r v - logisticMap r u) := by
  have hEq : logisticMap r v - logisticMap r u = r * ((v - u) * (1 - (u + v))) := by
    unfold logisticMap; ring1
  rw [hEq]; exact ord.pos_mul hr (ord.pos_mul huv hSum)

private theorem logisticMap_strict_dec_right {K : Type*} [ExplicitField K] [DecidableEq K]
    (ord : ArchimedeanOrderedField K) {r u v : K} (hr : ord.Pos r)
    (huv : ord.Pos (v - u)) (hSum : ord.Pos ((u + v) - 1)) :
    ord.Pos (logisticMap r u - logisticMap r v) := by
  have hEq : logisticMap r u - logisticMap r v = r * ((v - u) * ((u + v) - 1)) := by
    unfold logisticMap; ring1
  rw [hEq]; exact ord.pos_mul hr (ord.pos_mul huv hSum)

/-- Polynomial representation of the `k`-th iterate `f_r^[k]` in `K[X]`. -/
private def iterLogisticPoly {K : Type*} [ExplicitField K] [DecidableEq K] (r : K) :
    Nat → DensePolynomial K
  | 0 => ⟨[1, 0]⟩
  | k + 1 =>
      let q := iterLogisticPoly r k
      DensePolynomial.constant r * q * (DensePolynomial.constant 1 - q)

private theorem iterLogisticPoly_eval {K : Type*} [ExplicitField K] [DecidableEq K] (r : K) :
    (k : Nat) → ∀ x : K, (iterLogisticPoly r k).eval x = iterLogistic r k x
  | 0, x => by
      change (0 * x + 1) * x + 0 = x; ring1
  | k + 1, x => by
      unfold iterLogisticPoly iterLogistic logisticMap
      rw [DensePolynomial.eval_mul, DensePolynomial.eval_mul, DensePolynomial.eval_sub,
        DensePolynomial.eval_constant, DensePolynomial.eval_constant, iterLogisticPoly_eval r k x]

private theorem poly_isZero_false_of_eval_ne_zero {K : Type*} [ExplicitField K] [DecidableEq K]
    {p : DensePolynomial K} {x : K} (h : p.eval x ≠ 0) : p.isZero = false := by
  cases hz : p.isZero with
  | false => rfl
  | true => exact False.elim (h (DensePolynomial.eval_eq_zero_of_isZero hz x))

/-! ### Exact ordered base field `ℚ(√2)` -/

private def polyX2Sub2 : DensePolynomial Rational := ⟨[1, 0, -2]⟩

private theorem polyX2Sub2_nz : polyX2Sub2.isZero = false := by decide +kernel

private theorem polyX2Sub2_irred : PolyIrreducible polyX2Sub2 := by
  let coeffs : Fin 3 → Int := fun k => match k.val with | 0 => -2 | 1 => 0 | _ => 1
  have hE := eisenstein_irred prime_two (by decide : 1 ≤ 2) coeffs rfl
    (fun k hk => match k with
      | ⟨0, _⟩ => ⟨-1, rfl⟩
      | ⟨1, _⟩ => ⟨0, rfl⟩
      | ⟨2, _⟩ => False.elim (Nat.lt_irrefl 2 hk))
    (fun ⟨q, hq⟩ => by change (-2 : Int) = 4 * q at hq; omega0)
  intro u v hu hv hEq
  exact hE u v hu hv fun x => by
    have hP : (polyOfAscCoeffs (fun k : Fin 3 => (coeffs k : Rational))).eval x = polyX2Sub2.eval x := by
      change (((0 * x + 1) * x + 0) * x + (-2)) = (((0 * x + 1) * x + 0) * x + (-2)); rfl
    rw [hP]; exact hEq x

private theorem polyX2Sub2_int :
    ArchimedeanOrderedField.rationalArchimedeanOrderedField.Pos ((2 : Rational) - 1) :=
  (ArchimedeanOrderedField.rationalArchimedeanOrderedField_pos_iff _).mpr (by decide +kernel)

private theorem polyX2Sub2_sign :
    ArchimedeanOrderedField.rationalArchimedeanOrderedField.Pos (-(polyX2Sub2.eval 1 * polyX2Sub2.eval 2)) :=
  (ArchimedeanOrderedField.rationalArchimedeanOrderedField_pos_iff _).mpr (by decide +kernel)

/-- Explicit quadratic field `ℚ(√2) = ℚ[X]/(X^2 - 2)`. -/
def fieldQSqrt2 : FinFieldExt Rational 2 :=
  monogenicFieldExt charZero_rational polyX2Sub2 polyX2Sub2_nz (by decide : 1 ≤ polyX2Sub2.natDegree) polyX2Sub2_irred

/-- Executable Archimedean order on `ℚ(√2)` isolating the positive root `√2 ∈ (1, 2)`. -/
def ordQSqrt2 : ArchimedeanOrderedField (AlgElem fieldQSqrt2.toFinAlgebra) :=
  archimedeanOrderedMonogenic ArchimedeanOrderedField.rationalArchimedeanOrderedField
    polyX2Sub2 polyX2Sub2_nz (by decide : 2 ≤ polyX2Sub2.natDegree) polyX2Sub2_irred
    1 2 polyX2Sub2_int polyX2Sub2_sign

/-- Positive generator `√2 ∈ ℚ(√2)`. -/
def sqrt2Q2 : AlgElem fieldQSqrt2.toFinAlgebra :=
  monogenicGen charZero_rational polyX2Sub2 polyX2Sub2_nz (by decide : 1 ≤ polyX2Sub2.natDegree) polyX2Sub2_irred

private theorem pos_scalar_Q2 {q : Rational} (hq : (0 : Rational) < q) :
    ordQSqrt2.Pos (AlgElem.scalar (A := fieldQSqrt2.toFinAlgebra) q) :=
  archimedeanOrderedMonogenic_pos_scalar ArchimedeanOrderedField.rationalArchimedeanOrderedField
    polyX2Sub2 polyX2Sub2_nz (by decide : 2 ≤ polyX2Sub2.natDegree) polyX2Sub2_irred
    1 2 polyX2Sub2_int polyX2Sub2_sign
    ((ArchimedeanOrderedField.rationalArchimedeanOrderedField_pos_iff q).mpr hq)

/-- Exact algebraic square `√2 * √2 = 2` in `ℚ(√2)`. -/
theorem sqrt2Q2_sq : sqrt2Q2 * sqrt2Q2 = 2 := by
  have hR : evalPolyAlg polyX2Sub2 sqrt2Q2 = 0 :=
    evalPolyAlg_monogenicGen charZero_rational polyX2Sub2 polyX2Sub2_nz
      (by decide : 1 ≤ polyX2Sub2.natDegree) polyX2Sub2_irred
  have hEv : evalPolyAlg polyX2Sub2 sqrt2Q2 = sqrt2Q2 * sqrt2Q2 - 2 := by
    change ((0 * sqrt2Q2 + AlgElem.scalar 1) * sqrt2Q2 + AlgElem.scalar 0) * sqrt2Q2 + AlgElem.scalar (-2) = _
    rw [AlgElem.scalar_one, AlgElem.scalar_zero, AlgElem.scalar_neg, ← ofNat_eq_scalar 2]; ring1
  rw [hEv] at hR
  calc sqrt2Q2 * sqrt2Q2 = (sqrt2Q2 * sqrt2Q2 - 2) + 2 := by ring1
    _ = 0 + 2 := by rw [hR]
    _ = 2 := by ring1

/-- Exact rational bounds `7/5 < √2 < 17/12` in `ℚ(√2)`. -/
theorem sqrt2Q2_bounds :
    ordQSqrt2.Pos (sqrt2Q2 - AlgElem.scalar (7 / 5)) ∧
    ordQSqrt2.Pos (AlgElem.scalar (17 / 12) - sqrt2Q2) := by
  have hB : ordQSqrt2.Pos (sqrt2Q2 - AlgElem.scalar 1) ∧ ordQSqrt2.Pos (AlgElem.scalar 2 - sqrt2Q2) :=
    archimedeanOrderedMonogenic_gen_bounds
      ArchimedeanOrderedField.rationalArchimedeanOrderedField
      polyX2Sub2 polyX2Sub2_nz (by decide : 2 ≤ polyX2Sub2.natDegree) polyX2Sub2_irred
      1 2 polyX2Sub2_int polyX2Sub2_sign
  have hS2Pos : ordQSqrt2.Pos sqrt2Q2 := by
    have h1 := ordQSqrt2.pos_add hB.1 (pos_scalar_Q2 (by decide +kernel : (0 : Rational) < 1))
    have hEq : (sqrt2Q2 - AlgElem.scalar 1) + AlgElem.scalar 1 = sqrt2Q2 := by ring1
    rwa [hEq] at h1
  constructor
  · have hSumPos : ordQSqrt2.Pos (sqrt2Q2 + AlgElem.scalar (7 / 5)) :=
      ordQSqrt2.pos_add hS2Pos (pos_scalar_Q2 (by decide +kernel : (0 : Rational) < 7 / 5))
    apply ordQSqrt2.pos_of_pos_mul_right hSumPos
    apply ordQSqrt2.pos_of_pos_mul_left (ord_pos_ofNat ordQSqrt2 25)
    have h5 : (5 : AlgElem fieldQSqrt2.toFinAlgebra) * AlgElem.scalar (7 / 5) = 7 := by
      rw [mul_scalar_div_nat (7 : Rational) 5, ← ofNat_eq_scalar 7]
    have hEq : 25 * ((sqrt2Q2 - AlgElem.scalar (7 / 5)) * (sqrt2Q2 + AlgElem.scalar (7 / 5))) = 1 := by
      calc 25 * ((sqrt2Q2 - AlgElem.scalar (7 / 5)) * (sqrt2Q2 + AlgElem.scalar (7 / 5)))
          = 25 * (sqrt2Q2 * sqrt2Q2) - (5 * AlgElem.scalar (7 / 5)) * (5 * AlgElem.scalar (7 / 5)) := by ring1
        _ = 25 * 2 - 7 * 7 := by rw [sqrt2Q2_sq, h5]
        _ = 1 := by ring1
    rw [hEq]; exact ordQSqrt2.pos_one
  · have hSumPos : ordQSqrt2.Pos (AlgElem.scalar (17 / 12) + sqrt2Q2) :=
      ordQSqrt2.pos_add (pos_scalar_Q2 (by decide +kernel : (0 : Rational) < 17 / 12)) hS2Pos
    apply ordQSqrt2.pos_of_pos_mul_right hSumPos
    apply ordQSqrt2.pos_of_pos_mul_left (ord_pos_ofNat ordQSqrt2 144)
    have h12 : (12 : AlgElem fieldQSqrt2.toFinAlgebra) * AlgElem.scalar (17 / 12) = 17 := by
      rw [mul_scalar_div_nat (17 : Rational) 12, ← ofNat_eq_scalar 17]
    have hEq : 144 * ((AlgElem.scalar (17 / 12) - sqrt2Q2) * (AlgElem.scalar (17 / 12) + sqrt2Q2)) = 1 := by
      calc 144 * ((AlgElem.scalar (17 / 12) - sqrt2Q2) * (AlgElem.scalar (17 / 12) + sqrt2Q2))
          = (12 * AlgElem.scalar (17 / 12)) * (12 * AlgElem.scalar (17 / 12)) - 144 * (sqrt2Q2 * sqrt2Q2) := by ring1
        _ = 17 * 17 - 144 * 2 := by rw [h12, sqrt2Q2_sq]
        _ = 1 := by ring1
    rw [hEq]; exact ordQSqrt2.pos_one

/-! ### Exact algebraic period-3 saddle-node orbit at `r = 1 + 2√2` -/

private def windowCubicPolyQ2 : DensePolynomial (AlgElem fieldQSqrt2.toFinAlgebra) :=
  ⟨[343, -(490 + 49 * sqrt2Q2), 91 + 112 * sqrt2Q2, 31 - 41 * sqrt2Q2]⟩

private theorem windowCubicPolyQ2_eval (x : AlgElem fieldQSqrt2.toFinAlgebra) :
    windowCubicPolyQ2.eval x = windowCubicScaled sqrt2Q2 x := by
  change (((0 * x + 343) * x + (-(490 + 49 * sqrt2Q2))) * x + (91 + 112 * sqrt2Q2)) * x + (31 - 41 * sqrt2Q2) = _
  unfold windowCubicScaled; ring1

set_option genInjectivity false in
/-- Order-preserving embedding of `ℚ(√2)` and positive `√2` defining `r = 1 + 2√2` in `field`. -/
structure WindowFieldEmbedding {dim : Nat} (field : FinFieldExt Rational dim)
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    (r : AlgElem field.toFinAlgebra) where
  /-- Order-preserving inclusion `ℚ(√2) ↪ E`. -/
  inclQ2 : AlgHom fieldQSqrt2.toFinAlgebra field.toFinAlgebra
  /-- Positivity preservation of `inclQ2`. -/
  inclQ2_pos : ∀ {x : AlgElem fieldQSqrt2.toFinAlgebra}, ordQSqrt2.Pos x → ord.Pos (inclQ2.toFun x)
  /-- Positive square root `√2 ∈ E`. -/
  sqrt2 : AlgElem field.toFinAlgebra
  /-- Exact square identity `√2^2 = 2` in `E`. -/
  sqrt2_sq : sqrt2 * sqrt2 = 2
  /-- Positivity `0 < √2` in `E`. -/
  sqrt2_pos : ord.Pos sqrt2
  /-- Defining equation `r = 1 + 2√2`. -/
  r_eq : r = 1 + 2 * sqrt2

set_option genInjectivity false in
/-- Rational brackets and strict ordering `x0 < x1 < x2` of the saddle-node period-3 orbit. -/
structure WindowOrbitBounds {dim : Nat} {field : FinFieldExt Rational dim}
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    (x0 x1 x2 : AlgElem field.toFinAlgebra) : Prop where
  /-- Exact bracket `5/32 < x0 < 11/64`. -/
  x0_bounds : ord.Pos (x0 - AlgElem.scalar (5 / 32)) ∧ ord.Pos (AlgElem.scalar (11 / 64) - x0)
  /-- Exact bracket `1/2 < x1 < 5/8`. -/
  x1_bounds : ord.Pos (x1 - AlgElem.scalar (1 / 2)) ∧ ord.Pos (AlgElem.scalar (5 / 8) - x1)
  /-- Exact bracket `7/8 < x2 < 1`. -/
  x2_bounds : ord.Pos (x2 - AlgElem.scalar (7 / 8)) ∧ ord.Pos (1 - x2)
  /-- Strict orbit ordering `x0 < x1`. -/
  lt01 : ord.Pos (x1 - x0)
  /-- Strict orbit ordering `x1 < x2`. -/
  lt12 : ord.Pos (x2 - x1)

set_option genInjectivity false in
/-- Algebraic period-3 cycle, window-cubic vanishing, and unit-multiplier laws. -/
structure WindowOrbitLaws {dim : Nat} {field : FinFieldExt Rational dim}
    (r sqrt2 x0 x1 x2 : AlgElem field.toFinAlgebra) : Prop where
  /-- First orbit step `f_r(x0) = x1`. -/
  map01 : logisticMap r x0 = x1
  /-- Second orbit step `f_r(x1) = x2`. -/
  map12 : logisticMap r x1 = x2
  /-- Third orbit step `f_r(x2) = x0`. -/
  map20 : logisticMap r x2 = x0
  /-- Exact vanishing of the window cubic on `x0`, `x1`, and `x2`. -/
  cubic_roots : windowCubicScaled sqrt2 x0 = 0 ∧ windowCubicScaled sqrt2 x1 = 0 ∧ windowCubicScaled sqrt2 x2 = 0
  /-- Exact saddle-node tangent-bifurcation multiplier identity `f_r'(x0) · f_r'(x1) · f_r'(x2) = 1`. -/
  multiplier_eq_one : logisticDeriv r x0 * logisticDeriv r x1 * logisticDeriv r x2 = 1

set_option genInjectivity false in
/-- Packaged exact algebraic period-3 saddle-node orbit of `f_r(x) = r x (1 - x)` at
`r = 1 + 2√2` inside a finite-dimensional Archimedean ordered field extension `E / ℚ`. -/
structure WindowPeriodThreeData where
  /-- Degree of the ordered splitting field `E` over `ℚ`. -/
  dim : Nat
  /-- Explicit finite-dimensional field `E / ℚ`. -/
  field : FinFieldExt Rational dim
  /-- Computable Archimedean order on `E`. -/
  ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  /-- Parameter `r = 1 + 2√2 ∈ E`. -/
  r : AlgElem field.toFinAlgebra
  /-- Leftmost orbit point `x0 ∈ (5/32, 11/64)`. -/
  x0 : AlgElem field.toFinAlgebra
  /-- Middle orbit point `x1 = f_r(x0) ∈ (1/2, 5/8)`. -/
  x1 : AlgElem field.toFinAlgebra
  /-- Rightmost orbit point `x2 = f_r(x1) ∈ (7/8, 1)`. -/
  x2 : AlgElem field.toFinAlgebra
  /-- Order-preserving inclusion of `ℚ(√2)`, positive `√2`, and `r = 1 + 2√2`. -/
  embedding : WindowFieldEmbedding field ord r
  /-- Rational isolating brackets and strict ordering `x0 < x1 < x2`. -/
  bounds : WindowOrbitBounds ord x0 x1 x2
  /-- Exact period-3 cycle, window-cubic root, and unit-multiplier laws. -/
  laws : WindowOrbitLaws r embedding.sqrt2 x0 x1 x2

/-- Construct the exact algebraic period-3 saddle-node orbit at `r = 1 + 2√2` in a finite-dimensional
Archimedean ordered extension `E / ℚ`. -/
def windowPeriodThree : WindowPeriodThreeData := by
  have hS2B := sqrt2Q2_bounds
  -- Verify `windowCubicPolyQ2(5/32) < 0 < windowCubicPolyQ2(11/64)` by cleared-denominator integer algebra:
  have hValLo : ordQSqrt2.Pos (-(windowCubicPolyQ2.eval (AlgElem.scalar (5 / 32)))) := by
    rw [windowCubicPolyQ2_eval]
    apply ordQSqrt2.pos_of_pos_mul_left (ord_pos_ofNat ordQSqrt2 163840)
    have h32 : (32 : AlgElem fieldQSqrt2.toFinAlgebra) * AlgElem.scalar (5 / 32) = 5 := by
      rw [mul_scalar_div_nat (5 : Rational) 32, ← ofNat_eq_scalar 5]
    have h5 : (5 : AlgElem fieldQSqrt2.toFinAlgebra) * AlgElem.scalar (7 / 5) = 7 := by
      rw [mul_scalar_div_nat (7 : Rational) 5, ← ofNat_eq_scalar 7]
    have hEq : 163840 * (-(windowCubicScaled sqrt2Q2 (AlgElem.scalar (5 / 32)))) =
        4046240 * (sqrt2Q2 - AlgElem.scalar (7 / 5)) + 1721 := by
      unfold windowCubicScaled
      calc 163840 * (-(343 * (AlgElem.scalar (5 / 32)) ^ 3 -
              (490 + 49 * sqrt2Q2) * (AlgElem.scalar (5 / 32)) ^ 2 +
              (91 + 112 * sqrt2Q2) * AlgElem.scalar (5 / 32) + (31 - 41 * sqrt2Q2)))
          = -(5 * (343 * (32 * AlgElem.scalar (5 / 32)) ^ 3 -
              32 * (490 + 49 * sqrt2Q2) * (32 * AlgElem.scalar (5 / 32)) ^ 2 +
              1024 * (91 + 112 * sqrt2Q2) * (32 * AlgElem.scalar (5 / 32)) +
              32768 * (31 - 41 * sqrt2Q2))) := by ring1
        _ = -(5 * (343 * 5 ^ 3 - 32 * (490 + 49 * sqrt2Q2) * 5 ^ 2 +
              1024 * (91 + 112 * sqrt2Q2) * 5 + 32768 * (31 - 41 * sqrt2Q2))) := by rw [h32]
        _ = 4046240 * sqrt2Q2 - 809248 * 7 + 1721 := by ring1
        _ = 4046240 * sqrt2Q2 - 809248 * (5 * AlgElem.scalar (7 / 5)) + 1721 := by rw [h5]
        _ = 4046240 * (sqrt2Q2 - AlgElem.scalar (7 / 5)) + 1721 := by ring1
    rw [hEq]
    exact ordQSqrt2.pos_add (ordQSqrt2.pos_mul (ord_pos_ofNat ordQSqrt2 4046240) hS2B.1)
      (ord_pos_ofNat ordQSqrt2 1721)
  have hValHi : ordQSqrt2.Pos (windowCubicPolyQ2.eval (AlgElem.scalar (11 / 64))) := by
    rw [windowCubicPolyQ2_eval]
    apply ordQSqrt2.pos_of_pos_mul_left (ord_pos_ofNat ordQSqrt2 3145728)
    have h64 : (64 : AlgElem fieldQSqrt2.toFinAlgebra) * AlgElem.scalar (11 / 64) = 11 := by
      rw [mul_scalar_div_nat (11 : Rational) 64, ← ofNat_eq_scalar 11]
    have h12 : (12 : AlgElem fieldQSqrt2.toFinAlgebra) * AlgElem.scalar (17 / 12) = 17 := by
      rw [mul_scalar_div_nat (17 : Rational) 12, ← ofNat_eq_scalar 17]
    have hEq : 3145728 * windowCubicScaled sqrt2Q2 (AlgElem.scalar (11 / 64)) =
        72973056 * (AlgElem.scalar (17 / 12) - sqrt2Q2) + 3283900 := by
      unfold windowCubicScaled
      calc 3145728 * (343 * (AlgElem.scalar (11 / 64)) ^ 3 -
              (490 + 49 * sqrt2Q2) * (AlgElem.scalar (11 / 64)) ^ 2 +
              (91 + 112 * sqrt2Q2) * AlgElem.scalar (11 / 64) + (31 - 41 * sqrt2Q2))
          = 12 * (343 * (64 * AlgElem.scalar (11 / 64)) ^ 3 -
              64 * (490 + 49 * sqrt2Q2) * (64 * AlgElem.scalar (11 / 64)) ^ 2 +
              4096 * (91 + 112 * sqrt2Q2) * (64 * AlgElem.scalar (11 / 64)) +
              262144 * (31 - 41 * sqrt2Q2)) := by ring1
        _ = 12 * (343 * 11 ^ 3 - 64 * (490 + 49 * sqrt2Q2) * 11 ^ 2 +
              4096 * (91 + 112 * sqrt2Q2) * 11 + 262144 * (31 - 41 * sqrt2Q2)) := by rw [h64]
        _ = 6081088 * 17 - 72973056 * sqrt2Q2 + 3283900 := by ring1
        _ = 6081088 * (12 * AlgElem.scalar (17 / 12)) - 72973056 * sqrt2Q2 + 3283900 := by rw [h12]
        _ = 72973056 * (AlgElem.scalar (17 / 12) - sqrt2Q2) + 3283900 := by ring1
    rw [hEq]
    exact ordQSqrt2.pos_add (ordQSqrt2.pos_mul (ord_pos_ofNat ordQSqrt2 72973056) hS2B.2)
      (ord_pos_ofNat ordQSqrt2 3283900)
  have hPolyNz : windowCubicPolyQ2.isZero = false :=
    poly_isZero_false_of_eval_ne_zero (ordQSqrt2.pos_ne_zero hValHi)
  have hIntPos : ordQSqrt2.Pos (AlgElem.scalar (11 / 64) - AlgElem.scalar (5 / 32)) := by
    rw [scalar_sub_eq]; exact pos_scalar_Q2 (by decide +kernel)
  have hSign : ordQSqrt2.Pos
      (-(windowCubicPolyQ2.eval (AlgElem.scalar (5 / 32)) * windowCubicPolyQ2.eval (AlgElem.scalar (11 / 64)))) := by
    have hEq : -(windowCubicPolyQ2.eval (AlgElem.scalar (5 / 32)) * windowCubicPolyQ2.eval (AlgElem.scalar (11 / 64))) =
        (-(windowCubicPolyQ2.eval (AlgElem.scalar (5 / 32)))) * windowCubicPolyQ2.eval (AlgElem.scalar (11 / 64)) := by
      ring1
    rw [hEq]; exact ordQSqrt2.pos_mul hValLo hValHi
  let ext := adjoinOrderedRoot fieldQSqrt2 ordQSqrt2 windowCubicPolyQ2 hPolyNz
    (AlgElem.scalar (5 / 32)) (AlgElem.scalar (11 / 64)) hIntPos hSign
  let E := ext.field
  let ordE := ext.ord
  let ι := ext.incl
  let s2 : AlgElem E.toFinAlgebra := ι.toFun sqrt2Q2
  let r : AlgElem E.toFinAlgebra := 1 + 2 * s2
  let x0 : AlgElem E.toFinAlgebra := ext.root
  let x1 : AlgElem E.toFinAlgebra := logisticMap r x0
  let x2 : AlgElem E.toFinAlgebra := logisticMap r x1
  have hs2Sq : s2 * s2 = 2 := by
    dsimp only [s2]; rw [← ι.map_mul, sqrt2Q2_sq, algHom_ofNat_qw ι 2]
  have hs2Bounds : ordE.Pos (s2 - AlgElem.scalar (7 / 5)) ∧ ordE.Pos (AlgElem.scalar (17 / 12) - s2) := by
    constructor
    · rw [← algHom_scalar_qw ι (7 / 5), algHom_sub_qw]; exact ext.incl_pos hS2B.1
    · rw [← algHom_scalar_qw ι (17 / 12), algHom_sub_qw]; exact ext.incl_pos hS2B.2
  have hs2Pos : ordE.Pos s2 := by
    apply ordE.pos_of_pos_mul_left (ord_pos_ofNat ordE 5)
    have h5 : (5 : AlgElem E.toFinAlgebra) * AlgElem.scalar (7 / 5) = 7 := by
      rw [mul_scalar_div_nat (7 : Rational) 5, ← ofNat_eq_scalar 7]
    have hEq : 5 * s2 = 5 * (s2 - AlgElem.scalar (7 / 5)) + 7 := by
      calc 5 * s2 = 5 * (s2 - AlgElem.scalar (7 / 5)) + 5 * AlgElem.scalar (7 / 5) := by ring1
        _ = 5 * (s2 - AlgElem.scalar (7 / 5)) + 7 := by rw [h5]
    rw [hEq]; exact ordE.pos_add (ordE.pos_mul (ord_pos_ofNat ordE 5) hs2Bounds.1) (ord_pos_ofNat ordE 7)
  have hrBounds : ordE.Pos (5 * r - 19) ∧ ordE.Pos (23 - 6 * r) := by
    constructor
    · have h5 : (5 : AlgElem E.toFinAlgebra) * AlgElem.scalar (7 / 5) = 7 := by
        rw [mul_scalar_div_nat (7 : Rational) 5, ← ofNat_eq_scalar 7]
      have hEq : 5 * r - 19 = 10 * (s2 - AlgElem.scalar (7 / 5)) := by
        dsimp only [r]
        calc 5 * (1 + 2 * s2) - 19 = 10 * s2 - 2 * 7 := by ring1
          _ = 10 * s2 - 2 * (5 * AlgElem.scalar (7 / 5)) := by rw [h5]
          _ = 10 * (s2 - AlgElem.scalar (7 / 5)) := by ring1
      rw [hEq]; exact ordE.pos_mul (ord_pos_ofNat ordE 10) hs2Bounds.1
    · have h12 : (12 : AlgElem E.toFinAlgebra) * AlgElem.scalar (17 / 12) = 17 := by
        rw [mul_scalar_div_nat (17 : Rational) 12, ← ofNat_eq_scalar 17]
      have hEq : 23 - 6 * r = 12 * (AlgElem.scalar (17 / 12) - s2) := by
        dsimp only [r]
        calc 23 - 6 * (1 + 2 * s2) = 17 - 12 * s2 := by ring1
          _ = 12 * AlgElem.scalar (17 / 12) - 12 * s2 := by rw [h12]
          _ = 12 * (AlgElem.scalar (17 / 12) - s2) := by ring1
      rw [hEq]; exact ordE.pos_mul (ord_pos_ofNat ordE 12) hs2Bounds.2
  have hrPos : ordE.Pos r := by
    apply ordE.pos_of_pos_mul_left (ord_pos_ofNat ordE 5)
    have hEq : 5 * r = (5 * r - 19) + 19 := by ring1
    rw [hEq]; exact ordE.pos_add hrBounds.1 (ord_pos_ofNat ordE 19)
  have hx0Bounds : ordE.Pos (x0 - AlgElem.scalar (5 / 32)) ∧ ordE.Pos (AlgElem.scalar (11 / 64) - x0) := by
    constructor
    · have h := ext.gt_lower; rwa [algHom_scalar_qw ι (5 / 32)] at h
    · have h := ext.lt_upper; rwa [algHom_scalar_qw ι (11 / 64)] at h
  -- Root vanishing on `x0, x1, x2`:
  have hx0Root : windowCubicScaled s2 x0 = 0 := by
    have hR := ext.is_root
    have hEv : evalPolyRing ι.ringMap windowCubicPolyQ2 x0 = windowCubicScaled s2 x0 := by
      change (((0 * x0 + ι.toFun 343) * x0 + ι.toFun (-(490 + 49 * sqrt2Q2))) * x0 +
        ι.toFun (91 + 112 * sqrt2Q2)) * x0 + ι.toFun (31 - 41 * sqrt2Q2) = _
      rw [algHom_neg_qw, ι.map_add, ι.map_add, ← algHom_sub_qw, ι.map_mul, ι.map_mul, ι.map_mul,
        algHom_ofNat_qw ι 343, algHom_ofNat_qw ι 490, algHom_ofNat_qw ι 49,
        algHom_ofNat_qw ι 91, algHom_ofNat_qw ι 112, algHom_ofNat_qw ι 31, algHom_ofNat_qw ι 41]
      unfold windowCubicScaled; dsimp only [s2]; ring1
    rwa [hEv] at hR
  have hx1Root : windowCubicScaled s2 x1 = 0 := by
    dsimp only [x1, r]; rw [windowCubicScaled_logisticMap hs2Sq x0, hx0Root, mul_zero]
  have hx2Root : windowCubicScaled s2 x2 = 0 := by
    dsimp only [x2, r]; rw [windowCubicScaled_logisticMap hs2Sq x1, hx1Root, mul_zero]
  -- Bracket propagation via cleared-denominator integer algebra:
  have h32_x0 : (32 : AlgElem E.toFinAlgebra) * AlgElem.scalar (5 / 32) = 5 := by
    rw [mul_scalar_div_nat (5 : Rational) 32, ← ofNat_eq_scalar 5]
  have h64_x0 : (64 : AlgElem E.toFinAlgebra) * AlgElem.scalar (11 / 64) = 11 := by
    rw [mul_scalar_div_nat (11 : Rational) 64, ← ofNat_eq_scalar 11]
  have h2_half : (2 : AlgElem E.toFinAlgebra) * AlgElem.scalar (1 / 2) = 1 := by
    rw [mul_scalar_div_nat (1 : Rational) 2, AlgElem.scalar_one]
  have h8_58 : (8 : AlgElem E.toFinAlgebra) * AlgElem.scalar (5 / 8) = 5 := by
    rw [mul_scalar_div_nat (5 : Rational) 8, ← ofNat_eq_scalar 5]
  have h8_78 : (8 : AlgElem E.toFinAlgebra) * AlgElem.scalar (7 / 8) = 7 := by
    rw [mul_scalar_div_nat (7 : Rational) 8, ← ofNat_eq_scalar 7]
  have hx0LoInt : ordE.Pos (32 * x0 - 5) := by
    have h := ordE.pos_mul (ord_pos_ofNat ordE 32) hx0Bounds.1
    have hEq : 32 * (x0 - AlgElem.scalar (5 / 32)) = 32 * x0 - 5 := by
      calc 32 * (x0 - AlgElem.scalar (5 / 32)) = 32 * x0 - 32 * AlgElem.scalar (5 / 32) := by ring1
        _ = 32 * x0 - 5 := by rw [h32_x0]
    rwa [hEq] at h
  have hx0HiInt : ordE.Pos (11 - 64 * x0) := by
    have h := ordE.pos_mul (ord_pos_ofNat ordE 64) hx0Bounds.2
    have hEq : 64 * (AlgElem.scalar (11 / 64) - x0) = 11 - 64 * x0 := by
      calc 64 * (AlgElem.scalar (11 / 64) - x0) = 64 * AlgElem.scalar (11 / 64) - 64 * x0 := by ring1
        _ = 11 - 64 * x0 := by rw [h64_x0]
    rwa [hEq] at h
  have hx1Bounds : ordE.Pos (x1 - AlgElem.scalar (1 / 2)) ∧ ordE.Pos (AlgElem.scalar (5 / 8) - x1) := by
    have hx0Q1 : ordE.Pos (1024 * (x0 * (1 - x0)) - 135) := by
      have hSum : ordE.Pos (54 - 64 * x0) := by
        have hEq : 54 - 64 * x0 = (11 - 64 * x0) + 43 := by ring1
        rw [hEq]; exact ordE.pos_add hx0HiInt (ord_pos_ofNat ordE 43)
      have hProd := ordE.pos_mul hx0LoInt hSum
      have hEq : (32 * x0 - 5) * (54 - 64 * x0) = 2 * (1024 * (x0 * (1 - x0)) - 135) := by ring1
      rw [hEq] at hProd
      exact ordE.pos_of_pos_mul_left (ord_pos_ofNat ordE 2) hProd
    have hx0Q2 : ordE.Pos (583 - 4096 * (x0 * (1 - x0))) := by
      have hSum : ordE.Pos (53 - 64 * x0) := by
        have hEq : 53 - 64 * x0 = (11 - 64 * x0) + 42 := by ring1
        rw [hEq]; exact ordE.pos_add hx0HiInt (ord_pos_ofNat ordE 42)
      have hProd := ordE.pos_mul hx0HiInt hSum
      have hEq : (11 - 64 * x0) * (53 - 64 * x0) = 583 - 4096 * (x0 * (1 - x0)) := by ring1
      rwa [hEq] at hProd
    constructor
    · apply ordE.pos_of_pos_mul_left (ord_pos_ofNat ordE 5120)
      have h1 := ordE.pos_mul (ordE.pos_mul (ord_pos_ofNat ordE 5) hrPos) hx0Q1
      have h2 := ordE.pos_mul hrBounds.1 (ord_pos_ofNat ordE 135)
      have h3 := ordE.pos_add (ordE.pos_add h1 h2) (ord_pos_ofNat ordE 5)
      have hEq : ((5 * r) * (1024 * (x0 * (1 - x0)) - 135) + (5 * r - 19) * 135) + 5 =
          5120 * (x1 - AlgElem.scalar (1 / 2)) := by
        dsimp only [x1]; unfold logisticMap
        calc ((5 * r) * (1024 * (x0 * (1 - x0)) - 135) + (5 * r - 19) * 135) + 5
            = 5120 * (r * x0 * (1 - x0)) - 2560 * 1 := by ring1
          _ = 5120 * (r * x0 * (1 - x0)) - 2560 * (2 * AlgElem.scalar (1 / 2)) := by rw [h2_half]
          _ = 5120 * (r * x0 * (1 - x0) - AlgElem.scalar (1 / 2)) := by ring1
      rwa [hEq] at h3
    · apply ordE.pos_of_pos_mul_left (ord_pos_ofNat ordE 24576)
      have h1 := ordE.pos_mul (ordE.pos_mul (ord_pos_ofNat ordE 6) hrPos) hx0Q2
      have h2 := ordE.pos_mul hrBounds.2 (ord_pos_ofNat ordE 583)
      have h3 := ordE.pos_add (ordE.pos_add h1 h2) (ord_pos_ofNat ordE 1951)
      have hEq : ((6 * r) * (583 - 4096 * (x0 * (1 - x0))) + (23 - 6 * r) * 583) + 1951 =
          24576 * (AlgElem.scalar (5 / 8) - x1) := by
        dsimp only [x1]; unfold logisticMap
        calc ((6 * r) * (583 - 4096 * (x0 * (1 - x0))) + (23 - 6 * r) * 583) + 1951
            = 3072 * 5 - 24576 * (r * x0 * (1 - x0)) := by ring1
          _ = 3072 * (8 * AlgElem.scalar (5 / 8)) - 24576 * (r * x0 * (1 - x0)) := by rw [h8_58]
          _ = 24576 * (AlgElem.scalar (5 / 8) - r * x0 * (1 - x0)) := by ring1
      rwa [hEq] at h3
  have hx1LoInt : ordE.Pos (2 * x1 - 1) := by
    have h := ordE.pos_mul (ord_pos_ofNat ordE 2) hx1Bounds.1
    have hEq : 2 * (x1 - AlgElem.scalar (1 / 2)) = 2 * x1 - 1 := by
      calc 2 * (x1 - AlgElem.scalar (1 / 2)) = 2 * x1 - 2 * AlgElem.scalar (1 / 2) := by ring1
        _ = 2 * x1 - 1 := by rw [h2_half]
    rwa [hEq] at h
  have hx1HiInt : ordE.Pos (5 - 8 * x1) := by
    have h := ordE.pos_mul (ord_pos_ofNat ordE 8) hx1Bounds.2
    have hEq : 8 * (AlgElem.scalar (5 / 8) - x1) = 5 - 8 * x1 := by
      calc 8 * (AlgElem.scalar (5 / 8) - x1) = 8 * AlgElem.scalar (5 / 8) - 8 * x1 := by ring1
        _ = 5 - 8 * x1 := by rw [h8_58]
    rwa [hEq] at h
  have hx2Bounds : ordE.Pos (x2 - AlgElem.scalar (7 / 8)) ∧ ordE.Pos (1 - x2) := by
    have hx1Q1 : ordE.Pos (64 * (x1 * (1 - x1)) - 15) := by
      have hSum : ordE.Pos (8 * x1 - 3) := by
        have hEq : 8 * x1 - 3 = 4 * (2 * x1 - 1) + 1 := by ring1
        rw [hEq]; exact ordE.pos_add (ordE.pos_mul (ord_pos_ofNat ordE 4) hx1LoInt) ordE.pos_one
      have hProd := ordE.pos_mul hx1HiInt hSum
      have hEq : (5 - 8 * x1) * (8 * x1 - 3) = 64 * (x1 * (1 - x1)) - 15 := by ring1
      rwa [hEq] at hProd
    have hx1Q2 : ordE.Pos (1 - 4 * (x1 * (1 - x1))) := by
      have hEq : 1 - 4 * (x1 * (1 - x1)) = (2 * x1 - 1) * (2 * x1 - 1) := by ring1
      rw [hEq]; exact ordE.pos_mul hx1LoInt hx1LoInt
    constructor
    · apply ordE.pos_of_pos_mul_left (ord_pos_ofNat ordE 320)
      have h1 := ordE.pos_mul (ordE.pos_mul (ord_pos_ofNat ordE 5) hrPos) hx1Q1
      have h2 := ordE.pos_mul hrBounds.1 (ord_pos_ofNat ordE 15)
      have h3 := ordE.pos_add (ordE.pos_add h1 h2) (ord_pos_ofNat ordE 5)
      have hEq : ((5 * r) * (64 * (x1 * (1 - x1)) - 15) + (5 * r - 19) * 15) + 5 =
          320 * (x2 - AlgElem.scalar (7 / 8)) := by
        dsimp only [x2]; unfold logisticMap
        calc ((5 * r) * (64 * (x1 * (1 - x1)) - 15) + (5 * r - 19) * 15) + 5
            = 320 * (r * x1 * (1 - x1)) - 40 * 7 := by ring1
          _ = 320 * (r * x1 * (1 - x1)) - 40 * (8 * AlgElem.scalar (7 / 8)) := by rw [h8_78]
          _ = 320 * (r * x1 * (1 - x1) - AlgElem.scalar (7 / 8)) := by ring1
      rwa [hEq] at h3
    · apply ordE.pos_of_pos_mul_left (ord_pos_ofNat ordE 24)
      have h1 := ordE.pos_mul (ordE.pos_mul (ord_pos_ofNat ordE 6) hrPos) hx1Q2
      have h2 := ordE.pos_mul hrBounds.2 ordE.pos_one
      have h3 := ordE.pos_add (ordE.pos_add h1 h2) ordE.pos_one
      have hEq : ((6 * r) * (1 - 4 * (x1 * (1 - x1))) + (23 - 6 * r) * 1) + 1 = 24 * (1 - x2) := by
        dsimp only [x2]; unfold logisticMap; ring1
      rwa [hEq] at h3
  have hx2LoInt : ordE.Pos (8 * x2 - 7) := by
    have h := ordE.pos_mul (ord_pos_ofNat ordE 8) hx2Bounds.1
    have hEq : 8 * (x2 - AlgElem.scalar (7 / 8)) = 8 * x2 - 7 := by
      calc 8 * (x2 - AlgElem.scalar (7 / 8)) = 8 * x2 - 8 * AlgElem.scalar (7 / 8) := by ring1
        _ = 8 * x2 - 7 := by rw [h8_78]
    rwa [hEq] at h
  have hFx2LtHalf : ordE.Pos (AlgElem.scalar (1 / 2) - logisticMap r x2) := by
    have hx2Q : ordE.Pos (7 - 64 * (x2 * (1 - x2))) := by
      have hSum : ordE.Pos (8 * x2 - 1) := by
        have hEq : 8 * x2 - 1 = (8 * x2 - 7) + 6 := by ring1
        rw [hEq]; exact ordE.pos_add hx2LoInt (ord_pos_ofNat ordE 6)
      have hProd := ordE.pos_mul hx2LoInt hSum
      have hEq : (8 * x2 - 7) * (8 * x2 - 1) = 7 - 64 * (x2 * (1 - x2)) := by ring1
      rwa [hEq] at hProd
    apply ordE.pos_of_pos_mul_left (ord_pos_ofNat ordE 384)
    have h1 := ordE.pos_mul (ordE.pos_mul (ord_pos_ofNat ordE 6) hrPos) hx2Q
    have h2 := ordE.pos_mul hrBounds.2 (ord_pos_ofNat ordE 7)
    have h3 := ordE.pos_add (ordE.pos_add h1 h2) (ord_pos_ofNat ordE 31)
    have hEq : ((6 * r) * (7 - 64 * (x2 * (1 - x2))) + (23 - 6 * r) * 7) + 31 =
        384 * (AlgElem.scalar (1 / 2) - logisticMap r x2) := by
      unfold logisticMap
      calc ((6 * r) * (7 - 64 * (x2 * (1 - x2))) + (23 - 6 * r) * 7) + 31
          = 192 * 1 - 384 * (r * x2 * (1 - x2)) := by ring1
        _ = 192 * (2 * AlgElem.scalar (1 / 2)) - 384 * (r * x2 * (1 - x2)) := by rw [h2_half]
        _ = 384 * (AlgElem.scalar (1 / 2) - r * x2 * (1 - x2)) := by ring1
    rwa [hEq] at h3
  have hlt01 : ordE.Pos (x1 - x0) := by
    have hGap : ordE.Pos (AlgElem.scalar (A := E.toFinAlgebra) (1 / 2) - AlgElem.scalar (11 / 64)) := by
      rw [scalar_sub_eq, ← algHom_scalar_qw ι]; exact ext.incl_pos (pos_scalar_Q2 (by decide +kernel))
    exact ordE.lt_trans (ordE.lt_trans hx0Bounds.2 hGap) hx1Bounds.1
  have hlt12 : ordE.Pos (x2 - x1) := by
    have hGap : ordE.Pos (AlgElem.scalar (A := E.toFinAlgebra) (7 / 8) - AlgElem.scalar (5 / 8)) := by
      rw [scalar_sub_eq, ← algHom_scalar_qw ι]; exact ext.incl_pos (pos_scalar_Q2 (by decide +kernel))
    exact ordE.lt_trans (ordE.lt_trans hx1Bounds.2 hGap) hx2Bounds.1
  have hlt02 : ordE.Pos (x2 - x0) := ordE.lt_trans hlt01 hlt12
  -- Monic cubic splitting via 3-point Vandermonde elimination:
  have hSplit : ∀ x : AlgElem E.toFinAlgebra,
      windowCubicScaled s2 x = 343 * ((x - x0) * (x - x1) * (x - x2)) := by
    let A : AlgElem E.toFinAlgebra := 343 * (x0 + x1 + x2) - (490 + 49 * s2)
    let B : AlgElem E.toFinAlgebra := (91 + 112 * s2) - 343 * (x0 * x1 + x0 * x2 + x1 * x2)
    let C : AlgElem E.toFinAlgebra := (31 - 41 * s2) + 343 * (x0 * x1 * x2)
    have hDiff : ∀ x : AlgElem E.toFinAlgebra,
        windowCubicScaled s2 x - 343 * ((x - x0) * (x - x1) * (x - x2)) = A * x ^ 2 + B * x + C := fun x => by
      unfold windowCubicScaled; dsimp only [A, B, C]; ring1
    have hD0 : A * x0 ^ 2 + B * x0 + C = 0 := by rw [← hDiff x0, hx0Root]; ring1
    have hD1 : A * x1 ^ 2 + B * x1 + C = 0 := by rw [← hDiff x1, hx1Root]; ring1
    have hD2 : A * x2 ^ 2 + B * x2 + C = 0 := by rw [← hDiff x2, hx2Root]; ring1
    have hAB01 : A * (x1 + x0) + B = 0 := by
      have hM : (x1 - x0) * (A * (x1 + x0) + B) = 0 := by
        calc (x1 - x0) * (A * (x1 + x0) + B) = (A * x1 ^ 2 + B * x1 + C) - (A * x0 ^ 2 + B * x0 + C) := by ring1
          _ = 0 - 0 := by rw [hD1, hD0]
          _ = 0 := by ring1
      exact ExplicitField.eq_zero_of_mul_eq_zero_left (ordE.pos_ne_zero hlt01) hM
    have hAB02 : A * (x2 + x0) + B = 0 := by
      have hM : (x2 - x0) * (A * (x2 + x0) + B) = 0 := by
        calc (x2 - x0) * (A * (x2 + x0) + B) = (A * x2 ^ 2 + B * x2 + C) - (A * x0 ^ 2 + B * x0 + C) := by ring1
          _ = 0 - 0 := by rw [hD2, hD0]
          _ = 0 := by ring1
      exact ExplicitField.eq_zero_of_mul_eq_zero_left (ordE.pos_ne_zero hlt02) hM
    have hA0 : A = 0 := by
      have hM : (x2 - x1) * A = 0 := by
        calc (x2 - x1) * A = (A * (x2 + x0) + B) - (A * (x1 + x0) + B) := by ring1
          _ = 0 - 0 := by rw [hAB02, hAB01]
          _ = 0 := by ring1
      exact ExplicitField.eq_zero_of_mul_eq_zero_left (ordE.pos_ne_zero hlt12) hM
    have hB0 : B = 0 := by rw [hA0, zero_mul, zero_add] at hAB01; exact hAB01
    have hC0 : C = 0 := by rw [hA0, hB0, zero_mul, zero_mul, zero_add, zero_add] at hD0; exact hD0
    intro x
    have hZ := hDiff x
    rw [hA0, hB0, hC0] at hZ
    calc windowCubicScaled s2 x
        = (windowCubicScaled s2 x - 343 * ((x - x0) * (x - x1) * (x - x2))) +
            343 * ((x - x0) * (x - x1) * (x - x2)) := by ring1
      _ = (0 * x ^ 2 + 0 * x + 0) + 343 * ((x - x0) * (x - x1) * (x - x2)) := by rw [hZ]
      _ = 343 * ((x - x0) * (x - x1) * (x - x2)) := by ring1
  -- Exact 3-cycle closure `f_r(x2) = x0`:
  have h343Nz : (343 : AlgElem E.toFinAlgebra) ≠ 0 := ordE.pos_ne_zero (ord_pos_ofNat ordE 343)
  have hMap20 : logisticMap r x2 = x0 := by
    have hRoot3 : windowCubicScaled s2 (logisticMap r x2) = 0 := by
      dsimp only [r]; rw [windowCubicScaled_logisticMap hs2Sq x2, hx2Root, mul_zero]
    rw [hSplit (logisticMap r x2)] at hRoot3
    have hProd0 := ExplicitField.eq_zero_of_mul_eq_zero_left h343Nz hRoot3
    have hNe2 : logisticMap r x2 - x2 ≠ 0 := by
      have hLt : ordE.Pos (x2 - logisticMap r x2) :=
        ordE.lt_trans (ordE.lt_trans hFx2LtHalf hx1Bounds.1) hlt12
      intro h0
      have hEq : x2 - logisticMap r x2 = -(logisticMap r x2 - x2) := by ring1
      rw [h0] at hEq
      have hZ : x2 - logisticMap r x2 = 0 := by rw [hEq]; ring1
      rw [hZ] at hLt; exact ordE.not_pos_zero hLt
    have hNe1 : logisticMap r x2 - x1 ≠ 0 := by
      have hLt : ordE.Pos (x1 - logisticMap r x2) := ordE.lt_trans hFx2LtHalf hx1Bounds.1
      intro h0
      have hEq : x1 - logisticMap r x2 = -(logisticMap r x2 - x1) := by ring1
      rw [h0] at hEq
      have hZ : x1 - logisticMap r x2 = 0 := by rw [hEq]; ring1
      rw [hZ] at hLt; exact ordE.not_pos_zero hLt
    have h01 : (logisticMap r x2 - x0) * (logisticMap r x2 - x1) = 0 :=
      ExplicitField.eq_zero_of_mul_eq_zero_right hNe2 hProd0
    have h0 : logisticMap r x2 - x0 = 0 := ExplicitField.eq_zero_of_mul_eq_zero_right hNe1 h01
    calc logisticMap r x2 = (logisticMap r x2 - x0) + x0 := by ring1
      _ = 0 + x0 := by rw [h0]
      _ = x0 := by ring1
  -- Exact tangent-bifurcation multiplier identity `f_r'(x0) * f_r'(x1) * f_r'(x2) = 1`:
  have hMult1 : logisticDeriv r x0 * logisticDeriv r x1 * logisticDeriv r x2 = 1 := by
    have hHalf := hSplit (AlgElem.scalar (1 / 2))
    have hScaledHalf : 8 * windowCubicScaled s2 (AlgElem.scalar (1 / 2)) =
        343 - 2 * (490 + 49 * s2) + 4 * (91 + 112 * s2) + 8 * (31 - 41 * s2) := by
      unfold windowCubicScaled
      have hH2 : (4 : AlgElem E.toFinAlgebra) * (AlgElem.scalar (1 / 2)) ^ 2 = 1 := by
        calc (4 : AlgElem E.toFinAlgebra) * (AlgElem.scalar (1 / 2)) ^ 2
            = (2 * AlgElem.scalar (1 / 2)) * (2 * AlgElem.scalar (1 / 2)) := by ring1
          _ = 1 * 1 := by rw [h2_half]
          _ = 1 := by ring1
      have hH3 : (8 : AlgElem E.toFinAlgebra) * (AlgElem.scalar (1 / 2)) ^ 3 = 1 := by
        calc (8 : AlgElem E.toFinAlgebra) * (AlgElem.scalar (1 / 2)) ^ 3
            = (2 * AlgElem.scalar (1 / 2)) * ((2 * AlgElem.scalar (1 / 2)) * (2 * AlgElem.scalar (1 / 2))) := by ring1
          _ = 1 * (1 * 1) := by rw [h2_half]
          _ = 1 := by ring1
      calc 8 * (343 * (AlgElem.scalar (1 / 2)) ^ 3 - (490 + 49 * s2) * (AlgElem.scalar (1 / 2)) ^ 2 +
              (91 + 112 * s2) * AlgElem.scalar (1 / 2) + (31 - 41 * s2))
          = 343 * (8 * (AlgElem.scalar (1 / 2)) ^ 3) - 2 * (490 + 49 * s2) * (4 * (AlgElem.scalar (1 / 2)) ^ 2) +
              4 * (91 + 112 * s2) * (2 * AlgElem.scalar (1 / 2)) + 8 * (31 - 41 * s2) := by ring1
        _ = 343 - 2 * (490 + 49 * s2) + 4 * (91 + 112 * s2) + 8 * (31 - 41 * s2) := by
            rw [hH3, hH2, h2_half]; ring1
    have hDerivProd :
        343 * (logisticDeriv r x0 * logisticDeriv r x1 * logisticDeriv r x2) =
        r ^ 3 * (8 * windowCubicScaled s2 (AlgElem.scalar (1 / 2))) := by
      rw [hHalf]
      unfold logisticDeriv
      have hF : ∀ y : AlgElem E.toFinAlgebra, 1 - 2 * y = 2 * (AlgElem.scalar (1 / 2) - y) := fun y => by
        calc 1 - 2 * y = (2 * AlgElem.scalar (1 / 2)) - 2 * y := by rw [h2_half]
          _ = 2 * (AlgElem.scalar (1 / 2) - y) := by ring1
      rw [hF x0, hF x1, hF x2]; ring1
    have h343Eq : 343 * (logisticDeriv r x0 * logisticDeriv r x1 * logisticDeriv r x2 - 1) = 0 := by
      have hId := windowMultiplier_scaled_half hs2Sq
      calc 343 * (logisticDeriv r x0 * logisticDeriv r x1 * logisticDeriv r x2 - 1)
          = 343 * (logisticDeriv r x0 * logisticDeriv r x1 * logisticDeriv r x2) - 343 := by ring1
        _ = r ^ 3 * (8 * windowCubicScaled s2 (AlgElem.scalar (1 / 2))) - 343 := by rw [hDerivProd]
        _ = (1 + 2 * s2) ^ 3 * (343 - 2 * (490 + 49 * s2) + 4 * (91 + 112 * s2) + 8 * (31 - 41 * s2)) - 343 := by
            rw [hScaledHalf]
        _ = 343 - 343 := by rw [hId]
        _ = 0 := by ring1
    have hSub0 := ExplicitField.eq_zero_of_mul_eq_zero_left h343Nz h343Eq
    calc logisticDeriv r x0 * logisticDeriv r x1 * logisticDeriv r x2
        = (logisticDeriv r x0 * logisticDeriv r x1 * logisticDeriv r x2 - 1) + 1 := by ring1
      _ = 0 + 1 := by rw [hSub0]
      _ = 1 := by ring1
  exact
    { dim := ext.dim
      field := E
      ord := ordE
      r := r
      x0 := x0
      x1 := x1
      x2 := x2
      embedding :=
        { inclQ2 := ι
          inclQ2_pos := ext.incl_pos
          sqrt2 := s2
          sqrt2_sq := hs2Sq
          sqrt2_pos := hs2Pos
          r_eq := rfl }
      bounds :=
        { x0_bounds := hx0Bounds
          x1_bounds := hx1Bounds
          x2_bounds := hx2Bounds
          lt01 := hlt01
          lt12 := hlt12 }
      laws :=
        { map01 := rfl
          map12 := rfl
          map20 := hMap20
          cubic_roots := ⟨hx0Root, hx1Root, hx2Root⟩
          multiplier_eq_one := hMult1 } }

/-! ### Exact minimal period-`n` algebraic orbits for every `n ≥ 1` -/

set_option genInjectivity false in
/-- Packaged exact minimal period-`n` algebraic orbit of `f_r(x) = (1 + 2√2) x (1 - x)` inside
a finite-dimensional Archimedean ordered extension of `ℚ`. -/
structure WindowPeriodicOrbit (n : Nat) where
  /-- Degree of the ordered field extension over `ℚ`. -/
  dim : Nat
  /-- Explicit finite-dimensional field over `ℚ`. -/
  field : FinFieldExt Rational dim
  /-- Computable Archimedean order on `field`. -/
  ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  /-- Positive square root `√2` in `field`. -/
  sqrt2 : AlgElem field.toFinAlgebra
  /-- Exact square identity `√2^2 = 2`. -/
  sqrt2_sq : sqrt2 * sqrt2 = 2
  /-- Positivity `0 < √2`. -/
  sqrt2_pos : ord.Pos sqrt2
  /-- Exact periodic point `p` with `f_r^[n](p) = p`. -/
  point : AlgElem field.toFinAlgebra
  /-- Exact periodicity `f_r^[n](p) = p`. -/
  periodic : iterLogistic (1 + 2 * sqrt2) n point = point
  /-- Exact minimality: `f_r^[k](p) ≠ p` for all `0 < k < n`. -/
  minimal : ∀ k : Nat, 0 < k → k < n → iterLogistic (1 + 2 * sqrt2) k point ≠ point

private theorem windowPeriodThree_r_pos : windowPeriodThree.ord.Pos windowPeriodThree.r := by
  have h2s : 2 * windowPeriodThree.embedding.sqrt2 =
      windowPeriodThree.embedding.sqrt2 + windowPeriodThree.embedding.sqrt2 := by ring1
  rw [windowPeriodThree.embedding.r_eq, h2s]
  exact windowPeriodThree.ord.pos_add windowPeriodThree.ord.pos_one
    (windowPeriodThree.ord.pos_add windowPeriodThree.embedding.sqrt2_pos windowPeriodThree.embedding.sqrt2_pos)

private theorem map_one_half_lt_x1 {d : Nat} {F : FinFieldExt Rational d}
    {ord : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {ι : AlgHom windowPeriodThree.field.toFinAlgebra F.toFinAlgebra}
    (hPos : ∀ {x}, windowPeriodThree.ord.Pos x → ord.Pos (ι.toFun x)) :
    ord.Pos (ι.toFun windowPeriodThree.x1 - AlgElem.scalar (1 / 2)) := by
  have h := hPos windowPeriodThree.bounds.x1_bounds.1
  rwa [← algHom_sub_qw, algHom_scalar_qw] at h

private theorem map_r_pos {d : Nat} {F : FinFieldExt Rational d}
    {ord : ArchimedeanOrderedField (AlgElem F.toFinAlgebra)}
    {ι : AlgHom windowPeriodThree.field.toFinAlgebra F.toFinAlgebra}
    (hPos : ∀ {x}, windowPeriodThree.ord.Pos x → ord.Pos (ι.toFun x)) :
    ord.Pos (ι.toFun windowPeriodThree.r) :=
  hPos windowPeriodThree_r_pos

set_option genInjectivity false in
/-- Pull back a point `y ∈ [x0, x2]` along the decreasing branch `f_r` on `[x1, x2]`. -/
private structure PreimageB {d : Nat} (F : FinFieldExt Rational d)
    (ord : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (ι : AlgHom windowPeriodThree.field.toFinAlgebra F.toFinAlgebra)
    (y : AlgElem F.toFinAlgebra) where
  dim : Nat
  field : FinFieldExt Rational dim
  ord' : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  step : AlgHom F.toFinAlgebra field.toFinAlgebra
  step_pos : ∀ {x}, ord.Pos x → ord'.Pos (step.toFun x)
  pre : AlgElem field.toFinAlgebra
  ge_x1 : ord'.Nonneg (pre - step.toFun (ι.toFun windowPeriodThree.x1))
  le_x2 : ord'.Nonneg (step.toFun (ι.toFun windowPeriodThree.x2) - pre)
  maps_to : logisticMap (step.toFun (ι.toFun windowPeriodThree.r)) pre = step.toFun y

private def preimageOnB {d : Nat} (F : FinFieldExt Rational d)
    (ord : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (ι : AlgHom windowPeriodThree.field.toFinAlgebra F.toFinAlgebra)
    (hιPos : ∀ {x}, windowPeriodThree.ord.Pos x → ord.Pos (ι.toFun x))
    (y : AlgElem F.toFinAlgebra)
    (hyLo : ord.Nonneg (y - ι.toFun windowPeriodThree.x0))
    (hyHi : ord.Nonneg (ι.toFun windowPeriodThree.x2 - y)) : PreimageB F ord ι y :=
  let rF := ι.toFun windowPeriodThree.r
  let x0F := ι.toFun windowPeriodThree.x0
  let x1F := ι.toFun windowPeriodThree.x1
  let x2F := ι.toFun windowPeriodThree.x2
  if hEq2 : y = x2F then
    { dim := d, field := F, ord' := ord, step := AlgHom.id F.toFinAlgebra, step_pos := id
      pre := x1F
      ge_x1 := Or.inl (by change x1F - x1F = 0; ring1)
      le_x2 := Or.inr (by
        change ord.Pos (x2F - x1F)
        have h := hιPos windowPeriodThree.bounds.lt12
        rwa [← algHom_sub_qw] at h)
      maps_to := by
        change logisticMap rF x1F = y
        rw [hEq2]; dsimp only [rF, x1F, x2F]
        rw [← algHom_logisticMap, windowPeriodThree.laws.map12] }
  else if hEq0 : y = x0F then
    { dim := d, field := F, ord' := ord, step := AlgHom.id F.toFinAlgebra, step_pos := id
      pre := x2F
      ge_x1 := Or.inr (by
        change ord.Pos (x2F - x1F)
        have h := hιPos windowPeriodThree.bounds.lt12
        rwa [← algHom_sub_qw] at h)
      le_x2 := Or.inl (by change x2F - x2F = 0; ring1)
      maps_to := by
        change logisticMap rF x2F = y
        rw [hEq0]; dsimp only [rF, x0F, x2F]
        rw [← algHom_logisticMap, windowPeriodThree.laws.map20] }
  else
    let g : DensePolynomial (AlgElem F.toFinAlgebra) := ⟨[-rF, rF, -y]⟩
    have hgEval : ∀ t : AlgElem F.toFinAlgebra, g.eval t = logisticMap rF t - y := fun t => by
      change ((0 * t + (-rF)) * t + rF) * t + (-y) = rF * t * (1 - t) - y; ring1
    have hGt0 : ord.Pos (y - x0F) := match hyLo with
      | Or.inl h0 => False.elim (hEq0 (by
          calc y = (y - x0F) + x0F := by ring1
            _ = 0 + x0F := by rw [h0]
            _ = x0F := by ring1))
      | Or.inr hp => hp
    have hLt2 : ord.Pos (x2F - y) := match hyHi with
      | Or.inl h0 => False.elim (hEq2 (by
          calc y = x2F - (x2F - y) := by ring1
            _ = x2F - 0 := by rw [h0]
            _ = x2F := by ring1))
      | Or.inr hp => hp
    have hgX1 : ord.Pos (g.eval x1F) := by
      rw [hgEval x1F]; dsimp only [rF, x1F, x2F]
      rw [← algHom_logisticMap, windowPeriodThree.laws.map12]; exact hLt2
    have hgX2 : ord.Pos (-(g.eval x2F)) := by
      rw [hgEval x2F]; dsimp only [rF, x2F]
      rw [← algHom_logisticMap, windowPeriodThree.laws.map20]
      have hEq : -(x0F - y) = y - x0F := by ring1
      rw [hEq]; exact hGt0
    have hgNz : g.isZero = false := poly_isZero_false_of_eval_ne_zero (ord.pos_ne_zero hgX1)
    have h12 : ord.Pos (x2F - x1F) := by
      have h := hιPos windowPeriodThree.bounds.lt12; rwa [← algHom_sub_qw] at h
    have hSign : ord.Pos (-(g.eval x1F * g.eval x2F)) := by
      have hEq : -(g.eval x1F * g.eval x2F) = g.eval x1F * (-(g.eval x2F)) := by ring1
      rw [hEq]; exact ord.pos_mul hgX1 hgX2
    let ext := adjoinOrderedRoot F ord g hgNz x1F x2F h12 hSign
    { dim := ext.dim, field := ext.field, ord' := ext.ord, step := ext.incl, step_pos := ext.incl_pos
      pre := ext.root
      ge_x1 := Or.inr ext.gt_lower
      le_x2 := Or.inr ext.lt_upper
      maps_to := by
        have hR := ext.is_root
        have hEv : evalPolyRing ext.incl.ringMap g ext.root =
            logisticMap (ext.incl.toFun rF) ext.root - ext.incl.toFun y := by
          change ((0 * ext.root + ext.incl.toFun (-rF)) * ext.root + ext.incl.toFun rF) * ext.root +
            ext.incl.toFun (-y) = _
          rw [algHom_neg_qw, algHom_neg_qw]; unfold logisticMap; ring1
        rw [hEv] at hR
        calc logisticMap (ext.incl.toFun rF) ext.root
            = (logisticMap (ext.incl.toFun rF) ext.root - ext.incl.toFun y) + ext.incl.toFun y := by ring1
          _ = 0 + ext.incl.toFun y := by rw [hR]
          _ = ext.incl.toFun y := by ring1 }

set_option genInjectivity false in
/-- Pull back a point `y ∈ (x1, x2)` along the increasing branch `f_r` on `(x0, 1/2)`. -/
private structure PreimageA {d : Nat} (F : FinFieldExt Rational d)
    (ord : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (ι : AlgHom windowPeriodThree.field.toFinAlgebra F.toFinAlgebra)
    (y : AlgElem F.toFinAlgebra) where
  dim : Nat
  field : FinFieldExt Rational dim
  ord' : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  step : AlgHom F.toFinAlgebra field.toFinAlgebra
  step_pos : ∀ {x}, ord.Pos x → ord'.Pos (step.toFun x)
  pre : AlgElem field.toFinAlgebra
  gt_x0 : ord'.Pos (pre - step.toFun (ι.toFun windowPeriodThree.x0))
  lt_half : ord'.Pos (AlgElem.scalar (1 / 2) - pre)
  maps_to : logisticMap (step.toFun (ι.toFun windowPeriodThree.r)) pre = step.toFun y

private def preimageOnA {d : Nat} (F : FinFieldExt Rational d)
    (ord : ArchimedeanOrderedField (AlgElem F.toFinAlgebra))
    (ι : AlgHom windowPeriodThree.field.toFinAlgebra F.toFinAlgebra)
    (hιPos : ∀ {x}, windowPeriodThree.ord.Pos x → ord.Pos (ι.toFun x))
    (y : AlgElem F.toFinAlgebra)
    (hyLo : ord.Pos (y - ι.toFun windowPeriodThree.x1))
    (hyHi : ord.Pos (ι.toFun windowPeriodThree.x2 - y)) : PreimageA F ord ι y :=
  let rF := ι.toFun windowPeriodThree.r
  let x0F := ι.toFun windowPeriodThree.x0
  let x1F := ι.toFun windowPeriodThree.x1
  let x2F := ι.toFun windowPeriodThree.x2
  let halfF : AlgElem F.toFinAlgebra := AlgElem.scalar (1 / 2)
  let g : DensePolynomial (AlgElem F.toFinAlgebra) := ⟨[-rF, rF, -y]⟩
  have hgEval : ∀ t : AlgElem F.toFinAlgebra, g.eval t = logisticMap rF t - y := fun t => by
    change ((0 * t + (-rF)) * t + rF) * t + (-y) = rF * t * (1 - t) - y; ring1
  have hgX0 : ord.Pos (-(g.eval x0F)) := by
    rw [hgEval x0F]; dsimp only [rF, x0F]
    rw [← algHom_logisticMap, windowPeriodThree.laws.map01]
    have hEq : -(x1F - y) = y - x1F := by ring1
    rw [hEq]; exact hyLo
  have hHalfGtX2 : ord.Pos (logisticMap rF halfF - x2F) := by
    have h1 : x2F = logisticMap rF x1F := by
      dsimp only [rF, x1F, x2F]; rw [← algHom_logisticMap, windowPeriodThree.laws.map12]
    rw [h1]
    have hEq : logisticMap rF halfF - logisticMap rF x1F = rF * ((x1F - halfF) * (x1F - halfF)) := by
      unfold logisticMap
      have h2H : (2 : AlgElem F.toFinAlgebra) * halfF = 1 := by
        dsimp only [halfF]; rw [mul_scalar_div_nat (1 : Rational) 2, AlgElem.scalar_one]
      have hQuad : halfF * (1 - halfF) - x1F * (1 - x1F) = (x1F - halfF) * (x1F - halfF) := by
        calc halfF * (1 - halfF) - x1F * (1 - x1F)
            = halfF * (2 * halfF - halfF) - x1F * (2 * halfF - x1F) := by rw [h2H]
          _ = (x1F - halfF) * (x1F - halfF) := by ring1
      calc rF * halfF * (1 - halfF) - rF * x1F * (1 - x1F)
          = rF * (halfF * (1 - halfF) - x1F * (1 - x1F)) := by ring1
        _ = rF * ((x1F - halfF) * (x1F - halfF)) := by rw [hQuad]
    rw [hEq]
    have hx1Half := map_one_half_lt_x1 (ord := ord) (ι := ι) hιPos
    exact ord.pos_mul (map_r_pos (ord := ord) (ι := ι) hιPos) (ord.pos_mul hx1Half hx1Half)
  have hgHalf : ord.Pos (g.eval halfF) := by
    rw [hgEval halfF]; exact ord.lt_trans hyHi hHalfGtX2
  have hgNz : g.isZero = false := poly_isZero_false_of_eval_ne_zero (ord.pos_ne_zero hgHalf)
  have hX0Half : ord.Pos (halfF - x0F) := by
    have hGap : windowPeriodThree.ord.Pos (AlgElem.scalar (1 / 2) - windowPeriodThree.x0) := by
      have hG : windowPeriodThree.ord.Pos
          (AlgElem.scalar (A := windowPeriodThree.field.toFinAlgebra) (1 / 2) - AlgElem.scalar (11 / 64)) := by
        rw [scalar_sub_eq, ← algHom_scalar_qw windowPeriodThree.embedding.inclQ2]
        exact windowPeriodThree.embedding.inclQ2_pos (pos_scalar_Q2 (by decide +kernel))
      exact windowPeriodThree.ord.lt_trans windowPeriodThree.bounds.x0_bounds.2 hG
    have h := hιPos hGap; rwa [← algHom_sub_qw, algHom_scalar_qw] at h
  have hSign : ord.Pos (-(g.eval x0F * g.eval halfF)) := by
    have hEq : -(g.eval x0F * g.eval halfF) = (-(g.eval x0F)) * g.eval halfF := by ring1
    rw [hEq]; exact ord.pos_mul hgX0 hgHalf
  let ext := adjoinOrderedRoot F ord g hgNz x0F halfF hX0Half hSign
  { dim := ext.dim, field := ext.field, ord' := ext.ord, step := ext.incl, step_pos := ext.incl_pos
    pre := ext.root
    gt_x0 := ext.gt_lower
    lt_half := by have h := ext.lt_upper; rwa [algHom_scalar_qw] at h
    maps_to := by
      have hR := ext.is_root
      have hEv : evalPolyRing ext.incl.ringMap g ext.root =
          logisticMap (ext.incl.toFun rF) ext.root - ext.incl.toFun y := by
        change ((0 * ext.root + ext.incl.toFun (-rF)) * ext.root + ext.incl.toFun rF) * ext.root +
          ext.incl.toFun (-y) = _
        rw [algHom_neg_qw, algHom_neg_qw]; unfold logisticMap; ring1
      rw [hEv] at hR
      calc logisticMap (ext.incl.toFun rF) ext.root
          = (logisticMap (ext.incl.toFun rF) ext.root - ext.incl.toFun y) + ext.incl.toFun y := by ring1
        _ = 0 + ext.incl.toFun y := by rw [hR]
        _ = ext.incl.toFun y := by ring1 }

set_option genInjectivity false in
/-- Endpoint ordering, covering, and interior-iterate invariants for `PullbackBState`. -/
private structure PullbackBLaws (s : Nat) {dim : Nat} {field : FinFieldExt Rational dim}
    (ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra))
    (incl : AlgHom windowPeriodThree.field.toFinAlgebra field.toFinAlgebra)
    (u v : AlgElem field.toFinAlgebra) : Prop where
  x1_le_u : ord.Nonneg (u - incl.toFun windowPeriodThree.x1)
  u_lt_v : ord.Pos (v - u)
  v_le_x2 : ord.Nonneg (incl.toFun windowPeriodThree.x2 - v)
  v_lt_x2_of_pos : 0 < s → ord.Pos (incl.toFun windowPeriodThree.x2 - v)
  x1_lt_u_of_two : 2 ≤ s → ord.Pos (u - incl.toFun windowPeriodThree.x1)
  endpoints :
    (iterLogistic (incl.toFun windowPeriodThree.r) (s + 1) u = incl.toFun windowPeriodThree.x2 ∧
      iterLogistic (incl.toFun windowPeriodThree.r) (s + 1) v = incl.toFun windowPeriodThree.x0) ∨
    (iterLogistic (incl.toFun windowPeriodThree.r) (s + 1) u = incl.toFun windowPeriodThree.x0 ∧
      iterLogistic (incl.toFun windowPeriodThree.r) (s + 1) v = incl.toFun windowPeriodThree.x2)
  interior : ∀ {d2 : Nat} {F2 : FinFieldExt Rational d2}
      (ord2 : ArchimedeanOrderedField (AlgElem F2.toFinAlgebra))
      (ψ : AlgHom field.toFinAlgebra F2.toFinAlgebra),
      (∀ {x}, ord.Pos x → ord2.Pos (ψ.toFun x)) →
      ∀ t : AlgElem F2.toFinAlgebra,
        ord2.Pos (t - ψ.toFun u) → ord2.Pos (ψ.toFun v - t) →
        ∀ k : Nat, k ≤ s →
          ord2.Pos (iterLogistic (ψ.toFun (incl.toFun windowPeriodThree.r)) k t -
            ψ.toFun (incl.toFun windowPeriodThree.x1)) ∧
          ord2.Pos (ψ.toFun (incl.toFun windowPeriodThree.x2) -
            iterLogistic (ψ.toFun (incl.toFun windowPeriodThree.r)) k t)

set_option genInjectivity false in
/-- Inductive pullback state `[u, v] ⊆ [x1, x2]` whose `(s + 1)`-st iterate covers `[x0, x2]`
while keeping all intermediate iterates `0 ≤ k ≤ s` strictly inside `(x1, x2)`. -/
private structure PullbackBState (s : Nat) where
  dim : Nat
  field : FinFieldExt Rational dim
  ord : ArchimedeanOrderedField (AlgElem field.toFinAlgebra)
  incl : AlgHom windowPeriodThree.field.toFinAlgebra field.toFinAlgebra
  incl_pos : ∀ {x}, windowPeriodThree.ord.Pos x → ord.Pos (incl.toFun x)
  u : AlgElem field.toFinAlgebra
  v : AlgElem field.toFinAlgebra
  laws : PullbackBLaws s ord incl u v

private def buildPullbackB : (s : Nat) → PullbackBState s
  | 0 =>
      { dim := windowPeriodThree.dim
        field := windowPeriodThree.field
        ord := windowPeriodThree.ord
        incl := AlgHom.id windowPeriodThree.field.toFinAlgebra
        incl_pos := id
        u := windowPeriodThree.x1
        v := windowPeriodThree.x2
        laws :=
          { x1_le_u := Or.inl (by change windowPeriodThree.x1 - windowPeriodThree.x1 = 0; ring1)
            u_lt_v := windowPeriodThree.bounds.lt12
            v_le_x2 := Or.inl (by change windowPeriodThree.x2 - windowPeriodThree.x2 = 0; ring1)
            v_lt_x2_of_pos := fun h => False.elim (Nat.lt_irrefl 0 h)
            x1_lt_u_of_two := fun h => False.elim (by omega0)
            endpoints := Or.inl ⟨windowPeriodThree.laws.map12, windowPeriodThree.laws.map20⟩
            interior := fun ord2 ψ _ t htU htV k hk => by
              have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
              subst hk0; exact ⟨htU, htV⟩ } }
  | s + 1 =>
      let prev := buildPullbackB s
      have hX0X1 : prev.ord.Pos (prev.incl.toFun windowPeriodThree.x1 - prev.incl.toFun windowPeriodThree.x0) := by
        have h := prev.incl_pos windowPeriodThree.bounds.lt01; rwa [← algHom_sub_qw] at h
      have huGe0 : prev.ord.Nonneg (prev.u - prev.incl.toFun windowPeriodThree.x0) :=
        Or.inr (pos_of_pos_add_nonneg prev.ord hX0X1 prev.laws.x1_le_u)
      have huLe2 : prev.ord.Nonneg (prev.incl.toFun windowPeriodThree.x2 - prev.u) :=
        Or.inr (pos_of_pos_add_nonneg prev.ord prev.laws.u_lt_v prev.laws.v_le_x2)
      let pU := preimageOnB prev.field prev.ord prev.incl prev.incl_pos prev.u huGe0 huLe2
      let ι1 := pU.step.comp prev.incl
      have hι1Pos : ∀ {x}, windowPeriodThree.ord.Pos x → pU.ord'.Pos (ι1.toFun x) := fun hx =>
        pU.step_pos (prev.incl_pos hx)
      have hvGe0 : pU.ord'.Nonneg (pU.step.toFun prev.v - ι1.toFun windowPeriodThree.x0) := by
        have h1 : prev.ord.Pos (prev.v - prev.incl.toFun windowPeriodThree.x0) :=
          pos_of_nonneg_add_pos prev.ord huGe0 prev.laws.u_lt_v
        have h2 := pU.step_pos h1; rw [← algHom_sub_qw] at h2; exact Or.inr h2
      have hvLe2 : pU.ord'.Nonneg (ι1.toFun windowPeriodThree.x2 - pU.step.toFun prev.v) := by
        have h := incl_nonneg_qw pU.step_pos prev.laws.v_le_x2; rwa [← algHom_sub_qw] at h
      let pV := preimageOnB pU.field pU.ord' ι1 hι1Pos (pU.step.toFun prev.v) hvGe0 hvLe2
      let stepAll := pV.step.comp pU.step
      let ι2 := stepAll.comp prev.incl
      have hStepPos : ∀ {x}, prev.ord.Pos x → pV.ord'.Pos (stepAll.toFun x) := fun hx =>
        pV.step_pos (pU.step_pos hx)
      have hι2Pos : ∀ {x}, windowPeriodThree.ord.Pos x → pV.ord'.Pos (ι2.toFun x) := fun hx =>
        hStepPos (prev.incl_pos hx)
      let u' := pV.pre
      let v' := pV.step.toFun pU.pre
      have hFU' : logisticMap (ι2.toFun windowPeriodThree.r) u' = stepAll.toFun prev.v := pV.maps_to
      have hFV' : logisticMap (ι2.toFun windowPeriodThree.r) v' = stepAll.toFun prev.u := by
        dsimp only [v', stepAll, ι2]
        change logisticMap (pV.step.toFun (pU.step.toFun (prev.incl.toFun windowPeriodThree.r)))
          (pV.step.toFun pU.pre) = pV.step.toFun (pU.step.toFun prev.u)
        rw [← algHom_logisticMap, pU.maps_to]
      have hU'GeX1 : pV.ord'.Nonneg (u' - ι2.toFun windowPeriodThree.x1) := pV.ge_x1
      have hV'GeX1 : pV.ord'.Nonneg (v' - ι2.toFun windowPeriodThree.x1) := by
        have h := incl_nonneg_qw pV.step_pos pU.ge_x1; rwa [← algHom_sub_qw] at h
      have hV'LeX2 : pV.ord'.Nonneg (ι2.toFun windowPeriodThree.x2 - v') := by
        have h := incl_nonneg_qw pV.step_pos pU.le_x2; rwa [← algHom_sub_qw] at h
      have hU'LtV' : pV.ord'.Pos (v' - u') := by
        have hImgPos : pV.ord'.Pos (logisticMap (ι2.toFun windowPeriodThree.r) u' -
            logisticMap (ι2.toFun windowPeriodThree.r) v') := by
          rw [hFU', hFV', algHom_sub_qw]; exact hStepPos prev.laws.u_lt_v
        have hRPos := map_r_pos (ord := pV.ord') (ι := ι2) hι2Pos
        have hSumGt1 : pV.ord'.Pos ((u' + v') - 1) := by
          have h1 := map_one_half_lt_x1 (ord := pV.ord') (ι := ι2) hι2Pos
          have hU := pos_of_pos_add_nonneg pV.ord' h1 hU'GeX1
          have hV := pos_of_pos_add_nonneg pV.ord' h1 hV'GeX1
          have hAdd := pV.ord'.pos_add hU hV
          have h2H : AlgElem.scalar (A := pV.field.toFinAlgebra) (1 / 2) + AlgElem.scalar (1 / 2) = 1 := by
            rw [← AlgElem.scalar_add, ← AlgElem.scalar_one]; exact congrArg AlgElem.scalar (by decide +kernel)
          have hEq : (u' - AlgElem.scalar (1 / 2)) + (v' - AlgElem.scalar (1 / 2)) = (u' + v') - 1 := by
            rw [← h2H]; ring1
          rwa [hEq] at hAdd
        have hFac : logisticMap (ι2.toFun windowPeriodThree.r) u' -
            logisticMap (ι2.toFun windowPeriodThree.r) v' =
            (v' - u') * (ι2.toFun windowPeriodThree.r * ((u' + v') - 1)) := by
          unfold logisticMap; ring1
        rw [hFac] at hImgPos
        exact pV.ord'.pos_of_pos_mul_right (pV.ord'.pos_mul hRPos hSumGt1) hImgPos
      { dim := pV.dim
        field := pV.field
        ord := pV.ord'
        incl := ι2
        incl_pos := hι2Pos
        u := u'
        v := v'
        laws :=
          { x1_le_u := hU'GeX1
            u_lt_v := hU'LtV'
            v_le_x2 := hV'LeX2
            v_lt_x2_of_pos := fun _ => by
              cases hV'LeX2 with
              | inr hp => exact hp
              | inl h0 =>
                  exfalso
                  have hvEq : v' = ι2.toFun windowPeriodThree.x2 := by
                    calc v' = ι2.toFun windowPeriodThree.x2 - (ι2.toFun windowPeriodThree.x2 - v') := by ring1
                      _ = ι2.toFun windowPeriodThree.x2 - 0 := by rw [h0]
                      _ = ι2.toFun windowPeriodThree.x2 := by ring1
                  have hImg0 : stepAll.toFun prev.u = ι2.toFun windowPeriodThree.x0 := by
                    rw [← hFV', hvEq, ← algHom_logisticMap, windowPeriodThree.laws.map20]
                  have hGt0 : pV.ord'.Pos (stepAll.toFun prev.u - ι2.toFun windowPeriodThree.x0) := by
                    have h := hStepPos (pos_of_pos_add_nonneg prev.ord hX0X1 prev.laws.x1_le_u)
                    rwa [← algHom_sub_qw] at h
                  rw [hImg0] at hGt0
                  have hZ : ι2.toFun windowPeriodThree.x0 - ι2.toFun windowPeriodThree.x0 = 0 := by ring1
                  rw [hZ] at hGt0; exact pV.ord'.not_pos_zero hGt0
            x1_lt_u_of_two := fun h2 => by
              cases hU'GeX1 with
              | inr hp => exact hp
              | inl h0 =>
                  exfalso
                  have huEq : u' = ι2.toFun windowPeriodThree.x1 := by
                    calc u' = (u' - ι2.toFun windowPeriodThree.x1) + ι2.toFun windowPeriodThree.x1 := by ring1
                      _ = 0 + ι2.toFun windowPeriodThree.x1 := by rw [h0]
                      _ = ι2.toFun windowPeriodThree.x1 := by ring1
                  have hImg2 : stepAll.toFun prev.v = ι2.toFun windowPeriodThree.x2 := by
                    rw [← hFU', huEq, ← algHom_logisticMap, windowPeriodThree.laws.map12]
                  have hLt2 : pV.ord'.Pos (ι2.toFun windowPeriodThree.x2 - stepAll.toFun prev.v) := by
                    have h := hStepPos (prev.laws.v_lt_x2_of_pos (by omega0))
                    rwa [← algHom_sub_qw] at h
                  rw [hImg2] at hLt2
                  have hZ : ι2.toFun windowPeriodThree.x2 - ι2.toFun windowPeriodThree.x2 = 0 := by ring1
                  rw [hZ] at hLt2; exact pV.ord'.not_pos_zero hLt2
            endpoints := by
              have hStepIter : ∀ x, iterLogistic (ι2.toFun windowPeriodThree.r) (s + 1) (stepAll.toFun x) =
                  stepAll.toFun (iterLogistic (prev.incl.toFun windowPeriodThree.r) (s + 1) x) := fun x =>
                (algHom_iterLogistic stepAll (prev.incl.toFun windowPeriodThree.r) x (s + 1)).symm
              have hU : iterLogistic (ι2.toFun windowPeriodThree.r) (s + 2) u' =
                  stepAll.toFun (iterLogistic (prev.incl.toFun windowPeriodThree.r) (s + 1) prev.v) := by
                rw [iterLogistic_succ_right, hFU', hStepIter prev.v]
              have hV : iterLogistic (ι2.toFun windowPeriodThree.r) (s + 2) v' =
                  stepAll.toFun (iterLogistic (prev.incl.toFun windowPeriodThree.r) (s + 1) prev.u) := by
                rw [iterLogistic_succ_right, hFV', hStepIter prev.u]
              rw [hU, hV]
              cases prev.laws.endpoints with
              | inl h => exact Or.inr ⟨congrArg stepAll.toFun h.2, congrArg stepAll.toFun h.1⟩
              | inr h => exact Or.inl ⟨congrArg stepAll.toFun h.2, congrArg stepAll.toFun h.1⟩
            interior := fun {d2} {F2} ord2 ψ hψPos t htU htV k hk => by
              cases k with
              | zero =>
                  have hU1 := incl_nonneg_qw hψPos hU'GeX1; rw [← algHom_sub_qw] at hU1
                  have hV2 := incl_nonneg_qw hψPos hV'LeX2; rw [← algHom_sub_qw] at hV2
                  exact ⟨pos_of_nonneg_add_pos ord2 hU1 htU, pos_of_pos_add_nonneg ord2 htV hV2⟩
              | succ m =>
                  rw [iterLogistic_succ_right]
                  let ψAll := ψ.comp stepAll
                  have hψAllPos : ∀ {x}, prev.ord.Pos x → ord2.Pos (ψAll.toFun x) := fun hx =>
                    hψPos (hStepPos hx)
                  have hι3Pos : ∀ {x}, windowPeriodThree.ord.Pos x → ord2.Pos ((ψ.comp ι2).toFun x) := fun hx =>
                    hψPos (hι2Pos hx)
                  have hRPos := map_r_pos (ord := ord2) (ι := ψ.comp ι2) hι3Pos
                  have hHalfLtX1 := map_one_half_lt_x1 (ord := ord2) (ι := ψ.comp ι2) hι3Pos
                  have hU1 := incl_nonneg_qw hψPos hU'GeX1; rw [← algHom_sub_qw] at hU1
                  have hV1 := incl_nonneg_qw hψPos hV'GeX1; rw [← algHom_sub_qw] at hV1
                  have hUGtHalf : ord2.Pos (ψ.toFun u' - AlgElem.scalar (1 / 2)) :=
                    pos_of_pos_add_nonneg ord2 hHalfLtX1 hU1
                  have hTGtHalf : ord2.Pos (t - AlgElem.scalar (1 / 2)) := ord2.lt_trans hUGtHalf htU
                  have hVGtHalf : ord2.Pos (ψ.toFun v' - AlgElem.scalar (1 / 2)) :=
                    pos_of_pos_add_nonneg ord2 hHalfLtX1 hV1
                  have h2H : AlgElem.scalar (A := F2.toFinAlgebra) (1 / 2) + AlgElem.scalar (1 / 2) = 1 := by
                    rw [← AlgElem.scalar_add, ← AlgElem.scalar_one]
                    exact congrArg AlgElem.scalar (by decide +kernel)
                  have hSum1 : ord2.Pos ((ψ.toFun u' + t) - 1) := by
                    have h := ord2.pos_add hUGtHalf hTGtHalf
                    have hEq : (ψ.toFun u' - AlgElem.scalar (1 / 2)) + (t - AlgElem.scalar (1 / 2)) =
                        (ψ.toFun u' + t) - 1 := by rw [← h2H]; ring1
                    rwa [hEq] at h
                  have hSum2 : ord2.Pos ((t + ψ.toFun v') - 1) := by
                    have h := ord2.pos_add hTGtHalf hVGtHalf
                    have hEq : (t - AlgElem.scalar (1 / 2)) + (ψ.toFun v' - AlgElem.scalar (1 / 2)) =
                        (t + ψ.toFun v') - 1 := by rw [← h2H]; ring1
                    rwa [hEq] at h
                  have hFtLtV :
                      ord2.Pos (ψAll.toFun prev.v - logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) t) := by
                    have h := logisticMap_strict_dec_right ord2 hRPos htU hSum1
                    change ord2.Pos (logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) (ψ.toFun u') -
                      logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) t) at h
                    have hEq : logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) (ψ.toFun u') =
                        ψAll.toFun prev.v := by
                      rw [← algHom_logisticMap, hFU']; rfl
                    rwa [hEq] at h
                  have hFtGtU :
                      ord2.Pos (logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) t - ψAll.toFun prev.u) := by
                    have h := logisticMap_strict_dec_right ord2 hRPos htV hSum2
                    change ord2.Pos (logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) t -
                      logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) (ψ.toFun v')) at h
                    have hEq : logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) (ψ.toFun v') =
                        ψAll.toFun prev.u := by
                      rw [← algHom_logisticMap, hFV']; rfl
                    rwa [hEq] at h
                  exact prev.laws.interior ord2 ψAll hψAllPos
                    (logisticMap (ψ.toFun (ι2.toFun windowPeriodThree.r)) t)
                    hFtGtU hFtLtV m (Nat.le_of_succ_le_succ hk) } }

/-- Construct an exact minimal period-`n` algebraic orbit of `f_r(x) = (1 + 2√2) x (1 - x)` inside
a finite-dimensional Archimedean ordered extension of `ℚ`, for every `n ≥ 1`. -/
def windowPeriodicOrbit (n : Nat) (hn : 0 < n) : WindowPeriodicOrbit n :=
  match n, hn with
  | 1, _ =>
      let w := windowPeriodThree
      have hrPos : w.ord.Pos w.r := windowPeriodThree_r_pos
      let p1 : AlgElem w.field.toFinAlgebra := 1 - w.r⁻¹
      { dim := w.dim, field := w.field, ord := w.ord
        sqrt2 := w.embedding.sqrt2, sqrt2_sq := w.embedding.sqrt2_sq, sqrt2_pos := w.embedding.sqrt2_pos
        point := p1
        periodic := by
          dsimp only [p1]; rw [← w.embedding.r_eq]; unfold iterLogistic logisticMap
          have hInv := ExplicitField.mul_inv_cancel w.r (w.ord.pos_ne_zero hrPos)
          calc w.r * (1 - w.r⁻¹) * (1 - (1 - w.r⁻¹))
              = (w.r * w.r⁻¹) * (1 - w.r⁻¹) := by ring1
            _ = 1 * (1 - w.r⁻¹) := by rw [hInv]
            _ = 1 - w.r⁻¹ := by ring1
        minimal := fun k hk1 hk2 => False.elim (by omega0) }
  | 2, _ =>
      let w := windowPeriodThree
      let g : DensePolynomial (AlgElem w.field.toFinAlgebra) := ⟨[w.r * w.r, -(w.r * (w.r + 1)), w.r + 1]⟩
      have hgEval : ∀ t : AlgElem w.field.toFinAlgebra,
          g.eval t = w.r * w.r * t ^ 2 - w.r * (w.r + 1) * t + (w.r + 1) := fun t => by
        change ((0 * t + w.r * w.r) * t + (-(w.r * (w.r + 1)))) * t + (w.r + 1) = _; ring1
      have hScPos : ∀ {q : Rational}, (0 : Rational) < q →
          w.ord.Pos (AlgElem.scalar (A := w.field.toFinAlgebra) q) := fun {q} hq => by
        rw [← algHom_scalar_qw w.embedding.inclQ2 q]; exact w.embedding.inclQ2_pos (pos_scalar_Q2 hq)
      have hrPos : w.ord.Pos w.r := windowPeriodThree_r_pos
      have hrGt195 : w.ord.Pos (5 * w.r - 19) := by
        have hS2 := w.embedding.inclQ2_pos sqrt2Q2_bounds.1
        rw [← algHom_sub_qw, algHom_scalar_qw] at hS2
        have h5 : (5 : AlgElem w.field.toFinAlgebra) * AlgElem.scalar (7 / 5) = 7 := by
          rw [mul_scalar_div_nat (7 : Rational) 5, ← ofNat_eq_scalar 7]
        have hEq : 5 * w.r - 19 = 10 * (w.embedding.sqrt2 - AlgElem.scalar (7 / 5)) := by
          calc 5 * w.r - 19 = 5 * (1 + 2 * w.embedding.sqrt2) - 19 :=
                congrArg (fun x => 5 * x - 19) w.embedding.r_eq
            _ = 10 * w.embedding.sqrt2 - 2 * 7 := by ring1
            _ = 10 * w.embedding.sqrt2 - 2 * (5 * AlgElem.scalar (7 / 5)) := by rw [h5]
            _ = 10 * (w.embedding.sqrt2 - AlgElem.scalar (7 / 5)) := by ring1
        rw [hEq]; exact w.ord.pos_mul (ord_pos_ofNat w.ord 10) hS2
      have hrGt3 : w.ord.Pos (w.r - 3) := by
        apply w.ord.pos_of_pos_mul_left (ord_pos_ofNat w.ord 5)
        have hEq : 5 * (w.r - 3) = (5 * w.r - 19) + 4 := by ring1
        rw [hEq]; exact w.ord.pos_add hrGt195 (ord_pos_ofNat w.ord 4)
      have hg0 : w.ord.Pos (g.eval 0) := by
        rw [hgEval 0]; have hEq : w.r * w.r * 0 ^ 2 - w.r * (w.r + 1) * 0 + (w.r + 1) = w.r + 1 := by ring1
        rw [hEq]; exact w.ord.pos_add hrPos w.ord.pos_one
      have hgHalf : w.ord.Pos (-(g.eval (AlgElem.scalar (1 / 2)))) := by
        rw [hgEval]
        apply w.ord.pos_of_pos_mul_left (ord_pos_ofNat w.ord 100)
        have h2H : (2 : AlgElem w.field.toFinAlgebra) * AlgElem.scalar (1 / 2) = 1 := by
          rw [mul_scalar_div_nat (1 : Rational) 2, AlgElem.scalar_one]
        have h4H : (4 : AlgElem w.field.toFinAlgebra) * (AlgElem.scalar (1 / 2)) ^ 2 = 1 := by
          calc (4 : AlgElem w.field.toFinAlgebra) * (AlgElem.scalar (1 / 2)) ^ 2
              = (2 * AlgElem.scalar (1 / 2)) * (2 * AlgElem.scalar (1 / 2)) := by ring1
            _ = 1 * 1 := by rw [h2H]
            _ = 1 := by ring1
        have hEq : 100 * (-(w.r * w.r * (AlgElem.scalar (1 / 2)) ^ 2 -
            w.r * (w.r + 1) * AlgElem.scalar (1 / 2) + (w.r + 1))) =
            (5 * w.r - 19) * (5 * w.r - 19) + 28 * (5 * w.r - 19) + 71 := by
          calc 100 * (-(w.r * w.r * (AlgElem.scalar (1 / 2)) ^ 2 -
                  w.r * (w.r + 1) * AlgElem.scalar (1 / 2) + (w.r + 1)))
              = -(25 * w.r * w.r * (4 * (AlgElem.scalar (1 / 2)) ^ 2) -
                  50 * w.r * (w.r + 1) * (2 * AlgElem.scalar (1 / 2)) + 100 * (w.r + 1)) := by ring1
            _ = -(25 * w.r * w.r * 1 - 50 * w.r * (w.r + 1) * 1 + 100 * (w.r + 1)) := by rw [h4H, h2H]
            _ = (5 * w.r - 19) * (5 * w.r - 19) + 28 * (5 * w.r - 19) + 71 := by ring1
        rw [hEq]
        exact w.ord.pos_add (w.ord.pos_add (w.ord.pos_mul hrGt195 hrGt195)
          (w.ord.pos_mul (ord_pos_ofNat w.ord 28) hrGt195)) (ord_pos_ofNat w.ord 71)
      have hgNz : g.isZero = false := poly_isZero_false_of_eval_ne_zero (w.ord.pos_ne_zero hg0)
      have hInt : w.ord.Pos (AlgElem.scalar (1 / 2) - 0) := by
        have hEq : AlgElem.scalar (A := w.field.toFinAlgebra) (1 / 2) - 0 = AlgElem.scalar (1 / 2) := by ring1
        rw [hEq]; exact hScPos (by decide +kernel)
      have hSign : w.ord.Pos (-(g.eval 0 * g.eval (AlgElem.scalar (1 / 2)))) := by
        have hEq : -(g.eval 0 * g.eval (AlgElem.scalar (1 / 2))) =
            g.eval 0 * (-(g.eval (AlgElem.scalar (1 / 2)))) := by ring1
        rw [hEq]; exact w.ord.pos_mul hg0 hgHalf
      let ext := adjoinOrderedRoot w.field w.ord g hgNz 0 (AlgElem.scalar (1 / 2)) hInt hSign
      let s2' := ext.incl.toFun w.embedding.sqrt2
      let r' := 1 + 2 * s2'
      have hr'Eq : r' = ext.incl.toFun w.r := by
        have h := congrArg ext.incl.toFun w.embedding.r_eq
        rw [ext.incl.map_add, ext.incl.map_one, ext.incl.map_mul, algHom_ofNat_qw ext.incl 2] at h
        exact h.symm
      have hRootEq : r' * r' * ext.root ^ 2 - r' * (r' + 1) * ext.root + (r' + 1) = 0 := by
        have hR := ext.is_root
        have hEv : evalPolyRing ext.incl.ringMap g ext.root =
            r' * r' * ext.root ^ 2 - r' * (r' + 1) * ext.root + (r' + 1) := by
          change ((0 * ext.root + ext.incl.toFun (w.r * w.r)) * ext.root +
            ext.incl.toFun (-(w.r * (w.r + 1)))) * ext.root + ext.incl.toFun (w.r + 1) = _
          rw [algHom_neg_qw, ext.incl.map_mul, ext.incl.map_mul, ext.incl.map_add, ext.incl.map_one, ← hr'Eq]
          ring1
        rwa [hEv] at hR
      { dim := ext.dim, field := ext.field, ord := ext.ord
        sqrt2 := s2'
        sqrt2_sq := by
          dsimp only [s2']; rw [← ext.incl.map_mul, w.embedding.sqrt2_sq, algHom_ofNat_qw ext.incl 2]
        sqrt2_pos := ext.incl_pos w.embedding.sqrt2_pos
        point := ext.root
        periodic := by
          have hId : iterLogistic r' 2 ext.root - ext.root =
              (-ext.root * (r' * ext.root - (r' - 1))) *
                (r' * r' * ext.root ^ 2 - r' * (r' + 1) * ext.root + (r' + 1)) := by
            change logisticMap r' (logisticMap r' ext.root) - ext.root = _
            unfold logisticMap; ring1
          rw [hRootEq, mul_zero] at hId
          calc iterLogistic r' 2 ext.root = (iterLogistic r' 2 ext.root - ext.root) + ext.root := by ring1
            _ = 0 + ext.root := by rw [hId]
            _ = ext.root := by ring1
        minimal := fun k hk1 hk2 => by
          have hk : k = 1 := by omega0
          subst hk
          intro hFix
          have hP0 : ext.ord.Pos ext.root := by
            have h := ext.gt_lower; rw [ext.incl.map_zero] at h
            have hEq : ext.root - 0 = ext.root := by ring1
            rwa [hEq] at h
          have hPLtHalf : ext.ord.Pos (AlgElem.scalar (1 / 2) - ext.root) := by
            have h := ext.lt_upper; rwa [algHom_scalar_qw] at h
          have hR'Gt2 : ext.ord.Pos (r' - 2) := by
            have h := ext.incl_pos hrGt3
            rw [← algHom_sub_qw, algHom_ofNat_qw ext.incl 3, ← hr'Eq] at h
            have h2 := ext.ord.pos_add h ext.ord.pos_one
            have hEq : (r' - 3) + 1 = r' - 2 := by ring1
            rwa [hEq] at h2
          have hR'Pos : ext.ord.Pos r' := by
            have h := ext.ord.pos_add hR'Gt2 (ord_pos_ofNat ext.ord 2)
            have hEq : (r' - 2) + 2 = r' := by ring1
            rwa [hEq] at h
          have hDiffPos : ext.ord.Pos (iterLogistic r' 1 ext.root - ext.root) := by
            have h2H : (2 : AlgElem ext.field.toFinAlgebra) * AlgElem.scalar (1 / 2) = 1 := by
              rw [mul_scalar_div_nat (1 : Rational) 2, AlgElem.scalar_one]
            have hHalfPos : ext.ord.Pos (AlgElem.scalar (A := ext.field.toFinAlgebra) (1 / 2)) := by
              apply ext.ord.pos_of_pos_mul_left (ord_pos_ofNat ext.ord 2)
              rw [h2H]; exact ext.ord.pos_one
            have hEq : iterLogistic r' 1 ext.root - ext.root =
                ext.root * (r' * (AlgElem.scalar (1 / 2) - ext.root) + (r' - 2) * AlgElem.scalar (1 / 2)) := by
              unfold iterLogistic logisticMap
              calc r' * ext.root * (1 - ext.root) - ext.root
                  = ext.root * (r' * (1 - ext.root) - 1) := by ring1
                _ = ext.root * (r' * (2 * AlgElem.scalar (1 / 2) - ext.root) - 2 * AlgElem.scalar (1 / 2)) := by
                      rw [h2H]
                _ = ext.root * (r' * (AlgElem.scalar (1 / 2) - ext.root) + (r' - 2) * AlgElem.scalar (1 / 2)) := by
                      ring1
            rw [hEq]
            exact ext.ord.pos_mul hP0 (ext.ord.pos_add (ext.ord.pos_mul hR'Pos hPLtHalf)
              (ext.ord.pos_mul hR'Gt2 hHalfPos))
          rw [hFix] at hDiffPos
          have hZ : ext.root - ext.root = 0 := by ring1
          rw [hZ] at hDiffPos; exact ext.ord.not_pos_zero hDiffPos }
  | 3, _ =>
      let w := windowPeriodThree
      { dim := w.dim, field := w.field, ord := w.ord
        sqrt2 := w.embedding.sqrt2, sqrt2_sq := w.embedding.sqrt2_sq, sqrt2_pos := w.embedding.sqrt2_pos
        point := w.x0
        periodic := by
          change logisticMap (1 + 2 * w.embedding.sqrt2)
            (logisticMap (1 + 2 * w.embedding.sqrt2)
              (logisticMap (1 + 2 * w.embedding.sqrt2) w.x0)) = w.x0
          rw [← w.embedding.r_eq, w.laws.map01, w.laws.map12, w.laws.map20]
        minimal := fun k hk1 hk2 => by
          have h12 : k = 1 ∨ k = 2 := by omega0
          cases h12 with
          | inl h1 =>
              subst h1
              change logisticMap (1 + 2 * w.embedding.sqrt2) w.x0 ≠ w.x0
              rw [← w.embedding.r_eq, w.laws.map01]
              intro hEq
              have h0 : w.ord.Pos (w.x1 - w.x0) := w.bounds.lt01
              rw [hEq] at h0
              have hZ : w.x0 - w.x0 = 0 := by ring1
              rw [hZ] at h0; exact w.ord.not_pos_zero h0
          | inr h2 =>
              subst h2
              change logisticMap (1 + 2 * w.embedding.sqrt2)
                (logisticMap (1 + 2 * w.embedding.sqrt2) w.x0) ≠ w.x0
              rw [← w.embedding.r_eq, w.laws.map01, w.laws.map12]
              intro hEq
              have h0 : w.ord.Pos (w.x2 - w.x0) := w.ord.lt_trans w.bounds.lt01 w.bounds.lt12
              rw [hEq] at h0
              have hZ : w.x0 - w.x0 = 0 := by ring1
              rw [hZ] at h0; exact w.ord.not_pos_zero h0 }
  | m + 4, _ =>
      let st := buildPullbackB (m + 2)
      have huGtX1 : st.ord.Pos (st.u - st.incl.toFun windowPeriodThree.x1) := st.laws.x1_lt_u_of_two (by omega0)
      have hvLtX2 : st.ord.Pos (st.incl.toFun windowPeriodThree.x2 - st.v) := st.laws.v_lt_x2_of_pos (by omega0)
      have huLtX2 : st.ord.Pos (st.incl.toFun windowPeriodThree.x2 - st.u) := st.ord.lt_trans st.laws.u_lt_v hvLtX2
      have hvGtX1 : st.ord.Pos (st.v - st.incl.toFun windowPeriodThree.x1) := st.ord.lt_trans huGtX1 st.laws.u_lt_v
      let pA := preimageOnA st.field st.ord st.incl st.incl_pos st.u huGtX1 huLtX2
      let ιA := pA.step.comp st.incl
      have hιAPos : ∀ {x}, windowPeriodThree.ord.Pos x → pA.ord'.Pos (ιA.toFun x) := fun hx =>
        pA.step_pos (st.incl_pos hx)
      have hvGtX1A : pA.ord'.Pos (pA.step.toFun st.v - ιA.toFun windowPeriodThree.x1) := by
        have h := pA.step_pos hvGtX1; rwa [← algHom_sub_qw] at h
      have hvLtX2A : pA.ord'.Pos (ιA.toFun windowPeriodThree.x2 - pA.step.toFun st.v) := by
        have h := pA.step_pos hvLtX2; rwa [← algHom_sub_qw] at h
      let pB := preimageOnA pA.field pA.ord' ιA hιAPos (pA.step.toFun st.v) hvGtX1A hvLtX2A
      let stepAB := pB.step.comp pA.step
      let ιAB := stepAB.comp st.incl
      have hStepABPos : ∀ {x}, st.ord.Pos x → pB.ord'.Pos (stepAB.toFun x) := fun hx =>
        pB.step_pos (pA.step_pos hx)
      have hιABPos : ∀ {x}, windowPeriodThree.ord.Pos x → pB.ord'.Pos (ιAB.toFun x) := fun hx =>
        hStepABPos (st.incl_pos hx)
      let rAB := ιAB.toFun windowPeriodThree.r
      let a := pB.step.toFun pA.pre
      let b := pB.pre
      have hFA : logisticMap rAB a = stepAB.toFun st.u := by
        dsimp only [rAB, a, stepAB, ιAB]
        change logisticMap (pB.step.toFun (pA.step.toFun (st.incl.toFun windowPeriodThree.r)))
          (pB.step.toFun pA.pre) = pB.step.toFun (pA.step.toFun st.u)
        rw [← algHom_logisticMap, pA.maps_to]
      have hFB : logisticMap rAB b = stepAB.toFun st.v := pB.maps_to
      have haGtX0 : pB.ord'.Pos (a - ιAB.toFun windowPeriodThree.x0) := by
        have h := pB.step_pos pA.gt_x0; rwa [← algHom_sub_qw] at h
      have haLtHalf : pB.ord'.Pos (AlgElem.scalar (1 / 2) - a) := by
        have h := pB.step_pos pA.lt_half; rwa [← algHom_sub_qw, algHom_scalar_qw] at h
      have hbLtHalf : pB.ord'.Pos (AlgElem.scalar (1 / 2) - b) := pB.lt_half
      have haLtB : pB.ord'.Pos (b - a) := by
        have hImg : pB.ord'.Pos (logisticMap rAB b - logisticMap rAB a) := by
          rw [hFB, hFA, algHom_sub_qw]; exact hStepABPos st.laws.u_lt_v
        have h2H : AlgElem.scalar (A := pB.field.toFinAlgebra) (1 / 2) + AlgElem.scalar (1 / 2) = 1 := by
          rw [← AlgElem.scalar_add, ← AlgElem.scalar_one]; exact congrArg AlgElem.scalar (by decide +kernel)
        have hSumLt1 : pB.ord'.Pos (1 - (a + b)) := by
          have h := pB.ord'.pos_add haLtHalf hbLtHalf
          have hEq : (AlgElem.scalar (1 / 2) - a) + (AlgElem.scalar (1 / 2) - b) = 1 - (a + b) := by
            rw [← h2H]; ring1
          rwa [hEq] at h
        have hFac : logisticMap rAB b - logisticMap rAB a = (b - a) * (rAB * (1 - (a + b))) := by
          unfold logisticMap; ring1
        rw [hFac] at hImg
        exact pB.ord'.pos_of_pos_mul_right
          (pB.ord'.pos_mul (map_r_pos (ord := pB.ord') (ι := ιAB) hιABPos) hSumLt1) hImg
      have hbGtX0 : pB.ord'.Pos (b - ιAB.toFun windowPeriodThree.x0) := pB.ord'.lt_trans haGtX0 haLtB
      have hHalfLtX2 : pB.ord'.Pos (ιAB.toFun windowPeriodThree.x2 - AlgElem.scalar (1 / 2)) := by
        have h1 := map_one_half_lt_x1 (ord := pB.ord') (ι := ιAB) hιABPos
        have h2 := hιABPos windowPeriodThree.bounds.lt12; rw [← algHom_sub_qw] at h2
        exact pB.ord'.lt_trans h1 h2
      have haLtX2 : pB.ord'.Pos (ιAB.toFun windowPeriodThree.x2 - a) := pB.ord'.lt_trans haLtHalf hHalfLtX2
      have hbLtX2 : pB.ord'.Pos (ιAB.toFun windowPeriodThree.x2 - b) := pB.ord'.lt_trans hbLtHalf hHalfLtX2
      let P : DensePolynomial (AlgElem pB.field.toFinAlgebra) :=
        iterLogisticPoly rAB (m + 4) - ⟨[1, 0]⟩
      have hPEval : ∀ t : AlgElem pB.field.toFinAlgebra, P.eval t = iterLogistic rAB (m + 4) t - t := fun t => by
        dsimp only [P]; rw [DensePolynomial.eval_sub, iterLogisticPoly_eval]
        have hX : (⟨[1, 0]⟩ : DensePolynomial (AlgElem pB.field.toFinAlgebra)).eval t = t := by
          change (0 * t + 1) * t + 0 = t; ring1
        rw [hX]
      have hIterA : iterLogistic rAB (m + 4) a =
          stepAB.toFun (iterLogistic (st.incl.toFun windowPeriodThree.r) (m + 3) st.u) := by
        rw [iterLogistic_succ_right, hFA]
        exact (algHom_iterLogistic stepAB (st.incl.toFun windowPeriodThree.r) st.u (m + 3)).symm
      have hIterB : iterLogistic rAB (m + 4) b =
          stepAB.toFun (iterLogistic (st.incl.toFun windowPeriodThree.r) (m + 3) st.v) := by
        rw [iterLogistic_succ_right, hFB]
        exact (algHom_iterLogistic stepAB (st.incl.toFun windowPeriodThree.r) st.v (m + 3)).symm
      have hPSign : pB.ord'.Pos (-(P.eval a * P.eval b)) := by
        rw [hPEval a, hPEval b, hIterA, hIterB]
        cases st.laws.endpoints with
        | inl h =>
            rw [h.1, h.2]
            change pB.ord'.Pos (-((ιAB.toFun windowPeriodThree.x2 - a) * (ιAB.toFun windowPeriodThree.x0 - b)))
            have hEq : -((ιAB.toFun windowPeriodThree.x2 - a) * (ιAB.toFun windowPeriodThree.x0 - b)) =
                (ιAB.toFun windowPeriodThree.x2 - a) * (b - ιAB.toFun windowPeriodThree.x0) := by ring1
            rw [hEq]; exact pB.ord'.pos_mul haLtX2 hbGtX0
        | inr h =>
            rw [h.1, h.2]
            change pB.ord'.Pos (-((ιAB.toFun windowPeriodThree.x0 - a) * (ιAB.toFun windowPeriodThree.x2 - b)))
            have hEq : -((ιAB.toFun windowPeriodThree.x0 - a) * (ιAB.toFun windowPeriodThree.x2 - b)) =
                (a - ιAB.toFun windowPeriodThree.x0) * (ιAB.toFun windowPeriodThree.x2 - b) := by ring1
            rw [hEq]; exact pB.ord'.pos_mul haGtX0 hbLtX2
      have hPNz : P.isZero = false := by
        have hPaNe : P.eval a ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hPSign
          have hZ : -(0 : AlgElem pB.field.toFinAlgebra) = 0 := by ring1
          rw [hZ] at hPSign; exact pB.ord'.not_pos_zero hPSign
        exact poly_isZero_false_of_eval_ne_zero hPaNe
      let ext := adjoinOrderedRoot pB.field pB.ord' P hPNz a b haLtB hPSign
      let ψAB := ext.incl.comp stepAB
      let ιAll := ext.incl.comp ιAB
      have hψABPos : ∀ {x}, st.ord.Pos x → ext.ord.Pos (ψAB.toFun x) := fun hx =>
        ext.incl_pos (hStepABPos hx)
      have hιAllPos : ∀ {x}, windowPeriodThree.ord.Pos x → ext.ord.Pos (ιAll.toFun x) := fun hx =>
        ext.incl_pos (hιABPos hx)
      let s2F := ιAll.toFun windowPeriodThree.embedding.sqrt2
      let rF := 1 + 2 * s2F
      have hrFEq : rF = ext.incl.toFun rAB := by
        have h := congrArg ιAll.toFun windowPeriodThree.embedding.r_eq
        rw [ιAll.map_add, ιAll.map_one, ιAll.map_mul, algHom_ofNat_qw ιAll 2] at h
        exact h.symm
      { dim := ext.dim, field := ext.field, ord := ext.ord
        sqrt2 := s2F
        sqrt2_sq := by
          dsimp only [s2F]; rw [← ιAll.map_mul, windowPeriodThree.embedding.sqrt2_sq, algHom_ofNat_qw ιAll 2]
        sqrt2_pos := hιAllPos windowPeriodThree.embedding.sqrt2_pos
        point := ext.root
        periodic := by
          have hR := ext.is_root
          have hMapIter : ∀ k : Nat,
              evalPolyRing ext.incl.ringMap (iterLogisticPoly rAB k) ext.root =
                iterLogistic rF k ext.root := by
            intro k
            induction k with
            | zero =>
                change (0 * ext.root + ext.incl.toFun 1) * ext.root + ext.incl.toFun 0 = ext.root
                rw [ext.incl.map_one, ext.incl.map_zero]; ring1
            | succ j ih =>
                unfold iterLogisticPoly iterLogistic logisticMap
                rw [evalPolyRing_mul pB.ord'.charZero, evalPolyRing_mul pB.ord'.charZero,
                  evalPolyRing_sub pB.ord'.charZero, ih]
                have hC : ∀ c : AlgElem pB.field.toFinAlgebra,
                    evalPolyRing ext.incl.ringMap (DensePolynomial.constant c) ext.root = ext.incl.toFun c :=
                  fun c => by
                    change 0 * ext.root + ext.incl.toFun c = ext.incl.toFun c; ring1
                rw [hC rAB, hC 1, ext.incl.map_one, ← hrFEq]
          have hEvP : evalPolyRing ext.incl.ringMap P ext.root =
              iterLogistic rF (m + 4) ext.root - ext.root := by
            dsimp only [P]
            rw [evalPolyRing_sub pB.ord'.charZero, hMapIter (m + 4)]
            have hX : evalPolyRing ext.incl.ringMap (⟨[1, 0]⟩ : DensePolynomial _) ext.root = ext.root := by
              change (0 * ext.root + ext.incl.toFun 1) * ext.root + ext.incl.toFun 0 = ext.root
              rw [ext.incl.map_one, ext.incl.map_zero]; ring1
            rw [hX]
          rw [hEvP] at hR
          calc iterLogistic rF (m + 4) ext.root
              = (iterLogistic rF (m + 4) ext.root - ext.root) + ext.root := by ring1
            _ = 0 + ext.root := by rw [hR]
            _ = ext.root := by ring1
        minimal := fun k hk1 hk2 => by
          cases k with
          | zero => exact False.elim (Nat.lt_irrefl 0 hk1)
          | succ j =>
              have hjLe : j ≤ m + 2 := by omega0
              have hpLtHalf : ext.ord.Pos (AlgElem.scalar (1 / 2) - ext.root) := by
                have hbH := ext.incl_pos hbLtHalf
                rw [← algHom_sub_qw, algHom_scalar_qw] at hbH
                exact ext.ord.lt_trans ext.lt_upper hbH
              have hHalfLtX1 := map_one_half_lt_x1 (ord := ext.ord) (ι := ιAll) hιAllPos
              have hPLtX1 : ext.ord.Pos (ιAll.toFun windowPeriodThree.x1 - ext.root) :=
                ext.ord.lt_trans hpLtHalf hHalfLtX1
              have h2H : AlgElem.scalar (A := ext.field.toFinAlgebra) (1 / 2) + AlgElem.scalar (1 / 2) = 1 := by
                rw [← AlgElem.scalar_add, ← AlgElem.scalar_one]; exact congrArg AlgElem.scalar (by decide +kernel)
              have haH : ext.ord.Pos (AlgElem.scalar (1 / 2) - ext.incl.toFun a) := by
                have h := ext.incl_pos haLtHalf; rwa [← algHom_sub_qw, algHom_scalar_qw] at h
              have hbH : ext.ord.Pos (AlgElem.scalar (1 / 2) - ext.incl.toFun b) := by
                have h := ext.incl_pos hbLtHalf; rwa [← algHom_sub_qw, algHom_scalar_qw] at h
              have hSum1 : ext.ord.Pos (1 - (ext.incl.toFun a + ext.root)) := by
                have h := ext.ord.pos_add haH hpLtHalf
                have hEq : (AlgElem.scalar (1 / 2) - ext.incl.toFun a) + (AlgElem.scalar (1 / 2) - ext.root) =
                    1 - (ext.incl.toFun a + ext.root) := by rw [← h2H]; ring1
                rwa [hEq] at h
              have hSum2 : ext.ord.Pos (1 - (ext.root + ext.incl.toFun b)) := by
                have h := ext.ord.pos_add hpLtHalf hbH
                have hEq : (AlgElem.scalar (1 / 2) - ext.root) + (AlgElem.scalar (1 / 2) - ext.incl.toFun b) =
                    1 - (ext.root + ext.incl.toFun b) := by rw [← h2H]; ring1
                rwa [hEq] at h
              have hRPos : ext.ord.Pos rF := by
                rw [hrFEq]; exact map_r_pos (ord := ext.ord) (ι := ιAll) hιAllPos
              have hFpGtU : ext.ord.Pos (logisticMap rF ext.root - ψAB.toFun st.u) := by
                have h := logisticMap_strict_inc_left ext.ord hRPos ext.gt_lower hSum1
                have hEq : logisticMap rF (ext.incl.toFun a) = ψAB.toFun st.u := by
                  rw [hrFEq, ← algHom_logisticMap, hFA]; rfl
                rwa [hEq] at h
              have hFpLtV : ext.ord.Pos (ψAB.toFun st.v - logisticMap rF ext.root) := by
                have h := logisticMap_strict_inc_left ext.ord hRPos ext.lt_upper hSum2
                have hEq : logisticMap rF (ext.incl.toFun b) = ψAB.toFun st.v := by
                  rw [hrFEq, ← algHom_logisticMap, hFB]; rfl
                rwa [hEq] at h
              have hInt := (st.laws.interior ext.ord ψAB hψABPos (logisticMap rF ext.root) hFpGtU hFpLtV j hjLe).1
              have hIterGtX1 : ext.ord.Pos (iterLogistic rF (j + 1) ext.root - ιAll.toFun windowPeriodThree.x1) := by
                rw [iterLogistic_succ_right]
                change ext.ord.Pos (iterLogistic (ext.incl.toFun rAB) j (logisticMap rF ext.root) -
                  ιAll.toFun windowPeriodThree.x1) at hInt
                rwa [← hrFEq] at hInt
              have hGtP : ext.ord.Pos (iterLogistic rF (j + 1) ext.root - ext.root) :=
                ext.ord.lt_trans hPLtX1 hIterGtX1
              intro hEq
              rw [hEq] at hGtP
              have hZ : ext.root - ext.root = 0 := by ring1
              rw [hZ] at hGtP; exact ext.ord.not_pos_zero hGtP }

end Purelib.Dynamics.Rational.QuadraticWindow
